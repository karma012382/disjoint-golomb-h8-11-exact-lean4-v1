/* search_matrix.c -- exhaustive search for families of disjoint Golomb rulers, bit-matrix method.

     search_matrix WEIGHTS THREADS J [I N]...

   For every requested cell (all cells with J marks in WEIGHTS by default) the program lists every Golomb ruler
   with J marks in {1,...,N} and decides whether I of them are pairwise disjoint.  One line per cell:

     I=.. J=.. N=.. rulers=.. first=.. NONE|FOUND seconds=.. nodes=n_I,...,n_0

   (first = number of first members to try, n_k = number of search nodes with k missing members; the numbers are
   the same for every number of threads when the answer is NONE).  A family that was found follows, one ruler per
   line.

   Method.  Give the cells symmetric weights w and a ruler R the cost c(R) = w(R) - b, where b is the smallest
   ruler weight.  The costs of a family add up to at most D = sum(w) - (the N - I*J smallest w) - I*b.  List the
   rulers by cost and choose the members of a family in this order: when k members are missing and the remaining
   budget is d, the next member costs at most d/k.  Mirror images are neighbours in the list (positions 2p and
   2p+1), and a family may be replaced by its mirror image, so the first member may be taken at an even position.
   The weights influence the running time only; the result is valid for every choice of symmetric weights.

   Disjointness among the first LIMIT rulers is precomputed as a bit matrix; later rulers are kept in filtered
   lists.  Exit code: 0 all cells NONE, 1 some cell FOUND, 2 error. */
#include "common.h"

static int I, J, N, T;

/* ---------------------------------------------------------------- enumeration */

typedef struct { int mark[MAX_MARKS]; MaskList out; } Maker;
static MaskList all;
static _Atomic long job;
static Mask below[MASK_BITS + 1];                           /* below[i] = bits 0..i-1 */

/* A finished shape 0 = mark[0] < ... < mark[J-1].  Of a shape and its mirror image exactly one satisfies
   mark[A] < length - mark[J-1-A]; equality would repeat a difference.  Write all translates of both. */
static void finish(Maker *m) {
    int length = m->mark[J - 1], A = (J - 1) / 2;
    if (m->mark[A] >= length - m->mark[J - 1 - A]) return;
    Mask x = empty(), y = empty();
    for (int i = 0; i < J; i++) {
        x = either(x, bit(m->mark[i]));
        y = either(y, bit(length - m->mark[i]));
    }
    for (int s = 0; s + length < N; s++) { append(&m->out, up(x, s)); append(&m->out, up(y, s)); }
}

/* d marks are placed.  used: differences, bit i = difference i.  blocked: positions excluded for later marks. */
static void extend(Maker *m, int d, Mask used, Mask blocked) {
    int missing = J - d, A = (J - 1) / 2, last = N - 1 - SPAN[missing];
    if (d <= A && (N - 2) / 2 - SPAN[A - d + 1] < last) last = (N - 2) / 2 - SPAN[A - d + 1];
    if (last <= m->mark[d - 1]) return;
    Mask open = without(without(below[last + 1], below[m->mark[d - 1] + 1]), blocked);
    for (int x; (x = take_lowest(&open)) >= 0;) {
        m->mark[d] = x;
        if (missing == 1) { finish(m); continue; }
        Mask fresh = empty();
        for (int i = 0; i < d; i++) fresh = either(fresh, bit(x - m->mark[i]));
        Mask now = either(used, fresh);
        /* the remaining gaps are different unused differences */
        Mask unused = without(without(below[N], now), bit(0));
        int reach = x;
        for (int i = 1; i < missing; i++) { int g = take_lowest(&unused); reach += g < 0 ? N : g; }
        if (reach >= N) continue;
        /* a later mark y must not create an old difference with any placed mark */
        Mask next = either(blocked, up(now, x));
        for (int i = 0; i < d; i++) next = either(next, up(fresh, m->mark[i]));
        extend(m, d + 1, now, next);
    }
}

static void *make(void *unused_argument) {
    (void)unused_argument;
    Maker m = {0};
    for (long q; (q = next_job(&job)) < (long)N * N;) {
        int a = (int)(q / N), b = (int)(q % N), A = (J - 1) / 2;
        if (a < 1 || b <= a || b == 2 * a) continue;
        if (b > N - 1 - SPAN[J - 2] || a > N - 1 - SPAN[J - 1] || a > (N - 2) / 2 - SPAN[A]) continue;
        if (A >= 2 && b > (N - 2) / 2 - SPAN[A - 1]) continue;
        m.mark[1] = a;
        m.mark[2] = b;
        if (J == 3) { finish(&m); continue; }
        Mask used = either(either(bit(a), bit(b)), bit(b - a));
        extend(&m, 3, used, either(either(used, up(used, a)), up(used, b)));
    }
    pthread_mutex_lock(&lock);
    append_all(&all, &m.out);
    pthread_mutex_unlock(&lock);
    free(m.out.m);
    return NULL;
}

/* ---------------------------------------------------------------- search */

#define LIMIT (1L << 16)
typedef struct { Mask x, key; int cost; } Row;
static int m, *cost, *upto;                                 /* upto[c] = number of rulers with cost <= c */
static Mask *ruler;
static long D, near, words;                                 /* near = number of rulers in the bit matrix */
static uint64_t *matrix;                                    /* bit j of row i: rulers i and j are disjoint */
static _Atomic bool found;
static long long total[MAX_RULERS_PER_FAMILY + 1];
static Mask family[MAX_RULERS_PER_FAMILY + 1];

/* Level k = number of missing members.  chosen[k+1..I] are the members chosen so far. */
typedef struct {
    long long nodes[MAX_RULERS_PER_FAMILY + 1];
    int chosen[MAX_RULERS_PER_FAMILY + 1];
    uint64_t *common[MAX_RULERS_PER_FAMILY + 1];            /* AND of the matrix rows of the chosen members */
    long end[MAX_RULERS_PER_FAMILY + 1];                    /* common[k] is computed up to this word */
    Mask *far_mask[MAX_RULERS_PER_FAMILY + 1];              /* rulers >= near that are disjoint from them */
    int *far_index[MAX_RULERS_PER_FAMILY + 1];
    long far_count[MAX_RULERS_PER_FAMILY + 1], far_bound[MAX_RULERS_PER_FAMILY + 1];
    bool far_ready[MAX_RULERS_PER_FAMILY + 1];
} Searcher;

static int by_cost(const void *a, const void *b) {
    const Row *p = a, *q = b;
    if (p->cost != q->cost) return p->cost < q->cost ? -1 : 1;
    int c = compare_masks(p->key, q->key);
    return c ? c : compare_masks(p->x, q->x);
}

/* Computes common[k] on the words from..to-1 and tells whether a bit is set there. */
static bool intersect(Searcher *c, int k, long from, long to) {
    uint64_t *out = c->common[k], any = 0;
    const uint64_t *row = matrix + (size_t)c->chosen[k + 1] * (size_t)words;
    if (k + 1 == I) {
        for (long z = from; z < to; z++) any |= out[z] = row[z];
        return any != 0;
    }
    const uint64_t *before = c->common[k + 1];
    long z = from, known = c->end[k + 1] < to ? c->end[k + 1] : to;
    for (; z < known; z++) any |= out[z] = row[z] & before[z];
    if (z < to) {
        long start = z;
        for (; z < to; z++) out[z] = row[z];
        for (int h = k + 2; h <= I; h++) {
            const uint64_t *other = matrix + (size_t)c->chosen[h] * (size_t)words;
            for (z = start; z < to; z++) out[z] &= other[z];
        }
        for (z = start; z < to; z++) any |= out[z];
    }
    return any != 0;
}

/* The rulers near <= i < far_bound[k] that are disjoint from all chosen members, filtered on demand. */
static void far_list(Searcher *c, int k) {
    if (c->far_ready[k]) return;
    if (!c->far_mask[k]) {
        c->far_mask[k] = checked(malloc((size_t)(m - near + 1) * sizeof(Mask)));
        c->far_index[k] = checked(malloc((size_t)(m - near + 1) * sizeof(int)));
    }
    Mask *x = c->far_mask[k], y = ruler[c->chosen[k + 1]];
    int *index = c->far_index[k];
    long n = 0, bound = c->far_bound[k];
    if (k == I - 1) {
        for (long i = near; i < bound; i++) { x[n] = ruler[i]; index[n] = (int)i; n += disjoint(ruler[i], y); }
    } else {
        far_list(c, k + 1);
        const Mask *px = c->far_mask[k + 1];
        const int *pi = c->far_index[k + 1];
        for (long i = 0; i < c->far_count[k + 1] && pi[i] < bound; i++) {
            x[n] = px[i]; index[n] = pi[i]; n += disjoint(px[i], y);
        }
    }
    c->far_count[k] = n;
    c->far_ready[k] = true;
}

static void report(Searcher *c) {
    pthread_mutex_lock(&lock);
    if (!found) {
        Mask seen = empty();
        for (int k = I; k > 0; k--) {
            if (!disjoint(seen, ruler[c->chosen[k]])) fail("internal: overlapping rulers");
            seen = either(seen, ruler[c->chosen[k]]);
            family[k] = ruler[c->chosen[k]];
        }
        found = true;
    }
    pthread_mutex_unlock(&lock);
}

/* k members are missing, the remaining budget is d, and all further members have index >= p. */
static void search(Searcher *c, int k, long d, long p) {
    c->nodes[k]++;
    if (k == 0) { report(c); return; }
    if (found) return;
    long last = upto[d / k];                                /* candidates for the next member: p <= i < last */
    if (last <= p) return;
    c->far_ready[k] = false;
    c->far_bound[k] = upto[d - (k - 1) * (long)cost[p]];     /* no member below this node has a larger index */
    if (p < near) {
        long stop = last < near ? last : near, from = p >> 6, to = (stop + 63) >> 6;
        bool some = intersect(c, k, from, to), widened = k == 1;
        c->end[k] = to;
        for (long z = from; some && z < to; z++) {
            uint64_t t = c->common[k][z];
            if (z == from) t &= ~UINT64_C(0) << (p & 63);
            for (; t; t &= t - 1) {
                long j = 64 * z + __builtin_ctzll(t);
                if (j >= stop) break;
                if (!widened) {                             /* the next level may use larger indices */
                    long far = upto[(d - cost[p]) / (k - 1)];
                    if (far > near) far = near;
                    long wide = (far + 63) >> 6;
                    if (wide > to) { intersect(c, k, to, wide); c->end[k] = wide; }
                    widened = true;
                }
                c->chosen[k] = (int)j;
                search(c, k - 1, d - cost[j], j + 1);
                if (found) return;
            }
        }
    }
    if (last > near) {
        far_list(c, k);
        const int *index = c->far_index[k];
        long lo = 0, hi = c->far_count[k];
        while (lo < hi) { long mid = (lo + hi) / 2; if (index[mid] < p) lo = mid + 1; else hi = mid; }
        for (; lo < c->far_count[k] && index[lo] < last; lo++) {
            c->chosen[k] = index[lo];
            search(c, k - 1, d - cost[index[lo]], index[lo] + 1L);
            if (found) return;
        }
    }
}

static void *fill(void *unused_argument) {
    (void)unused_argument;
    for (long i; (i = next_job(&job)) < near;)
        for (long j = 0; j < near; j++)
            matrix[i * words + (j >> 6)] |= (uint64_t)disjoint(ruler[i], ruler[j]) << (j & 63);
    return NULL;
}

static void *work(void *unused_argument) {
    (void)unused_argument;
    Searcher *c = checked(calloc(1, sizeof *c));
    for (int k = 0; k <= I; k++) c->common[k] = checked(malloc((size_t)(words + 1) * 8));
    for (long q; !found && (q = 2 * next_job(&job)) < upto[D / I];) {
        c->nodes[I]++;
        c->chosen[I] = (int)q;
        search(c, I - 1, D - cost[q], q + 1);
    }
    pthread_mutex_lock(&lock);
    for (int k = 0; k <= I; k++) total[k] += c->nodes[k];
    pthread_mutex_unlock(&lock);
    for (int k = 0; k <= I; k++) { free(c->common[k]); free(c->far_mask[k]); free(c->far_index[k]); }
    free(c);
    return NULL;
}

static bool solve(const Cell *cell) {
    long start = seconds();
    I = cell->I;
    N = cell->N;
    if (!symmetric(cell)) fail("the weights must be symmetric");
    Row *row = checked(malloc((size_t)(all.n + 1) * sizeof *row));
    long count = 0, least = LONG_MAX;
    for (long i = 0; i < all.n; i++) {
        Mask t = all.m[i];
        long c = 0;
        int x, high = 0;
        while ((x = take_lowest(&t)) >= 0) { high = x; if (x < N) c += cell->w[x]; }
        if (high >= N) continue;
        Mask r = mirror(all.m[i], N);
        row[count++] = (Row){all.m[i], compare_masks(r, all.m[i]) < 0 ? r : all.m[i], (int)c};
        if (c < least) least = c;
    }
    D = count && I * J <= N ? weight_budget(cell) - I * least : -1;
    found = false;
    memset(total, 0, sizeof total);
    long first = 0;
    if (D >= 0) {
        if (count > INT_MAX) fail("too many rulers");
        for (long i = 0; i < count; i++) row[i].cost -= (int)least;
        qsort(row, (size_t)count, sizeof *row, by_cost);
        m = 0;
        while (m < count && row[m].cost <= D) m++;
        ruler = checked(malloc((size_t)(m + 1) * sizeof *ruler));
        cost = checked(malloc((size_t)(m + 1) * sizeof *cost));
        for (int i = 0; i < m; i++) { ruler[i] = row[i].x; cost[i] = row[i].cost; }
        if (m & 1) fail("internal: unpaired ruler");
        for (int i = 0; i < m; i += 2)
            if (compare_masks(ruler[i + 1], mirror(ruler[i], N))) fail("internal: mirror pairs");
        upto = checked(malloc((size_t)(D + 1) * sizeof *upto));
        for (long c = 0, j = 0; c <= D; c++) { while (j < m && cost[j] <= c) j++; upto[c] = (int)j; }
        near = m < LIMIT ? m : LIMIT;
        words = (near + 63) / 64;
        matrix = checked(calloc((size_t)(near * words + 1), 8));
        first = upto[D / I] / 2;
        job = 0;
        run_threads(T, fill);
        job = 0;
        run_threads(T, work);
        free(matrix); free(upto); free(ruler); free(cost);
    }
    free(row);
    printf("I=%d J=%d N=%d rulers=%ld first=%ld %s seconds=%ld nodes=", I, J, N, count, first, found ? "FOUND" : "NONE", seconds() - start);
    for (int k = I; k >= 0; k--) printf("%lld%s", total[k], k ? "," : "\n");
    for (int k = I; found && k > 0; k--) print_marks(family[k]);
    fflush(stdout);
    return found;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc % 2) fail("usage: search_matrix WEIGHTS THREADS J [I N]...");
    T = integer(argv[2], 1, MAX_THREADS);
    J = integer(argv[3], 3, MAX_MARKS);
    Cell *cell;
    int cells = read_cells(argv[1], J, &cell), run = 0;
    bool *wanted = checked(calloc((size_t)cells, sizeof *wanted)), any = false;
    for (int i = 0; i < cells; i++) wanted[i] = argc == 4;
    for (int a = 4; a < argc; a += 2) {
        int i = 0, want_I = integer(argv[a], 1, MAX_RULERS_PER_FAMILY), want_N = integer(argv[a + 1], 1, MASK_BITS);
        while (i < cells && (cell[i].I != want_I || cell[i].N != want_N)) i++;
        if (i == cells) fail("no weights for the requested cell");
        wanted[i] = true;
    }
    N = 0;
    for (int i = 0; i < cells; i++) if (wanted[i] && cell[i].N > N) N = cell[i].N;
    for (int i = 0; i < MASK_BITS; i++) below[i + 1] = either(below[i], bit(i));
    long start = seconds();
    run_threads(T, make);
    printf("J=%d N=%d all rulers=%ld seconds=%ld\n", J, N, all.n, seconds() - start);
    fflush(stdout);
    for (int i = 0; i < cells; i++) if (wanted[i]) { any |= solve(&cell[i]); run++; }
    printf("cells=%d %s\n", run, any ? "SOME FOUND" : "ALL NONE");
    return any;
}
