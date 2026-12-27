/* search_lists.c -- exhaustive search for families of disjoint Golomb rulers, filtered-list method.

     search_lists WEIGHTS THREADS [--mirror] J [I N]...

   The program answers the same question as search_matrix.c with separate code: another enumeration of the rulers
   (gap by gap, with shifted difference masks) and another search (lists filtered in small pieces, no matrix).
   Without --mirror it does not use the reflection symmetry, so it also accepts asymmetric weights.

   Method.  List the rulers by weight w(R).  When k members are missing and the remaining weight budget is d, the
   lightest missing member weighs at most d/k.  The budget starts with sum(w) - (the N - I*J smallest w).
   With --mirror the weights must be symmetric, mirror images are neighbours in the list, and the first member is
   taken at an even position; the numbers of nodes then agree with search_matrix.

   Output and exit codes as in search_matrix.c. */
#include "common.h"

static int I, J, N, T;
static bool use_mirror;

/* ---------------------------------------------------------------- enumeration */

typedef struct { int mark[MAX_MARKS]; MaskList out; } Maker;
static MaskList all;
static _Atomic long job;

static void finish(Maker *m) {
    int length = m->mark[J - 1], h = (J - 1) / 2;
    if (m->mark[h] > length - m->mark[J - 1 - h]) return;   /* the mirror image is listed instead */
    for (int s = 0; s + length < N; s++) {
        Mask x = empty(), y = empty();
        for (int i = 0; i < J; i++) {
            x = either(x, bit(s + m->mark[i]));
            y = either(y, bit(s + length - m->mark[i]));
        }
        append(&m->out, x);
        append(&m->out, y);
    }
}

/* i marks are placed and the last one is at position p.  In all three masks bit g-1 stands for the number g:
     back    a mark lies g before p
     used    g is a difference of two marks
     closed  a gap g after p would repeat a difference */
static void extend(Maker *m, int i, Mask back, Mask used, Mask closed) {
    if (i == J) { finish(m); return; }
    int p = m->mark[i - 1], missing = J - i, h = (J - 1) / 2, room = N - 1 - SPAN[missing] - p;
    if (i <= h && (N - 1) / 2 - SPAN[h - i + 1] - p < room) room = (N - 1) / 2 - SPAN[h - i + 1] - p;
    int smallest = p, g = 0;                                /* the missing gaps are different unused numbers */
    for (int j = 0; j < missing; j++) {
        do g++; while (g <= MASK_BITS && !disjoint(used, bit(g - 1)));
        smallest += g;
    }
    if (smallest > N - 1) return;
    for (int s = 1; s <= room; s++) {
        if (!disjoint(closed, bit(s - 1))) continue;
        Mask b = either(up(back, s), bit(s - 1)), u = either(used, b);
        m->mark[i] = p + s;
        extend(m, i + 1, b, u, either(down(closed, s), u));
    }
}

static void *make(void *unused_argument) {
    (void)unused_argument;
    Maker m = {0};
    for (long q; (q = next_job(&job)) < (long)N * N;) {      /* first gap a, second gap b */
        int a = (int)(q / N), b = (int)(q % N), h = (J - 1) / 2;
        if (a < 1 || b < 1 || a == b || a + b > N - 1 - SPAN[J - 2]) continue;
        if (a > (N - 1) / 2 - SPAN[h] || (h >= 2 && a + b > (N - 1) / 2 - SPAN[h - 1])) continue;
        m.mark[1] = a;
        m.mark[2] = a + b;
        Mask back = either(bit(b - 1), bit(a + b - 1)), used = either(back, bit(a - 1));
        extend(&m, 3, back, used, either(down(bit(a - 1), b), used));
    }
    pthread_mutex_lock(&lock);
    append_all(&all, &m.out);
    pthread_mutex_unlock(&lock);
    free(m.out.m);
    return NULL;
}

/* ---------------------------------------------------------------- search */

typedef struct { Mask x; long weight; } Row;
static Mask *sorted;
static int *weight;
static long count, budget;
static _Atomic bool found;
static long long total[MAX_RULERS_PER_FAMILY + 1];
static Mask family[MAX_RULERS_PER_FAMILY + 1];

static int by_weight(const void *a, const void *b) {
    const Row *p = a, *q = b;
    return p->weight != q->weight ? (p->weight < q->weight ? -1 : 1) : compare_masks(p->x, q->x);
}

static Mask pair_key(Mask x) { Mask y = mirror(x, N); return compare_masks(x, y) < 0 ? x : y; }

static int by_weight_and_pair(const void *a, const void *b) {
    const Row *p = a, *q = b;
    if (p->weight != q->weight) return p->weight < q->weight ? -1 : 1;
    int c = compare_masks(pair_key(p->x), pair_key(q->x));
    return c ? c : compare_masks(p->x, q->x);
}

/* The list of a level contains the entries of the level above it, from entry `next` on, that are disjoint from
   the member chosen there.  It is extended by PIECE source entries at a time, when the search reaches its end. */
#define PIECE 256
typedef struct { Mask *x, avoid; int *weight; long n, capacity, next; bool closed; } Level;
typedef struct { Level level[MAX_RULERS_PER_FAMILY + 1]; Mask chosen[MAX_RULERS_PER_FAMILY + 1];
                 long long nodes[MAX_RULERS_PER_FAMILY + 1]; } Searcher;

static bool grow(Searcher *c, int k) {
    Level *z = &c->level[k], *above = z + 1;
    long before = z->n;
    while (!z->closed && z->n == before) {
        if (z->next >= above->n && !grow(c, k + 1)) { z->closed = true; break; }
        long stop = z->next + PIECE < above->n ? z->next + PIECE : above->n, n = z->n;
        if (n + PIECE > z->capacity) {
            z->capacity = 2 * z->capacity + 4 * PIECE;
            z->x = checked(realloc(z->x, (size_t)z->capacity * sizeof *z->x));
            z->weight = checked(realloc(z->weight, (size_t)z->capacity * sizeof *z->weight));
        }
        for (long i = z->next; i < stop; i++) {
            z->x[n] = above->x[i];
            z->weight[n] = above->weight[i];
            n += disjoint(above->x[i], z->avoid);
        }
        z->n = n;
        z->next = stop;
    }
    return z->n > before;
}

static void report(Searcher *c) {
    pthread_mutex_lock(&lock);
    if (!found) memcpy(family, c->chosen, sizeof family);
    found = true;
    pthread_mutex_unlock(&lock);
}

static void open_level(Searcher *c, int k, Mask member, long next) {
    Level *z = &c->level[k];
    c->chosen[k + 1] = member;
    z->avoid = member;
    z->next = next;
    z->n = 0;
    z->closed = false;
}

static void search(Searcher *c, int k, long d) {
    c->nodes[k]++;
    if (k == 0) { report(c); return; }
    for (long i = 0; !found; i++) {
        if (i >= c->level[k].n && !grow(c, k)) return;
        long v = c->level[k].weight[i];
        if (k * v > d) return;
        open_level(c, k - 1, c->level[k].x[i], i + 1);
        search(c, k - 1, d - v);
    }
}

static void *work(void *unused_argument) {
    (void)unused_argument;
    Searcher *c = checked(calloc(1, sizeof *c));
    c->level[I].x = sorted;
    c->level[I].weight = weight;
    c->level[I].n = count;
    c->level[I].closed = true;
    while (!found) {
        long i = (1 + use_mirror) * next_job(&job);
        if (i >= count || I * (long)weight[i] > budget) break;
        c->nodes[I]++;
        open_level(c, I - 1, sorted[i], i + 1);
        search(c, I - 1, budget - weight[i]);
    }
    pthread_mutex_lock(&lock);
    for (int k = 0; k <= I; k++) total[k] += c->nodes[k];
    pthread_mutex_unlock(&lock);
    for (int k = 0; k < I; k++) { free(c->level[k].x); free(c->level[k].weight); }
    free(c);
    return NULL;
}

static bool solve(const Cell *cell) {
    long start = seconds(), first = 0;
    I = cell->I;
    N = cell->N;
    Row *row = checked(malloc((size_t)(all.n + 1) * sizeof *row));
    count = 0;
    for (long i = 0; i < all.n; i++) {
        Mask t = all.m[i];
        long v = 0;
        bool inside = true;
        for (int x; (x = take_lowest(&t)) >= 0;) { if (x < N) v += cell->w[x]; else inside = false; }
        if (inside) row[count++] = (Row){all.m[i], v};
    }
    if (use_mirror && !symmetric(cell)) fail("the weights must be symmetric");
    qsort(row, (size_t)count, sizeof *row, use_mirror ? by_weight_and_pair : by_weight);
    for (long i = 0; use_mirror && i < count; i += 2)
        if (i + 1 >= count || compare_masks(row[i + 1].x, mirror(row[i].x, N))) fail("internal: mirror pairs");
    sorted = checked(malloc((size_t)(count + 1) * sizeof *sorted));
    weight = checked(malloc((size_t)(count + 1) * sizeof *weight));
    for (long i = 0; i < count; i++) { sorted[i] = row[i].x; weight[i] = (int)row[i].weight; }
    free(row);
    budget = weight_budget(cell);
    while (first < count && I * (long)weight[first] <= budget) first++;
    if (use_mirror) first /= 2;
    found = false;
    memset(total, 0, sizeof total);
    job = 0;
    run_threads(T, work);
    free(sorted);
    free(weight);
    printf("I=%d J=%d N=%d rulers=%ld first=%ld %s seconds=%ld nodes=", I, J, N, count, first, found ? "FOUND" : "NONE", seconds() - start);
    for (int k = I; k >= 0; k--) printf("%lld%s", total[k], k ? "," : "\n");
    for (int k = I; found && k > 0; k--) print_marks(family[k]);
    fflush(stdout);
    return found;
}

int main(int argc, char **argv) {
    if (argc > 3 && !strcmp(argv[3], "--mirror")) {
        use_mirror = true;
        for (int a = 3; a + 1 < argc; a++) argv[a] = argv[a + 1];
        argc--;
    }
    if (argc < 4 || argc % 2) fail("usage: search_lists WEIGHTS THREADS [--mirror] J [I N]...");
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
    long start = seconds();
    run_threads(T, make);
    printf("J=%d N=%d all rulers=%ld seconds=%ld\n", J, N, all.n, seconds() - start);
    fflush(stdout);
    for (int i = 0; i < cells; i++) if (wanted[i]) { any |= solve(&cell[i]); run++; }
    printf("cells=%d %s\n", run, any ? "SOME FOUND" : "ALL NONE");
    return any;
}
