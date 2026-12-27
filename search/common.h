/* common.h -- bit masks, input parsing and threads shared by the two exclusion programs.

   A ruler inside {1,...,N} is stored as a mask: mark x is bit x-1.  MASK_WORDS is 2 for N <= 128 and 3 for
   N <= 192.  All quantities are integers; malformed input ends the program with exit code 2. */
#ifndef DGR_COMMON_H
#define DGR_COMMON_H

#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#ifndef MASK_WORDS
#define MASK_WORDS 2
#endif
#define MASK_BITS (64 * MASK_WORDS)
#define MAX_MARKS 15
#define MAX_RULERS_PER_FAMILY 15
#define MAX_THREADS 64

/* Length of an optimal Golomb ruler with r marks.  The table only shortens the enumeration.  Enumerating
   rulers with J marks uses the entries r < J, and the cells (1, J, SPAN[J]) confirm the entry for J: no ruler
   with J marks fits into SPAN[J] consecutive integers.  Run in the order J = 3, 4, ..., 15, these cells
   confirm the whole table. */
static const int SPAN[MAX_MARKS + 1] = {0, 0, 1, 3, 6, 11, 17, 25, 34, 44, 55, 72, 85, 106, 127, 151};

static _Noreturn void fail(const char *why) {
    fprintf(stderr, "ERROR: %s\n", why);
    exit(2);
}

static void *checked(void *p) {
    if (!p) fail("out of memory");
    return p;
}

/* ---------------------------------------------------------------- masks */

typedef struct { uint64_t w[MASK_WORDS]; } Mask;

static inline Mask empty(void) { Mask r = {{0}}; return r; }

static inline Mask bit(int i) { Mask r = empty(); r.w[i >> 6] = UINT64_C(1) << (i & 63); return r; }

static inline Mask either(Mask a, Mask b) {
    for (int i = 0; i < MASK_WORDS; i++) a.w[i] |= b.w[i];
    return a;
}

static inline Mask without(Mask a, Mask b) {
    for (int i = 0; i < MASK_WORDS; i++) a.w[i] &= ~b.w[i];
    return a;
}

static inline bool disjoint(Mask a, Mask b) {
    uint64_t t = 0;
    for (int i = 0; i < MASK_WORDS; i++) t |= a.w[i] & b.w[i];
    return t == 0;
}

static inline Mask up(Mask a, int s) {                     /* bits move from i to i + s */
    Mask r = empty();
    int q = s >> 6, t = s & 63;
    for (int i = MASK_WORDS - 1; i >= q; i--) {
        r.w[i] = a.w[i - q] << t;
        if (t && i > q) r.w[i] |= a.w[i - q - 1] >> (64 - t);
    }
    return r;
}

static inline Mask down(Mask a, int s) {                   /* bits move from i to i - s */
    Mask r = empty();
    int q = s >> 6, t = s & 63;
    for (int i = 0; i + q < MASK_WORDS; i++) {
        r.w[i] = a.w[i + q] >> t;
        if (t && i + q + 1 < MASK_WORDS) r.w[i] |= a.w[i + q + 1] << (64 - t);
    }
    return r;
}

/* Position of the lowest bit, or -1 for the empty mask; the bit is removed. */
static inline int take_lowest(Mask *a) {
    for (int i = 0; i < MASK_WORDS; i++)
        if (a->w[i]) {
            int b = __builtin_ctzll(a->w[i]);
            a->w[i] &= a->w[i] - 1;
            return 64 * i + b;
        }
    return -1;
}

static inline int compare_masks(Mask a, Mask b) {
    for (int i = MASK_WORDS - 1; i >= 0; i--)
        if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
    return 0;
}

/* The mirror image x -> n + 1 - x of a mask inside {1,...,n}. */
static inline Mask mirror(Mask a, int n) {
    Mask r = empty();
    for (int x; (x = take_lowest(&a)) >= 0;) r = either(r, bit(n - 1 - x));
    return r;
}

static void print_marks(Mask a) {
    for (int x; (x = take_lowest(&a)) >= 0;) printf("%d ", x + 1);
    printf("\n");
}

/* ---------------------------------------------------------------- input */

static int integer(const char *text, long low, long high) {
    char *end;
    if (!isdigit((unsigned char)*text)) fail("decimal integer expected");
    errno = 0;
    long v = strtol(text, &end, 10);
    if (errno || *end || v < low || v > high) fail("integer out of range");
    return (int)v;
}

typedef struct { int I, J, N, w[MASK_BITS]; long sum; } Cell;

/* Reads "I J N w_1 ... w_N" lines ('#' starts a comment line) and keeps the cells with J marks. */
static int read_cells(const char *path, int J, Cell **out) {
    FILE *f = fopen(path, "r");
    if (!f) fail("cannot open the weight file");
    static char line[1 << 16];
    int count = 0;
    *out = NULL;
    while (fgets(line, sizeof line, f)) {
        if (!strchr(line, '\n') && !feof(f)) fail("line too long");
        if (line[0] == '#' || line[strspn(line, " \t\r\n")] == 0) continue;
        long v[3 + 256];
        int n = 0;
        for (char *t = strtok(line, " \t\r\n"); t; t = strtok(NULL, " \t\r\n")) {
            if (n == 3 + 256) fail("too many weights");
            v[n++] = integer(t, 0, 10000000);
        }
        if (n < 3 || n != 3 + v[2]) fail("a line must contain I J N and N weights");
        if (v[1] != J) continue;
        if (v[0] < 1 || v[0] > MAX_RULERS_PER_FAMILY || v[2] < J) fail("cell out of range");
        if (v[2] > MASK_BITS) fail("N too large for this build; compile with -DMASK_WORDS=3");
        *out = checked(realloc(*out, (size_t)(count + 1) * sizeof **out));
        Cell *c = &(*out)[count++];
        memset(c, 0, sizeof *c);
        c->I = (int)v[0]; c->J = J; c->N = (int)v[2];
        for (int i = 0; i < c->N; i++) c->sum += c->w[i] = (int)v[3 + i];
    }
    if (ferror(f) || fclose(f)) fail("cannot read the weight file");
    if (!count) fail("no cell with this J in the weight file");
    return count;
}

/* The members of a family are disjoint, so their weights add up to at most the total weight minus the
   N - I*J smallest weights.  Returns a negative number when the cells do not suffice. */
static long weight_budget(const Cell *c) {
    int s[MASK_BITS], free_cells = c->N - c->I * c->J;
    if (free_cells < 0) return -1;
    memcpy(s, c->w, sizeof s);
    long total = c->sum;
    for (int i = 0; i < free_cells; i++) {                 /* selection of the smallest weights */
        int m = i;
        for (int j = i + 1; j < c->N; j++) if (s[j] < s[m]) m = j;
        int t = s[i]; s[i] = s[m]; s[m] = t;
        total -= s[i];
    }
    return total;
}

static bool symmetric(const Cell *c) {
    for (int i = 0; i < c->N; i++) if (c->w[i] != c->w[c->N - 1 - i]) return false;
    return true;
}

/* ---------------------------------------------------------------- threads */

static pthread_mutex_t lock = PTHREAD_MUTEX_INITIALIZER;

static void run_threads(int count, void *(*body)(void *)) {
    pthread_t t[MAX_THREADS];
    for (int i = 0; i < count; i++) if (pthread_create(&t[i], NULL, body, NULL)) fail("cannot start a thread");
    for (int i = 0; i < count; i++) if (pthread_join(t[i], NULL)) fail("cannot join a thread");
}

static long next_job(_Atomic long *counter) { return atomic_fetch_add(counter, 1); }

typedef struct { Mask *m; long n, capacity; } MaskList;

static void append(MaskList *a, Mask x) {
    if (a->n == a->capacity) {
        a->capacity = a->capacity ? 2 * a->capacity : 4096;
        a->m = checked(realloc(a->m, (size_t)a->capacity * sizeof(Mask)));
    }
    a->m[a->n++] = x;
}

static void append_all(MaskList *a, const MaskList *b) {
    a->m = checked(realloc(a->m, (size_t)(a->n + b->n + 1) * sizeof(Mask)));
    if (b->n) memcpy(a->m + a->n, b->m, (size_t)b->n * sizeof(Mask));
    a->n += b->n;
    a->capacity = a->n + 1;
}

static long seconds(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t)) fail("clock");
    return (long)t.tv_sec;
}

#endif
