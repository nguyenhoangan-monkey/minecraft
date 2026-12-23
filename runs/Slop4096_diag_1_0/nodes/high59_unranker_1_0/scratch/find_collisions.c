// Parallel collision finder for D(w, 1, 0) via distinguished-point walks.
// Collects collision pairs (w1, w2) with D(w1) == D(w2) and w1 != w2 whose
// 59-bit high differences u1 ^ u2 are linearly independent over GF(2).
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <stdatomic.h>
#include <time.h>

static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static inline uint64_t mix64(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static inline uint64_t D10(uint64_t w) {
    uint64_t s = w ^ 0x6a09e667f3bcc909ULL;
    uint64_t lo = mix64(s);
    uint64_t hi = mix64(s + 0x9e3779b97f4a7c15ULL);
    uint64_t r1 = rotl(lo + hi, 17) + lo;
    uint64_t h = hi ^ lo;
    uint64_t nlo = rotl(lo, 49) ^ h ^ (h << 21);
    uint64_t nhi = rotl(h, 28);
    uint64_t r2 = rotl(nlo + nhi, 17) + nlo;
    uint32_t hi32 = (uint32_t)(r1 >> 32), lo32 = (uint32_t)(r2 >> 32);
    uint32_t hiAdj = hi32 - (lo32 >> 31);
    uint64_t a = ((uint64_t)hiAdj << 32) | lo32 | 1ULL;
    return (16ULL * a) ^ w;
}

#define DP_BITS 22
#define DP_MASK ((1ULL << DP_BITS) - 1)
#define MAX_LEN (1ULL << 23)
#define HT_BITS 20
#define HT_SIZE (1 << HT_BITS)
#define HT_MASK (HT_SIZE - 1)
#define NTHREADS 8

typedef struct { uint64_t dp, start; uint32_t len; int used; } DPEntry;
typedef struct { uint64_t w1, w2, diff; } Pair;

static DPEntry dp_table[HT_SIZE];
static pthread_mutex_t mutex = PTHREAD_MUTEX_INITIALIZER;
static _Atomic uint64_t next_seed = 0x9e3779b97f4a7c15ULL;
static _Atomic int done = 0;
static Pair pairs[128];
static int npairs = 0;
static uint64_t basis[59]; // basis[b] has lowest set bit b (row echelon)
static int rank_count = 0;

static inline int try_insert_basis(uint64_t d) {
    uint64_t x = d;
    for (int b = 58; b >= 0; b--) {
        if ((x >> b) & 1ULL) {
            if (basis[b]) x ^= basis[b];
            else {
                basis[b] = x;
                // reduce existing higher-pivot rows for clean echelon form
                for (int b2 = b + 1; b2 < 59; b2++)
                    if (basis[b2] & (1ULL << b)) basis[b2] ^= x;
                return 1;
            }
        }
    }
    return 0;
}

static void hash_insert_dp(uint64_t dp, uint64_t start, uint32_t len) {
    uint32_t h = (uint32_t)(((dp >> 20) & DP_MASK) * 0x9E3779B1ULL) & HT_MASK;
    while (dp_table[h].used && dp_table[h].dp != dp) h = (h + 1) & HT_MASK;
    if (!dp_table[h].used) {
        dp_table[h].used = 1; dp_table[h].dp = dp;
        dp_table[h].start = start; dp_table[h].len = len;
    }
}

static DPEntry hash_lookup_dp(uint64_t dp) {
    uint32_t h = (uint32_t)(((dp >> 20) & DP_MASK) * 0x9E3779B1ULL) & HT_MASK;
    while (dp_table[h].used && dp_table[h].dp != dp) h = (h + 1) & HT_MASK;
    return dp_table[h];
}

typedef struct { uint64_t key; uint64_t idx; int used; } WalkSlot;
static pthread_mutex_t walk_mutex = PTHREAD_MUTEX_INITIALIZER;
static WalkSlot *walk_ht = NULL;
static uint64_t walk_ht_size = 0;

static void walk_ht_insert(uint64_t key, uint64_t idx) {
    uint64_t mask = walk_ht_size - 1;
    uint64_t h = (key * 0x9E3779B97F4A7C15ULL) >> 40 & mask;
    while (walk_ht[h].used && walk_ht[h].key != key) h = (h + 1) & mask;
    if (!walk_ht[h].used) { walk_ht[h].used = 1; walk_ht[h].key = key; walk_ht[h].idx = idx; }
}

static long walk_ht_find(uint64_t key) {
    uint64_t mask = walk_ht_size - 1;
    uint64_t h = (key * 0x9E3779B97F4A7C15ULL) >> 40 & mask;
    while (walk_ht[h].used) {
        if (walk_ht[h].key == key) return (long)walk_ht[h].idx;
        h = (h + 1) & mask;
    }
    return -1;
}

static int find_collision(uint64_t sA, uint32_t lenA, uint64_t sB, uint32_t lenB,
                          uint64_t *out1, uint64_t *out2) {
    uint64_t *wA = malloc(sizeof(uint64_t) * (lenA + 1));
    uint64_t x = sA;
    wA[0] = x;
    for (uint32_t i = 1; i <= lenA; i++) { x = D10(x); wA[i] = x; }
    if (x != 0 || 0) {} // silence
    // size hash table to next pow2 >= 4*(lenA+1)
    walk_ht_size = 1;
    while (walk_ht_size < 4ULL * (lenA + 1)) walk_ht_size <<= 1;
    walk_ht = calloc(walk_ht_size, sizeof(WalkSlot));
    for (uint64_t i = 0; i <= lenA; i++) walk_ht_insert(wA[i], i);
    // walk B until first hit in A
    uint64_t y = sB, prevB = 0;
    long hit_idx = -1;
    uint64_t hit_y = 0;
    for (uint32_t j = 0; j < lenB; j++) {
        uint64_t nextY = D10(y);
        long pos = walk_ht_find(nextY);
        if (pos >= 0) { hit_idx = pos; hit_y = nextY; prevB = y; break; }
        y = nextY;
    }
    free(walk_ht); walk_ht = NULL;
    int ok = 0;
    if (hit_idx > 0) {
        uint64_t prevA = wA[hit_idx - 1];
        if (prevA != prevB && D10(prevA) == D10(prevB)) {
            *out1 = prevA; *out2 = prevB;
            ok = 1;
        }
    }
    free(wA);
    return ok;
}

typedef struct { int tid; } TArg;
static void *worker(void *arg) {
    TArg *ta = (TArg *)arg;
    int tid = ta->tid;
    uint64_t local_seed_state = 0xabcdef0123456789ULL ^ (uint64_t)(tid * 0x9e3779b97f4a7c15ULL);
    time_t t_end = time(NULL) + 140;
    while (!atomic_load(&done) && time(NULL) < t_end) {
        uint64_t s = atomic_fetch_add(&next_seed, 0x9e3779b97f4a7c15ULL) ^ local_seed_state;
        s ^= s >> 30; s *= 0xbf58476d1ce4e5b9ULL;
        uint64_t x = s;
        uint32_t len = 0;
        while (1) {
            x = D10(x);
            len++;
            if (((x >> 20) & DP_MASK) == 0) break;
            if (len > MAX_LEN) break;
        }
        if (len > MAX_LEN || len == 0) continue;
        pthread_mutex_lock(&mutex);
        hash_insert_dp(x, s, len);
        DPEntry prev = hash_lookup_dp(x);
        pthread_mutex_unlock(&mutex);

        // If another trail already had this DP (start differs and len differs or start differs), check collision
        // Note: lookup returns the first inserted entry for dp. If our (s) was not first, prev.start != s.
        if (prev.start != s) {
            uint64_t w1, w2;
            pthread_mutex_lock(&walk_mutex);
            int found = find_collision(prev.start, prev.len, s, len, &w1, &w2);
            pthread_mutex_unlock(&walk_mutex);
            if (found) {
                uint64_t u1 = w1 >> 5, u2 = w2 >> 5;
                uint64_t diff = (u1 ^ u2) & ((1ULL << 59) - 1);
                pthread_mutex_lock(&mutex);
                if (!done && diff != 0 && try_insert_basis(diff)) {
                    pairs[npairs++] = (Pair){w1, w2, diff};
                    if (npairs % 5 == 0 || npairs == 1 || rank_count >= 50)
                        fprintf(stderr, "[tid %d] independent pair #%d (diff=%016llx)\n", tid, npairs, (unsigned long long)diff);
                    if (npairs >= 59) atomic_store(&done, 1);
                }
                pthread_mutex_unlock(&mutex);
            }
        }
    }
    return NULL;
}

int main(void) {
    // Fix global walk_ht access race: find_collision uses global walk_ht/walk_ht_size -> protect with mutex
    // Simplest: wrap find_collision call with a dedicated mutex (it only runs on candidate DP collisions).
    pthread_t th[NTHREADS];
    TArg ta[NTHREADS];
    for (int i = 0; i < NTHREADS; i++) { ta[i].tid = i; pthread_create(&th[i], NULL, worker, &ta[i]); }
    for (int i = 0; i < NTHREADS; i++) pthread_join(th[i], NULL);

    FILE *f = fopen("runs/Slop4096_diag_1_0/nodes/high59_unranker_1_0/scratch/collisions.txt", "w");
    for (int i = 0; i < npairs; i++) {
        fprintf(f, "0x%016llx 0x%016llx 0x%016llx\n",
            (unsigned long long)pairs[i].w1, (unsigned long long)pairs[i].w2,
            (unsigned long long)pairs[i].diff);
    }
    fclose(f);
    fprintf(stderr, "STATS pairs=%d\n", npairs);
    fprintf(stderr, "DONE: wrote %d independent collision pairs (rank=%d)\n", npairs, npairs);
    return npairs == 59 ? 0 : 1;
}
