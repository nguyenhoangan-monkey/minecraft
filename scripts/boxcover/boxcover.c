// Offline prototype: small-residue box covering of WorldBorder for one output bit.
//
// decorationObs X Z w = (16*X*a + 16*Z*b) ^ w, where (a, b) are the first two
// nextLongJ outputs (forced odd) of xSetSeed w. Bit i of 16*(X*a + Z*b) is bit
// i-4 of y = (X*a + Z*b) mod M with M = 2^(i-3), i.e. [y >= M/2].
//
// If a seed has signed residues |a_s|, |b_s| < delta (mod M), then on the box
// (X0, Z0) + [-R, R]^2 the value y stays within y0 +- R*(|a_s| + |b_s|), so the
// bit is constant on the box whenever that interval avoids the multiples of M/2.
// That is one linear inequality per (box, seed): the certificate a Lean proof
// could check with `omega`.
//
//   boxcover verify
//   boxcover mine  <i> <logR> <nseeds> <outfile>     (threads = all cores)
//   boxcover cover <i> <logR> <seedfile>              (greedy cover report)

#include <inttypes.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
typedef int64_t i64;

static const u64 kSilver = 0x6a09e667f3bcc909ULL;
static const u64 kGolden = 0x9e3779b97f4a7c15ULL;
static const u64 kMix1 = 0xbf58476d1ce4e5b9ULL;
static const u64 kMix2 = 0x94d049bb133111ebULL;

static inline u64 rotl(u64 x, int r) { return (x << r) | (x >> (64 - r)); }

static inline u64 mix64(u64 x) {
  x = (x ^ (x >> 30)) * kMix1;
  x = (x ^ (x >> 27)) * kMix2;
  return x ^ (x >> 31);
}

typedef struct { u64 lo, hi; } St;

static inline St xSetSeed(u64 s) {
  s ^= kSilver;
  St st = {mix64(s), mix64(s + kGolden)};
  return st;
}

static inline u64 next64(St *st) {
  u64 lo = st->lo, hi = st->hi;
  u64 result = rotl(lo + hi, 17) + lo;
  u64 h = hi ^ lo;
  st->lo = rotl(lo, 49) ^ h ^ (h << 21);
  st->hi = rotl(h, 28);
  return result;
}

static inline u64 nextLongJ(St *st) {
  int32_t hi32 = (int32_t)(uint32_t)(next64(st) >> 32);
  int32_t lo32 = (int32_t)(uint32_t)(next64(st) >> 32);
  return ((u64)(i64)hi32 << 32) + (u64)(i64)lo32;
}

static inline void rngAB(u64 w, u64 *a, u64 *b) {
  St st = xSetSeed(w);
  *a = nextLongJ(&st) | 1;
  *b = nextLongJ(&st) | 1;
}

static u64 decorationSeed(u64 w, u64 X, u64 Z) {
  u64 a, b;
  rngAB(w, &a, &b);
  return (16 * X * a + 16 * Z * b) ^ w;
}

// Signed residue of x mod 2^k, in [-2^(k-1), 2^(k-1)).
static inline i64 sres(u64 x, int k) {
  u64 m = (k == 64) ? ~0ULL : ((1ULL << k) - 1);
  u64 r = x & m;
  if (k < 64 && r >= (1ULL << (k - 1))) return (i64)r - (i64)(1ULL << k);
  return (i64)r;
}

// The seed enumeration is a bijection of the counter, so seed bits look random
// (the pinned-bit clauses need seeds with high bits both 0 and 1).
static inline u64 seedOf(u64 ctr) { return (ctr * 0xd1342543de82ef95ULL) ^ 0x2545f4914f6cdd1dULL; }

// ---------------------------------------------------------------- verify

static int verify(void) {
  // decorationObs 1 0 (seed64 r) = obsTable[r] for r = 0, 1, 32 (seed64 32 = ~0).
  struct { u64 w, want; } t[] = {
    {0, 0xa2ca487ccbc22d70ULL}, {1, 0x1a7acb25988f2031ULL}, {~0ULL, 0x86924210c0dd642fULL}};
  int ok = 1;
  for (unsigned k = 0; k < sizeof t / sizeof t[0]; k++) {
    u64 got = decorationSeed(t[k].w, 1, 0);
    printf("w=%016" PRIx64 " got %016" PRIx64 " want %016" PRIx64 " %s\n", t[k].w, got, t[k].want,
           got == t[k].want ? "ok" : "MISMATCH");
    ok &= got == t[k].want;
  }
  return ok ? 0 : 1;
}

// ---------------------------------------------------------------- mine

static int gK;          // M = 2^gK
static i64 gDelta;      // need |a_s|, |b_s| < gDelta
static atomic_ullong gNext;     // next counter block
static atomic_int gFound;
static int gWant;
static FILE *gOut;
static pthread_mutex_t gLock = PTHREAD_MUTEX_INITIALIZER;
static atomic_ullong gEvals;

#define BLOCK (1ULL << 24)

static void *mineThread(void *arg) {
  (void)arg;
  while (atomic_load(&gFound) < gWant) {
    u64 start = atomic_fetch_add(&gNext, BLOCK);
    for (u64 c = start; c < start + BLOCK; c++) {
      u64 w = seedOf(c);
      St st = xSetSeed(w);
      u64 a = nextLongJ(&st) | 1;
      i64 as = sres(a, gK);
      if (as >= gDelta || as <= -gDelta) continue;
      u64 b = nextLongJ(&st) | 1;
      i64 bs = sres(b, gK);
      if (bs >= gDelta || bs <= -gDelta) continue;
      pthread_mutex_lock(&gLock);
      if (atomic_load(&gFound) < gWant) {
        fprintf(gOut, "%016" PRIx64 " %016" PRIx64 " %016" PRIx64 "\n", w, a, b);
        fflush(gOut);
        int n = atomic_fetch_add(&gFound, 1) + 1;
        fprintf(stderr, "  seed %d: w=%016" PRIx64 " a_s=%" PRId64 " b_s=%" PRId64 "\n", n, w, as, bs);
      }
      pthread_mutex_unlock(&gLock);
    }
    atomic_fetch_add(&gEvals, BLOCK);
  }
  return NULL;
}

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

static int mine(int i, int logR, int nseeds, const char *outfile) {
  gK = i - 3;
  // delta = M / (8R): the paste's threshold. Then R*(|a_s|+|b_s|) < M/4, and on
  // average R*(|a_s|+|b_s|) ~ M/8, so a seed fixes the bit on about 1/4 of boxes
  // for each target value.
  gDelta = (i64)1 << (gK - 3 - logR);
  gWant = nseeds;
  gOut = fopen(outfile, "a");
  if (!gOut) { perror(outfile); return 1; }
  int nt = (int)sysconf(_SC_NPROCESSORS_ONLN);
  fprintf(stderr, "mine i=%d M=2^%d R=2^%d delta=2^%d threads=%d (hit prob 2^-%d)\n", i, gK, logR,
          gK - 3 - logR, nt, 2 * (logR + 2));
  double t0 = now();
  pthread_t th[64];
  for (int t = 0; t < nt; t++) pthread_create(&th[t], NULL, mineThread, NULL);
  for (int t = 0; t < nt; t++) pthread_join(th[t], NULL);
  double dt = now() - t0;
  u64 ev = atomic_load(&gEvals);
  fprintf(stderr, "found %d seeds, %.3g evals in %.1fs (%.3g evals/s)\n", atomic_load(&gFound),
          (double)ev, dt, ev / dt);
  fclose(gOut);
  return 0;
}

// ---------------------------------------------------------------- cover

#define XMIN (-1875000LL)
#define XMAX (1875000LL)  // exclusive

typedef struct { u64 w, a, b; } Seed;

// Does `s` fix obs bit i to `t` on the box centered (X0, Z0) of half-width R?
// Returns 1 if fixed to t, 0 otherwise.
static int fixes(const Seed *s, int i, i64 R, i64 X0, i64 Z0, int t) {
  int k = i - 3;
  i64 M = (i64)1 << k, H = M / 2;
  i64 as = sres(s->a, k), bs = sres(s->b, k);
  i64 y0 = (i64)(((u64)X0 * s->a + (u64)Z0 * s->b) & (u64)(M - 1));
  i64 r = R * ((as < 0 ? -as : as) + (bs < 0 ? -bs : bs));
  i64 lo = y0 - r, hi = y0 + r;
  // floor division by H
  i64 qlo = lo >= 0 ? lo / H : -((-lo + H - 1) / H);
  i64 qhi = hi >= 0 ? hi / H : -((-hi + H - 1) / H);
  if (qlo != qhi) return 0;
  int dbit = (int)(((qlo % 2) + 2) % 2);          // bit i of 16*(X*a+Z*b)
  int wbit = (int)((s->w >> i) & 1);
  return (dbit ^ wbit) == t;
}

// The box containing (0, 0) can never be fixed: L = X*a_s + Z*b_s is 0 at the
// origin and changes sign across it, so bit i flips inside the box for every
// seed. Instead, on that box |L| < M/2 and the bit is decided by the sign of L:
// a seed with w[i] = t gives obs[i] = t on the closed half-plane L >= 0, and a
// seed with w[i] = 1 - t gives it on the open half-plane L < 0. Those half-planes
// cover the box minus (0, 0) iff their inward normals leave no angular gap of pi
// or more. The origin itself is never needed: NotEvenChunkCoords excludes it
// (and there obs = w, so obs[i] = t is impossible when w[i] is pinned to 1 - t).
static int originCovered(const Seed *seeds, int ns, int i, i64 R, int t, int k, int pin) {
  int kk = i - 3;
  double ang[4096];
  int n = 0;
  for (int j = 0; j < ns && n < 4096; j++) {
    if (k >= 0 && (int)((seeds[j].w >> k) & 1) != pin) continue;
    i64 as = sres(seeds[j].a, kk), bs = sres(seeds[j].b, kk);
    if (2 * R * ((as < 0 ? -as : as) + (bs < 0 ? -bs : bs)) >= ((i64)1 << (kk - 1))) continue;
    int wbit = (int)((seeds[j].w >> i) & 1);
    double sgn = wbit == t ? 1.0 : -1.0;
    ang[n++] = atan2(sgn * (double)bs, sgn * (double)as);
  }
  if (n < 3) return 0;
  // insertion sort
  for (int x = 1; x < n; x++) for (int y = x; y > 0 && ang[y] < ang[y - 1]; y--) {
    double tmp = ang[y]; ang[y] = ang[y - 1]; ang[y - 1] = tmp; }
  double gap = ang[0] + 2 * M_PI - ang[n - 1];
  for (int x = 1; x < n; x++) if (ang[x] - ang[x - 1] > gap) gap = ang[x] - ang[x - 1];
  return gap < M_PI - 1e-9;
}

static int cover(int i, int logR, const char *seedfile) {
  FILE *f = fopen(seedfile, "r");
  if (!f) { perror(seedfile); return 1; }
  Seed *seeds = NULL;
  int ns = 0, cap = 0;
  Seed s;
  while (fscanf(f, "%" SCNx64 " %" SCNx64 " %" SCNx64, &s.w, &s.a, &s.b) == 3) {
    u64 a2, b2;
    rngAB(s.w, &a2, &b2);
    if (a2 != s.a || b2 != s.b) { fprintf(stderr, "bad seed line %d\n", ns); return 1; }
    if (ns == cap) seeds = realloc(seeds, (cap = cap ? 2 * cap : 64) * sizeof(Seed));
    seeds[ns++] = s;
  }
  fclose(f);
  i64 R = (i64)1 << logR, side = 2 * R + 1;
  int nb = (int)((XMAX - XMIN + side - 1) / side);
  int nbox = nb * nb;
  printf("i=%d R=2^%d: %d x %d = %d boxes, %d seeds\n", i, logR, nb, nb, nbox, ns);
  int obx = (int)((0 - XMIN) / side), oq = obx * nb + obx;  // box containing (0, 0)

  // cov[t][seed][box]
  unsigned char *cov = malloc((size_t)2 * ns * nbox);
  for (int t = 0; t < 2; t++)
    for (int j = 0; j < ns; j++)
      for (int bx = 0; bx < nb; bx++)
        for (int bz = 0; bz < nb; bz++) {
          i64 X0 = XMIN + R + (i64)bx * side, Z0 = XMIN + R + (i64)bz * side;
          cov[((size_t)t * ns + j) * nbox + bx * nb + bz] = (unsigned char)fixes(&seeds[j], i, R, X0, Z0, t);
        }

  double avg[2] = {0, 0};
  for (int t = 0; t < 2; t++) {
    for (size_t q = 0; q < (size_t)ns * nbox; q++) avg[t] += cov[(size_t)t * ns * nbox + q];
    avg[t] /= (double)ns * nbox;
  }
  printf("mean fraction of boxes fixed per seed: t=0 %.3f, t=1 %.3f\n", avg[0], avg[1]);

  // Greedy set cover, optionally restricted to seeds with w[k] = pin (k = -1: none).
  // Prints the number of seeds used, or the uncovered count on failure.
  unsigned char *done = malloc(nbox);
  int worst = 0, fails = 0;
  for (int k = -1; k < 64; k++) {
    if (k >= 0 && k < 5) continue;
    for (int pin = 0; pin < (k < 0 ? 1 : 2); pin++)
      for (int t = 0; t < 2; t++) {
        memset(done, 0, nbox);
        done[oq] = 1;
        int left = nbox - 1, used = 0;
        if (!originCovered(seeds, ns, i, R, t, k, k < 0 ? 0 : pin)) {
          left++;
          printf("  k=%d pin=%d t=%d: origin box NOT covered by half-planes\n", k, pin, t);
        }
        while (left > 0) {
          int best = -1, bestc = 0;
          for (int j = 0; j < ns; j++) {
            if (k >= 0 && (int)((seeds[j].w >> k) & 1) != pin) continue;
            const unsigned char *c = cov + ((size_t)t * ns + j) * nbox;
            int cnt = 0;
            for (int q = 0; q < nbox; q++) cnt += c[q] & !done[q];
            if (cnt > bestc) { bestc = cnt; best = j; }
          }
          if (best < 0) break;
          const unsigned char *c = cov + ((size_t)t * ns + best) * nbox;
          for (int q = 0; q < nbox; q++)
            if (c[q] && !done[q]) { done[q] = 1; left--; }
          used++;
        }
        if (k < 0)
          printf("no pin, obs[%d]=%d: %s, %d seeds used (+ origin half-planes)\n", i, t,
                 left ? "FAIL" : "covered", used);
        if (left) {
          fails++;
          if (k < 0 || fails <= 10)
            printf("  k=%d pin=%d t=%d: %d boxes uncovered (greedy used %d)\n", k, pin, t, left, used);
        } else if (used > worst) worst = used;
      }
  }
  printf("all (k,pin,t) incl. unpinned: %d failing of %d; worst greedy size %d\n", fails, 2 + 59 * 4,
         worst);
  free(done);
  free(cov);
  free(seeds);
  return 0;
}

int main(int argc, char **argv) {
  if (argc >= 2 && !strcmp(argv[1], "verify")) return verify();
  if (argc == 6 && !strcmp(argv[1], "mine"))
    return mine(atoi(argv[2]), atoi(argv[3]), atoi(argv[4]), argv[5]);
  if (argc == 5 && !strcmp(argv[1], "cover")) return cover(atoi(argv[2]), atoi(argv[3]), argv[4]);
  fprintf(stderr, "usage: boxcover verify | mine i logR nseeds out | cover i logR seedfile\n");
  return 2;
}
