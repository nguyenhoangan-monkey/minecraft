#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <math.h>

static inline uint64_t rotl(uint64_t x, int r) { return (x << r) | (x >> (64 - r)); }
static uint64_t mix64(uint64_t x) {
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static uint64_t D10(uint64_t w) {
    uint64_t s = w ^ 0x6a09e667f3bcc909ULL;
    uint64_t lo = mix64(s);
    uint64_t hi = mix64(s + 0x9e3779b97f4a7c15ULL);
    uint64_t r1 = rotl(lo + hi, 17) + lo;
    uint64_t h = hi ^ lo;
    uint64_t nlo = rotl(lo, 49) ^ h ^ (h << 21);
    uint64_t nhi = rotl(h, 28);
    uint64_t r2 = rotl(nlo + nhi, 17) + nlo;
    uint32_t hi32 = (uint32_t)(r1 >> 32), lo32 = (uint32_t)(r2 >> 32);
    uint32_t hiAdj = hi32 - ((lo32 >> 31) & 1);
    uint64_t a = ((uint64_t)hiAdj << 32) | lo32 | 1ULL;
    return (16ULL * a) ^ w;
}
static uint64_t rng_state = 0x123456789abcdef1ULL;
static uint64_t xr(void) {
    uint64_t x = rng_state;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    rng_state = x;
    return x * 0x2545F4914F6CDD1DULL;
}

int main(void) {
    // Generate N random worlds on coset L=0 (w = 32*u), evaluate D(w), and target u[0] = w[5].
    const int NEXP = 1 << 21; // 2M samples per batch
    const int NFORMS = 20000;
    // Precompute worlds D values and u[0] signs (+1 for 0, -1 for 1)
    uint64_t *Ds = malloc(sizeof(uint64_t) * NEXP);
    double *sgn = malloc(sizeof(double) * NEXP);
    for (int i = 0; i < NEXP; i++) {
        uint64_t u = xr() & ((1ULL << 59) - 1);
        uint64_t w = u << 5; // coset L = 0
        Ds[i] = D10(w);
        sgn[i] = ((u & 1) ? -1.0 : 1.0);
    }
    // Test 20,000 random quadratic forms in bits of D: f(D) = parity(D & mask1) ^ parity(D & mask2) ^ product terms (up to 3 AND terms of pairs)
    double best_z = 0;
    int best_j = -1;
    double sigma = sqrt((double)NEXP);
    for (int f = 0; f < NFORMS; f++) {
        uint64_t m1 = xr(), m2 = xr();
        uint64_t p1 = xr(), p2 = xr(), p3 = xr(), p4 = xr();
        long sum = 0;
        for (int i = 0; i < NEXP; i++) {
            uint64_t d = Ds[i];
            int b = __builtin_parityll(d & m1) ^ __builtin_parityll(d & m2)
                ^ (__builtin_parityll(d & p1) & __builtin_parityll(d & p2))
                ^ (__builtin_parityll(d & p3) & __builtin_parityll(d & p4));
            sum += b ? (long)(-sgn[i]) : (long)(sgn[i]); // correlation with target sign
        }
        double z = fabs((double)sum) / sigma;
        if (z > best_z) { best_z = z; best_j = f; }
    }
    // Bonferroni 4.5-sigma threshold for 20,000 tests is ~4.4 sigma; noise max expected ~4.1 sigma.
    printf("Quadratic probe on coset L=0: N=%d, forms=%d, max |z| = %.4f (expected random max ~3.9-4.2, Bonferroni 0.05 threshold ~4.4)\n", NEXP, NFORMS, best_z);
    free(Ds); free(sgn);
    return 0;
}
