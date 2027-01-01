// Does the "pin every high seed bit" witness family (Step 6's method) extend to obs bits 9..63?
// For chunks inside WorldBorder, search for (X,Z) non-even and j in 5..59 such that bit j of
// X*a_w + Z*b_w is the same for all 32 seeds of a slice (w < 32, or w = ~0 ^ r).
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
typedef uint64_t u64;
static u64 mix64(u64 x){ x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31);}
static u64 rotl(u64 x,int r){return (x<<r)|(x>>(64-r));}
static u64 next64(u64*lo,u64*hi){u64 r=rotl(*lo+*hi,17)+*lo; u64 h=*hi^*lo; *lo=rotl(*lo,49)^h^(h<<21); *hi=rotl(h,28); return r;}
static u64 nextLongJ(u64*lo,u64*hi){ int32_t h=(int32_t)(next64(lo,hi)>>32); int32_t l=(int32_t)(next64(lo,hi)>>32);
  return ((u64)(int64_t)h<<32) + (u64)(int64_t)l; }
static void mult(u64 w,u64*a,u64*b){ u64 s=w^0x6a09e667f3bcc909ULL; u64 lo=mix64(s), hi=mix64(s+0x9e3779b97f4a7c15ULL);
  *a=nextLongJ(&lo,&hi)|1; *b=nextLongJ(&lo,&hi)|1; }
static u64 rng=88172645463325252ULL; static u64 xr(){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
int main(){
  u64 a,b; mult(0,&a,&b); printf("check seedMultipliers 0 = %016llx %016llx\n",(unsigned long long)a,(unsigned long long)b);
  for(int slice=0;slice<2;slice++){
    u64 A[32],B[32];
    for(int r=0;r<32;r++) mult(slice? (~0ULL)^(u64)r : (u64)r, &A[r],&B[r]);
    u64 mask=((1ULL<<60)-1) & ~((1ULL<<5)-1);   // j = 5..59  <->  obs bits 9..63
    long found=0; long tries=0;
    for(tries=1; tries<=200000000L && found<5; tries++){
      int64_t X=(int64_t)(xr()%3750000)-1875000, Z=(int64_t)(xr()%3750000)-1875000;
      if(!((X|Z)&1)) continue;
      u64 andv=~0ULL, orv=0;
      for(int r=0;r<32;r++){ u64 L=(u64)X*A[r]+(u64)Z*B[r]; andv&=L; orv|=L; }
      u64 cst=(andv|~orv)&mask;
      if(cst){ found++; int j=__builtin_ctzll(cst);
        printf("slice hiVal=%d: X=%lld Z=%lld  obs bit %d is %d on all 32 seeds (tries %ld)\n",
          slice,(long long)X,(long long)Z,j+4,(int)((andv>>j)&1)^(slice),tries); }
    }
    printf("slice hiVal=%d: %ld hits in %ld tries\n",slice,found,tries-1);
  }
}
