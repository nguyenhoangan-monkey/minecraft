// (1) Residue enumeration: does the 32-seed slice family cover every non-even (x,z) mod 2^(m+1)
//     at bit m (obs bit m+4), and how many seeds does a greedy cover need?
// (2) Partial collisions: cost to find w1 != w2 with a1 = a2 and b1 = b2 mod 2^m.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
static u64 mix64(u64 x){ x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL; x=(x^(x>>27))*0x94d049bb133111ebULL; return x^(x>>31);}
static u64 rotl(u64 x,int r){return (x<<r)|(x>>(64-r));}
static u64 next64(u64*lo,u64*hi){u64 r=rotl(*lo+*hi,17)+*lo; u64 h=*hi^*lo; *lo=rotl(*lo,49)^h^(h<<21); *hi=rotl(h,28); return r;}
static u64 nextLongJ(u64*lo,u64*hi){ int32_t h=(int32_t)(next64(lo,hi)>>32); int32_t l=(int32_t)(next64(lo,hi)>>32);
  return ((u64)(int64_t)h<<32) + (u64)(int64_t)l; }
static void mult(u64 w,u64*a,u64*b){ u64 s=w^0x6a09e667f3bcc909ULL; u64 lo=mix64(s), hi=mix64(s+0x9e3779b97f4a7c15ULL);
  *a=nextLongJ(&lo,&hi)|1; *b=nextLongJ(&lo,&hi)|1; }
static int cmp(const void*p,const void*q){u64 x=*(u64*)p,y=*(u64*)q;return x<y?-1:x>y;}
int main(int argc,char**argv){
  for(int slice=0;slice<2;slice++){
    u64 A[32],B[32]; for(int r=0;r<32;r++) mult(slice?(~0ULL)^(u64)r:(u64)r,&A[r],&B[r]);
    for(int m=4;m<=12;m++){
      u64 N=1ULL<<(m+1), bad=0;   // (x,z) where every seed gives the same bit m, for some target value
      for(u64 x=0;x<N;x++) for(u64 z=0;z<N;z++){ if(!((x|z)&1)) continue;
        int s0=0,s1=0; for(int r=0;r<32;r++){ int bit=(int)(((x*A[r]+z*B[r])>>m)&1); if(bit) s1=1; else s0=1; }
        if(!(s0&&s1)) bad++; }
      printf("slice %d, obs bit %2d (m=%2d): %llu non-even residue pairs mod 2^%d where all 32 seeds agree\n",
        slice,m+4,m,(unsigned long long)bad,m+1);
    }
  }
  for(int m=12;m<=24;m+=4){
    u64 n=1ULL<<(m+1); u64*K=malloc(n*sizeof(u64)); u64 mask=(1ULL<<m)-1;
    for(u64 w=0;w<n;w++){u64 a,b; mult(w,&a,&b); K[w]=(((a&mask)>>1)<<(m-1)|((b&mask)>>1))<<0; K[w]=(K[w]<<(64-2*(m-1))) | (w>>( (m+1) - (64-2*(m-1)) > 0 ? 0:0));}
    // recompute simply: key only, count equal keys after sort
    for(u64 w=0;w<n;w++){u64 a,b; mult(w,&a,&b); K[w]=(((a&mask)>>1)<<(m-1))|((b&mask)>>1);}
    qsort(K,n,sizeof(u64),cmp); u64 c=0; 
    for(u64 t=1;t<n;t++) if(K[t]==K[t-1]) c++;
    printf("collisions mod 2^%d among first 2^%d seeds: %llu (birthday estimate %.1f)\n",m,m+1,(unsigned long long)c,
      (double)n*n/2/(double)(1ULL<<(2*(m-1))));
    free(K);
  }
}
