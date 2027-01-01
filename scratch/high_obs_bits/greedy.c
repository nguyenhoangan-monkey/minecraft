// Greedy: smallest seed subfamily of the hiVal=0 slice whose bit-m values take both values at
// every non-even (x,z) mod 2^(m+1). Kernel cost of a tripleCoverCheck-style proof ~ 4^(m+1) * k.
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
int main(){
  u64 A[32],B[32]; for(int r=0;r<32;r++) mult((u64)r,&A[r],&B[r]);
  for(int m=2;m<=10;m++){
    u64 N=1ULL<<(m+1); u64 P=N*N; unsigned char*seen=calloc(P,1); // bit0: saw 0, bit1: saw 1
    int used[32]={0}, k=0;
    for(;;){ u64 left=0; for(u64 p=0;p<P;p++){u64 x=p/N,z=p%N; if(((x|z)&1)&&seen[p]!=3) left++;}
      if(!left) break;
      int best=-1; u64 bestgain=0;
      for(int r=0;r<32;r++){ if(used[r]) continue; u64 g=0;
        for(u64 p=0;p<P;p++){u64 x=p/N,z=p%N; if(!((x|z)&1)||seen[p]==3) continue;
          int bit=(int)(((x*A[r]+z*B[r])>>m)&1); unsigned char ns=seen[p]|(1<<bit); if(ns==3) g++; else if(ns!=seen[p]) g+=0; }
        if(best<0||g>bestgain){best=r;bestgain=g;} }
      used[best]=1; k++;
      for(u64 p=0;p<P;p++){u64 x=p/N,z=p%N; int bit=(int)(((x*A[best]+z*B[best])>>m)&1); seen[p]|=(1<<bit);}
      if(k>=32) break; }
    printf("obs bit %2d (m=%2d): greedy cover uses %2d seeds; check size 4^%d*%d = %.2e\n",m+4,m,k,m+1,k,(double)P*k);
    free(seen);
  }
}
