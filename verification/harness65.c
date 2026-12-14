#include "core63.h"
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <assert.h>
#include <stdlib.h>
#define E 8
#define N (4+9*E)
static uint64_t le(const uint8_t *p) {
    uint64_t r=0; for(int j=3;j>=0;--j) r=r*256+p[j]; return r;
}
static int reference(const uint8_t *in,size_t n,uint8_t *out,size_t e) {
    if(n<4) return 1;
    uint64_t count=le(in); size_t i=4,o=0; uint8_t tmp[E]={0};
    if(count>e) return 1;
    for(uint64_t j=0;j<count;++j){
        if(n-i<8) return 1;
        uint64_t w=le(in+i),k=le(in+i+4); i+=8;
        if(w==0 || k==0 || w>n-i || w>e-o || k>e-o) return 1;
        for(uint64_t rep=0;rep<k;++rep)
            for(uint64_t b=0;b<w;++b){if(o==e) return 1;tmp[o++]=in[i+b];}
        i+=(size_t)w;
    }
    if(i!=n || o!=e) return 1;
    for(size_t b=0;b<e;++b)out[b]=tmp[b];
    return 0;
}
extern unsigned char nondet_uchar(void);
extern size_t nondet_size_t(void);
int main(void){
    uint8_t in[N]; for(size_t i=0;i<N;++i)in[i]=nondet_uchar();
    size_t n=nondet_size_t(),e=nondet_size_t();
    __CPROVER_assume(n<=N && e<=E);
    uint8_t actual[E+2],wanted[E+2];
    memset(actual,0xa5,sizeof actual);memset(wanted,0xa5,sizeof wanted);
    int a=aim_core63_decode(in,n,actual+1,e),b=reference(in,n,wanted+1,e);
    assert(a==b);assert(memcmp(actual,wanted,sizeof actual)==0);
    uint8_t *exact_in=malloc(n?n:1), *p=malloc(e?e:1), *q=malloc(e?e:1);
    __CPROVER_assume(exact_in && p && q);
    for(size_t i=0;i<n;++i) exact_in[i]=in[i];
    for(size_t i=0;i<e;++i) p[i]=q[i]=0xa5;
    a=aim_core63_decode(exact_in,n,p,e); b=reference(exact_in,n,q,e);
    assert(a==b);assert(memcmp(p,q,e)==0);
    free(exact_in);free(p);free(q);return 0;
}
