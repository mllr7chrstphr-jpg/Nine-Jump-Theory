#include "core63.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static uint32_t state=0x92ac31u;
static uint32_t rng(void) { state ^= state<<13; state ^= state>>17; state ^= state<<5; return state; }
static void put32(uint8_t *p,uint32_t x) {
    for(unsigned j=0;j<4;j++) p[j]=(uint8_t)(x>>(8*j));
}
static uint32_t get32(const uint8_t *p) {
    uint32_t x=0;
    for(unsigned j=0;j<4;j++) x+=(uint32_t)p[j]<<(8*j);
    return x;
}
static int reference(const uint8_t *p,size_t n,uint8_t *out,size_t e) {
    if(n<4) return 1;
    size_t pos=4,used=0;
    uint32_t count=get32(p);
    if(count>(n-4)/9 || count>e) return 1;
    for(uint32_t j=0;j<count;j++) {
        if(n-pos<8) return 1;
        uint32_t w=get32(p+pos),k=get32(p+pos+4);
        pos+=8;
        uint64_t len=(uint64_t)w*k;
        if(!w||!k||w>n-pos||len>e-used) return 1;
        pos+=w;used+=(size_t)len;
    }
    if(pos!=n||used!=e) return 1;
    pos=4;used=0;
    for(uint32_t j=0;j<count;j++) {
        uint32_t w=get32(p+pos),k=get32(p+pos+4);pos+=8;
        for(uint32_t r=0;r<k;r++) {
            memcpy(out+used,p+pos,w);used+=w;
        }
        pos+=w;
    }
    return 0;
}
static unsigned accepted,rejected;
static void check(const uint8_t *bytes,size_t n,size_t e) {
    uint8_t *src=malloc(n?n:1), *out=malloc(e?e:1), *want=malloc(e?e:1);
    if(!src||!out||!want) abort();
    memcpy(src,bytes,n);
    memset(out,0xa5,e?e:1);memset(want,0xa5,e?e:1);
    int a=aim_core63_decode(src,n,out,e);
    int b=reference(bytes,n,want,e);
    if(a!=b||memcmp(out,want,e?e:1)||memcmp(src,bytes,n)) {
        fprintf(stderr,"mismatch n=%zu expected=%zu status=%d/%d\n",n,e,a,b);abort();
    }
    if(a) rejected++;else accepted++;
    free(src);free(out);free(want);
}
int main(void) {
    uint8_t buf[512];
    for(unsigned t=0;t<5000;t++) {
        unsigned count=rng()%9;
        size_t n=4,e=0;
        put32(buf,count);
        for(unsigned j=0;j<count;j++) {
            unsigned w=1+rng()%16,k=1+rng()%32;
            put32(buf+n,w);put32(buf+n+4,k);n+=8;
            for(unsigned i=0;i<w;i++) buf[n++]=(uint8_t)rng();
            e+=w*k;
        }
        check(buf,n,e);check(buf,n-1,e);check(buf,n,e+1);
        buf[n]=0x31;check(buf,n+1,e);
        size_t ix=rng()%n;buf[ix]^=(uint8_t)(1u<<(rng()%8));check(buf,n,e);
    }
    for(unsigned t=0;t<10000;t++) {
        size_t n=rng()%sizeof(buf),e=rng()%1024;
        for(size_t i=0;i<n;i++) buf[i]=(uint8_t)rng();
        check(buf,n,e);
    }
    /* Explicit zero-length null-output and null-input contract cases. */
    put32(buf,0);
    if(aim_core63_decode(buf,4,NULL,0)!=0) abort();
    if(aim_core63_decode(NULL,0,NULL,0)!=1) abort();
    if(aim_core63_decode(buf,4,NULL,1)!=1) abort();
    printf("sanitizer_cases=%u accepted=%u rejected=%u null_controls=3\n",accepted+rejected,accepted,rejected);
    return 0;
}
