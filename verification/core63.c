#include "core63.h"
#include "copy62.h"
#include "token62.h"
#include <string.h>
#define LIMIT63 ((size_t)67108864)
/* Every caller establishes at least four readable bytes. */
static uint32_t read32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1]<<8) | ((uint32_t)p[2]<<16) | ((uint32_t)p[3]<<24);
}
int aim_core63_decode(const uint8_t *input,size_t n,uint8_t *output,size_t expected) {
    if (!input || (!output && expected) || n<4 || expected>LIMIT63 || n>4+9*LIMIT63) return 1;
    uint32_t count=read32(input);
    if (count>(n-4)/9 || count>expected) return 1;
    size_t i=4,off=0;
    /* First pass: no writes. Invariant i<=n, off<=expected. */
    for(uint32_t j=0;j<count;++j) {
        if(n-i<8) return 1;
        uint32_t w=read32(input+i),k=read32(input+i+4);
        i+=8;
        if(!aim_token_valid(w,k,n-i,expected-off)) return 1;
        i+=w; off+=(size_t)w*k;
    }
    if(i!=n || off!=expected) return 1;
    /* Replay the validated immutable input. Each token has positive width/count. */
    i=4;off=0;
    for(uint32_t j=0;j<count;++j) {
        uint32_t w=read32(input+i),k=read32(input+i+4);
        i+=8;
        size_t total=(size_t)w*k,filled=w;
        memcpy(output+off,input+i,w);
        while(filled<total) {
            size_t step=(size_t)aim_copy_step(filled,total);
            memcpy(output+off+filled,output+off,step);
            filled+=step;
        }
        i+=w;off+=total;
    }
    return 0;
}
