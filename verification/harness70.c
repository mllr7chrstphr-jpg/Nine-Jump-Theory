/* Include the unchanged production source to expose its static header reader. */
#include "core63.c"
#include <assert.h>
extern uint8_t nondet_u8(void);
extern uint32_t nondet_u32(void);
extern uint64_t nondet_u64(void);
extern size_t nondet_size(void);
void header(void) {
 uint8_t p[4]={nondet_u8(),nondet_u8(),nondet_u8(),nondet_u8()};
 uint64_t ref=p[0]+256ULL*p[1]+65536ULL*p[2]+16777216ULL*p[3];
 assert(read32(p)==ref);
}
void token_division(void) {
 uint32_t w=nondet_u32(), k=nondet_u32();
 uint64_t i=nondet_u64(),o=nondet_u64();
 int ref=0;
 if(w && k && w<=i) ref=w<=o/k;
 assert(aim_token_valid(w,k,i,o)==ref);
}
/* Native predicate check without expensive symbolic division.
 * The exact multiplication-vs-division equivalence is a separate proof obligation. */
void token_product(void) {
 uint32_t w=nondet_u32(), k=nondet_u32();
 uint64_t i=nondet_u64(),o=nondet_u64();
 uint64_t product=(uint64_t)w*(uint64_t)k;
 int accepted=aim_token_valid(w,k,i,o);
 if(accepted) {
  assert(w>0 && k>0 && w<=i && product<=o);
  assert(product>0);
 } else {
  assert(w==0 || k==0 || w>i || product>o);
 }
}
void copy_step(void) {
 uint64_t f=nondet_u64(),t=nondet_u64(),off=nondet_u64(),e=nondet_u64();
 __CPROVER_assume(f>0 && f<t && t<=67108864 && off<=e && t<=e-off);
 uint64_t m=aim_copy_step(f,t);
 assert(m>0 && m<=f && f+m<=t);
 assert(off+m<=off+f && off+f+m<=e);
 assert(f+m==t || f+m==2*f);
}
#ifndef E
#define E 2
#endif
#define N (4+9*E)
static uint64_t le(const uint8_t *p) {
 return p[0]+256ULL*p[1]+65536ULL*p[2]+16777216ULL*p[3];
}
static int reference(const uint8_t *in,size_t n,uint8_t *out,size_t e){
 if(n<4)return 1;
 uint64_t c=le(in);size_t i=4,o=0;uint8_t tmp[E]={0};
 if(c>e)return 1;
 for(uint64_t j=0;j<c;j++){
  if(n-i<8)return 1;
  uint64_t w=le(in+i),k=le(in+i+4);i+=8;
  if(!w||!k||w>n-i||w>e-o||k>e-o)return 1;
  for(uint64_t rep=0;rep<k;rep++)
   for(uint64_t b=0;b<w;b++){if(o==e)return 1;tmp[o++]=in[i+b];}
  i+=(size_t)w;
 }
 if(i!=n||o!=e)return 1;
 for(size_t b=0;b<e;b++)out[b]=tmp[b];
 return 0;
}
void decoder(void){
 uint8_t in[N];for(size_t j=0;j<N;j++)in[j]=nondet_u8();
 size_t n=nondet_size(),e=nondet_size();
 __CPROVER_assume(n<=N && e<=E);
 uint8_t a[E+2],b[E+2];
 for(size_t j=0;j<E+2;j++)a[j]=b[j]=nondet_u8();
 int x=aim_core63_decode(in,n,a+1,e);
 int y=reference(in,n,b+1,e);
 assert(x==y);
 for(size_t j=0;j<E+2;j++)assert(a[j]==b[j]);
}
void null_contract(void){
 uint8_t in[4]={0,0,0,0};
 assert(aim_core63_decode(in,4,0,0)==0);
 assert(aim_core63_decode(in,4,0,1)==1);
 assert(aim_core63_decode(0,0,0,0)==1);
}

/* Full-width acceptance equivalence, with identical arithmetic subexpression. */
void token_boolean(void) {
 uint32_t w=nondet_u32(), k=nondet_u32();
 uint64_t i=nondet_u64(),o=nondet_u64();
 uint64_t p=(uint64_t)w*k;
 assert(aim_token_valid(w,k,i,o)==(w!=0 && k!=0 && w<=i && p<=o));
}
