// Experimental byte equality kernel, not a proof checker.
#include <immintrin.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <random>
#include <vector>
using B=std::vector<unsigned char>;
__attribute__((noinline,optimize("no-tree-vectorize")))
bool scalar(const unsigned char*a,const unsigned char*b,size_t n){
    for(size_t i=0;i<n;++i) if(a[i]!=b[i]) return false;
    return true;
}
__attribute__((noinline,target("avx2")))
bool simd(const unsigned char*a,const unsigned char*b,size_t n){
    size_t i=0;
    for(;n-i>=32;i+=32){
        auto x=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(a+i));
        auto y=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(b+i));
        if(static_cast<uint32_t>(_mm256_movemask_epi8(_mm256_cmpeq_epi8(x,y)))!=UINT32_MAX)return false;
    }
    return scalar(a+i,b+i,n-i);
}
__attribute__((noinline))
bool libc_eq(const unsigned char*a,const unsigned char*b,size_t n){return std::memcmp(a,b,n)==0;}
int main(){
    if(!__builtin_cpu_supports("avx2")){std::cout<<"AVX2 unavailable; no verdict\n";return 77;}
    std::mt19937 rng(194);
    size_t checks=0;
    for(size_t n=0;n<=513;n++){
        B a(n+1),b(n+1);
        for(auto&x:a)x=static_cast<unsigned char>(rng());
        b=a;
        if(!simd(a.data(),b.data(),n))return 1;
        for(size_t j=0;j<n;j++){
            b[j]^=1;
            if(simd(a.data(),b.data(),n)!=scalar(a.data(),b.data(),n))return 2;
            b[j]^=1; ++checks;
        }
    }
    std::cout<<"negative_checks="<<checks<<"\n";
    using Fn=bool(*)(const unsigned char*,const unsigned char*,size_t);
    for(size_t n:{64u,512u,4096u,65536u}){
        // Half exact duplicates, half mismatches at varying positions.
        std::vector<B> a(128,B(n)),b(128,B(n));
        for(size_t j=0;j<a.size();j++){
            for(auto&x:a[j])x=static_cast<unsigned char>(rng());
            b[j]=a[j];if(j%2)b[j][rng()%n]^=1;
        }
        std::vector<double> times[3]; Fn fn[]={scalar,libc_eq,simd};
        volatile size_t sink=0;
        for(int rep=0;rep<9;rep++)for(int z=0;z<3;z++){
            int m=(rep+z)%3;auto start=std::chrono::steady_clock::now();
            size_t count=0;
            for(int r=0;r<100;r++)for(size_t j=0;j<a.size();j++)count+=fn[m](a[j].data(),b[j].data(),n);
            auto end=std::chrono::steady_clock::now();sink=count;
            if(sink!=6400)return 3;
            times[m].push_back(std::chrono::duration<double,std::milli>(end-start).count());
        }
        for(auto&v:times)std::sort(v.begin(),v.end());
        std::cout<<"bytes="<<n<<" scalar_ms="<<times[0][4]<<" libc_ms="<<times[1][4]<<" avx2_ms="<<times[2][4]<<"\n";
    }
}
