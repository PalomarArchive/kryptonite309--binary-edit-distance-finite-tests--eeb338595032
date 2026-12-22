// Exact global unit-cost edit distance. Derived from bit-vector column differences.
// The strip implementation passes signed boundary differences. The other scans
// the entire pattern as a single long integer with a carry between 64-bit limbs.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __AVX512F__
#include <immintrin.h>
#endif

using U=std::uint64_t;
using Word=std::vector<U>;
static_assert(std::endian::native==std::endian::little);
static int bit(const Word& a,size_t i) { return int((a[i/64]>>(i%64))&1); }
static void need(bool ok,const char* s){ if(!ok)throw std::runtime_error(s); }
static int direct(const Word& a,const Word& b){
    std::vector<int> row(64*b.size()+1);
    std::iota(row.begin(),row.end(),0);
    for(size_t i=0;i<64*a.size();++i){
        int prev=row[0]++;
        for(size_t j=1;j<row.size();++j){
            int up=row[j];
            row[j]=std::min({up+1,row[j-1]+1,prev+(bit(a,i)!=bit(b,j-1))});
            prev=up;
        }
    }
    return row.back();
}

static int flat(const Word& pattern,const Word& text){
    Word plus(pattern.size(),~U(0)),minus(pattern.size(),0);
    for(size_t j=0;j<text.size()*64;++j){
        U inv=U(bit(text,j))-1;
        U add=0, hp=1, hn=0;
        for(size_t i=0;i<pattern.size();++i){
            U p=plus[i], m=minus[i], x=(pattern[i]^inv)|m;
            __uint128_t a=__uint128_t(x&p)+p+add;
            add=U(a>>64);
            U z=(U(a)^p)|x;
            U pos=m|~(z|p),neg=p&z;
            U move=(pos<<1)|hp;
            plus[i]=((neg<<1)|hn)|~(z|move);
            minus[i]=move&z;
            hp=pos>>63; hn=neg>>63;
        }
    }
    int d=int(text.size()*64);
    for(size_t i=0;i<pattern.size();++i)d+=std::popcount(plus[i])-std::popcount(minus[i]);
    return d;
}

static int strip(const Word& pattern,const Word& text){
    const size_t n=64*text.size();
    std::vector<signed char> boundary(n,1);
    for(U block:pattern){
        U p=~U(0),m=0;
        for(size_t j=0;j<n;++j){
            U eq=block^(U(bit(text,j))-1),v=eq|m;
            const int in=boundary[j];
            eq|=U(in<0);
            U hz=(((eq&p)+p)^p)|eq;
            U pos=m|~(hz|p),neg=p&hz;
            boundary[j]=static_cast<signed char>(int(pos>>63)-int(neg>>63));
            pos=(pos<<1)|U(in>0);
            neg=(neg<<1)|U(in<0);
            p=neg|~(v|pos);
            m=pos&v;
        }
    }
    return std::accumulate(boundary.begin(),boundary.end(),int(pattern.size()*64));
}

#ifdef __AVX512F__
// One wavefront per group of eight consecutive pattern limbs. Lane i sees
// column j-i. A boundary delta travels to lane i+1 in the next iteration.
static int wave(const Word& pattern,const Word& text){
    need(pattern.size()%8==0,"wave needs a multiple of 512 bits");
    const size_t n=64*text.size();
    std::vector<signed char> boundary(n+8,1);
    std::vector<unsigned char> bits(n+16,0);
    for(size_t j=0;j<n;++j)bits[n+6-j]=static_cast<unsigned char>(bit(text,j));
    using V=__m512i;
    V zero=_mm512_setzero_si512(),ones=_mm512_set1_epi64(1),all=_mm512_set1_epi64(-1);
    for(size_t i=0;i<pattern.size();i+=8){
        V chars=_mm512_loadu_si512(pattern.data()+i);
        V p=all,m=zero,last=zero;
        for(size_t j=0;j<n+7;++j){
            const auto b=_mm_loadl_epi64(reinterpret_cast<const __m128i*>(bits.data()+n+6-j));
            V eq=chars^(_mm512_cvtepu8_epi64(b)-ones);
            V incoming=_mm512_alignr_epi64(last,last,7);
            incoming=_mm512_mask_set1_epi64(incoming,1,boundary[j]);
            V v=eq|m;
            V minusbit=_mm512_srli_epi64(incoming,63);
            eq|=minusbit;
            V hz=((((eq&p)+p)^p)|eq);
            V pos=m|~(hz|p),neg=p&hz;
            last=_mm512_srli_epi64(pos,63)-_mm512_srli_epi64(neg,63);
            if(j>=7){
                auto high=_mm512_extracti64x2_epi64(last,3);
                boundary[j-7]=static_cast<signed char>(_mm_extract_epi64(high,1));
            }
            pos=_mm512_slli_epi64(pos,1)|(incoming&(ones^minusbit));
            neg=_mm512_slli_epi64(neg,1)|minusbit;
            const V newp=neg|~(v|pos),newm=pos&v;
            if(j<7){
                __mmask8 live=static_cast<__mmask8>((1u<<(j+1))-1);
                p=_mm512_mask_mov_epi64(all,live,newp);
                m=_mm512_mask_mov_epi64(zero,live,newm);
            }else { p=newp; m=newm; }
        }
    }
    return std::accumulate(boundary.begin(),boundary.begin()+n,int(pattern.size()*64));
}
#endif

static void tests(){
    std::mt19937_64 rng(918221);
    size_t seen=0,waves=0;
    for(int r=0;r<280;++r){
        size_t n=(r<100)?rng()%14:(8*(1+rng()%3)),l=rng()%26;
        Word a(n),b(l);
        for(auto& u:a)u=rng();
        for(auto& u:b)u=rng();
        if(r%8==0) b=a;
        if(r%12==1) for(auto& u:a)u=0;
        if(r%13==2) for(auto& u:b)u=~U(0);
        if(r%10==3){b=a;for(auto& u:b)u=~u;}
        if(r%18==4){b=a;if(n)b[n-1]^=U(1)<<63;}
        if(r%15==7){for(auto& u:a)u=0;for(auto& u:b)u=~U(0);}
        int d=direct(a,b);
        need(d==flat(b,a),"flat mismatch");
        need(d==strip(a,b),"strip mismatch");
        ++seen;
#ifdef __AVX512F__
        if(a.size()%8==0){need(d==wave(a,b),"wave mismatch");++waves;}
#endif
    }
    std::cout<<"PASS tests "<<seen<<" waves "<<waves<<"\n";
}
int main(int argc,char** argv){
    try{
        if(argc==2&&std::string(argv[1])=="test"){tests();return 0;}
        need(argc==4,"usage: distance {wave|strip|flat} input index");
        const std::string mode=argv[1];
        int index=std::stoi(argv[3]);
        need(0<=index&&index<8,"pair index");
        const size_t k=1U<<22;
        std::ifstream f(argv[2],std::ios::binary|std::ios::ate);
        need(f.good()&&f.tellg()==std::streampos(2*k),"sample file size");
        f.seekg(std::streamoff(index)*std::streamoff(k/4));
        Word a(k/64),b(k/64);
        for(auto* w:{&a,&b})f.read(reinterpret_cast<char*>(w->data()),k/8);
        need(f.good(),"sample read");
        auto t=std::chrono::steady_clock::now();
        int d=-1;
        if(mode=="flat")d=flat(b,a);
        if(mode=="strip")d=strip(a,b);
#ifdef __AVX512F__
        if(mode=="wave")d=wave(a,b);
#endif
        need(d>=0&&d<=int(k),"unsupported mode or bad value");
        auto clock=std::chrono::duration<double>(std::chrono::steady_clock::now()-t);
        std::cout<<mode<<" "<<index<<" "<<d<<" "<<clock.count()<<"\n";
    }catch(const std::exception& e){std::cerr<<e.what()<<"\n";return 1;}
}
