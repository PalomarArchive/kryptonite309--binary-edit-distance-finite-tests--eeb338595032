// The driver in controls.py combines this test with the unmodified
// distance functions, replacing only the command-line entry point.
static int unpadded(unsigned a, unsigned b, int n) {
    int d[9][9]={};
    for(int i=0;i<=n;++i) d[i][0]=d[0][i]=i;
    for(int i=1;i<=n;++i)for(int j=1;j<=n;++j) {
        int neq=int(((a>>(i-1))^(b>>(j-1)))&1);
        d[i][j]=std::min({d[i-1][j-1]+neq,d[i-1][j]+1,d[i][j-1]+1});
    }
    return d[n][n];
}
int main(){
    tests();
    Word a(8),b(8);
    std::size_t count=0;
    for(unsigned u=0;u<256;++u)for(unsigned v=0;v<256;++v) {
        // A common suffix preserves the global distance. For a nontrivial
        // prefix of pairs, also compare to the complete 512-by-512 DP.
        a[0]=u;b[0]=v;
        int exact=unpadded(u,v,8);
        if(((u*256u+v)%257u)==2)need(exact==direct(a,b),"padded mismatch");
        need(exact==flat(b,a) && exact==strip(a,b),"8-bit exhaustive mismatch");
#ifdef __AVX512F__
        need(exact==wave(a,b),"8-bit wave mismatch");
#endif
        ++count;
    }
    std::cout<<"common suffix: "<<count<<" ordered input pairs passed\n";
    // Each of the 16 long input words contributes non-aligned windows.
    std::ifstream data("sample.bin",std::ios::binary);
    need(data.good(),"cannot open sample");
    const size_t len=1u<<22;
    for(int i=0;i<8;++i){
        Word x(len/64),y(len/64);
        data.read(reinterpret_cast<char*>(x.data()),len/8);
        data.read(reinterpret_cast<char*>(y.data()),len/8);
        need(data.good(),"truncated");
        for(int r=0;r<6;++r) {
            const size_t size=512*(r+1);
            Word s(size/64,0),t(size/64,0);
            for(size_t j=0;j<size;++j){
                size_t k=(r==5?len-size:((len-size)*r)/5);
                s[j/64]|=U(bit(x,k+j))<<(j%64);
                t[j/64]|=U(bit(y,k+j))<<(j%64);
            }
            int d=direct(s,t);
            need(d==flat(t,s) && d==strip(s,t),"slice mismatch");
#ifdef __AVX512F__
            need(d==wave(s,t),"wave slice mismatch");
#endif
        }
    }
    std::cout<<"48 sample windows passed full dynamic programming\n";
}
