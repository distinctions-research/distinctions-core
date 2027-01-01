// Optional finite check for n=8. Build with c++ -O3 -std=c++17.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using Matrix = array<unsigned char,8>;
using Key = uint64_t;
using Poly = array<int64_t,33>;
constexpr int n=8;
unsigned char popc[256];
Matrix unpack(Key h){
    Matrix a{};
    for(int i=0;i<n;i++) a[i]=h>>(8*i);
    return a;
}

// The current labels are a permutation of the vertices. Try every ordering
// among equal vertex invariants, taking the least simultaneous relabeling.
struct Canon {
    const Matrix &a;
    Key best=~Key(0);
    int mult=0;
    array<unsigned,8> sig{};
    array<int,8> p{};
    void visit(int j) {
        if(j==n){
            Key v=0;
            for(int i=0;i<n;i++){
                unsigned r=a[p[i]];
                unsigned out=0;
                for(int k=0;k<n;k++) out|=((r>>p[k])&1)<<k;
                v|=Key(out)<<(8*i);
            }
            if(v<best) best=v,mult=1;
            else if(v==best) mult++;
            return;
        }
        int end=j+1;
        while(end<n && sig[p[end]]==sig[p[j]]) end++;
        do { visit(end); } while(end>j+1 && next_permutation(p.begin()+j,p.begin()+end));
    }
    explicit Canon(const Matrix &v): a(v) {
        unsigned col[8]={};
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) col[j]|=((a[i]>>j)&1)<<i;
        for(int i=0;i<n;i++){
            p[i]=i;
            sig[i]=((a[i]>>i)&1) + 2*popc[a[i]] + 32*popc[col[i]] + 512*popc[col[i]&a[i]];
        }
        // Mixing only refines the labeling order. Hash collisions merely
        // increase the permutation work and never merge different matrices.
        for(int pass=0;pass<2;pass++){
            auto old=sig;
            for(int i=0;i<n;i++){
                unsigned v=old[i]*1000003u;
                for(int j=0;j<n;j++){
                    unsigned factor=(((a[i]>>j)&1)*12347u + ((col[i]>>j)&1)*937u);
                    v+=factor*(old[j]*old[j]+33u*old[j]);
                }
                sig[i]=v;
            }
        }
        sort(p.begin(),p.end(),[&](int i,int j){
            return sig[i]==sig[j]?i<j:sig[i]<sig[j];
        });
        visit(0);
    }
};

int main(){
#ifdef NDEBUG
    cerr<<"Assertions are needed. Recompile without NDEBUG.\n";
    return 1;
#endif
    for(int j=0;j<256;j++) popc[j]=__builtin_popcount(j);
    Matrix start{};
    for(int i=0;i<n;i+=2){start[i]=3<<i;start[i+1]=1<<i;}
    auto first=Canon(start);
    vector<Key> pending={first.best};
    unordered_set<Key> seen={first.best};
    Poly P{}; P[0]=1;
    for(int j=0;j<4;j++){
        Poly R{};
        for(int i=0;i<=7*j;i++){
            R[i]+=P[i]; R[i+3]+=3*P[i]; R[i+4]+=7*P[i];
            R[i+5]+=4*P[i]; R[i+7]+=P[i];
        }
        P=R;
    }
    int64_t binom[33][33]={};
    for(int i=0;i<=32;i++) for(int j=0;j<=i;j++)
        binom[i][j]=(j==0 || j==i)?1:binom[i-1][j-1]+binom[i-1][j];
    uint64_t count=0, ties=0;
    set<Poly> distinct;
    for(size_t x=0;x<pending.size();x++){
        Matrix a=unpack(pending[x]);
        auto rep=Canon(a);
        assert(rep.best==pending[x] && rep.mult && 40320%rep.mult==0);
        count+=40320/rep.mult;
        unsigned H[256],w[256];
        for(int u=0;u<256;u++){
            unsigned hu=0;
            for(int j=0;j<n;j++) hu|=(popc[u&a[j]]&1)<<j;
            H[u]=hu;
            w[u]=popc[u];
        }
        Poly W{};
        for(int v=0;v<256;v++){
            unsigned t=H[H[v]];
            assert(t==(v^H[v]));
            for(int u=0;u<256;u++) W[w[u]+w[v]+w[u^t]+w[H[u^v]]]++;
        }
        distinct.insert(W);
        if(W==P) ties+=40320/rep.mult;
        for(int i=0;i<=32;i++){
            int64_t d=0;
            for(int j=0;j<=i;j++) d+=(P[j]-W[j])*binom[32-j][i-j];
            assert(d>=0);
        }
        // Conjugate by every binary transvection x_i <- x_i + x_j.
        for(int i=0;i<n;i++) for(int j=0;j<n;j++) if(i!=j){
            auto b=a;
            b[i]^=b[j];
            for(int k=0;k<n;k++) b[k]^=((b[k]>>i)&1)<<j;
            auto code=Canon(b).best;
            if(seen.insert(code).second) pending.push_back(code);
        }
    }
    cout<<"n=8: "<<count<<" matrices, "<<seen.size()<<" permutation classes, "
        <<distinct.size()<<" enumerators, "<<ties<<" ties with pairing.\n";
    assert(count==1806106624ULL && ties==1680);
}
