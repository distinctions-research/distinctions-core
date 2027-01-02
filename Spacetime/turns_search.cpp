// D28 finite graph experiment. Compile with g++ -O3 -std=c++17.
// All distances include the source. No graph or target labels enter the search.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using namespace std;
using Six = array<int,6>;

struct Random {
    mt19937_64 engine;
    explicit Random(uint64_t seed) : engine(seed) {}
    int operator()(int n) {
        assert(n>0);
        uint64_t t = -uint64_t(n)%n;
        uint64_t x;
        do { x = engine(); } while (x<t);
        return int(x%n);
    }
    double unit() { return (engine()>>11)*0x1p-53; }
    vector<int> order(int n) {
        vector<int> v(n);
        iota(v.begin(),v.end(),0);
        for (int i=n-1; i>0; --i) swap(v[i],v[(*this)(i+1)]);
        return v;
    }
};

struct Graph {
    int n;
    vector<Six> nbr;
    vector<int> queue, dist;
    explicit Graph(int n) : n(n), nbr(n), queue(n), dist(n) {}
    bool edge(int a,int b) const {
        return find(nbr[a].begin(),nbr[a].end(),b)!=nbr[a].end();
    }
    void replace(int a,int x,int y) {
        auto it=find(nbr[a].begin(),nbr[a].end(),x);
        assert(it!=nbr[a].end());
        *it=y;
    }
    // (a,b) and (c,d) become (a,c) and (b,d). Swap b and c to undo.
    bool legal(int a,int b,int c,int d) const {
        return a!=c && a!=d && b!=c && b!=d && !edge(a,c) && !edge(b,d);
    }
    void move(int a,int b,int c,int d) {
        assert(legal(a,b,c,d));
        replace(a,b,c); replace(b,a,d); replace(c,d,a); replace(d,c,b);
    }
    bool bfs(int source) {
        fill(dist.begin(),dist.end(),-1);
        int size=1;
        dist[source]=0;
        queue[0]=source;
        for (int i=0;i<size;i++) {
            int x=queue[i];
            for (int y:nbr[x]) if (dist[y]<0) {
                dist[y]=dist[x]+1;
                queue[size++]=y;
            }
        }
        return size==n;
    }
    void check() {
        const bool connected=bfs(0);
        assert(connected);
        for(int x=0;x<n;x++) for(int y:nbr[x]) {
            assert(x!=y && edge(y,x));
            assert(count(nbr[x].begin(),nbr[x].end(),y)==1);
        }
    }
};

Graph torus(int L) {
    Graph g(L*L*L);
    for(int i=0;i<g.n;i++) {
        for(int k=0,p=1;k<3;k++,p*=L) {
            int digit=i/p%L;
            g.nbr[i][2*k]=i+p*(digit+1==L ? 1-L : 1);
            g.nbr[i][2*k+1]=i+p*(digit==0 ? L-1 : -1);
        }
    }
    g.check();
    return g;
}

// Start with disjoint random undirected Hamilton cycles, then randomize by switches.
// This construction is connected and does not sample the uniform regular ensemble.
Graph random_start(int n,Random& r) {
    Graph g(n);
    for(int cycle=0;cycle<3;) {
        auto seq=r.order(n);
        bool ok=true;
        for (int i=0;i<n;i++) {
            int x=seq[i], y=seq[(i+1)%n];
            for (int j=0;j<2*cycle;j++) if(g.nbr[x][j]==y) ok=false;
        }
        if(!ok) continue;
        for(int i=0;i<n;i++) {
            int x=seq[i], y=seq[(i+1)%n];
            g.nbr[x][2*cycle]=y;
            g.nbr[y][2*cycle+1]=x;
        }
        ++cycle;
    }
    for(int i=0;i<20*n;) {
        int a=r(n),b=g.nbr[a][r(6)],c=r(n),d=g.nbr[c][r(6)];
        if(!g.legal(a,b,c,d)) continue;
        g.move(a,b,c,d);
        if(g.bfs(0)) ++i;
        else g.move(a,c,b,d);
    }
    g.check();
    return g;
}

// Rewire 2*m distinct bonds, with all 4*m endpoints distinct.
void perturb(Graph& g,Random& r,int m) {
    vector<char> used(g.n);
    for(int i=0;i<m;) {
        int a=r(g.n),b=g.nbr[a][r(6)],c=r(g.n),d=g.nbr[c][r(6)];
        if(used[a]||used[b]||used[c]||used[d]||!g.legal(a,b,c,d)) continue;
        g.move(a,b,c,d);
        if(!g.bfs(0)) {g.move(a,c,b,d);continue;}
        used[a]=used[b]=used[c]=used[d]=1;
        ++i;
    }
    g.check();
}

struct Score {
    int E=0, broken=0, overflow=0, excess=0;
    int worst=0;
    vector<pair<int,int>> weak;
};

// A3 on 6 neighbors is equivalent to at least four doubles and no triples or higher.
// For two common neighbors, c and d are in disjoint exclusive sets, so a common
// neighbor of c and d cannot be x or z. Count the pair just once even if repeated.
struct Evaluate {
    int n;
    vector<unsigned char> common;
    vector<pair<int,int>> pairs;
    explicit Evaluate(int n) : n(n), common(n*n) { pairs.reserve(8*n); }
    unsigned char& q(int x,int y) {return common[x*n+y];}
    Score operator()(const Graph& g) {
        fill(common.begin(),common.end(),0);
        pairs.clear();
        for (auto& row:g.nbr) {
            for (int i=0;i<6;i++) for (int j=0;j<i;j++) {
                int x=row[i],z=row[j];
                ++q(x,z);
                if (++q(z,x)==2) pairs.emplace_back(x,z);
            }
        }
        Score s;
        for (int b=0;b<n;b++) for (int x:g.nbr[b]) {
            int two=0,extra=0;
            for(int z:g.nbr[b]) {
                int m=q(x,z); // sentinel q(x,x)=0
                two+=(m==2);
                extra+=max(0,m-2);
            }
            int defect=max(0,4-two)+2*extra;
            s.E+=defect;
            s.broken+=(defect>0);
            if (defect>s.worst) {s.worst=defect; s.weak.clear();}
            if (defect==s.worst && defect) s.weak.emplace_back(b,x);
        }
        for (auto [x,z]:pairs) {
            int m=q(x,z), cost=max(0,m-4);
            if (m==2) {
                int k=0;
                for (int c:g.nbr[x]) if (!g.edge(z,c)) {
                    for (int d:g.nbr[z]) if (q(c,d) && !g.edge(x,d)) ++k;
                }
                cost=max(0,k-2);
            }
            s.overflow+=(cost>0);
            s.excess+=cost;
            s.E+=2*cost;
        }
        return s;
    }
};

// Direct final audit independent of the fast score. Scan the signed coefficients
// and use the original quantified bypass constraints on the two common neighbors.
void audit(Graph& g,const Score& score) {
    g.check();
    auto diag=[&](int x,int z) {
        vector<int> v;
        for(int a:g.nbr[x]) if(g.edge(z,a)) v.push_back(a);
        return v;
    };
    int bad=0,fail=0,over=0;
    for(auto& row:g.nbr) for(int x:row) {
        int margin=0;
        for(int z:row) if(x!=z) {
            int m=int(diag(x,z).size());
            margin+=m==2?16:(m==1?-56:(m==4?-7616:-1809));
        }
        bad+=(margin<=0);
    }
    for(int x=0;x<g.n;x++) for(int z=0;z<x;z++) {
        auto D=diag(x,z);
        if(D.size()<2) continue;
        int m=int(D.size())-2;
        if (D.size()==2) {
            int b=D[0],a=D[1];
            for(int c:g.nbr[x]) for(int d:g.nbr[z])
                if(c!=b && c!=a && d!=b && d!=a && c!=d)
                    for(int w:diag(c,d)) if(w!=x && w!=z) {++m;break;}
        }
        fail+=(m>2);
        over+=max(0,m-2);
    }
    assert(score.broken==bad && score.overflow==fail && score.excess==over);
    assert((score.E==0)==(!bad&&!fail));
}

// Half of attempts start at a maximally deficient A3 row. Of all attempts,
// one quarter choose a second endpoint by a length-three walk. These are
// heuristic proposals with a global scorer, not a detailed balance sampler.
void optimize(Graph& g,Random& r,int budget) {
    Evaluate score(g.n);
    Score now=score(g);
    Graph best=g;
    int low=now.E;
    for(int i=0;i<budget && low>0;) {
        int mode=r(4);
        int a,b,c,d;
        if(mode<2 && !now.weak.empty()) {
            auto w=now.weak[r(int(now.weak.size()))];
            a=w.first; b=w.second;
        } else {a=r(g.n); b=g.nbr[a][r(6)];}
        if(mode==0) {
            c=a;
            for(int j=0;j<3;j++) c=g.nbr[c][r(6)];
        } else c=r(g.n);
        d=g.nbr[c][r(6)];
        if(!g.legal(a,b,c,d)) continue;
        g.move(a,b,c,d);
        if(!g.bfs(0)) {g.move(a,c,b,d);continue;}
        double f=1.0-double(i)/budget;
        double temp=min(6.0, double(now.E)/g.n)*f*f;
        Score candidate=score(g);
        if(candidate.E<=now.E || r.unit()<exp((now.E-candidate.E)/temp)) {
            now=move(candidate);
            if(now.E<low) {best=g;low=now.E;}
        } else g.move(a,c,b,d);
        ++i;
    }
    g=move(best);
}

constexpr array<int,8> radii={1,2,3,4,6,8,12,16};

void report(const string& kind,int seed,Graph& g,const vector<int>& sources,int budget, const Graph* planted=nullptr) {
    bool small=g.n<1000;
    cout<<kind<<','<<seed<<','<<g.n<<','<<budget<<','<<sources.size();
    if(small) {
        Evaluate evaluate(g.n);
        auto score=evaluate(g);
        audit(g,score);
        cout<<','<<score.E<<','<<score.broken<<','<<score.overflow<<','<<score.excess;
    } else cout<<",,,,";
    long long sum=0;
    vector<int> freq(g.n);
    for(int v:sources) {
        bool ok=g.bfs(v);
        assert(ok);
        for(int d:g.dist) {sum+=d; ++freq[d];}
    }
    partial_sum(freq.begin(),freq.end(),freq.begin());
    cout<<','<<double(sum)/(g.n*sources.size());
    for(int rad:radii) cout<<','<<double(freq[rad])/sources.size();
    cout<<',';
    if(planted) {
        int missing=0;
        for(int i=0;i<g.n;i++) for(int j:g.nbr[i]) missing+=(i<j&&!planted->edge(i,j));
        cout<<missing;
    }
    cout<<endl;
}

int main(int argc,char**argv) {
    int runs=argc>1?stoi(argv[1]):8;
    int budget=argc>2?stoi(argv[2]):48000;
    cout<<fixed<<setprecision(6);
    cout<<"condition,seed,sites,budget,origins,energy,A3_bad_rows,Delivered_bad_pairs,Delivered_excess,mean_distance";
    for(int rad:radii) cout<<",B"<<rad;
    cout<<",missing_planted_bonds"<<endl;
    if (budget>0) for(int L:{5,7}) {
        Graph clean=torus(L);
        vector<int> all(clean.n);
        iota(all.begin(),all.end(),0);
        report("torus",0,clean,all,0);
        for(int j=0;j<runs;j++) {
            int seed=280000+L*100+j;
            Random rng(seed);
            Graph g=random_start(clean.n,rng);
            report("random",seed,g,all,0);
            optimize(g,rng,budget);
            report("random_best",seed,g,all,budget);
            Graph h=clean;
            Random err(seed+10000);
            perturb(h,err,L==5?2:5);
            report("damaged",seed+10000,h,all,0,&clean);
            optimize(h,err,budget);
            report("damaged_best",seed+10000,h,all,budget,&clean);
        }
    }
    Graph ref=torus(40);
    report("large_torus",0,ref,{0},0);
    for(int dose:{1,2}) for(int j=0;j<runs;j++) {
        int seed=283000+1000*dose+j;
        Random rng(seed);
        Graph g=ref;
        perturb(g,rng,96*dose);
        auto sources=rng.order(g.n);
        sources.resize(128);
        report(dose==1?"large_damaged":"large_doubled",seed,g,sources,0,&ref);
    }
}
