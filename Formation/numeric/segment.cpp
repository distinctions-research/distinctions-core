/*
 * Expanding real-space Chebyshev evolution in the gauge psi_k=(-i)^k u_k.
 * Each row consists of the 2n amplitudes B_0,...,B_(n-1),W_0,...,W_(n-1).
 * Interior rows are contiguous. The two outermost rows are zero ghosts, or
 * copied periodic ghosts if the complete cycle is being tested.
 */
#include <vector>
#include <cmath>
#include <algorithm>
#include <cassert>
using std::vector;

static inline int mod(int k, int n) { int v=k%n; return v<0?v+n:v; }

extern "C" void segment(int n,int lo,int hi,int periodic,double h,double kap,
                       double *state, const double *coef,int m) {
  int L=n*(n-1), d=2*n, count=hi-lo;
  assert(!periodic || (count==L && !(L%4)));
  assert(count<=L && m>=1);
  int size=d*(count+2);
  vector<double> x(size,0.), y(size,0.);
  std::copy(state,state+d*count,x.data()+d);
  std::fill(state,state+d*count,0.);
  double scale=3*h+2*kap;
  vector<int> fa(count),fb(count);
  for(int row=0;row<count;row++) {
    int k=mod(lo+row,L);
    fa[row]=k/(n-1); fb[row]=n-k%(n-1);
  }
  for(int j=1;j<=m;j++) {
    if(periodic) {
      std::copy_n(x.data()+d*count,d,x.data());
      std::copy_n(x.data()+d,d,x.data()+d*(count+1));
    }
    const double a=(j==1?1.:2.)/scale;
    const double ca=coef[j], c0=(j==1?coef[0]:0.);
    for(int row=0;row<count;row++) {
      const double *__restrict__ r=x.data()+d*(row+1);
      double *__restrict__ q=y.data()+d*(row+1);
      double *__restrict__ v=state+d*row;
      const int s=fa[row], cut=fb[row];
      // The matching is two runs of consecutive receivers, each split at
      // its wrap. Pairwise rows exclude B_0, W_v and both permanent wraps.
      int vacancy=(cut+s)%n;
      auto black=[&](int i,double extra) {
        int ip=(i+1)%n;
        q[i]+=a*(h*(r[n+i]+r[n+ip]+extra)+kap*(r[i-d]-r[i+d]));
        v[i]+=ca*q[i]+c0*r[i];
      };
      auto white=[&](int j0,double extra) {
        int i=n+j0, im=(j0+n-1)%n;
        q[i]+=a*(-h*(r[j0]+r[im]+extra)+kap*(r[i-d]-r[i+d]));
        v[i]+=ca*q[i]+c0*r[i];
      };
      black(0,0.); white(vacancy,0.);
      int i=1;
      while(i<n) {
        int j0=(i+s+(i>=cut))%n;
        if(i==n-1 || j0==0) {
          black(i,r[n+j0]); white(j0,r[i]); ++i;
          continue;
        }
        int length=std::min(std::min(n-1-i,n-j0),(i<cut?cut-i:n-i));
        int diff=j0-i;
        for(int z=i;z<i+length;z++) {
          int w=z+diff;
          q[z]+=a*(h*(r[n+z]+r[n+z+1]+r[n+w])+kap*(r[z-d]-r[z+d]));
          q[n+w]+=a*(-h*(r[w]+r[w-1]+r[z])+kap*(r[n+w-d]-r[n+w+d]));
          v[z]+=ca*q[z]+c0*r[z];
          v[n+w]+=ca*q[n+w]+c0*r[n+w];
        }
        i+=length;
      }
    }
    x.swap(y);
  }
}
