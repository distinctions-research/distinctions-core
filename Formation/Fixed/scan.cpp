// g++ -std=c++17 -O3 -fopenmp scan.cpp -o /tmp/dist-scan
// OMP_NUM_THREADS=4 /tmp/dist-scan 128 0.25 uniform
// Arguments N, lambda, uniform|sine, optional full-cycle count and 'full' for no table cut.
// Independent real Chebyshev propagation. Never renormalize after projection.
#include <algorithm>
#include <vector>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <stdexcept>
#include <string>
using namespace std;
using Vec = vector<double>;
int mod(int a,int n){int r=a%n;return r<0?r+n:r;}
int main(int argc,char**argv){
 if(argc<4||argc>6)throw invalid_argument("N lambda uniform|sine [cycles [full]]");
 int n=stoi(argv[1]);double lam=stod(argv[2]);string mode=argv[3];
 if(n<4||n%4||n>4096||!(lam>0&&lam<=1)||!(mode=="sine"||mode=="uniform"))
    throw invalid_argument("use N divisible by four, 4..4096 and 0<lambda<=1");
 const double pi=acos(-1.),dt=pi/(6*lam),rho=2+3*lam,omega=rho*dt;
 int cycles=argc>=5?stoi(argv[4]):int(n/dt);
 if(cycles<1)throw invalid_argument("need at least one cycle");
 double T=2*cycles*dt, a=min(1.,cbrt(63./T));
 int L=n*(n-1), K=ceil((2*T*sinh(a)+44+log1p(T))/a);
 bool full=2*K+1>=L||argc==6;
 int rows=full?L:2*K+1,zero=rows/2,m=2*n;
 size_t len=size_t(rows)*m;
 // The wrap phase is 1 because 4 divides L. In gauge psi_k=(-i)^k v_k,
 // vdot_k = v_{k-1}-v_{k+1} + lambda*(C W, -C^t B).
 vector<int> partner(size_t(rows)*n), inverse(size_t(rows)*n);
 vector<char> changed(rows,true);
 for(int r=0;r<rows;++r){
  int k=mod(r-zero,L),s=k/(n-1),u=k%(n-1);size_t base=size_t(r)*n;
  partner[base]=m;inverse[base+mod(-k,n)]=m;
  for(int i=1;i<n;++i){
    int j=(i+s+(i+u>=n))%n;
    partner[base+i]=n+j; inverse[base+j]=i;
    if(i==j)changed[r]=false;
  }
 }
 // Two zero boundary rows (open interval) and a zero mobile-bond sentinel.
 // Store the latter as index len for each missing partner.
 Vec v(len+1),p(len+1),q(len+1),out(len+1);
 int w=n/2,first=(n-w)/2;
 for(int j=0;j<n;++j)v[size_t(zero)*m+j]=mode=="uniform"?1/sqrt(double(n)):
   (j>=first&&j<first+w?sqrt(2./(w+1))*sin(pi*(j-first+1)/(w+1)):0.);
 int deg=ceil(omega*1.6+30);
 auto tail=[&](int d){return 2*exp((d+1)*log(omega/2)-lgamma(d+2.)+omega*omega/(4*(d+2)))/(1-omega/(2*(d+2)));};
 while(tail(deg)>1e-17)++deg;
 vector<double> coef(deg+1);
 for(int i=0;i<=deg;i++)coef[i]=(i?2:1)*cyl_bessel_j(i,omega);
 for(int step=1;step<=2*cycles;++step){
   // B_j = (-i)^j T_j(i A/rho) v, where A is the skew generator.
   // p enters as B_{j-2} and is overwritten by B_j.
   copy(v.begin(),v.end(),q.begin());
   for(size_t i=0;i<len;i++)out[i]=coef[0]*q[i];
   for(int d=1;d<=deg;++d){
     const double scale=(d==1?1.:2.)/rho, c=coef[d];
     #pragma omp parallel for schedule(static) if(rows>160)
     for(int r=0;r<rows;r++){
       size_t s=size_t(r)*m,base=size_t(r)*n;
       size_t left=(r?s-m:len-m),right=(r==rows-1?0:s+m);
       for(int i=0;i<m;++i){
         int t=i<n?partner[base+i]:inverse[base+i-n];
         double extra=q[t==m?len:s+t];
         double x=i<n ? q[s+n+i]+q[s+n+(i==n-1?0:i+1)]+extra :
                         -(q[s+i-n]+q[s+(i==n?n-1:i-n-1)]+extra);
         double y=((r||full)?q[left+i]:0.)-((r+1<rows||full)?q[right+i]:0.);
         p[s+i]=(d==1?0.:p[s+i])+scale*(y+lam*x);
         out[s+i]+=c*p[s+i];
       }
     }
     swap(p,q);
   }
   double before=0,after=0;
   for(size_t i=0;i<len;++i){before+=v[i]*v[i];after+=out[i]*out[i];}
   if(!isfinite(after)||abs(after-before)>1e-8)throw runtime_error("norm drift");
   for(int r=0;r<rows;++r){auto i=out.begin()+size_t(r)*m+(step%2?0:n);fill(i,i+n,0.);}
   swap(out,v);
 }
 double survival=0,both=0;
 for(int r=0;r<rows;r++)for(int i=0;i<n;++i){
   double x=v[size_t(r)*m+i];survival+=x*x;if(changed[r])both+=x*x;
 }
 cout<<setprecision(11)<<n<<" "<<lam<<" "<<mode<<" "<<cycles<<" "<<T<<" "<<survival<<" "<<both<<" "<<rows<<" "<<deg<<"\n";
}
