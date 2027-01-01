// Same projected law as cells.py. Continuous-time direct attempts:
 // each type has unit rate per packet. No lineage tracking or stopping.
#include <vector>
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <cassert>
using namespace std;
static uint64_t seed=8871821;
uint64_t draw(){
 uint64_t x=(seed+=0x9e3779b97f4a7c15ULL);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
int sign(int x){return (x>0)-(x<0);}
struct stats{long long k=0,p=0,b=0,d=0,c=0,ss=0,odd=0,qq=0;};
void run(int n,int trials,int end){
 vector<stats> results(17);
 int frames=0;for(int i=1;i<=end;i*=2)frames++;
 for(int h=0;h<trials;h++){
  vector<int>w(n),z(n);
  for(int i=0;i<n;i++)z[i]=draw()&1;
  w[0]=w[2]=w[n/2]=w[n/2+2]=1;w[1]=w[n/2+1]=2;
  auto g=[&](int j)->int&{if(j<0)j+=n;else if(j>=n)j-=n;return w[j];};
  int K=2,P=0,F=0,B=0,D=0,piv=0;
  auto wait=[&](){return -log(((draw()>>12)+.5)*0x1p-52)/(3*n);};
  double t=wait();
  for(int r=0;r<frames;r++){
    while(t<=(1<<r)){
      int j=draw()%(3*n),k=j/n,i=j%n;
      int a=g(i-1),b=g(i),c=g(i+1);
      if(k==0 && a!=c && (a==b || b==c)){
        if(!a || !c)z[i]^=(abs(g(i-2))==2)^(abs(g(i+2))==2);
        g(i)=a+c-b;
      } else if(k==1 && abs(b)==2 && b==2*a && a==c && !g(i-2) && !g(i+2)){
        P-=a;piv++;g(i-1)=-a;g(i)=-b;g(i+1)=-c;
      } else if(k==2 && abs(a)==1 && a==c && g(i-3)==a && g(i+3)==a && z[(i+n-1)%n]==z[(i+1)%n]){
        if(!b && g(i-2)==a && g(i+2)==a){
         g(i-2)=g(i+2)=0;g(i)=2*a;K++;F-=a;B++;
        }else if(b==2*a && !g(i-2) && !g(i+2)){
         g(i-2)=g(i+2)=a;g(i)=0;K--;F+=a;D++;
        }
      }
      t+=wait();
    }
    int q=0,count=0;
    for(int i=0;i<n;i++)if(g(i) && !g(i-1)){count++;q+=sign(g(i));}
    assert(count==K && K==2+B-D && q==2+2*P-F);
    stats &s=results[r];s.k+=K;s.p+=piv;s.b+=B;s.d+=D;
    s.c+=P*F;s.ss+=P*P;s.odd+=q;s.qq+=F*F;
  }
 }
 for(int i=0;i<frames;i++){
   auto s=results[i];double a=trials;
   printf("%d %d %d %.5f %.5f %.5f %.5f %.5f %.5f\n",n,trials,1<<i,s.k/a,s.b/a,s.d/a,s.p/a,s.odd/a,s.ss && s.qq?s.c/sqrt(double(s.ss)*s.qq):0.);
 }
}
int main(){
 puts("N trials age groups births dissolutions pivots group_sign_sum uncentered_PF_similarity");
 run(34,400,4096);run(66,240,8192);
}
