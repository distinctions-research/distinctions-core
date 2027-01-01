// Uniformized continuous-time encounter experiment. Positive integer lengths
// A B A neutral A B A neutral. Stop scoring at the FIRST population change,
// or N units after first contact if neither direction has occurred.
#include <cstdint>
#include <cassert>
#include <cstdio>
#include <cmath>
#include <vector>
using namespace std;
static uint64_t seed=12782;
uint64_t draw(){
 uint64_t x=(seed+=0x9e3779b97f4a7c15ULL);
 x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
 x=(x^(x>>27))*0x94d049bb133111ebULL;return x^(x>>31);
}
double waittime(){return -log(((draw()>>12)+0.5)*0x1p-52)/20;}
struct obs{int closure=0,success=0,correct=0,loss=0,same=0;};
void run(int N,int trials){
 vector<int> z(N);
 // Couple both choices of the second founder by flipping that sign.
 // Until first population change, no sign affects the lengths or marks.
 obs o[2];double T=0;
 for(int iter=0;iter<trials;iter++){
  int r[8]={1,1,1,N/2-3,1,1,1,N/2-3},start=0,s[2]={1,1};
  for(int &b:z)b=draw()&1;
  bool close=false,done[2]={false,false};
  double t=0,deadline=1e100;
  auto x=[&](int j){int c=start;for(int a=0;a<j;a++)c+=r[a];return c%N;};
  while(!done[0] || !done[1]){
    t+=waittime(); if(t>deadline)break;
    int k=draw()%20;
    if(k<16){
      int h=k/2,u=k%2?h:(h+7)%8,v=k%2?(h+7)%8:h;
      if(r[u]==1)continue;
      if(h%4==0 || h%4==3){
       bool donorA=(u%4)!=3;
       if(donorA?r[u]==2:r[v]==1){
        int at=(x(h)+N-(k%2==0))%N; z[at]^=1;
       }
      }
      r[u]--;r[v]++;
      if(!h)start=(start+(k%2?1:N-1))%N;
      if(!close && (r[3]==1 || r[7]==1)){
        close=true;deadline=t+N;T+=t;
        for(int b=0;b<2;b++)o[b].same+=((s[0]==s[1])==(b==0));
      }
    }else if(k<18){
      int h=(k-16)*4;
      if(r[h]+r[h+1]+r[h+2]==3)s[h/4]*=-1;
    }else{
      // Each of two designated F clocks covers one contact and one
      // possible dissolution. Both cannot be enabled for the same clock.
      int a=4*(k-18),h=a+3;
      bool birth=r[h]==1 && r[h-1]>=3 && r[(h+1)%8]>=3;
      bool death=r[a]+r[a+1]+r[a+2]+r[3]+r[7]==5;
      if(!birth && !death)continue;
      assert(close && birth!=death);
      int at=x(birth?h:a+1);
      if(z[(at+N-1)%N]!=z[(at+1)%N])continue;
      int b=s[0]!=s[1];
      if(!done[b]){
       done[b]=true;o[b].loss+=death;o[b].success+=birth;
       if(birth && s[0]>0)o[b].correct++;
      }
    }
  }
  assert(close);
 }
 for(int b=0;b<2;b++)
 printf("%d %d %s %.6f %.6f %.6f %.6f %.6f %.6f\n",N,trials,b?"opposed":"matched",
 T/trials/N/N, double(o[b].same)/trials,double(o[b].correct)/trials,double(o[b].success-o[b].correct)/trials,double(o[b].loss)/trials,1.-double(o[b].success+o[b].loss)/trials);
}
int main(){
 puts("N trials initial mean_contact/N^2 equal_at_contact born_positive born_negative dissolved unchanged");
 for(int n:{34,66,130,258})run(n,24000);
}
