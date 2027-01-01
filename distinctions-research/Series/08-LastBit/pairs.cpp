#include <array>
#include <vector>
#include <algorithm>
#include <iostream>
#include <cstdint>
using namespace std;
using tab=array<int,9>;
int J[4]={15,7,13,11};
int choose_[9][9],cost[4][256][256];
vector<tab> best;
long long n;
bool le(const tab &a,const tab &b){for(int i=0;i<=8;i++)if(a[i]>b[i])return false;return true;}
// Each local function packs four two-bit answers into one byte.
// H[local][prediction][k] is reader 4's contribution for that local state.
// Coefficients add across states, so componentwise pruning preserves optima.
int main(){
 for(int i=0;i<=8;i++){
   choose_[i][0]=1;for(int j=1;j<=i;j++)choose_[i][j]=choose_[i-1][j]+choose_[i-1][j-1];
 }
 for(int i=0;i<4;i++)for(int f=0;f<256;f++)for(int u=0;u<256;u++){
   int l=((u>>i)&1)+2*((u>>(i+4))&1);
   int y=__builtin_parity(u&J[i])+2*__builtin_parity((u>>4)&J[i]);
   cost[i][f][u]=2-__builtin_popcount(((f>>(2*l))&3)^y);
 }
 for(int a=0;a<256;a+=4)for(int b=0;b<256;b+=4)for(int c=0;c<256;c++){
   int H[4][4][9]={};
   for(int u=0;u<256;u++){
     int l=((u>>3)&1)+2*(u>>7); int w=cost[0][a][u]+cost[1][b][u]+cost[2][c][u];
     for(int z=0;z<4;z++){
       int v=w+cost[3][85*z][u];
       for(int k=0;k<=8;k++)H[l][z][k]+=choose_[v][k];
     }
   }
   int f[4][4],m[4]={};
   for(int i=0;i<4;i++)for(int z=0;z<4;z++){
      bool dom=false;
      for(int y=0;y<4;y++)if(y!=z){
        int t=0;for(int k=0;k<=8;k++){if(H[i][y][k]<H[i][z][k]){t=-1;break;}if(H[i][y][k]>H[i][z][k])t=1;}
        if(t>0||(t==0&&y<z)){dom=true;break;}
      }
      if(!dom)f[i][m[i]++]=z;
   }
   for(int x=0;x<m[0];x++)for(int y=0;y<m[1];y++)for(int z=0;z<m[2];z++)for(int w=0;w<m[3];w++){
     n++;
     tab A={};for(int k=0;k<=8;k++)A[k]=H[0][f[0][x]][k]+H[1][f[1][y]][k]+H[2][f[2][z]][k]+H[3][f[3][w]][k];
     bool dom=false;for(auto &B:best)if(le(A,B)){dom=true;break;}
     if(!dom){
       best.erase(remove_if(best.begin(),best.end(),[&](const tab &B){return le(B,A);}),best.end());best.push_back(A);
     }
   }
 }
 const tab expected{256,1024,1792,1888,1472,944,448,128,16};
 if(best.size()!=1 || best.front()!=expected || n!=2519736) return 1;
 cout<<n<<" "<<best.size()<<"\n";for(auto A:best){for(auto x:A)cout<<x<<" ";cout<<"\n";}
}
