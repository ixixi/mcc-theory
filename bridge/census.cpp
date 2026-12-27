// Independent exhaustive cross-check for the 40-bit, 8-output instance.
// No transfer-DP states: tag all 40 physical bits and run every schema.
#include <array>
#include <algorithm>
#include <iostream>
#include <cstdint>
using namespace std;
using U=uint64_t;
static uint64_t total=0, passed=0;
static array<uint64_t,10> countByA{};
static array<int,8> w{};
static void test(){
 ++total;
 array<U,2> source{}; int live=0,field=0,pos=0,takesA=0;
 U used=0;
 for(int cmd: {32,-1,8,-2,-1,-1,-1,-2,-1,-1,-1}){
   if(field==8)return;
   if(cmd>0){source[live++]=(cmd==32?((U(1)<<32)-1):U(255)<<32);continue;}
   const int r= -1-cmd;
   if(r>=live)return;
   if(source[r]&0xffffffffU)++takesA;
   do {
     auto bit=source[r]&-source[r];
     if(!bit||(used&bit))throw 1;
     used|=bit; source[r]^=bit; ++pos;
   }while(pos<w[field]&&source[r]);
   if(!source[r]){if(r==0)source[0]=source[1];--live;}
   if(pos==w[field]){++field;pos=0;}
 }
 if(field==8 && live==0 && used==(U(1)<<40)-1){++passed;++countByA.at(takesA);}
}
static void split(int d,int left){
 if(d==7){if(left>0&&left<=32){w[d]=left;test();}return;}
 for(int v=1;v<=min(32,left-(7-d));++v){w[d]=v;split(d+1,left-v);}
}
int main(){
 split(0,40);
 cout<<"exhaustive total "<<total<<" accepted "<<passed<<"\n";
 for(int t=0;t<10;t++)if(countByA[t])cout<<"transfers from A "<<t<<" count "<<countByA[t]<<"\n";
 return !(total==15380929 && passed==9823370 && countByA[7]==5153966 &&
          countByA[5]==1101274 && countByA[6]==3568130);
}
