#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;
int pc(unsigned x){return __builtin_popcount(x);}
struct Check{
    int adj[13]{},block[13]{};
    const int prime[14]={1,2,3,5,7,11,13,17,19,23,29,31,37,41};
    map<pair<int,int>,int> eta;
    array<array<int,2>,8192> c{};
    int partitions=0;
    Check(string s){
        assert(s.size()==14 && s.front()=='L');
        for(int i=0;i<13;i++)for(int j=0;j<i;j++){
            int k=i*(i-1)/2+j;
            if((s.at(1+k/6)-63)&(32>>(k%6))){
                adj[i]|=1<<j; adj[j]|=1<<i;
            }
        }
        partition(0,0,1,0);
        for(int mask=1;mask<8192;mask++)if(pc(mask)>=3 && pc(mask)<=6)
            connected_counts(mask);
    }
    // Encode the multiset of block sizes by a product of distinct size-specific primes.
    void partition(int i,int n,int key,int edges){
        if(i==13){++eta[{key,edges}];++partitions;return;}
        for(int b=0;b<n;b++){
            int m=block[b],s=pc(m);block[b]|=1<<i;
            partition(i+1,n,key/prime[s]*prime[s+1],edges+pc(adj[i]&m));
            block[b]=m;
        }
        block[n]=1<<i;partition(i+1,n+1,key*prime[1],edges);block[n]=0;
    }
    // Coefficients of y^0,y^1 in sum over connected spanning edge sets of (y-1)^nullity.
    void connected_counts(int m){
        vector<pair<int,int>> e;
        for(int i=0;i<13;i++)if(m&(1<<i))for(int j=0;j<i;j++)
            if((m&adj[i])&(1<<j))e.emplace_back(i,j);
        int s=pc(m);
        for(int f=0;f<(1<<e.size());f++){
            int r=pc(f)-s+1;if(r<0)continue;
            int a[13]{};for(unsigned t=f;t;t&=t-1){
                auto [i,j]=e[__builtin_ctz(t)];a[i]|=1<<j;a[j]|=1<<i;
            }
            int seen=m&-m, todo=seen;
            while(todo){int i=__builtin_ctz(todo);todo&=todo-1;
                todo|=a[i]&~seen;seen|=a[i];}
            if(seen==m){int sign=r%2?-1:1;c[m][0]+=sign;c[m][1]-=r*sign;}
        }
    }
    long long witness(int s){
        long long sum=0;
        for(int a=1;a<8192;a++)if(pc(a)==s){
            int rest=8191^a;
            for(int b=rest;b;b=(b-1)&rest)if(pc(b)==9-s)
                sum+=1LL*c[a][4-s]*c[b][s-3];
        }
        return sum;
    }
};
int main(){
    Check g(R"(L?`@?bG\\faA?S)"),h(R"(L?`@?bGkzjaA?S)");
    cout<<"vertex partitions per graph: "<<g.partitions<<" "<<h.partitions
        <<"\npolychromate coefficient tables equal: "<<(g.eta==h.eta)<<"\n";
    for(int s:{3,4})cout<<"block sizes "<<s<<","<<9-s<<": "<<g.witness(s)<<" "<<h.witness(s)<<"\n";
    cout<<"loopy witness: "<<g.witness(3)+g.witness(4)<<" "<<h.witness(3)+h.witness(4)<<"\n";
}
