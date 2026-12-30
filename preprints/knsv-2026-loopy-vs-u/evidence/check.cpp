#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Poly = map<vector<int>,long long>;
struct Check {
    int p[13], sz[13], act[13]{};
    vector<pair<int,int>> edges;
    Poly U,L;
    Check(string s) {
        assert(s.size()==14 && s[0]=='L');
        iota(p,p+13,0); fill(sz,sz+13,1);
        int k=0;
        for(int j=1;j<13;j++) for(int i=0;i<j;i++,k++)
            if(((s[1+k/6]-63)>>(5-k%6))&1) edges.emplace_back(i,j);
        assert(edges.size()==24); walk(23);
    }
    int root(int v){while(v!=p[v]) v=p[v]; return v;}
    void walk(int k){
        if(k<0){
            vector<int> sizes,indices; int a=0;
            for(int i=0;i<13;i++) if(p[i]==i){
                sizes.push_back(sz[i]); a+=act[i];
                indices.push_back(sz[i]-1+act[i]);
            }
            sort(sizes.begin(),sizes.end()); sort(indices.begin(),indices.end());
            sizes.push_back(a); // Last entry is the exponent of y.
            ++U[sizes]; ++L[indices]; return;
        }
        int u=root(edges[k].first),v=root(edges[k].second);
        if(u==v){ // Its fundamental cycle uses only larger forest edges.
            ++act[u]; walk(k-1); --act[u]; return;
        }
        walk(k-1); // omit edge
        p[v]=u; sz[u]+=sz[v]; act[u]+=act[v]; walk(k-1);
        act[u]-=act[v]; sz[u]-=sz[v]; p[v]=v;
    }
};
int main(){
    Check g(R"(L?`@?bG\\faA?S)"), h(R"(L?`@?bGkzjaA?S)");
    cout<<"U terms "<<g.U.size()<<" "<<h.U.size()<<" equal "<<(g.U==h.U)<<"\n";
    cout<<"L terms "<<g.L.size()<<" "<<h.L.size()<<" equal "<<(g.L==h.L)<<"\n";
    auto all=g.L; all.insert(h.L.begin(),h.L.end());
    for(auto &[key,_]:all) if(g.L[key]!=h.L[key]){
        cout<<"x indices:"; for(auto i:key)cout<<" "<<i;
        cout<<" coefficients "<<g.L[key]<<" "<<h.L[key]<<"\n";
    }
}
