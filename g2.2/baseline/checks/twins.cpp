// Two proper colourings with identical loads. Compile with C++17 and -O3.
// Assign columns to the first half of the rows, enforcing distinct sums.
// Translating all rows of that group by a constant gives the other group,
// shifting all sums by that constant. The same counts apply to both groups.
// For n<=16 even the unconstrained total n! fits in a signed 64-bit integer.
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <vector>
#include <cmath>
#include <cassert>
#include <algorithm>
#include <numeric>
using namespace std;
struct Table {
    int n;
    uint32_t full;
    vector<int> rows;
    vector<int64_t> ways;
    explicit Table(int order, int group) : n(order), full((1u<<n)-1), ways(1u<<n,0){
        assert(n%4==0 && n<=16 && (group==1 || group==2));
        for (int i=0;i<n;++i) if ((i/group)%2==0) rows.push_back(i);
        visit(0,0,0);
    }
    void visit(int t,uint32_t used,uint32_t sums){
        if(t==n/2){++ways[used];return;}
        int r=rows[t];
        uint32_t blocked=((sums>>r)|(sums<<(n-r))) & full;
        uint32_t choices=full & ~(used|blocked);
        while(choices){
            uint32_t c=choices & (0u-choices);
            choices ^= c;
            uint32_t s=((c<<r)|(c>>(n-r))) & full;
            visit(t+1,used|c,sums|s);
        }
    }
    int64_t total() const{
        int64_t q=0;
        for(uint32_t y=0;y<=full;++y) q+=ways[y]*ways[full^y];
        return q;
    }
};
int64_t brute(int n,int group){
    vector<int> p(n);
    iota(p.begin(),p.end(),0);
    int64_t count=0;
    do{
        uint32_t mask=0;
        bool legal=true;
        for (int i=0;i<n;i++){
            int colour=((i/group)%2)*n+(i+p[i])%n;
            if(mask & (1u<<colour)){legal=false;break;}
            mask |= 1u<<colour;
        }
        count+=legal;
    }while(next_permutation(p.begin(),p.end()));
    return count;
}
int main(){
    cout<<fixed<<setprecision(9)<<"n  parity  pairs_mod4  observed_ratio  predicted_limit  ratio_over_limit\n";
    for (int n : {4,8,12,16}){
        auto a=Table(n,1).total(), b=Table(n,2).total();
        if(n<=8){assert(a==brute(n,1));assert(b==brute(n,2));}
        double obs=double(a)/b, pred=sqrt(9.0/8);
        cout<<n<<"  "<<a<<"  "<<b<<"  "<<obs<<"  "<<pred<<"  "<<obs/pred<<"\n";
    }
}
