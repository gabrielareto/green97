// Exact finite counts for odd n. First n-r rows have both torus constraints,
// last r rows have private labels. No predicted count enters the search.
#include <cstdint>
#include <cassert>
#include <iostream>
#include <algorithm>
#include <numeric>
#include <vector>
#include <string>
using namespace std;
using Wide = unsigned __int128;
using Word = uint32_t;
struct Board {
    int n, rows;
    Word full;
    Word inc(Word x)const{return ((x<<1)&full)|(x>>(n-1));}
    Word dec(Word x)const{return (x>>1)|((x&1)<<(n-1));}
    uint64_t visit(int i,Word cols,Word plus,Word minus)const {
        Word available=full&~(cols|plus|minus);
        if (i==1) available &= ((1u<<((n+1)/2))-1u);
        if (i+1==rows) return __builtin_popcount(available);
        uint64_t z=0;
        while(available){
            Word bit=available&-available; available-=bit;
            z+=visit(i+1,cols|bit,dec(plus|bit),inc(minus|bit));
        }
        return z;
    }
    Wide count()const{
        assert(n<=21 && n%2==1 && rows>=2);
        // Translation sets column of row 0 to 0. Reflection fixes the
        // second column in {1,...,(n-1)/2} without fixed points.
        Wide z=Wide(2*n)*visit(1,1,dec(1),inc(1));
        for(int i=1;i<=n-rows;i++) z*=i;
        return z;
    }
    uint64_t brute()const {
        vector<int> p(n);
        iota(p.begin(),p.end(),0);
        uint64_t z=0;
        do{
            Word x=0,y=0;
            for(int i=0;i<rows;i++){
                x|=1u<<((i+p[i])%n);
                y|=1u<<((i-p[i]+n)%n);
            }
            z+=__builtin_popcount(x)==rows && __builtin_popcount(y)==rows;
        }while(next_permutation(p.begin(),p.end()));
        return z;
    }
};
string digits(Wide v){
    string s;
    do{s.push_back(char('0'+v%10));v/=10;}while(v);
    reverse(s.begin(),s.end());
    return s;
}
int main(){
    cout<<"n,r,Q"<<endl;
    for(int n=3;n<=21;n+=2){
        for(int r: {1,(n+2)/3}){
            if (n==3 && r==1) continue;
            if (r==1 && n%3!=0) continue;
            // Do not invoke the modular obstruction to obtain the count.
            if (r==1 && n>15) continue;
            Board board{n,n-r,(1u<<n)-1};
            Wide z=board.count();
            if(n<=9)assert(z==board.brute());
            cout<<n<<","<<r<<","<<digits(z)<<endl;
        }
    }
}
