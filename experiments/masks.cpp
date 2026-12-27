// Exact finite sanity check by eliminating z and t over rational half-planes.
// Independent of the tree bound and both witness constructions in the Lean files.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using namespace std;
using Int = int64_t;

int power(int b, int n) {
    int result = 1;
    for (int i = 0; i < n; i++) result *= b;
    return result;
}

// Each row imposes d*E - Q*t <= E*r < (d+1)*E - Q*t, where
// z=(u+r)/S, 0<=r<1, S=b^(2*N[m-1]), Q=E*S/b^(2*N[i]).
// A dummy row (d,Q)=(0,0) encodes the bounds on r.
struct Row {
    Int d, Q;
};

// Compare every lower bound on r with every upper bound and intersect
// the resulting exact intervals for 1<=t<2.  At z+t*a_0=1 we impose
// the extra closed bound E*r <= d_0*E-Q_0*t.
bool feasible(const vector<Row> &rows, Int E, bool endpoint) {
    Int loNum=1, loDen=1, hiNum=2, hiDen=1;
    bool loClosed=true, hiClosed=false;
    for (auto [d,Q] : rows) {
        for (unsigned j=0; j<rows.size()+endpoint; j++) {
            bool closed = j==rows.size();
            auto [v,P] = rows[closed ? 1 : j];
            // dE - Qt <= (v+!closed)E - Pt
            Int delta = (v + (!closed) - d)*E;
            if (P==Q) {
                if (delta<0 || (!closed && delta==0)) return false;
            } else if (P>Q) {
                Int cmp=delta*hiDen-hiNum*(P-Q);
                if (cmp<0) {
                    hiNum=delta; hiDen=P-Q; hiClosed=closed;
                } else if (cmp==0) hiClosed &= closed;
            } else {
                Int cmp=(-delta)*loDen-loNum*(Q-P);
                if (cmp>0) {
                    loNum=-delta; loDen=Q-P; loClosed=closed;
                } else if (cmp==0) loClosed &= closed;
            }
        }
    }
    Int cmp=hiNum*loDen-loNum*hiDen;
    return cmp>0 || (cmp==0 && loClosed && hiClosed);
}

void check(int b, vector<int> N, bool ruler=true) {
    int m=N.size()-1;
    int S=power(b,2*N[m-1]);
    int E=power(b,2*(N[m]-N[m-1]));
    int words=power(b,m);
    assert(words<=27);
    vector<int> digits(S+1);
    vector<Row> rows={{0,0}};
    for (int i=0; i<m; i++) {
        int q=power(b,2*(N[m-1]-N[i]));
        rows.push_back({0,q*E});
        for (int u=0; u<=S; u++) digits[u]=b*digits[u]+(u/q)%b;
    }
    rows.push_back({0,1});

    // Every i>m has strictly smaller shift than i=m. Its last integer
    // cell is therefore either u or u+d_m since d_m is zero or one.
    vector<uint8_t> contains(1u<<words);
    vector<uint8_t> pattern(power(words,m+1));
    int sectors=0;
    auto visit = [&](auto &&self, int j) -> void {
        if (j<=m+1) {
            int q=rows[j].Q/E;
            for (int d=q; d<=max(1,2*q); d++) {
                rows[j].d=d;
                self(self,j+1);
            }
            return;
        }
        if (!feasible(rows,E,false)) return;
        sectors++;
        int last=S-rows[1].d-(feasible(rows,E,true) ? 0 : 1);
        for (int u=0; u<=last; u++) {
            uint32_t edge=1u<<digits[u];
            int index=digits[u];
            for (int i=1; i<=m; i++) {
                int w=digits[u+rows[i].d];
                edge |= 1u<<w;
                index=words*index+w;
            }
            int tail=digits[u+rows.back().d];
            contains[edge | (1u<<tail)]=1;
            if (tail==digits[u]) pattern[index]=1;
        }
    };
    visit(visit,1);
    // Exhaust all mask cardinalities using the subset zeta transform.
    for (unsigned step=1; step<contains.size(); step*=2)
        for (unsigned off=0; off<contains.size(); off+=2*step)
            for (unsigned i=0; i<step; i++)
                contains[off+step+i] |= contains[off+i];
    int best=-1,count=0;
    for (unsigned A=0; A<contains.size(); A++) {
        if (contains[A]) continue;
        int size=__builtin_popcount(A);
        if (size>best) { best=size; count=0; }
        if (size==best) count++;
    }
    int requirements=0,missed=0;
    for (int index=0; index<(int)pattern.size(); index++) {
        int x=index/power(words,m);
        int tail=index;
        bool required=true;
        for (int i=m-1; i>=0; i--) {
            int y=tail%words;
            tail/=words;
            int divisor=power(b,m-1-i);
            int delta=(y/divisor-x/divisor+b)%b;
            if (x/(b*divisor)!=y/(b*divisor) || !(delta==1 || delta==2%b)) {
                required=false;
                break;
            }
        }
        if (!required) continue;
        requirements++;
        if (!pattern[index]) missed++;
    }
    cout<<"base="<<b<<" N=";
    for (auto k : N) cout<<k;
    cout<<" m="<<m<<" feasible_shift_sectors="<<sectors
        <<" masks="<<contains.size()<<" maximum="<<best<<" ties="<<count
        <<" missing="<<missed<<"/"<<requirements<<endl;
    if (ruler) {
        assert(3*best+power(b%3,m)==words);
        if (b>=3) assert(!missed);
    }
}

int main() {
    for (int b=2; b<=10; b++) check(b,{1,2});
    for (int b=2; b<=5; b++) check(b,{1,2,4});
    check(2,{1,2,4,8});
    check(3,{1,2,4,8});
    check(3,{1,3,4,8});
    check(3,{1,2,3,4},false);
}
