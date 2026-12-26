"""Exact finite tests of the entropy identity and uniform thinning."""
from itertools import permutations, combinations
from math import comb, lcm
from fractions import Fraction as F
from collections import Counter, defaultdict

def subsets(L,lo=0,hi=None):
    for k in range(lo,1+(len(L) if hi is None else min(hi,len(L)))):
        for t in combinations(L,k): yield frozenset(t)

def factors(x):
    d=2
    while d*d<=x:
        while x%d==0: yield d; x//=d
        d+=1
    if x!=1: yield x

def verify(n,d,p,cut):
    # p=0 makes every extra private. Otherwise split length-n classes at row cut.
    E={(i,j):frozenset((r,(i+r*j)%p if p else i+n*j) for r in range(1,d+1)) for i in range(n) for j in range(n)}
    sizes=Counter(t for group in E.values() for t in group)
    E={e:frozenset((r,t,int(sizes[r,t]==n and e[0]<cut)) for r,t in group) for e,group in E.items()}
    T=set().union(*E.values())
    B={e:E[e]|{('r',e[0]),('c',e[1])} for e in E}
    assert max(Counter(t for group in E.values() for t in group).values())<n # strict feasibility W=1/n
    assert all(len(B[e]&B[f])<=1 for e,f in combinations(B,2))
    marker={l:frozenset([l]) for l in T}
    B.update(marker)
    k=d+2
    S=[]
    a=n+len(T)-d*n
    for pi in permutations(range(n)):
        sol=frozenset(enumerate(pi))
        used=set().union(*(E[e] for e in sol))
        if len(used)==d*n:
            S.append(sol|(T-used))
    assert S and all(len(J)==a for J in S)
    stats=Counter()
    W=lcm(*(a*comb(a-1,r) for r in range(a)))
    for H in subsets(S,1):
        stats['families']+=1
        N=len(H)
        # Exposed object set h is sufficient, conditional order uniform under both laws.
        m=Counter(h for J in H for h in subsets(J))
        occ=Counter(y for J in H for y in J)
        avail=defaultdict(Counter)
        nxt=defaultdict(Counter)
        history_marker=defaultdict(Counter)
        # Verify the original entropy identity by adding prime coefficients of log rational terms.
        diff=Counter()
        def add(logQ,num):
            for f in factors(logQ.numerator): diff[f]+=num
            for f in factors(logQ.denominator): diff[f]-=num
        add(F(N),W*N)
        for y,num in occ.items(): add(F(num,N),W*num)
        zero_case=False
        for h,mh in m.items():
            r=len(h)
            if r==a: continue
            j=a-r
            seen=set().union(*(B[y] for y in h))
            tested=h&T
            stats['histories']+=1
            for y in B:
                mhy=m.get(h|{y},0) if y not in h else 0
                A=B[y].isdisjoint(seen)
                if A:
                    avail[r][y]+=mh
                    if y in T and 3*j>=a and 3*j<=2*a:
                        for D in subsets(tested,1,2*d-1):
                            history_marker[r,y,'R'][D]+=mh
                            if mhy: history_marker[r,y,'P'][D]+=mhy
                if mhy:
                    assert A
                    nxt[r][y]+=mhy
                    # Distinct available histories can lead to different posterior solutions.
                    stats['positive_transitions']+=1
                    # Contributions of the conditional probabilities P_y(h)/R_y(h), except normalizers.
                    add(F(mhy,mh),W//(a*comb(a-1,r))*mhy)
                elif A and occ[y]:
                    zero_case=True
        stats['families_with_strict_support']+=zero_case
        for r in range(a):
            j=a-r
            t=F(comb(j-1,k-1),comb(a-1,k-1))
            for y in B:
                q=F(occ[y],N)
                R=q+(1-q)*t if y in E else F(1)
                assert F(avail[r][y],N*comb(a,r))==F(j,a)*R
                assert nxt[r][y]==occ[y]*comb(a-1,r)
                if not occ[y]:continue
                add(F(avail[r][y],nxt[r][y]),W//a*occ[y])
                if y in E:add(R,-W//a*occ[y])
                if y in T and 3*j>=a and 3*j<=2*a:
                    Dtests={D for J in H for D in subsets((J&T)-{y},1,2*d-1)}
                    # Every omitted D has zero probability by support.
                    for D in Dtests:
                        C=F(comb(r,len(D)),comb(a-1,len(D)))
                        assert F(history_marker[r,y,'R'][D],avail[r][y])==C*F(m[D],N)
                        assert F(history_marker[r,y,'P'][D],nxt[r][y])==C*F(m[D|{y}],occ[y])
                        stats['marker_tests']+=1
        assert not {f:v for f,v in diff.items() if v}
    # Independent exhaustive conditional sampling of the full solution, given a live label.
    for J in S:
        Jc=J-T
        for target in set().union(*B.values()):
            forced={e for e in Jc if target in B[e]}
            assert len(forced)<=1
            b=len(forced)
            for m_ in range(max(b,1),n+1):
                tot=Counter()
                num=0
                for new in combinations(Jc-forced,m_-b):
                    kept=frozenset(new)|forced
                    lost=set().union(*(B[e] for e in Jc-kept))
                    for e in E:
                        if target in B[e] and B[e].isdisjoint(lost):tot[e]+=1
                    num+=1
                for e in E:
                    if target not in B[e]:continue
                    r=0 if e in J else len(B[e]-{target}-J)
                    expected=F(comb(m_-b,r),comb(n-b,r))
                    assert F(tot[e],num)==expected
                    stats['thinning_tests']+=1
    print((n,d,p,cut),'solutions',len(S),'a',a,dict(stats),flush=True)

for example in ((3,1,0,0),(4,1,5,2),(4,2,5,1),(6,2,7,1),(6,3,7,1)):
    verify(*example)
