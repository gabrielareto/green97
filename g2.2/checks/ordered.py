"""Enumerate ordered exposures directly. No call to the prefix-set checker.
Test the entropy identity by multiplying rational factors instead of logs.
A vacancy object is ('v', colour). A cell is ('s', i, j).
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, combinations
from math import comb, factorial as fac, perm


def check():
    n = 3
    I = range(n)
    colour = {(i,j): (i+j if (i,j) != (0,2) else 5) for i in I for j in I}
    assert max(Counter(colour.values()).values()) == 2  # strictly feasible
    C = set(colour.values())
    labels = {('s',i,j): {('r',i),('c',j),('v',v)} for (i,j),v in colour.items()}
    for v in C:
        labels['v',v] = {('v',v)}
    assert all(len(labels[x] & labels[y]) <= 1 for x,y in combinations(labels,2))
    sols = []
    for p in permutations(I):
        cells = [('s',i,p[i]) for i in I]
        used = {colour[i,p[i]] for i in I}
        if len(used) == n:
            sols.append(frozenset(cells + [('v',v) for v in C-used]))
    a = len(C)
    assert a == 6 and len(sols) == 3 and all(len(s) == a for s in sols)
    stats = Counter()
    for N in range(1,len(sols)+1):
        for H in combinations(sols,N):
            stats['families'] += 1
            L = N*fac(a)
            counts = Counter(y for s in H for y in s)
            hcount, joint = Counter(), defaultdict(Counter)
            for s in H:
                # The order in the loop is immaterial. All a! orders appear once.
                for path in permutations(sorted(s)):
                    stats['full_histories'] += 1
                    for r, y in enumerate(path):
                        h = path[:r]
                        hcount[h] += 1
                        joint[r,y][h] += 1
            ratio_product = Q(N**L)
            for r in range(a):
                j = a-r
                denom = N*perm(a-1,r)
                seen = {h:set().union(*(labels[o] for o in h)) for h in hcount if len(h) == r}
                for y,ny in sorted(counts.items()):
                    w = Q(ny,N)
                    available = {h:hcount[h] for h in seen if not labels[y]&seen[h]}
                    next_y = joint[r,y]
                    assert next_y.keys() <= available.keys()
                    stats['strict_pairs'] += int(next_y.keys() < available.keys())
                    P, R = sum(next_y.values()),sum(available.values())
                    assert Q(P,L) == w/a
                    rho = Q(1) if y[0]=='v' else w+(1-w)*Q(comb(j-1,2),comb(a-1,2))
                    assert Q(R,L) == Q(j,a)*rho
                    ratio_product *= (w/rho)**P
                    for h, ch in available.items():
                        nh = sum(set(h) <= s for s in H)
                        assert Q(ch,R) == nh/(rho*denom)
                        if h not in next_y:
                            stats['zero_next'] += 1
                            continue
                        stats['atoms'] += 1
                        nhy = sum(set(h+(y,)) <= s for s in H)
                        observed = Q(next_y[h],P)
                        assert observed == nhy/(w*denom)
                        quotient = observed/Q(ch,R)
                        assert quotient == Q(nhy,nh)*rho/w
                        ratio_product *= quotient**next_y[h]
                    if y[0] == 'v':
                        for v in sorted(C-{y[1]}):
                            test = ('v',v)
                            preP = sum(t for h,t in next_y.items() if test in h)
                            preR = sum(t for h,t in available.items() if test in h)
                            c = Q(r,a-1)
                            assert Q(preP,P) == c*Q(sum({test,y} <= s for s in H),ny)
                            assert Q(preR,R) == c*Q(counts[test],N)
                            stats['marker_tests'] += 1
            assert ratio_product == 1
            stats['identities'] += 1
    assert stats['zero_next'] and stats['strict_pairs']
    for k in sorted(stats):
        print(k, stats[k])
    print('PASS')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()
