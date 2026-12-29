"""Enclose N/F for the balanced ordinary board at n=30 (G2.1 §11).

Python 3.10+ standard library. The checker uses only integers and rational
arithmetic. The positive trial can come from any source. N is reference data,
not computed here. OEIS A000170, term 30 credited to F. Salvi, revision 340.
https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A000/A000170.seq
"""
from fractions import Fraction as F
from math import factorial, isqrt, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python without optimization so assertions execute.")


def det_bounds(matrix):
    """Integer bounds for det(matrix). Each update rounds out to integers."""
    L = [row[:] for row in matrix]
    H = [row[:] for row in matrix]
    n = len(matrix)
    assert all(matrix[i][j] == matrix[j][i] for i in range(n) for j in range(i))
    low = high = 1
    for k in range(n):
        p, q = L[k][k], H[k][k]
        assert 0 < p <= q
        low *= p
        high *= q
        for i in range(k+1, n):
            a, b = L[k][i], H[k][i]
            for j in range(i, n):
                c, d = L[k][j], H[k][j]
                v = a*c, a*d, b*c, b*d
                mn, mx = min(v), max(v)
                # Outward rounding of the Schur term. Use only upper triangle.
                lo = mn // (p if mn < 0 else q)
                hi = -((-mx) // (q if mx < 0 else p))
                L[i][j] -= hi
                H[i][j] -= lo
                assert L[i][j] <= H[i][j]
    return low, high


def outward(x, upper):
    return -((-x.numerator)//x.denominator) if upper else x.numerator//x.denominator


def exp_bound(x, upper):
    """Outward bound for exp(x), x positive. No floating-point calls."""
    unit = 10**45
    y = F(outward(x*unit/256, upper), unit)
    assert 0 < y < 1
    # Positive series. Ratios after term 29 are at most y/30.
    term = total = F(1)
    for k in range(1,29):
        term *= y/k
        total += term
    if upper:
        total += (term*y/29)/(1-y/30)
    a = outward(total*unit, upper)
    for _ in range(8):
        a = (a*a + (unit-1 if upper else 0))//unit
    return F(a, unit)


def check(nums):
    n, d, k, q = 30, 2, 4, 178
    N = 337398182595093939472
    B0, D = 10**16, 10**64
    assert D == B0**k and q == 6*n-2
    assert len(nums) == q and min(nums) > 0
    M = [[0]*q for i in range(q)]
    weights = []
    for i in range(n):
        for j in range(n):
            labels = (i, n+j, 2*n+i+j, 5*n-2+i-j)
            assert 2*n <= labels[2] < 4*n-1 <= labels[3] < q
            w = prod(nums[t] for t in labels)
            weights.append(w)
            for a in labels:
                for b in labels:
                    M[a][b] += w
    # M is D times the full Hessian. The slack block is still to be added.
    U = F(max(M[i][i] for i in range(2*n,q)), D)
    for i in range(2*n,q):
        M[i][i] += nums[i]*B0**3
    assert all(sum(row[:n]) == sum(row[n:2*n]) for row in M)
    A = F(n*min(weights),D)
    B = F(min(nums[2*n:]),B0)
    S2 = F(sum(w*w for w in weights), D*D)
    gap = min(A/2, A*B/(A+2*d*U))
    delta = F(isqrt(sum((M[i][i]-D)**2 for i in range(q)))+1,D)
    R = 2*delta/gap
    assert gap > 0 and 2*k*R < 1
    # sqrt(q) <= 14, exp(x)-1 <= x/(1-x) for 0 <= x < 1.
    err = 14*R + (q-1)*k*R/2 + F(d*(d+1),4)*S2*(2*k*R)/(1-2*k*R)
    assert err < F(1,10**8)
    print("n", n, "input count", N, "trial weights", q)
    print("Hessian gap at least", int(gap*10**6), "x 10^-6")
    print("Euclidean residual at most", outward(delta*10**18,True), "x 10^-18")
    print("abs(log(F_trial/F_balanced)) at most", outward(err*10**15,True), "x 10^-15")
    # Axis cofactor = Gamma/(2n). M here is scaled by D.
    piv = det_bounds([row[1:] for row in M[1:]])
    assert piv[1]-piv[0] < F(piv[0],10**30)
    print("axis minor enclosed by 177 positive pivots, relative width below 10^-30")
    # Square N/F_trial. Incorporate the certified balance error in the exponent.
    top = (N*n**n*prod(nums))**2 * n
    bottom = (factorial(n)*B0**q)**2 * D**(q-1)
    digits = 10
    scale = 10**digits
    both = []
    for upper in (False, True):
        ex = exp_bound(4*n+3*S2+(2*err if upper else -2*err), upper)
        num = top*piv[upper]*ex.numerator
        den = bottom*ex.denominator
        both.append(isqrt(num*scale**2//den)+int(upper))
    a,b = both
    assert F(10101149,10**7) < F(a,scale) < F(b,scale) < F(10101150,10**7)
    def decimal(x):
        return f"{x//scale}.{x%scale:0{digits}d}"
    print("N/F_balanced in ["+decimal(a)+", "+decimal(b)+"]")
    print("PASS conditional on the supplied N, independently of the asymptotic")


if __name__ == "__main__":
    check([int(t) for t in Path(__file__).with_name("weights30.txt").read_text().split()])
