"""Duplicate labels, growing d and the modular obstruction."""
from decimal import Decimal as D, localcontext
import sympy as sp

def duplicate(n,h):
    # h copies of the parity colouring. The legal permutations are identical.
    N=2*n*(h+1)
    I=sp.zeros(N,n*n)
    for i in range(n):
        for j in range(n):
            key=(i%2)*n+(i+j)%n
            col=n*i+j
            a=[i,n+j]+[2*n*(1+u)+key for u in range(h)]
            for z in a: I[z,col]=1
    s=sp.diag(*([0]*(2*n)+[sp.Rational(1,2)]*(2*n*h)))
    M=s+I*I.T/n
    assert all(v==1 for v in M.diagonal())
    g=sp.Matrix([1]*n+[-1]*n+[0]*(2*n*h))
    gamma=(M+g*g.T/(2*n)).det(method="domain-ge")
    target=sp.Rational(1,4) if h==1 else sp.Rational(2,27)*sp.Rational(3,4)**(2*n)
    assert gamma==target and gamma>0
    return gamma

def growth(d):
    # One row and one column, plus d private labels per cell. Q=n! identically.
    n=d**3
    a,b=1-1/n,1+(d-1)/n
    logT=-d*n-d*n*(n-1)*a.ln()
    logG=n*n*((d-1)*a.ln()+b.ln())+(2*n-1)*(a.ln()-b.ln())
    return (logT-logG/2-d*(d+1)/4).exp()

if __name__=="__main__":
    for n in (4,6,8,10):
        print('n',n,'Gamma original',duplicate(n,1),'duplicated',duplicate(n,2))
    with localcontext() as ctx:
        ctx.prec=70
        print("d n=d^3 F/Q")
        for d in (2,5,10,30,100,1000,10000):
            print(d,d**3,format(growth(D(d)),'.13f'))
        print("exp(-1/6)",format((-D(1)/6).exp(),'.13f'))
    # Arithmetic obstruction for n = 6h+3. Let S = sum i^2, 0 <= i < n.
    # Torus would force n|2S. But 3*2S/n == 1 mod 3.
    t=sp.symbols('h', integer=True,nonnegative=True)
    i=sp.symbols('i', integer=True,nonnegative=True)
    n=6*t+3
    r=sp.expand(sp.cancel(6*sp.summation(i**2,(i,0,n-1))/n))
    assert sp.expand(r-(n-1)*(2*n-1))==0
    assert sp.Poly(r,t,modulus=3)==sp.Poly(1,t,modulus=3)
    print("6*sum(i^2)/n =",r,"= 1 mod 3")
