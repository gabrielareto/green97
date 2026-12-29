"""Exact Taylor coefficients with t=1/m. Domains: d fixed positive integer, t small and positive."""
import sympy as s
t,d=s.symbols('t d',positive=True)
a,b=1-t,1+(d-1)*t
k=d+2
lam=d*(d+1)/2
Y=d*(d+1-t)/b
X=Y/a+b/a*(2/t-s.Rational(3,2))-2/t+2
B2=2+d*t
logG=((d-1)*s.log(a)+s.log(b))/t**2+(2/t-1)*(s.log(a)-s.log(b))
logT=-d/t-d*(1-t)*s.log(a)/t**2
logF=logT-logG/2-lam/2
def jet(expr,n=4):
    return s.series(expr,t,0,n).removeO().expand()
def shift(poly):
    return jet(poly.subs(t,t/a)-poly,4)
def show(label,expr,count):
    print(label)
    print([s.factor(expr.expand().coeff(t,j)) for j in range(count)])
G=jet(logG)
F=jet(logF)
show('log(Gamma/2) [1,t,t^2]',G,3)
show('log(F/m!) [1,t,t^2]',F,3)
Z=shift(F)
show('log Z [1,t,t^2]',Z,3)
for poly, expected in [
    (F, [0, 0, -d**3/6, d*(d-1)*(3*d**2-d-1)/24]),
    (Z, [0, 0, 0, -d**3/6]),
]:
    for j, value in enumerate(expected, start=-1):
        assert s.simplify(poly.coeff(t,j)-value)==0
mean_leading=jet(Y-lam*B2,3)
single_scaled=jet((X-Y)-2*(X-Y)+(1+t)*X-2*lam*(1-t)-k*(k-1)*t/2,3)
mean_error=jet(shift(G)/t-mean_leading,3)
single_error=jet(shift(G)-t*single_scaled,3)
show('mean log determinant residual [1,t]',mean_error,2)
show('single log determinant residual [1,t,t^2]',single_error,3)
assert s.simplify(mean_error.coeff(t,0))==0
assert s.simplify(single_error.coeff(t,0))==s.simplify(single_error.coeff(t,1))==0
# Test X, Y, the minor identity, tr(A²) and the log determinant expansion
# via rational incidence matrices and direct deletion of cell (0,0).
def incidence(m,q,child=False):
    L=2*m+q*m*m
    I=s.zeros(L,m*m)
    ids=[j for j in range(L)]
    for i in range(m):
        for j in range(m):
            ix=i*m+j
            for z in [i,m+j]+list(range(2*m+q*ix,2*m+q*(ix+1))):
                I[z,ix]=1
    h=s.Matrix([1]*m+[-1]*m+[0]*(L-2*m))
    n=m
    if child:
        ids=[z for z in ids if not I[z,0]]
        cols=[i for i in range(m*m) if i//m and i%m]
        I=I.extract(ids,cols)
        h=h.extract(ids,[0])
        n=m-1
    E=h*h.T/(2*n)
    D=s.diag(*(1-sum(row)/s.Integer(n) for row in I.tolist()))
    M=D+I*I.T/n
    return M,D,E,ids
for m,q in [(3,1),(3,2),(4,1),(4,2),(4,3)]:
    M,D,E,idx=incidence(m,q)
    Mc,Dc,Ec,R=incidence(m,q,True)
    H=(M+E).inv()
    C=H-s.eye(M.rows)+M-s.eye(M.rows)+E
    def at(p):
        return p.subs({t:s.Rational(1,m),d:q})
    assert s.trace(C)==at(X) and s.trace(D*C)==at(Y)
    U=sorted(set(idx)-set(R))
    A=Mc-M.extract(R,R)
    K=(M+E).extract(R,R)
    assert (Mc+Ec).det(method='domain-ge')/(M+E).det(method='domain-ge')==H.extract(U,U).det()*m/(m-1)*(s.eye(len(R))+K.inv()*A).det(method='domain-ge')
    assert m*s.trace(A*A)==at(4*lam*(1-t)+k*(k-1)*t)
    assert m*(s.trace(C.extract(U,U))+s.trace(H.extract(R,R)*A)-s.trace(A*A)/2)==at(Y+t*X-2*lam*(1-t)-k*(k-1)*t/2)
    print('Exact identities passed for m,d =',m,q)

