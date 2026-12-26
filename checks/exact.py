"""Exact arithmetic checks on finite boards. Requires SymPy."""
from sympy import Matrix, Rational as R, eye, diag, zeros, symbols, expand

def test(n, model, private=0):
    cells = []
    for i in range(n):
        for j in range(n):
            labels = [('r',i),('c',j)]
            if model != 'plain':
                group = (i // (1 if model=='parity' else 2)) % 2
                labels += [('colour',group,(i+j)%n)]
            labels += [('private',i,j,t) for t in range(private)]
            cells.append(labels)
    k=len(cells[0])
    assert n>k
    indices = {l:i for i,l in enumerate(dict.fromkeys(l for e in cells for l in e))}
    t=len(indices)
    p=R(1,n)
    # A vertex for each incidence, and a column for each label.
    A=zeros(k*n*n,t)
    r=zeros(t,n*n)
    for e,labels in enumerate(cells):
        for a,l in enumerate(labels):
            A[k*e+a,indices[l]]=1
            r[indices[l],e]=1
    s=diag(*(1-p*sum(row) for row in r.tolist()))
    h=Matrix([int(l[0]=='r')-int(l[0]=='c') for l in indices])
    E=h*h.T/(2*n)
    M=s+p*r*r.T
    assert (M*h).is_zero_matrix
    gamma=(M+E).det(method='domain-ge')
    target={'plain':2,'parity':R(1,4),'block':R(9,32)}
    if not private:
        assert gamma==target[model]
    # D(t)=det(I+t*U). The coefficient of x in det(xI+I+U) is
    # -D'(1) when det(I+U)=0, by homogeneity. Use integer charpoly.
    a=k*n*n
    L=diag(*([Matrix.ones(k,k)-eye(k)]*(n*n)))
    V=(n-1)*eye(a)+L*(A*A.T-eye(a))
    cp=V.charpoly().all_coeffs()
    assert cp[-1]==0
    lhs=R((-1)**(a-1)*cp[-2],(n-1)**(a-1))
    correction=(k-1)*p*p/(1-k*p)*(r*r.T)
    rhs=(1-p)*((1-k*p)/(1-p)**k)**(n*n)*(M+E+correction).det(method='domain-ge')
    assert lhs==rhs and lhs>0
    print('n',n,'model',model,'private',private,'k',k,'Gamma',gamma,
          'loop derivative identity exact:',lhs==rhs)

def cancellation():
    d,y,b,s=symbols('d Y B2 S2')
    k=d+2
    t=(k-1)*s-k*(k-1)*s/2+y/2
    det=y-(k-1)*(k-2)*b/2
    c=d*(d+1)/4
    assert expand(t-det/2-c*(b-2*s))==0
    assert expand(-s/2+(d+1)*s/2-(c-c.subs(d,d-1))*s)==0
    assert expand(c+(k-1)/2-k*(k-1)/4)==0
    print("Fixed-d polynomial cancellations for mean, private labels and Bethe identity: exact")

if __name__=='__main__':
    cancellation()
    test(4,'plain')
    test(4,'parity')
    test(4,'block')
    test(6,'parity',1)
    test(8,'block')

