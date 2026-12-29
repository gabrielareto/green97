"""Direct test of G2.1 §11 for ordinary queens. Python 3.10+ and NumPy.

Selected integer inputs from OEIS A000170, %S/T/U, revision #340.
https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A000/A000170.seq
The terms for n=28,29,30 are credited to S. Cherepanov, P. A. Webb and
F. Salvi, respectively. Counts are input data. No claim of reproduction.
"""
from math import ceil, log, lgamma, exp, fsum
import os
for var in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[var] = "1"
import numpy as np

if not __debug__:
    raise SystemExit("Run Python without optimization so assertions execute.")


SAMPLE = {4:2, 8:92, 12:14200, 16:14772512, 20:39029188884,
          24:227514171973736, 28:2564269152506723832,
          29:28898919943828158328, 30:337398182595093939472}


def measures(n, trial=False):
    q = 6*n-2
    cell = np.zeros((q,n*n))
    for i in range(n):
        for j in range(n):
            cell[[i,n+j,2*n+i+j,5*n-2+i-j],n*i+j] = 1
    assert np.all(cell.sum(axis=0)==4)
    g = np.zeros(q)
    g[:n] = 1
    g[n:2*n] = -1
    g /= np.sqrt(2*n)

    def products(z):
        p = np.exp(cell.T@z)
        s = np.zeros_like(z)
        s[2*n:] = np.exp(z[2*n:])
        return p, s, cell@p+s

    def value(z):
        p,s,v = products(z)
        M = (cell*p)@cell.T+np.diag(s)
        assert np.max(np.abs(M@g)) < 1e-13
        sgn, lg = np.linalg.slogdet(M+np.outer(g,g))
        sgn2, minor = np.linalg.slogdet(M[1:,1:])
        assert sgn == sgn2 == 1 and abs(lg-log(2*n)-minor) < 1e-10
        return (lgamma(n+1)-n*log(n)-2*n-fsum(z)
                +.5*(log(2)-lg)-1.5*(p@p)), max(abs(v-1))

    z = np.zeros(q)
    z[:2*n] = -.5*log(n)
    steps = ceil(n*log(n+1))
    for i in range(steps):
        v = products(z)[2]
        z -= np.log(v)/4
        z -= (z@g)*g
    fixed, residual = value(z)
    # A separate stopping rule measures the error from stopping at t_n.
    for i in range(5000):
        v = products(z)[2]
        if max(abs(v-1)) < 4e-15:
            break
        z -= np.log(v)/4
        z -= (z@g)*g
    ref, final = value(z)
    assert final < 4e-15
    if trial:
        return [round(float(x)*10**16) for x in np.exp(z)]
    return steps,residual,fixed,ref


if __name__ == "__main__":
    print("n  t  max_residual_t  Fstar/Fref  Q/Fstar  Q/Fref")
    for n,count in SAMPLE.items():
        t,err,f,b = measures(n)
        print(f"{n} {t} {err:.6g} {exp(f-b):.9f} {exp(log(count)-f):.9f} {exp(log(count)-b):.9f}")
