"""All-child stress test for C2, pp. 7–8. Board, deletion and Newton balance
adapted from the Green 97 G2.2 baseline checks/local.py. Only ordinary queens.
Recompute the logarithmic drift, also after deliberately dropping the S term.
No assertion of a uniform asymptotic from these finite computations.
"""
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import math
import numpy as np


def board(n):
    i, j = np.indices((n, n)).reshape(2, -1)
    soft = (i+j, i-j)
    columns = [i, n + j]
    size = 2 * n
    for family in soft:
        keys, ids = np.unique(family, return_inverse=True)
        columns.append(size + ids)
        size += keys.size
    edges = np.column_stack(columns)
    # Any assignment of off-diagonal entries below requires linearity.
    for a in range(edges.shape[1]):
        for b in range(a):
            if np.unique(size * edges[:, a] + edges[:, b]).size != len(edges):
                raise ValueError("two edges have more than one common label")
    return n, size, edges


def delete(state, e):
    """Remove the whole edge e, retaining all other labels, even isolated ones."""
    m, size, edges = state
    live = np.ones(size, dtype=bool)
    live[e] = False
    kept = edges[live[edges].all(axis=1)]
    new_id = np.cumsum(live) - 1
    return (m - 1, size - len(e), new_id[kept]), live


def balance(state, initial=None):
    """Damped Newton steps on log weights. Fix the axis null direction."""
    m, size, edges = state
    k = edges.shape[1]
    z = np.zeros(size) if initial is None else initial.copy()
    if initial is None:
        z[:2*m] = -0.5 * math.log(m)
    g = np.repeat([1.0, -1.0], m) / math.sqrt(2*m)
    z[:2*m] -= g * (z[:2*m] @ g)
    shift = np.outer(g, g)

    def evaluate(x):
        p = np.exp(x[edges].sum(axis=1))
        v = np.bincount(edges.ravel(), weights=np.repeat(p, k), minlength=size)
        v[2*m:] += np.exp(x[2*m:])
        return p, v, np.max(np.abs(v - 1))

    for _ in range(50):
        p, v, err = evaluate(z)
        K = np.diag(v)
        for a in range(k):
            for b in range(a):
                i, j = edges[:, a], edges[:, b]
                K[i, j] = p
                K[j, i] = p
        K[:2*m, :2*m] += shift
        if err < 2e-14:
            logdet = 2 * np.log(np.diag(np.linalg.cholesky(K))).sum()
            logT = math.lgamma(m+1) - m*math.log(m) - (k-2)*m - z.sum()
            bare = logT + 0.5 * (math.log(2) - logdet)
            return z, bare, p @ p, p, err
        step = np.linalg.solve(K, 1 - v)
        for _ in range(24):
            if evaluate(z + step)[2] < err:
                z += step
                break
            step *= 0.5
        else:
            raise ArithmeticError("Newton stalled")
    raise ArithmeticError("balance tolerance missed")


def run(state):
    m,_,edges=state
    z,bare,S,p,err=balance(state)
    assert abs(p.sum()-m)<1e-10
    mean=control=worst=0.
    for e,w in zip(edges,p):
        child, live=delete(state,e)
        _,b,V,_,residual=balance(child, z[live])
        err=max(err,residual)
        y=b-bare-math.log(w)
        d=y-1.5*(V-S)
        mean+=w*d/m
        control+=w*y/m
        worst=max(abs(d),worst)
    print(m,len(edges),*(round(x,7) for x in (m*worst, m*m*mean,m*mean,m*control)), "%.2g"%err)

if __name__ == '__main__':
    print("m children m*max|d| m^2*E[d] m*E[d] m*E[uncorrected] residual")
    for n in (12,18,24,32):
        s=board(n)
        run(s)
        # One asymmetric deletion, retaining original integer diagonals.
        run(delete(s,s[2][n+3])[0])
