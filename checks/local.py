"""Finite local deletion diagnostics. Run python local.py.

Requires Python 3.9+ and NumPy. Every listed state, including every one-edge
child, is balanced separately. We use double precision, without interval
bounds or a certificate of convergence for the sequence of boards.
"""
import os

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import math
import numpy as np


def board(model, n):
    i, j = np.indices((n, n)).reshape(2, -1)
    parity = 2 * ((i + j) % n) + (i % 2)
    soft = {
        "parity": (parity,),
        "queens": (i + j, i - j),
        "crossed": (i + j, 2 * i - j),
        "slopes3": (i + j, i - j, 2 * i - j),
        "mixed": (parity, n*i + j),
    }[model]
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


def check_incidence(state, z, bare):
    """Rebuild the shifted Hessian densely and evaluate T via the potential."""
    m, size, edges = state
    r = np.zeros((size, len(edges)))
    r[edges.T, np.arange(len(edges))] = 1
    p = np.exp(r.T @ z)
    slack = np.exp(z)
    slack[:2*m] = 0
    g = np.r_[np.ones(m), -np.ones(m), np.zeros(size - 2*m)] / math.sqrt(2*m)
    K = (r * p) @ r.T + np.diag(slack) + np.outer(g, g)
    eigenvalues = np.linalg.eigvalsh(K)
    if eigenvalues.min() <= 0:
        raise ArithmeticError("nonpositive shifted Hessian")
    potential = p.sum() + np.expm1(z[2*m:]).sum() - z.sum()
    trial = math.lgamma(m+1) - m*math.log(m) - m + potential
    trial += 0.5 * (math.log(2) - np.log(eigenvalues).sum())
    if abs(trial - bare) > 1e-10:
        raise ArithmeticError("potential and incidence cross-check failed")


def report(model, n, prefix=()):
    state = board(model, n)
    original = state[2]
    live = np.ones(state[1], dtype=bool)
    for i, j in prefix:
        e = original[n*i+j]
        if not live[e].all():
            raise ValueError("illegal prefix")
        state, _ = delete(state, (np.cumsum(live) - 1)[e])
        live[e] = False
    m, size, edges = state
    d = edges.shape[1] - 2
    a = d * (d+1) / 4
    z, parent, s2, p, worst = balance(state)
    check_incidence(state, z, parent)
    ratios = []
    for t, e in enumerate(edges):
        child, keep = delete(state, e)
        _, bare, child_s2, _, err = balance(child, z[keep])
        worst = max(worst, err)
        ratios.append((bare - parent, child_s2 - s2))
        if t in (0, len(edges) // 2, len(edges)-1):
            # Also check from fresh zero soft logs and equal axis logs.
            cold_z, check, check_s2, _, err = balance(child)
            check_incidence(child, cold_z, check)
            worst = max(worst, err)
            if max(abs(check - bare), abs(check_s2 - child_s2)) > 1e-10:
                raise ArithmeticError("warm and cold starts disagree")
    raw, ds2 = np.array(ratios).T
    fixed = raw - a * ds2
    z0 = math.fsum(np.exp(raw)) / m - 1
    za = math.fsum(np.exp(fixed)) / m - 1
    point = np.max(np.abs(fixed - np.log(p)))
    print(f"{model:8s} {n:2d} {m:2d} {size:4d} {len(edges):4d} "
          f"{worst:.1e} {s2:.5f} {p @ ds2:+.5f} {z0:+.5e} {za:+.5e} "
          f"{m*z0:+.5f} {m*m*za:+.5f} {m*point:.5f}", flush=True)


if __name__ == "__main__":
    print("""All available deletions, using natural logs. Coordinates start at 0.
parity   ((i+j) mod n, i mod 2) as ONE colour
queens   i+j, i-j
crossed  i+j, 2i-j
slopes3  i+j, i-j, 2i-j
mixed    parity plus a private colour per cell
Each listed colour family is distinct. The n=m cases start on the full board.
Cases n=m+2 start after removing queens at (0,0), (1,3).
V counts all live labels. E counts available cells and children computed.
res is the worst absolute line residual over parent, children and cold checks.
Three children per state are checked from a second start, tolerance 1e-10.
For each parent and those three children, log F0 is also checked within
1e-10 via the potential, dense incidence matrix and Hessian eigenvalues.
S2=sum p^2 on the parent. drift=sum p_e (S2(child e)-S2(parent)).
F_a=(m!/m^m) exp(-dm-sum z-a*S2) sqrt(2/det(M+gg^T)), d=#colour families.
D_a=sum F_a(child)/(m F_a(parent))-1. D0 omits the correction.
Da uses a=d(d+1)/4. pt=max |log(F_a(child)/(p_e F_a(parent)))|.
model     n  m    V    E res     S2      drift    D0           Da           m*D0     m^2*Da   m*pt""")
    for model in ("parity", "queens", "crossed", "slopes3"):
        for n in (12, 16, 24, 32):
            report(model, n)
    for model in ("queens", "slopes3", "mixed"):
        report(model, 14, ((0, 0), (1, 3)))
    report("mixed", 16)
    print("Finite diagnostics only. No exact counts, global transfer tests,")
    print("asymptotic error bounds or verification of mathematical proofs.")
