"""G2-B: Maxwell analogue of the G1 conservation law (exact up to float error).

Axial gauge on the cube {0..n}^d, conditional mean of every plaquette field
F_p given the boundary links a_B (R = E[F | a_B]).
1) The uniform field F_{mu nu} = 1 (potential A_nu(x) = x_mu) is reproduced
   exactly: R a_B^lin = 1 on (mu,nu)-plaquettes, 0 elsewhere.
2) For d >= 3, R factors through the gauge-invariant boundary fluxes F_∂:
   R = K D_∂.  K is not unique (D_∂ has a left kernel), but for every choice
   sum_q K(p,q) F_∂^lin(q) = 1 with |F_∂^lin(q)| <= 1, hence ||K(p,.)||_1 >= 1.
"""
import numpy as np
from itertools import product
def build(d, n):
    verts = list(product(range(n + 1), repeat=d))
    intv = lambda v: all(0 < c < n for c in v)
    links = [(v, mu) for v in verts for mu in range(d) if v[mu] < n]
    sh = lambda v, mu: tuple(c + (k == mu) for k, c in enumerate(v))
    isB = lambda v, mu: (not intv(v)) and (not intv(sh(v, mu)))
    T = set((v, d-1) for v in verts if all(0 < v[k] < n for k in range(d-1)) and v[d-1] < n-1)
    B = [e for e in links if isB(*e)]; Bs = set(B)
    I = [e for e in links if e not in Bs and e not in T]
    iI = {e: k for k, e in enumerate(I)}; iB = {e: k for k, e in enumerate(B)}
    plaqs = [(v, mu, nu) for v in verts for mu in range(d) for nu in range(mu+1, d) if v[mu] < n and v[nu] < n]
    DI = np.zeros((len(plaqs), len(I))); DB = np.zeros((len(plaqs), len(B)))
    for r, (v, mu, nu) in enumerate(plaqs):
        for e, s in [((v, mu), 1), ((sh(v, mu), nu), 1), ((sh(v, nu), mu), -1), ((v, nu), -1)]:
            if e in iI: DI[r, iI[e]] += s
            elif e in iB: DB[r, iB[e]] += s
    R = DB - DI @ np.linalg.solve(DI.T @ DI, DI.T @ DB)   # E[F_p | a_B]
    bdry = [r for r, (v, mu, nu) in enumerate(plaqs) if all(isB(*e) for e in [(v, mu), (sh(v, mu), nu), (sh(v, nu), mu), (v, nu)])]
    inner = [r for r in range(len(plaqs)) if r not in set(bdry)]
    return plaqs, B, R, DB, bdry, inner
for d, n in [(3, 3), (3, 4), (4, 2), (4, 3)]:
    plaqs, B, R, DB, bdry, inner = build(d, n)
    # 1) uniform field F_{mu nu} = 1: A_nu(x) = x_mu
    err = 0
    for mu in range(d):
        for nu in range(mu+1, d):
            aB = np.array([v[mu] if lam == nu else 0.0 for (v, lam) in B])
            F = R @ aB
            target = np.array([1.0 if (p[1], p[2]) == (mu, nu) else 0.0 for p in plaqs])
            err = max(err, np.abs(F - target).max())
    # 2) gauge-invariant kernel: R = K · D_∂, D_∂ = boundary-plaquette rows of DB
    Dd = DB[bdry]
    K = np.linalg.lstsq(Dd.T, R.T, rcond=None)[0].T   # one choice of K; K is not unique
    fact = np.abs(K @ Dd - R).max()
    rows = np.abs(K[inner]).sum(axis=1)
    print(f"d={d} n={n}: |B|={len(B)} boundary plaquettes={len(bdry)} non-boundary={len(inner)} | "
          f"uniform-field error {err:.1e} | R factors through F_∂: {fact:.1e} | "
          f"min/max l1 row of the min-norm K on non-boundary plaquettes: {rows.min():.4f} / {rows.max():.4f}")
