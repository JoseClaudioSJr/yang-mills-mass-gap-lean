import sympy as sp
import cube  # noqa: F401  (prints the link-response table)
from itertools import product

def plaquette_response(d, n):
    # recompute matrices (copy of construction) to get D_I, D_B
    verts = list(product(range(n + 1), repeat=d))
    is_int_v = lambda v: all(0 < c < n for c in v)
    links = [(v, mu) for v in verts for mu in range(d) if v[mu] < n]
    def is_b(v, mu):
        v2 = list(v); v2[mu] += 1
        return (not is_int_v(v)) and (not is_int_v(tuple(v2)))
    T = set((v, d - 1) for v in verts if all(0 < v[k] < n for k in range(d - 1)) and 0 <= v[d - 1] < n - 1)
    B = [e for e in links if is_b(*e)]; Bs = set(B)
    I = [e for e in links if e not in Bs and e not in T]
    iI = {e: k for k, e in enumerate(I)}; iB = {e: k for k, e in enumerate(B)}
    plaqs = [(v, mu, nu) for v in verts for mu in range(d) for nu in range(mu + 1, d) if v[mu] < n and v[nu] < n]
    DI = sp.zeros(len(plaqs), len(I)); DB = sp.zeros(len(plaqs), len(B))
    for r, (v, mu, nu) in enumerate(plaqs):
        vm = list(v); vm[mu] += 1; vm = tuple(vm); vn = list(v); vn[nu] += 1; vn = tuple(vn)
        for e, s in [((v, mu), 1), ((vm, nu), 1), ((vn, mu), -1), ((v, nu), -1)]:
            if e in iI: DI[r, iI[e]] += s
            elif e in iB: DB[r, iB[e]] += s
    M = DI.T * DI
    R = DB - DI * M.LUsolve(DI.T * DB)   # conditional mean of each plaquette F_p as a linear map of a_B
    # distance of plaquette from the boundary: min over its corner coordinates
    out = []
    for r, (v, mu, nu) in enumerate(plaqs):
        cs = [v[mu], v[nu]]; dist = min(min(v[k], n - v[k] - (1 if k in (mu, nu) else 0)) for k in range(d))
        out.append((dist, sum(abs(R[r, j]) for j in range(R.cols))))
    best = {}
    for dist, s in out:
        best[dist] = max(best.get(dist, 0), s)
    return best

for d, n in [(2, 4), (2, 6), (3, 4)]:
    b = plaquette_response(d, n)
    print(f"d={d}, n={n}: max l1 boundary influence on a plaquette, by distance to boundary:",
          {k: (str(v), round(float(v), 4)) for k, v in sorted(b.items())})
