import sympy as sp
from itertools import product

def maxwell_cube_exact(d, n):
    verts = list(product(range(n + 1), repeat=d))
    is_int_v = lambda v: all(0 < c < n for c in v)
    links = [(v, mu) for v in verts for mu in range(d) if v[mu] < n]
    def is_boundary_link(v, mu):
        v2 = list(v); v2[mu] += 1
        return (not is_int_v(v)) and (not is_int_v(tuple(v2)))
    T = [(v, d - 1) for v in verts
         if all(0 < v[k] < n for k in range(d - 1)) and (0 <= v[d - 1] < n - 1)]
    T_set = set(T)
    B = [e for e in links if is_boundary_link(*e)]
    B_set = set(B)
    I = [e for e in links if e not in B_set and e not in T_set]
    idx_I = {e: k for k, e in enumerate(I)}; idx_B = {e: k for k, e in enumerate(B)}
    plaqs = [(v, mu, nu) for v in verts for mu in range(d) for nu in range(mu + 1, d)
             if v[mu] < n and v[nu] < n]
    D_I = sp.zeros(len(plaqs), len(I)); D_B = sp.zeros(len(plaqs), len(B))
    for row, (v, mu, nu) in enumerate(plaqs):
        v_mu = list(v); v_mu[mu] += 1; v_mu = tuple(v_mu)
        v_nu = list(v); v_nu[nu] += 1; v_nu = tuple(v_nu)
        for e, sgn in [((v, mu), 1), ((v_mu, nu), 1), ((v_nu, mu), -1), ((v, nu), -1)]:
            if e in idx_I: D_I[row, idx_I[e]] += sgn
            elif e in idx_B: D_B[row, idx_B[e]] += sgn
    M_II = D_I.T * D_I
    K_T = -M_II.LUsolve(D_I.T * D_B)
    S_T = sum(abs(x) for x in K_T)
    rows = [sum(abs(K_T[i, j]) for j in range(K_T.cols)) for i in range(K_T.rows)]
    return dict(I=len(I), B=len(B), T=len(T), det=M_II.det(), S_T=S_T, ratio=S_T/len(I),
                max_row=max(rows), M=M_II, K=K_T, Ilist=I)

r = maxwell_cube_exact(2, 2)
print("d=2,n=2:", {k: r[k] for k in ["I","B","T","det","S_T","ratio","max_row"]})
print("M_II =", r["M"].tolist(), " links I =", r["Ilist"])
for d, n in [(2, 3), (2, 4), (3, 2)]:
    r = maxwell_cube_exact(d, n)
    print(f"d={d},n={n}:", {k: r[k] for k in ["I","B","T","det","S_T","ratio","max_row"]})
