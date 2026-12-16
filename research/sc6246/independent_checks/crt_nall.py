"""CRT for n60_all_labels output: max over the 16 D-label classes of N_m, compared with counts60.txt.
Usage: python3 -I crt_nall.py n60all_out.txt counts60.txt"""
import sys
PR=[2305843009213693951,2305843009213693921,2305843009213693907]
Mod=PR[0]*PR[1]*PR[2]
def crt(rs):
    x=0
    for r,p in zip(rs,PR):
        q=Mod//p; x+=r*q*pow(q,-1,p)
    return x%Mod
tab=[tuple(map(int,l.split())) for l in open(sys.argv[2]).read().splitlines()[1:]]
N={m:n for m,a,n,p in tab}
res={}
for l in open(sys.argv[1]).read().splitlines():
    w=l.split()
    if w[0]=='Nmod': res.setdefault(int(w[1]),{})[int(w[2])]=list(map(int,w[3:]))
assert len(res)==16
vals={u:[crt([r[q][m-1] for q in range(3)]) for m in range(1,61)] for u,r in res.items()}
mx=[max(v[m-1] for v in vals.values()) for m in range(1,61)]
print('labels',len(vals),'; all labels equal:',all(v==mx for v in vals.values()))
assert all(mx[m-1]==N[m] for m in range(2,61,2))
print('max_label N_m == table N_m for all even m<=60: True')
