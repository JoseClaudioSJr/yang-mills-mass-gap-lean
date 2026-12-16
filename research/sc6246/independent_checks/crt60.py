"""CRT post-processing of c60.cpp output; compares with counts60.txt.
Usage: python3 -I crt60.py c60_out.txt counts60.txt"""
import sys
PR=[2305843009213693951,2305843009213693921,2305843009213693907]
Mod=PR[0]*PR[1]*PR[2]
def crt(rs):
    x=0
    for r,p in zip(rs,PR):
        q=Mod//p; x+=r*q*pow(q,-1,p)
    return x%Mod
out=[l.split() for l in open(sys.argv[1]).read().splitlines()]
tab=[tuple(map(int,l.split())) for l in open(sys.argv[2]).read().splitlines()[1:]]
A={m:a for m,a,n,p in tab}; N={m:n for m,a,n,p in tab}; P={m:p for m,a,n,p in tab}
M=60
adiag=[l for l in out if l[0]=='Adiag']; assert len(adiag)==32
for l in adiag:
    v=list(map(int,l[3:])); assert len(v)==3*M
    vals=[crt([v[q*M+m-1] for q in range(3)]) for m in range(1,M+1)]
    assert all(vals[m-1]==0 for m in range(1,M+1,2))
    assert all(vals[m-1]==A[m] for m in range(2,M+1,2)), l[:3]
nm={int(l[1]):list(map(int,l[2:])) for l in out if l[0]=='Nmod'}
Nu=[crt([nm[q][m-1] for q in range(3)]) for m in range(1,M+1)]
assert all(Nu[m-1]==0 for m in range(1,M+1,2))
eqN=[m for m in range(2,M+1,2) if Nu[m-1]==N[m]]
assert len(eqN)==30
print('N for label u equals table N at all even m<=60: True')
pl=[list(map(int,l[2:])) for l in out if l[0]=='P']; assert len(pl)==384
Pk=[max(crt(r[3*(k-1):3*k]) for r in pl) for k in range(1,31)]
assert all(Pk[k-1]==P[2*k] for k in range(1,31))
print('P max over 384 starts equals table P_upper for all k<=30: True')
print('A_m for all 32 representatives equal table A_m, m<=60: True')
print('P60 =',Pk[-1])
