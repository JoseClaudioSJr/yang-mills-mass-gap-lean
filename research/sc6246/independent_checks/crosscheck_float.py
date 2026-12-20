"""Non-certified floating-point cross-check of the closed forms used in sc6246.py.
Computes bad, B, J directly as truncated z-series from the walk counts A_m (m<=60)
and the tree counts T_m, and compares with the Ihara-Bass closed forms in r.
Usage: python3 -I crosscheck_float.py path/to/counts60.txt
"""
import sys, math
rows=[tuple(map(int,l.split())) for l in open(sys.argv[1]).read().splitlines()[1:]]
A={m:a for m,a,n,p in rows}; N={m:n for m,a,n,p in rows}
# closed walks of length m at the root of the 6-regular tree
d={0:1}; T={}
for m in range(1,61):
    nd={}
    for h,c in d.items():
        nd[h+1]=nd.get(h+1,0)+c*(6 if h==0 else 5)
        if h: nd[h-1]=nd.get(h-1,0)+c
    d=nd
    if m%2==0: T[m]=d[0]
beta=0.6246; K=0.05339; s=2e-5
# true slot weights p_i = 8/j_{1,i}^2 via the first zeros of J_1 (McMahon + Newton)
def J1(x):  # series is fine for x<40 in double precision? use recurrence-free integral instead
    n=2000; h=math.pi/n
    return sum(math.cos(t*0+(-x*math.sin(th))+th) for th in [ (k+0.5)*h for k in range(n)] for t in [0])*h/math.pi
def j1zero(k):
    b=(k+0.25)*math.pi; x=b-3/(8*b)
    for _ in range(30):
        f=J1(x); df=(J1(x+1e-6)-J1(x-1e-6))/2e-6; x-=f/df
    return x
p=[8/j1zero(k)**2 for k in range(1,40)]
rest=1-sum(p)
print('sum p (39 zeros)',sum(p),' missing mass',rest,' sum p^2',sum(q*q for q in p))
H=sum(q*math.exp(K*q) for q in p)+rest  # tail slots tiny: p e^{Kp}~p
G=sum(q*q*math.exp(2*K*q) for q in p)
z=beta/4*H*math.exp(s)
bad=2*sum((A[m]-T[m])*z**m for m in A)/H
B=2*sum(m*(A[m]-T[m])*z**m for m in A)/H
J=2*sum((m-1)*A[m]*z**m for m in A)/H
thr=(1-math.exp(-K*p[0]))/p[0]
print('H',H,'G',G,'6z',6*z)
print('bad (z-series, m<=60)',bad,' exact threshold',thr)
print('B',B,'J',J,'lambda=GJ/H',G*J/H)
r=(1-math.sqrt(1-20*z*z))/(10*z)
C=2*sum(m*N[m]*r**m for m in N); h=(1+5*r*r)/(1-5*r*r)
Q=C+h*C*(G/H)*B/(1-G*J/H)
print('r',r,'C',C,'Ffull',h*C,'Q (truncated, true p)',Q)
