"""Exact rational checks for SU(2) single-link transport on |h|<=9369/2500.
Python standard library only. No numerical Bessel evaluation.
"""
from fractions import Fraction as F
from math import factorial
from itertools import combinations

N=2000
K=15
M=16
ZMAX=(6*F(6246,10000))**2/4
T=F(501,2000)  # 0.2505
LIMIT=4*T*T
assert ZMAX == (6*F(6246,10000))**2/4

def f_bounds(z,n):
    # F_n(z) = sum_{k>=0} z^k/(k! (n+k+1)!).
    term=F(1,factorial(n+1)); s=term
    for k in range(1,K+1):
        term*=z/(k*(n+k+1))
        s+=term
    nxt=term*z/((K+1)*(n+K+2))
    # Subsequent term ratios <= 1/2 for 0 <= z <= ZMAX.
    return s,s+2*nxt

# For n>=16, F_n <= 2/(n+1)! by geometric domination
# (term ratio <= z/(n+2) <= ZMAX/(M+2)). F_0>=1, F_1<=F_0,
# F_{n+1}<=F_n, hence |R_n'|<=F_n. Then both tails are
# bounded by sum 25*n*z^(n-1)/(n!)^2 (very conservative),
# consecutive ratios z/(n*(n+1)) < 1/2.
assert ZMAX/(M+2)<F(1,2) and ZMAX/(M*(M+1))<F(1,2)
assert ZMAX/((K+2)*(K+3))<F(1,2)
tail=2*25*M*ZMAX**(M-1)/factorial(M)**2
assert tail < F(1,10**12)

# To keep exact rational arithmetic fast, round each summand UP onto
# the 10^-15 grid, after exact interval evaluation.
S=10**15

def ceil_scaled(x):
    return (x.numerator*S+x.denominator-1)//x.denominator

mx=[0,0]; arg=[0,0]
left=[f_bounds(F(0),n) for n in range(M+1)]
for i in range(N):
    a=ZMAX*i/N; b=ZMAX*(i+1)/N
    right=[f_bounds(b,n) for n in range(M+1)]
    L=[v[0] for v in left]; U=[v[1] for v in right]
    sx=sz=ceil_scaled(tail)
    for n in range(1,M):
        rl=L[n]/U[0]; rh=U[n]/L[0]
        dl=L[n+1]/U[0]-U[n]*U[1]/L[0]**2
        dh=U[n+1]/L[0]-L[n]*L[1]/U[0]**2
        corners=(a*dl,b*dl,a*dh,b*dh)
        wl=n*rl+2*min(corners); wh=n*rh+2*max(corners)
        w=max(abs(wl),abs(wh))
        fac=(n+1)**2*b**(n-1)
        sx+=ceil_scaled(fac*(n+2)*rh**2/12)
        sz+=ceil_scaled(fac*w*w/(4*n))
    for j,val in enumerate((sx,sz)):
        assert F(val,S)<=LIMIT,(i,j,F(val,S))
        if val>mx[j]: mx[j]=val; arg[j]=i
    left=right
print('Qx <=', F(mx[0],S),float(F(mx[0],S)), 'interval',arg[0])
print('Qz <=', F(mx[1],S),float(F(mx[1],S)), 'interval',arg[1])
print('transport T =', T, 'verified on z in [0,', ZMAX, ']' )


q=6*T*F(6246,10000)
assert q < 1
print("fiber row at beta=6246/10000:",q,float(q))
