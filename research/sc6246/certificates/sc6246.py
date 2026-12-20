"""SC6246-R1: rational certificate, conditional on slot-loop representation and core-count identity.
Count.cpp and counts.txt supply new integer counts. All tests use exact Fraction.
"""
from fractions import Fraction as F
from pathlib import Path
from math import factorial
import sys
fallback = "--fallback" in sys.argv
def load(countfile,momentfile):
    rows=[tuple(map(int,l.split())) for l in Path(__file__).with_name(countfile).read_text().splitlines()[1:]]
    M=rows[-1][0]; assert [v[0] for v in rows]==list(range(2,M+1,2))
    A=[a for m,a,n,p0 in rows]
    moments=[list(map(int,l.split())) for l in Path(__file__).with_name(momentfile).read_text().splitlines()]
    assert {(v[0],v[1]) for v in moments}=={(i,j) for i in range(16) for j in (1,2)}
    assert all(v[2:]==A for v in moments)
    polys=[[1],[0,1],[-6,0,1]]
    for m in range(3,M+1):
        poly=[0]+polys[-1]
        for i,c in enumerate(polys[-2]):poly[i]-=5*c
        polys.append(poly)
    Am={0:1,**dict(zip(range(2,M+1,2),A))}
    Hn={m:sum(c*Am.get(i,0) for i,c in enumerate(polys[m])) for m in range(2,M+1,2)}
    assert min(Hn.values())>=0
    return rows,Hn,{m:n for m,a,n,p0 in rows}
old,H_old,N_old=load('counts28.txt','moments28.txt')
mid,Hmid,Nmid=load('counts44.txt','moments44.txt')
new,Hn,N=load('counts60.txt','moments60.txt')
assert mid[-1][0]==44
assert new[:22]==mid
assert all(Hn[m]==v for m,v in Hmid.items())
assert all(N[m]==v for m,v in Nmid.items())
assert old[-1][0]==28 and new[-1][0]==60
assert all(Hn[m]>=v for m,v in H_old.items())
assert all(N[m]>=v for m,v in N_old.items())
Hn.update(H_old); N.update(N_old)
M=60; P=new[-1][3]
t=F(6243 if fallback else 6246,40000); p=F(109,200); K=F(5298 if fallback else 5339,100000)
k=F(1,100000); s=2*k

def expup(x):
    term=out=F(1)
    for j in range(1,16):
        term*=x/j;out+=term
    assert 0<=x<17
    return out+term*x/16/(1-x/17)
# Exact power sums of the slot weights, via Newton identities.
el=[F(2**n,factorial(n)*factorial(n+1)) for n in range(13)]
ps=[F(0)]
for n in range(1,13):
    ps.append(sum((-1)**(j-1)*el[j]*ps[n-j] for j in range(1,n))+(-1)**(n-1)*n*el[n])
assert ps[1:4]==[1,F(1,3),F(1,6)]
assert ps[8]<p**8
# Sum p_i^a exp(x p_i), truncate at degree 12-a; positive tail.
def moment_exp_up(a,x):
    n=12-a
    val=sum(ps[a+j]*x**j/factorial(j) for j in range(n+1))
    nxt=ps[12]*p*x**(n+1)/factorial(n+1)
    assert x*p/(n+2)<1
    return val+nxt/(1-x*p/(n+2))
E=expup(K*p); H=moment_exp_up(1,K); G=moment_exp_up(2,2*K)
print('p upper',float(p),'H upper',float(H),'G upper',float(G))
z=t*H*expup(s); u=(6*z)**2
assert u<1
lo=0;hi=2000000
assert F(hi,10**7)>=z*(1+5*F(hi,10**7)**2)
while hi-lo>1:
    mid=(hi+lo)//2;r=F(mid,10**7)
    if r>=z*(1+5*r*r):hi=mid
    else:lo=mid
r=F(hi,10**7);u=25*r*r
assert u<1
f=(1+5*r*r)/(1-r*r); fp=12*r*r/(1-r*r)**2
h=(1+5*r*r)/(1-5*r*r)
# H_m(v,v) <= 36 P_60 * 5^(m-1-60) for even m >=62.
tail=180*P*r**(M+2)
S=sum(n*r**m for m,n in Hn.items())+tail/(1-u)
S1=sum(m*n*r**m for m,n in Hn.items())+tail*((M+2)/(1-u)+2*u/(1-u)**2)
bad=2*f*S/H
B=2*h*(fp*S+f*S1)/H
J=2*(h*fp*(1+S)+f*(h*S1-S)-(f-1))/H
threshold=K-K*K*p/2+K**3*p**2/6-K**4*p**3/24
a=E*E/3 if fallback else G/H
lam=a*J; source=B
assert bad<threshold,(float(bad),float(threshold))
assert lam<1
C=2*sum(m*n*r**m for m,n in N.items())+24*P*r**M*(M*u/(1-u)+2*u/(1-u)**2)
Ffull=C*(1+5*r*r)/(1-5*r*r)
Q=C+Ffull*a*source/(1-lam)
assert Q<F(999,1000),(float(Q),)
for name,v in [('beta',4*t),('kappa',k),('K',K),('6z',6*z),('negative/p',bad),('threshold/p',threshold),('weighted cavity row',lam),('cavity source B',source),('r upper',r),('direct marginal row',C),('full length marked moment',Ffull),('indirect marginal row',Q-C),('marginal total Q',Q)]:print(name, float(v))
# Periodic comparison, conditional on geometry and earlier single-link transport.
T=F(501,2000); beta=4*t; q=6*beta*T; e=1/(1-k)
assert q*e<1
CD=100000; CBC=4000000; QD=F(999,1000)
source_boundary=6*F(22,7)*beta*e**2
assert QD*CD+source_boundary<CD
assert q*e*(CBC+2*CD)<CBC
assert CD/e>1 and CBC/e>2
pref=16*6*beta*2*(2*CD+2*CBC)
L=2**28; R=L//4
assert L>16/k
block=1/k; assert block.denominator==1
block=int(block)
assert R >= 4*block  # controls dyadic L intervals, see README
# Bernoulli: (1+k)^block >= 2.
bound=16*pref*L**4/F(2**((R-2)//block))
assert bound<F(8,1000)
for name,v in [('BC q',q),('weighted BC RHS',q*e*(CBC+2*CD)),('CD',CD),('CBC',CBC),('prefactor',pref),('L',L),('uniform periodic bound',bound)]:print(name,float(v))
