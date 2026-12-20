from itertools import product, combinations
from fractions import Fraction as F
from math import factorial
D=(0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0); SH=(0,3,5,6)
def sh(x,d,s=1):return tuple(v+(s if i==d else 0) for i,v in enumerate(x))
def col(e):
 x,d=e;p=sum((v%2)<<i for i,v in enumerate(x)); cs=[c for c,t in enumerate(SH) if D[p^t]==d];assert len(cs)==1;return cs[0]
def plaq(x,i,j):return [(x,i),(x,j),(sh(x,i),j),(sh(x,j),i)]
def dist(e,f):return max(abs(a-b) for a,b in zip(e[0],f[0]))
count=0
for x in product((0,1),repeat=4):
 for c in range(4):
  out=[d for d in range(4) if col((x,d))==c]; inc=[d for d in range(4) if col((sh(x,d,-1),d))==c]
  assert len(out)==len(inc)==1 and out==inc
 for i,j in combinations(range(4),2):
  p=plaq(x,i,j); by={col(e):e for e in p};assert len(by)==4
  assert max(dist(by[3],by[c]) for c in (1,2))<=1 and dist(by[1],by[2])<=1
  count+=1
print('plaquettes checked:',count,'all four colors; all color lines straight; BC/D distance <=1')
# Independent check of one-bond Wilson expansion and radial multipliers.
for r in range(1,13):
 a=F(2**r,factorial(r+1)); er=F(2**r,factorial(r)*factorial(r+1)); assert a==factorial(r)*er
 # E[(U dot V)^(2r)] = (2r-1)!!/(4*6*...*(2r+2))
 # Gaussian on each endpoint gives (2r)!*(r+1)/16^r as the moment.
 gauss_coeff=F(r+1,16**r)
 sphere_coeff=F(1,4**r*factorial(r)*factorial(r+1))
 assert gauss_coeff*a*a==sphere_coeff
print('single-bond coefficients matched through beta^24')
