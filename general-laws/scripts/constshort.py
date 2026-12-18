# item 2: A=x^l, B with at least two letters other than x, l=2..6. exact fractions.
from fractions import Fraction as F
P={2:F(1,3),3:F(3464,10000),4:F(3635,10000),5:F(3777,10000),6:F(3895,10000)}
# P_l >= C/(1+C), C^l = (l-1)^(l-1)/l^l : check  (P/(1-P))^l >= (l-1)^(l-1)/l^l
for l,p in P.items(): assert (p/(1-p))**l>=F((l-1)**(l-1),l**l)
Rr={3:F(112,100),4:F(105,100),5:F(102,100),6:F(101,100)}
for l in (3,4,5,6):
    p=P[l]; r=Rr[l]; pi=p**l; assert 1-r+2*pi*r**l<=0,(l,float(1-r+2*pi*r**l)); rho=p*r; S=rho**l
    b1={3:F(1,4),4:F(4,27),5:F(1,3),6:F(1,3)}[l]; b=b1*r**(l-1); Y=S*(1+2*b)+2*rho**(l+1)/(1-rho); M=1/(1-Y); assert (1+rho)*b*M<1
    v=[1-((1+rho)*b+rho)*M,1-((1+rho)*b+rho**2+rho*b)*M,1-((1+rho)*b+S+b)*M]; print(l,'r',float(r),'rho %.4f beta %.4f Y %.4f M %.4f'%tuple(map(float,(rho,b,Y,M))),'lower bounds 1/G, R/G, J\'/G:',[round(float(x),4) for x in v]); assert min(v)>0
