import math
# Section 8: impure slides with a shift-one cross overlap, l>=7, exact fractions
from fractions import Fraction as F
# pi bound: max(2^-l, (l-2)^(l-2)/l^l, m=1 term); l*pi <= 7/128 for l>=7
for l in range(7,200):
    p=max(F(1,2**l),F((l-2)**(l-2),l**l),F(1,2)*F((l-1)**(l-1),l**l)*F((l-2)**(l-2),(l-1)**(l-1)))
    assert l*p<=F(7,128) and p<=F(1,128) and (l-1)*p<=F(6,128)
c=F(23,10)/128
def ub(k):  # r^n <= exp(2.3 n pi) <= exp(x), x = 2.3 k/128; exp(x) <= sum_{j<=5} x^j/j! + x^6 for 0<=x<=1
    x=c*k; return sum(x**j/math.factorial(j) for j in range(6))+x**6
r1,r2,r3,rl1,rl=1+c,ub(2),ub(3),ub(6),ub(7)
assert 1-r1+2*F(1,128)*rl<=0   # exact: 1-r+2 pi r^l = pi(-2.3+2 r^l) <= 0 since r^l<=1.15
assert rl<=F(115,100)
t=F(1,2); X3=F(1,3); X4=F(1,4)
a_alt=F(1,4)*r2/(1-F(1,4)*r2); a_non=max(F(4,27)*r3*(1+rl1/3),F(27,256)*F(4,3)*rl1,F(4,27)*rl1)
print('r^2,r^3,r^(l-1) <=',[round(float(x),4) for x in (r2,r3,rl1)],'a alt',float(a_alt),'a nonalt',float(a_non))
def sums(a,b,u,v):
    m=2*u*v/(u+v) if u+v else 0; return [u+v+2*a*b,a+b+2*a*b+m,a+b+a*b+u*v+max(a,b)]
# d1=2 (Y alternates): u=0, v <= t r (1+r^(l-2) X), X<=1/3; at most one word alternates
v=t*r1+t*rl1*X3; print('d1=2, u=0, v<=%.4f'%v, [round(float(x),3) for x in sums(a_alt,a_non,0,v)]); assert max(sums(a_alt,a_non,0,v))<1
# d1>=3, d>=4 or u=0: v <= t r + t r^(l-1) /4, u <= a_non (common words begin with y and end with T, not constant), neither alternates
v=t*r1+t*rl1*X4; print('d>=4, v<=%.4f u<=%.4f'%(v,a_non), [round(float(x),3) for x in sums(a_non,a_non,a_non,v)]); assert max(sums(a_non,a_non,a_non,v))<1
# d=3: period 3, Pi<=1/8
Pi=F(1,8); den=1-Pi*r3; irr=rl1*Pi**2
v=t*r1/den+irr; u=F(1,4)*r2/den+irr; a=Pi*r3/den+irr
print('d=3 v,u,a <=',[round(float(x),4) for x in (v,u,a)], [round(float(x),3) for x in sums(a,a,u,v)]); assert max(sums(a,a,u,v))<1
