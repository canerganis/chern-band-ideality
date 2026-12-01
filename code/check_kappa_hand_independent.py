from sympy import *
A,t,M,L,x,tau=symbols('A t M L x tau')
# paper (appK:33): A j_k = rho_k - A^2 sigma_k t L3
r0=Rational(1,240)*(69+20*t+7*t**2+10*t**3-6*t**4); r1=-Rational(1,30)*(22-3*t-2*t**2+3*t**3); r2=Rational(1,30)*(32+7*t-2*t**2+3*t**3)
Ah=(1+t)/2; s0=-2*(Ah-1)**2; s1=-4*(Ah-1); s2=4*(Ah-1)
Aj=[r-Ah**2*s*t*M for r,s in [(r0,s0),(r1,s1),(r2,s2)]]
def A2D(cA): return expand(4*Aj[2]*(Aj[0]-cA)-Aj[1]**2)
mu=2*Ah**2*(Ah-1)*t*M
cI=Rational(31,96)*Ah; cII=Rational(31,192)
# check (2.1) forms
D0I=-t*(1+t)*(497-1258*t+421*t**2+236*t**3-168*t**4+72*t**5)/7200
D1I=(-25+227*t+12*t**2-32*t**3+48*t**4)/120
D0II=t*(4463+1846*t+527*t**2-192*t**3-68*t**4+96*t**5-72*t**6)/7200
D1II=(-25+72*t+12*t**2-32*t**3+48*t**4)/120
print('2.1 I ',simplify(A2D(cI)-(D0I+D1I*mu-4*t*mu**2))==0)
print('2.1 II',simplify(A2D(cII)-(D0II+D1II*mu-4*t*mu**2))==0)
# closed form vs (appK:33): substitute L = 1 - t/3 + t^2/5 - t^3 M
j=[((20*A**4-24*A**3+9*A**2-2*A+2)/(12*A)-2*A*(A-1)**2*L)/(2*A-1)**2,
   (2*(4*A**3-7*A**2+3*A-1)/(3*A)-4*A*(A-1)*L)/(2*A-1)**2,
   (2*(3*A**2-2*A+1)/(3*A)+4*A*(A-1)*L)/(2*A-1)**2]
sub={A:Ah,L:1-t/3+t**2/5-t**3*M}
print('closed=33',[simplify(Ah*jj.subs(sub)-a)==0 for jj,a in zip(j,Aj)])
# (2.2), case II, A>=1
nu=2*A**2*(A-1)*L; tt=2*A-1
lhs=expand(simplify(A**2*tt**4*(4*j[2]*(j[0]-Rational(31,192)/A)-j[1]**2)))
g0=224*A**5+112*A**4-538*A**3+457*A**2-220*A+31; g1=160*A**3-80*A**2-94*A-1
print('2.2',simplify(lhs-(tt*g0/72+tt*g1/24*nu-4*tt*nu**2))==0)
H=expand((g0/72+g1/24*nu-4*nu**2).subs(L,Rational(4,5)).subs(A,1+x)*1800)
print('1800H',Poly(H,x).all_coeffs()[::-1]); print('g0(1+x)',Poly(expand(g0.subs(A,1+x)),x).all_coeffs()[::-1])
# case I bound: D0+D1*mu_hi
mh=tau*(1+tau)*(1-tau)/28
P=expand(simplify((D0I+D1I*(-mh)*0+D1I*mh).subs(t,-tau)*50400/(tau*(1-tau))))
print('P',Poly(P,tau).all_coeffs()[::-1])
