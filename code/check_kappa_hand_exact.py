# Exact sympy checks of every algebraic claim in kappa_hand_proof.md
import sympy as sp
R=sp.Rational
t,A,M,L,mu,nu,x,tau=sp.symbols('t A M L mu nu x tau')
ok=lambda c,msg: print(('OK   ' if c else 'FAIL ')+msg) or (c or exit(1))
At=(1+t)/2
# closed form (Lemma appK:closed), as functions of A and L
j0=((20*A**4-24*A**3+9*A**2-2*A+2)/(12*A)-2*A*(A-1)**2*L)/(2*A-1)**2
j1=(2*(4*A**3-7*A**2+3*A-1)/(3*A)-4*A*(A-1)*L)/(2*A-1)**2
j2=(2*(3*A**2-2*A+1)/(3*A)+4*A*(A-1)*L)/(2*A-1)**2
# eq (33) data
rho0=R(1,240)*(69+20*t+7*t**2+10*t**3-6*t**4); rho1=-R(1,30)*(22-3*t-2*t**2+3*t**3); rho2=R(1,30)*(32+7*t-2*t**2+3*t**3)
Lsub=1-t/3+t**2/5-t**3*M
# (33) from closed form
for jk,rk,sk in [(j0,rho0,-2*(At-1)**2),(j1,rho1,-4*(At-1)),(j2,rho2,4*(At-1))]:
    e=sp.simplify((A*jk).subs(L,Lsub).subs(A,At)-(rk-At**2*sk*t*M))
    ok(e==0,'eq (33) consistent with closed form')
mu_def=2*At**2*(At-1)*t*M
B=25+227*tau-12*tau**2-32*tau**3-48*tau**4
for name,c in [('I',R(31,96)),('II',R(31,192)/A)]:
    Delta=4*j2*(j0-c)-j1**2
    lhs=sp.simplify((A**2*Delta).subs(L,Lsub).subs(A,At))
    a0=sp.expand(rho0-(c*A).subs(A,At))
    D0=sp.expand(4*rho2*a0-rho1**2); D1=sp.expand(4*(At-1)*rho2-8*a0-4*rho1)
    ok(sp.simplify(lhs-(D0+D1*mu_def-4*t*mu_def**2))==0, f'case {name}: A^2 Delta = D0 + D1 mu - 4 t mu^2')
    if name=='I':
        ok(sp.expand(960*a0-(121-75*t+28*t**2+40*t**3-24*t**4))==0,'I: 960(rho0-cA)')
        C=497-1258*t+421*t**2+236*t**3-168*t**4+72*t**5
        ok(sp.expand(7200*D0+t*(1+t)*C)==0,'I: 7200 D0 = -t(1+t)C(t)')
        ok(sp.expand(120*D1-(48*t**4-32*t**3+12*t**2+227*t-25))==0,'I: 120 D1')
        ok(sp.expand(120*D1.subs(t,-tau)+B)==0,'I: 120 D1 = -B(tau)')
        Ct=sp.expand(C.subs(t,-tau)); ok(sp.expand(Ct-(497+1258*tau+421*tau**2-236*tau**3-168*tau**4-72*tau**5))==0,'I: C(-tau)')
        ok(sp.expand(mu_def.subs(t,-tau)-(1-tau)**2*(1+tau)*tau*M/4)==0,'I: mu in tau')
        P=sp.expand(7*Ct-15*(1+tau)*B)
        ok(sp.expand(P-(3104+5026*tau-278*tau**2-992*tau**3+24*tau**4+216*tau**5))==0,'I: P(tau)')
        # chain: D0 + D1*mu_hi = tau(1-tau)P/50400 with mu_hi=(1-tau)(1+tau)tau/28
        muh=(1-tau)*(1+tau)*tau/28
        ok(sp.expand(D0.subs(t,-tau)+D1.subs(t,-tau)*muh - tau*(1-tau)*P/50400)==0,'I: D0+D1 mu_hi = tau(1-tau)P/50400')
        # positivity: B >= 25+135 tau, P >= 3104+3756 tau on [0,1]: check differences are >=0 via structure
        ok(sp.expand(B-(25+135*tau)-(92*tau-12*tau**2-32*tau**3-48*tau**4))==0,'I: B grouping identity')
        ok(sp.expand(P-(3104+3756*tau)-(1270*tau-278*tau**2-992*tau**3+24*tau**4+216*tau**5))==0,'I: P grouping identity')
        for poly,nm in [(B,'B'),(C.subs(t,-tau),'C'),(P,'P')]:
            n=sp.Poly(poly,tau).count_roots(0,1); ok(n==0 and poly.subs(tau,R(1,2))>0, f'I: {nm}>0 on [0,1] (Sturm count {n})')
    else:
        ok(sp.expand(960*a0-(121+80*t+28*t**2+40*t**3-24*t**4))==0,'II: 960(rho0-cA)')
        C2=4463+1846*t+527*t**2-192*t**3-68*t**4+96*t**5-72*t**6
        ok(sp.expand(7200*D0-t*C2)==0,'II: 7200 D0 = t C2(t)')
        D1p=48*t**4-32*t**3+12*t**2+72*t-25
        ok(sp.expand(120*D1-D1p)==0,'II: 120 D1')
        ok(sp.expand(mu_def+t*(1+t)**2*(1-t)*M/4)==0,'II: mu = -t(1+t)^2(1-t)M/4')
        const=R(4463,7200)-R(107,840)-R(4,49); print('   II small-t margin constant =',const, float(const)); ok(const>0,'II: 4463/7200-107/840-4/49>0')
        ok(sp.Poly(sp.cancel((C2-4463)/t),t).count_roots(0,1)==0 and (C2-4463).subs(t,R(1,2))>0,'II: C2>4463 on (0,1] (Sturm)')
        ok(sp.Poly(D1p-107,t).count_roots(0,1)==0 and sp.Poly(D1p+57,t).count_roots(0,1)==0,'II: -57<120D1<107 on [0,1]')
        ok(sp.maximum(D1p,t,sp.Interval(0,1))<=107 and sp.minimum(D1p,t,sp.Interval(0,1))>=-57,'II: D1p range')
        # The case-II t>=1 form
        q0=(20*A**4-24*A**3+9*A**2-2*A+2)/12; q1=R(2,3)*(4*A**3-7*A**2+3*A-1); q2=R(2,3)*(3*A**2-2*A+1)
        ok(sp.simplify(A*(2*A-1)**2*j0-(q0-(A-1)*2*A**2*(A-1)*L))==0 and sp.simplify(A*(2*A-1)**2*j1-(q1-2*2*A**2*(A-1)*L))==0 and sp.simplify(A*(2*A-1)**2*j2-(q2+2*2*A**2*(A-1)*L))==0,'II: A t^2 j_k = q_k + (-(A-1),-2,2) nu')
        qp=q0-R(31,192)*(2*A-1)**2
        ok(sp.expand(192*qp-(320*A**4-384*A**3+20*A**2+92*A+1))==0,'II: 192(q0-31t^2/192)')
        G0=sp.expand(4*q2*qp-q1**2); G1=sp.expand(8*qp-4*(A-1)*q2+4*q1)
        nud=2*A**2*(A-1)*L
        ok(sp.simplify(A**2*(2*A-1)**4*Delta-(G0+G1*nud-4*(2*A-1)*nud**2))==0,'II: A^2 t^4 Delta = G0+G1 nu-4 t nu^2')
        g0=(224*A**5+112*A**4-538*A**3+457*A**2-220*A+31); g1=(160*A**3-80*A**2-94*A-1)
        ok(sp.expand(72*G0-(2*A-1)*g0)==0 and sp.expand(24*G1-(2*A-1)*g1)==0,'II: G0,G1 factorisations')
        ok(sp.expand(72*G0-((3*A**2-2*A+1)*(320*A**4-384*A**3+20*A**2+92*A+1)-32*(4*A**3-7*A**2+3*A-1)**2))==0,'II: 72 G0 hand form')
        ok(sp.expand(24*G1-((320*A**4-384*A**3+20*A**2+92*A+1)-64*(A-1)*(3*A**2-2*A+1)+64*(4*A**3-7*A**2+3*A-1)))==0,'II: 24 G1 hand form')
        g0x=sp.expand(g0.subs(A,1+x)); ok(g0x==sp.expand(66+648*x+1755*x**2+2150*x**3+1232*x**4+224*x**5),'II: g0(1+x) coefficients')
        g1x=sp.expand(g1.subs(A,1+x)); ok(g1x==sp.expand(-15+226*x+400*x**2+160*x**3),'II: g1(1+x)')
        nh=R(8,5)*A**2*(A-1)
        H=sp.expand(g0/72+g1/24*nh-4*nh**2)
        Hx=sp.expand(H.subs(A,1+x)*1800)
        print('   1800*H(1+x) =',Hx)
        ok(all(cf>0 for cf in sp.Poly(Hx,x).all_coeffs()),'II: H(1+x) has positive coefficients')
        ok(sp.expand((G0+G1*nh-4*(2*A-1)*nh**2)-(2*A-1)*H)==0,'II: G0+G1 nu_hi-4t nu_hi^2 = t H')
# value at A=1/2
Phi=R(23,40)-R(22,15)**2/(4*R(32,15)); ok(2*Phi==R(31,48),'kappa(1/2)=31/48')
ok(4*R(32,15)*(R(23,40)-R(31,96))==R(22,15)**2,'Delta(1/2)=0')
ok(sp.pi<R(16,5) and sp.pi/4<R(4,5),'pi<16/5')

# ---- Block 2: formulas retyped from the text of kappa_hand_proof.md ----
S=sp.sympify
def cl(lst,v): return sum(S(c)*v**i for i,c in enumerate(lst))
p1=S('22-3*t-2*t**2+3*t**3'); p2=S('32+7*t-2*t**2+3*t**3')
aI=S('121-75*t+28*t**2+40*t**3-24*t**4'); aII=S('121+80*t+28*t**2+40*t**3-24*t**4')
ok(sp.expand(960*(rho0-R(31,96)*At)-aI)==0 and sp.expand(960*(rho0-R(31,192))-aII)==0,'md: alpha_I, alpha_II')
ok(sp.expand(-30*rho1-p1)==0 and sp.expand(30*rho2-p2)==0,'md: p1,p2')
ok(sp.expand(p2*aI-cl([3872,-1553,129,1989,-769,-164,168,-72],t))==0,'md table p2 aI')
ok(sp.expand(p2*aII-cl([3872,3407,1214,1679,-304,-164,168,-72],t))==0,'md table p2 aII')
ok(sp.expand(p2*aII-p2*aI-155*t*p2)==0,'md cross check 155 t p2')
ok(sp.expand(8*p1**2-cl([3872,-1056,-632,1152,-112,-96,72],t))==0,'md table 8p1^2')
ok(sp.expand(8*(t-1)*p2-cl([-256,200,72,-40,24],t))==0 and sp.expand(16*p1-cl([352,-48,-32,48],t))==0,'md table 8(t-1)p2, 16p1')
Cm=S('497-1258*t+421*t**2+236*t**3-168*t**4+72*t**5'); C2m=S('4463+1846*t+527*t**2-192*t**3-68*t**4+96*t**5-72*t**6')
ok(sp.expand(p2*aI-8*p1**2+t*(1+t)*Cm)==0,'md 7200 D0^I')
ok(sp.expand(p2*aII-8*p1**2-t*C2m)==0,'md 7200 D0^II')
ok(sp.expand(8*(t-1)*p2-aI+16*p1-S('-25+227*t+12*t**2-32*t**3+48*t**4'))==0,'md 120 D1^I')
ok(sp.expand(8*(t-1)*p2-aII+16*p1-S('-25+72*t+12*t**2-32*t**3+48*t**4'))==0,'md 120 D1^II')
# D0, D1 of (2.1) agree with these
for c,a,nm in [(R(31,96)*At,aI,'I'),(R(31,192),aII,'II')]:
    D0=4*rho2*a/960-rho1**2; D1=4*(At-1)*rho2-8*a/960-4*rho1
    ok(sp.expand(7200*D0-(p2*a-8*p1**2))==0 and sp.expand(120*D1-(8*(t-1)*p2-a+16*p1))==0,'md: 7200D0,120D1 formulas '+nm)
be=S('320*A**4-384*A**3+20*A**2+92*A+1')
ok(sp.expand((3*A**2-2*A+1)*be-cl([1,90,-161,-148,1148,-1792,960],A))==0,'md table q2 beta')
ok(sp.expand(32*(4*A**3-7*A**2+3*A-1)**2-cl([32,-192,736,-1600,2336,-1792,512],A))==0,'md table 32q1^2')
ok(sp.expand((3*A**2-2*A+1)*be-32*(4*A**3-7*A**2+3*A-1)**2-cl([-31,282,-897,1452,-1188,0,448],A))==0,'md table 72G0')
ok(sp.expand(64*(A-1)*(3*A**2-2*A+1)-cl([-64,192,-320,192],A))==0 and sp.expand(64*(4*A**3-7*A**2+3*A-1)-cl([-64,192,-448,256],A))==0,'md table 64 rows')
ok(sp.expand(be-64*(A-1)*(3*A**2-2*A+1)+64*(4*A**3-7*A**2+3*A-1)-cl([1,92,-108,-320,320],A))==0,'md table 24G1')
g0m=S('224*A**5+112*A**4-538*A**3+457*A**2-220*A+31'); g1m=S('160*A**3-80*A**2-94*A-1')
ok(sp.expand((2*A-1)*g0m-cl([-31,282,-897,1452,-1188,0,448],A))==0 and sp.expand((2*A-1)*g1m-cl([1,92,-108,-320,320],A))==0,'md g0,g1 factorisation')
g0xm=S('66+648*x+1755*x**2+2150*x**3+1232*x**4+224*x**5'); g1xm=S('-15+226*x+400*x**2+160*x**3')
ok(sp.expand(g0m.subs(A,1+x)-g0xm)==0 and sp.expand(g1m.subs(A,1+x)-g1xm)==0,'md Taylor shifts')
Bm=S('25+227*tau-12*tau**2-32*tau**3-48*tau**4')
ok(sp.expand(S('-25+227*t+12*t**2-32*t**3+48*t**4').subs(t,-tau)+Bm)==0,'md 120 D1^I = -B(tau)')
ok(sp.expand(Cm.subs(t,-tau)-S('497+1258*tau+421*tau**2-236*tau**3-168*tau**4-72*tau**5'))==0,'md C(-tau)')
ok(sp.expand(7*Cm.subs(t,-tau)-S('3479+8806*tau+2947*tau**2-1652*tau**3-1176*tau**4-504*tau**5'))==0,'md 7C(-tau)')
ok(sp.expand(15*(1+tau)*Bm-S('375+3780*tau+3225*tau**2-660*tau**3-1200*tau**4-720*tau**5'))==0,'md 15(1+tau)B')
Pm=S('3104+5026*tau-278*tau**2-992*tau**3+24*tau**4+216*tau**5')
ok(sp.expand(7*Cm.subs(t,-tau)-15*(1+tau)*Bm-Pm)==0 and Pm.subs(tau,1)==7100,'md P and P(1)=7100')
ok(sp.expand(Cm.subs(t,-tau)*tau*(1-tau)/7200-tau*(1-tau)*(1+tau)*Bm/3360-tau*(1-tau)*Pm/50400)==0,'md case I chain equality')
ok(sp.expand(At**2*(At-1)*2*t*M-(tau*(1+tau)*(1-tau)**2*M/4).subs(tau,-t))==0,'md mu (case I form)')
ok(R(4463,7200)-R(107,840)-R(4,49)==R(144947,352800) and R(4463,7200)>R(619,1000) and R(107,840)<R(128,1000) and R(4,49)<R(82,1000),'md case II small t constants')
ok(sp.maximum((1+t)**2*(1-t),t,sp.Interval(0,1))<=4,'md (1+t)^2(1-t)<=4')
x6=sp.expand(x*(1+x)**2*g1xm); ok(x6==S('-15*x+196*x**2+837*x**3+1186*x**4+720*x**5+160*x**6'),'md x(1+x)^2 g1')
ok(sp.expand(25*g0xm-cl([1650,16200,43875,53750,30800,5600],x))==0,'md 25 g0x')
ok(sp.expand(120*x6-cl([0,-1800,23520,100440,142320,86400,19200],x))==0,'md 120 x(1+x)^2 g1x')
ok(sp.expand(18432*x**2*(1+x)**4-cl([0,0,18432,73728,110592,73728,18432],x))==0,'md 18432 x^2(1+x)^4')
Hm=S('1650+14400*x+48963*x**2+80462*x**3+62528*x**4+18272*x**5+768*x**6')
ok(sp.expand(25*g0xm+120*x6-18432*x**2*(1+x)**4-Hm)==0,'md 1800 H')
nhx=R(8,5)*x*(1+x)**2; ok(sp.expand(1800*(g0xm/72+g1xm/24*nhx-4*nhx**2)-Hm)==0,'md 1800H = 1800 f(nu_hi)')
lam=sp.symbols('lam'); fl=sp.expand(g0m/72+g1m/24*2*lam*A**2*(A-1)-4*(2*lam*A**2*(A-1))**2)
ok(sp.expand(fl.coeff(A,6)-lam*(R(40,3)-16*lam))==0 and fl.coeff(A,6).subs(lam,R(4,5))==R(32,75),'md leading term lambda(40/3-16 lambda), 32/75')
ok(R(13,15)>R(5,6),'md 13/15 > 5/6')
ok(R(121,480)==R(484,225)*R(15,128) and R(23,40)-R(121,480)==R(31,96),'md value at 1/2')
print('ALL EXACT CHECKS PASSED')
