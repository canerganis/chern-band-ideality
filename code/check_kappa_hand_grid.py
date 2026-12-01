# Dense numerical sampling (60-digit mpmath) of kappa(A) and of each intermediate bound in kappa_hand_proof.md
import mpmath as mp
mp.mp.dps=60
def L(t):
    if t>0: return mp.atan(mp.sqrt(t))/mp.sqrt(t)
    if t<0: return mp.atanh(mp.sqrt(-t))/mp.sqrt(-t)
    return mp.mpf(1)
def L3(t):
    if abs(t)<mp.mpf('1e-6'): return mp.quad(lambda s:s**6/(1+t*s**2),[0,1])
    return (1-t/3+t**2/5-L(t))/t**3
def js(A):
    t=2*A-1; l=L(t)
    j0=((20*A**4-24*A**3+9*A**2-2*A+2)/(12*A)-2*A*(A-1)**2*l)/t**2
    j1=(2*(4*A**3-7*A**2+3*A-1)/(3*A)-4*A*(A-1)*l)/t**2
    j2=(2*(3*A**2-2*A+1)/(3*A)+4*A*(A-1)*l)/t**2
    return j0,j1,j2
def js33(A):  # eq (33) form, safe near t=0
    t=2*A-1; m=L3(t)
    r0=(69+20*t+7*t**2+10*t**3-6*t**4)/240; r1=-(22-3*t-2*t**2+3*t**3)/30; r2=(32+7*t-2*t**2+3*t**3)/30
    s0=-2*(A-1)**2; s1=-4*(A-1); s2=4*(A-1)
    return [(r-A**2*s*t*m)/A for r,s in ((r0,s0),(r1,s1),(r2,s2))]
target=mp.mpf(31)/48
pts=[]
# A in (0,1/2): fine grid in tau=1-2A on log and linear scales
for k in range(1,4001): pts.append(mp.mpf(k)/8001)                    # (0,1/2) linear
for e in range(1,200): pts.append(mp.mpf(10)**(-mp.mpf(e)/10))           # near 0
for e in range(30,400): pts.append(mp.mpf(1)/2-mp.mpf(10)**(-mp.mpf(e)/20)); pts.append(mp.mpf(1)/2+mp.mpf(10)**(-mp.mpf(e)/20))
for k in range(1,4001): pts.append(mp.mpf(1)/2+mp.mpf(k)/4000)          # (1/2,3/2]
for e in range(0,400): pts.append(mp.mpf(10)**(mp.mpf(e)/50))           # 1..1e8
worst=None; fails=0
for A in pts:
    if A==mp.mpf(1)/2: continue
    t=2*A-1
    j0,j1,j2=js33(A) if abs(t)<mp.mpf('0.05') else js(A)
    assert j2>0
    kap=max(2,4*A)*(j0-j1**2/(4*j2))
    if not kap>target: fails+=1; print('FAIL kappa',A,kap)
    rel=(kap-target)
    if worst is None or rel<worst[0]: worst=(rel,A)
    m=L3(t)
    if t<0:
        tau=-t
        assert 0<m<=1/(7*(1+t)), ('L3 bound',A)
        D=4*j2*(j0-mp.mpf(31)/96)-j1**2
        P=3104+5026*tau-278*tau**2-992*tau**3+24*tau**4+216*tau**5
        assert A**2*D>=tau*(1-tau)*P/50400*(1-mp.mpf('1e-30')), ('caseI chain',A)
    else:
        D=4*j2*(j0-mp.mpf(31)/(192*A))-j1**2
        if t<=1:
            assert 0<m<=mp.mpf(1)/7
            assert A**2*D>=t*mp.mpf(42893)/117600*(1-mp.mpf('1e-30')), ('caseII small t',A)
        else:
            l=L(t); assert l<mp.mpf(4)/5
            g0=(224*A**5+112*A**4-538*A**3+457*A**2-220*A+31)/72
            x=A-1; H=(768*x**6+18272*x**5+62528*x**4+80462*x**3+48963*x**2+14400*x+1650)/1800
            assert A**2*t**4*D>=min(t*g0,t*H)*(1-mp.mpf('1e-30')), ('caseII large t',A)
print('points',len(pts),'fails',fails,'min kappa-31/48 =',mp.nstr(worst[0],6),'at A=',mp.nstr(worst[1],8))
# cross-check closed form vs eq(33) away from 1/2
for A in [mp.mpf('0.1'),mp.mpf('0.3'),mp.mpf('0.8'),mp.mpf(3)]:
    a=js(A); b=js33(A); assert max(abs(a[i]-b[i]) for i in range(3))<mp.mpf('1e-40')
print('closed form and (33) agree; all chained bounds hold on the grid')
