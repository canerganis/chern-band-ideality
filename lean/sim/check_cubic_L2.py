"""Cross check of Lean's cubic N3 (Qgeo/CubicAlg.lean) against the paper and against Taylor.

1. N3 equals (|z|^4/2) dz g with g from Lemma appK:L2 and c3, c1 from eq. appK:c3.
2. N3 equals the t^3 coefficient of the true numerator along (t x, t y); t^0..t^2 vanish.
Not part of the proof. Run: python -I sim/check_cubic_L2.py (about a minute).
"""
import sympy as sp
x,y=sp.symbols('x y',real=True)
d=sp.symbols('d0:9'); s1,s2,A=sp.symbols('s1 s2 A',real=True)
I=sp.I
z=x+I*y; zb=x-I*y
# Lean N3 (coefficients from CubicAlg / gen_cubic.py), u->x, v->y
a0=-d[8]*I/2+I*s2/2; a1=-d[1]*I/2+d[2]*I/2-d[8]/2+I*s1-s2/2
a2=-d[1]/2+d[2]/2+d[8]*I/2-I*s2-s1/2; a3=d[8]/2-I*s1/2
N3lean=sp.expand(a0*x**3+a1*x**2*y+a2*x*y**2+a3*y**3)
# paper, eq appK:c3 and Lemma L2: c3=-(s1+i s2)/16, c1=(s1-i s2)/16; q2 = alpha z^2 + beta z zb + gamma zb^2
c3=-(s1+I*s2)/16; c1=(s1-I*s2)/16; c3b=sp.conjugate(c3)
q2=-(d[1]+d[3])*x**2/2-(d[2]+d[3])*y**2/2+d[8]*x*y
Z,Zb=sp.symbols('Z Zb')
q2z=sp.expand(q2.subs({x:(Z+Zb)/2,y:(Z-Zb)/(2*I)}))
P=sp.Poly(q2z,Z,Zb)
alpha=P.coeff_monomial(Z**2); gamma=P.coeff_monomial(Zb**2)
dzg=-8*c3*z/zb**2+(2*alpha-4*c1)/zb-(2*gamma-4*c3b)*zb/z**2
N3paper=sp.expand(sp.simplify((x**2+y**2)**2/2*dzg))
print("Lean N3 - paper (|z|^4/2) dz g =", sp.simplify(sp.expand(N3lean-N3paper)))
# independent check: cubic Taylor part of the actual numerator (series in t along (t x, t y))
t=sp.symbols('t')
sx,cx,sy,cy=sp.sin(t*x),sp.cos(t*x),sp.sin(t*y),sp.cos(t*y)
dd=list(d); dd[0]=-(d[1]+d[2]+d[3]); dd[4]=1-d[6]; dd[5]=I-d[7]
def T9(c): return c[0]+c[1]*cx+c[2]*cy+c[3]*cx*cy+c[4]*sx+c[5]*sy+c[6]*sx*cy+c[7]*cx*sy+c[8]*sx*sy
dX=[0,dd[4],0,dd[6],-dd[1],0,-dd[3],dd[8],-dd[7]]; dY=[0,0,dd[5],dd[7],0,-dd[2],dd[8],-dd[3],-dd[6]]
p=(A+1)-A*(cx+cy)-(1-A)*cx*cy+s1*sx*(1-cy)+s2*sy*(1-cx)
px=A*sx+(1-A)*sx*cy+s1*cx*(1-cy)+s2*sy*sx; py=A*sy+(1-A)*cx*sy+s1*sx*sy+s2*cy*(1-cx)
Num=(T9(dX)-I*T9(dY))*p-T9(dd)*(px-I*py)
ser=sp.expand(sp.series(Num,t,0,4).removeO())
print("order t^0..t^2:", [sp.simplify(ser.coeff(t,k)) for k in range(3)])
print("Lean N3 - Taylor cubic =", sp.simplify(sp.expand(ser.coeff(t,3)-N3lean)))
