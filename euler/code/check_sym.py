"""Symbolic checks for E_proof.md (sympy). Each check prints OK or the residual."""
import sympy as sp
from fractions import Fraction

t, th, x, y, r = sp.symbols('t theta x y r', real=True)
def ok(name, expr):
    e = sp.simplify(sp.expand(expr))
    print(f"{name}: {'OK' if e == 0 else e}")

# ---------- BP map m, deg -1 convention ----------
z2 = x**2 + y**2
m = sp.Matrix([2*x, 2*y, z2 - 1]) / (1 + z2)
mx, my = m.diff(x), m.diff(y)
ok("|m|=1", m.dot(m) - 1)
ok("F(m)=m_x - m x m_y = 0", sp.simplify(mx - m.cross(my)).norm()**2)
ok("|grad m|^2 = 8/(1+|z|^2)^2", mx.dot(mx) + my.dot(my) - 8/(1 + z2)**2)
ok("J(m) = m.(m_x x m_y) = -|grad m|^2/2", m.dot(mx.cross(my)) + (mx.dot(mx) + my.dot(my))/2)
e1, e2, e3 = sp.Matrix([1, 0, 0]), sp.Matrix([0, 1, 0]), sp.Matrix([0, 0, 1])
rdr = x*mx + y*my
ok("r d_r m = e3 - m3 m", (rdr - (e3 - m[2]*m)).norm()**2)
ok("d_x m = (e1 - m1 m) - e2 x m", (mx - ((e1 - m[0]*m) - e2.cross(m))).norm()**2)
ok("d_y m = (e2 - m2 m) + e1 x m", (my - ((e2 - m[1]*m) + e1.cross(m))).norm()**2)
# harmonic map equation  -Lap m = |grad m|^2 m
lap = m.diff(x, 2) + m.diff(y, 2)
ok("-Lap m = |grad m|^2 m", (lap + (mx.dot(mx) + my.dot(my))*m).norm()**2)
# energy of m on B_R: 4 pi R^2/(1+R^2)
R = sp.symbols('R', positive=True)
ok("E(m;B_R)", sp.integrate(sp.Rational(1, 2)*8/(1 + r**2)**2*2*sp.pi*r, (r, 0, R)) - 4*sp.pi*R**2/(1 + R**2))

# ---------- outer field b = 2(k1,k2,0)/|k|^2, D = d1 - e3 x d2 ----------
b = sp.Matrix([2*x, 2*y, 0]) / z2
Db = b.diff(x) - e3.cross(b.diff(y))
ok("Db = 0", Db.norm()**2)
c, s_ = sp.cos(th), sp.sin(th)
bc = b.subs({x: r*c, y: r*s_})
integrand = c*bc - s_*e3.cross(bc)
ok("flux integrand on circle = 2 e1 / r", (integrand - 2*e1/r).norm()**2)
# limit of (m_j - e3)/eps: m(z)-e3 = (2z,-2)/(1+|z|^2)
ok("m - e3 = (2x,2y,-2)/(1+|z|^2)", (m - e3 - sp.Matrix([2*x, 2*y, -2])/(1 + z2)).norm()**2)

# ---------- radial plane: (16) ----------
u = sp.Matrix([c, s_, 0]); v = sp.Matrix([-s_, c, 0])
mt = (2*t*u + (t**2 - 1)*e3) / (1 + t**2)
st = ((t**2 - 1)*u - 2*t*e3) / (1 + t**2)
ok("m(tu) agrees with m", (mt - m.subs({x: t*c, y: t*s_})).norm()**2)
ok("m.s=0, |s|=1", (mt.dot(st))**2 + (st.dot(st) - 1)**2)
p11, p22, p12, p13, p23 = sp.symbols('p11 p22 p12 p13 p23')
P = sp.Matrix([[p11, p12, p13], [p12, p22, p23], [p13, p23, 0]])
a_ = (u.T*P*u)[0]; b_ = (u.T*P*e3)[0]; c_ = (v.T*P*u)[0]; e_ = (v.T*P*e3)[0]
G = (1 + t**2)**2 * (st.T*P*mt)[0]
K = (1 + t**2) * (v.T*P*mt)[0]
ok("(16) G", G - (2*t*(t**2 - 1)*a_ + (t**4 - 6*t**2 + 1)*b_))
ok("(16) K", K - (2*t*c_ + (t**2 - 1)*e_))
# R(P) = S s + (v^T P m) v  =>  |R|^2 = |S|^2 + |vPm|^2
Rv = (sp.eye(3) - mt*mt.T)*P*mt
Sv = (st.T*P*mt)[0]; Kv = (v.T*P*mt)[0]
ok("R(P) = S(P) s + (v^T P m) v", (Rv - Sv*st - Kv*v).norm()**2)
# B = s m^T - m s^T : Bm = s, antisymmetric, B v = 0
B = st*mt.T - mt*st.T
ok("Bm = s", (B*mt - st).norm()**2); ok("Bv = 0", (B*v).norm()**2)

# ---------- coefficient recovery in (14),(15) ----------
A = sp.symbols('a0:4'); Bc = sp.symbols('b0:4'); C = sp.symbols('c0:3'); E = sp.symbols('e0:3')
for deg in (2, 3):
    a_t = sum(A[i]*t**i for i in range(deg + 1)); b_t = sum(Bc[i]*t**i for i in range(deg + 1))
    Gp = sp.Poly(sp.expand(2*t*(t**2 - 1)*a_t + (t**4 - 6*t**2 + 1)*b_t), t)
    Gc = [Gp.coeff_monomial(t**i) for i in range(deg + 5)]
    Godd1 = sum(Gc[i] for i in range(1, len(Gc), 2))
    if deg == 2:
        ok("q: b0=G0", Bc[0] - Gc[0]); ok("q: b2=G6", Bc[2] - Gc[6])
        ok("q: b1=-Godd(1)/4", Bc[1] + Godd1/4)
        ok("q: a0=(b1-G1)/2", A[0] - (Bc[1] - Gc[1])/2)
        ok("q: a1=(b2-6b0-G2)/2", A[1] - (Bc[2] - 6*Bc[0] - Gc[2])/2)
        ok("q: a2=(G5-b1)/2", A[2] - (Gc[5] - Bc[1])/2)
    else:
        ok("c: b0=G0", Bc[0] - Gc[0]); ok("c: b3=G7", Bc[3] - Gc[7])
        ok("c: b1=-Godd(1)/4-b3", Bc[1] - (-Godd1/4 - Bc[3]))
        ok("c: a0=(b1-G1)/2", A[0] - (Bc[1] - Gc[1])/2)
c_t = sum(C[i]*t**i for i in range(3)); e_t = sum(E[i]*t**i for i in range(3))
Kp = sp.Poly(sp.expand(2*t*c_t + (t**2 - 1)*e_t), t)
Kc = [Kp.coeff_monomial(t**i) for i in range(5)]
ok("e0=-K0", E[0] + Kc[0]); ok("e2=K4", E[2] - Kc[4]); ok("e1=2c0-K1", E[1] - (2*C[0] - Kc[1]))
ok("c1=(K2-e0+e2)/2", C[1] - (Kc[2] - E[0] + E[2])/2); ok("c2=(K3-e1)/2", C[2] - (Kc[3] - E[1])/2)

# ---------- univariate coefficient bounds, weight |t| dt on [-1,1] (mass 1), exact ----------
def coef_bound(n):
    M = sp.Matrix(n + 1, n + 1, lambda i, j: sp.Rational(2, i + j + 2) if (i + j) % 2 == 0 else 0)
    Mi = M.inv()
    return max(sp.sqrt(Mi[i, i]) for i in range(n + 1)), [Mi[i, i] for i in range(n + 1)]
for n, claim in ((4, 14), (6, 81), (7, 172)):
    bnd, diag = coef_bound(n)
    print(f"deg<={n}: max coefficient / L2 = {float(bnd):.3f} (claimed <= {claim}); diag(G^-1) = {diag}")

# ---------- Route B identities ----------
al, ps = sp.symbols('alpha psi', real=True)
w_hat = sp.Matrix([1, 0, 0]); w_perp = sp.Matrix([0, 1, 0])
n_ = sp.sin(al)*w_hat + sp.cos(al)*e3
ea = sp.cos(al)*w_hat - sp.sin(al)*e3
ok("e3 = cos(a) n - sin(a) e_alpha", (e3 - (sp.cos(al)*n_ - sp.sin(al)*ea)).norm()**2)
U = sp.cos(ps)*w_hat + sp.sin(ps)*w_perp
A11, A12, A22, l1 = sp.symbols('A11 A12 A22 lambda1')
# H = l1 n n^T + l1 (proj on n^perp) + A on n^perp, basis (e_alpha, w_perp) of n^perp
Hm = l1*sp.eye(3) + A11*ea*ea.T + A12*(ea*w_perp.T + w_perp*ea.T) + A22*w_perp*w_perp.T
cond = sp.solve(sp.Eq((e3.T*Hm*e3)[0], 0), l1)[0]
Q = sp.Matrix([[sp.cos(ps)**2*sp.cos(al)**2 - sp.sin(al)**2, sp.cos(ps)*sp.sin(ps)*sp.cos(al)],
               [sp.cos(ps)*sp.sin(ps)*sp.cos(al), sp.sin(ps)**2]])
Am = sp.Matrix([[A11, A12], [A12, A22]])
ok("u^T B u = Tr(A Q) given e3^T H e3 = 0", ((U.T*Hm*U)[0] - (Am*Q).trace()).subs(l1, cond))
ok("Tr Q = cos 2a + sin^2 a sin^2 psi", Q.trace() - (sp.cos(2*al) + sp.sin(al)**2*sp.sin(ps)**2))
ok("det Q = -sin^2 a sin^2 psi", Q.det() + sp.sin(al)**2*sp.sin(ps)**2)
R1 = sp.symbols('R1', positive=True)
mR = sp.Matrix([2*R1, 0, R1**2 - 1])/(1 + R1**2)
ok("|m(R1 X) - (X,0)|^2 = 2(R1-1)^2/(1+R1^2)", (mR - e1).dot(mR - e1) - 2*(R1 - 1)**2/(1 + R1**2))
print("cos alpha_std at R = 3, 3.5, 0.001, 1.01:",
      [float((q**2 - 1)/(q**2 + 1)) for q in (3, 3.5, 0.001, 1.01)])
