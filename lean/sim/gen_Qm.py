"""Reduction polynomials: d/dy[ sin y Q_m(cos y)/w^(m-1) ] = 1/w^m - Mp_m / w, w = al - be cos y.
Mp_m = M_m * S (rational in al, be). Not part of any proof; output is pasted into Lean and checked there."""
import sympy as sp
c, al, be = sp.symbols("c al be")
S2 = al**2 - be**2
Mp = {1: sp.Integer(1), 2: al/S2, 3: (2*al**2+be**2)/(2*S2**2), 4: al*(2*al**2+3*be**2)/(2*S2**3)}
w = al - be*c
for m in range(2, 5):
    qs = sp.symbols(f"q0:{m-1}")
    Q = sum(qs[i]*c**i for i in range(m-1))
    lhs = (c*Q - (1-c**2)*sp.diff(Q, c))*w - (m-1)*be*(1-c**2)*Q
    rhs = 1 - Mp[m]*w**(m-1)
    eqs = sp.Poly(sp.expand(sp.together(lhs - rhs)*S2**(m-1)), c).all_coeffs()
    sol = sp.solve(eqs, qs, dict=True)
    print(m, len(sol), {k: sp.factor(v) for k, v in sol[0].items()})
