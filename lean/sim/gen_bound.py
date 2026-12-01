"""Decompose Re N = r0 + A r1 at X = 1-a, Y = 1-c as a^2 T1 + a c T2 + c^2 T3 (for the bound |Re N| <= M (a+c)^2)."""
import sympy as sp
X, Y, A, b, a, c = sp.symbols("X Y A b a c")
p = (A+1) - A*(X+Y) - (1-A)*X*Y
reN = p*((1-b)*(X+Y) + 2*b*X*Y)/2 - ((1-X**2)*(1-b+b*Y)*(A+(1-A)*Y) + (1-Y**2)*(1-b+b*X)*(A+(1-A)*X))/2
for i, ri in enumerate([reN.subs(A, 0), sp.expand(reN.subs(A, 1) - reN.subs(A, 0))]):
    R = sp.expand(ri.subs({X: 1-a, Y: 1-c}))
    P = sp.Poly(R, a, c)
    print("r%d min total degree:" % i, min(sum(m) for m in P.monoms()))
    T1 = T2 = T3 = 0
    for (i1, j1), co in P.terms():
        mono = co * a**i1 * c**j1
        if i1 >= 2: T1 += mono / a**2
        elif i1 == 1 and j1 >= 1: T2 += mono / (a*c)
        else:
            assert j1 >= 2; T3 += mono / c**2
    assert sp.expand(a**2*T1 + a*c*T2 + c**2*T3 - R) == 0
    for k, T in enumerate([T1, T2, T3]):
        print(f"T{i}{k+1} :=", str(sp.expand(T)).replace("**", "^"))
