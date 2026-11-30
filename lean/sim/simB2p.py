"""Simulate a Lean-friendly B2' certificate. pi only from Mathlib's pi_gt_d20 / pi_lt_d20.
arctan x for |x| <= 1/2 from x*L(x^2), L(u) = sum_{n<N} (-u)^n/(2n+1) + (-u)^N R, 0 <= R <= 1/(2N+1).
Reductions: h in [1,2): arctan h = pi/4 + arctan((h-1)/(h+1)); h >= 2: arctan h = pi/2 - arctan(1/h)."""
from fractions import Fraction as Fr
from math import floor, ceil
W = [(0, 1, Fr(80, 3)), (0, 2, Fr(-32)), (1, 0, Fr(56, 9)), (1, 1, Fr(-160, 3)), (1, 2, Fr(80)), (2, 1, Fr(53, 3)), (2, 2, Fr(-64)), (3, 0, Fr(-33, 2)), (3, 1, Fr(50, 3)), (3, 2, Fr(16)), (4, 0, Fr(121, 6)), (4, 1, Fr(-91, 12)), (5, 0, Fr(-299, 24)), (5, 1, Fr(-1, 12)), (6, 0, Fr(47, 12)), (7, 0, Fr(-31, 72))]
PI_LO, PI_HI = Fr(314159265358979323846, 10**20), Fr(314159265358979323847, 10**20)
N = 20
def Lsmall(u):          # enclosure of L(u), 0 <= u <= 1/4
    S, pw = Fr(0), Fr(1)
    for n in range(N):
        S += pw / (2 * n + 1); pw *= -u
    r = pw / (2 * N + 1)   # (-u)^N * [0, 1/(2N+1)]
    return (S + min(r, 0), S + max(r, 0))
def atan_small(x):      # |x| <= 1/2
    lo, hi = Lsmall(x * x)
    return (x * lo, x * hi) if x >= 0 else (x * hi, x * lo)
def atan_enc(h):
    if h < 2:
        lo, hi = atan_small((h - 1) / (h + 1)); return PI_LO / 4 + lo, PI_HI / 4 + hi
    lo, hi = atan_small(1 / h); return PI_LO / 2 - hi, PI_HI / 2 - lo
def Lpos(h):
    lo, hi = atan_enc(h); return lo / h, hi / h
def lo_bound(p, x, y):
    (x0, x1), (y0, y1) = x, y
    return sum(c * x0**i * y0**j if c > 0 else c * x1**i * y1**j for i, j, c in p)
stack, cells, worst = [(Fr(1), Fr(8), 0)], 0, None
while stack:
    a, b, d = stack.pop()
    v = lo_bound(W, (2 / (1 + b * b), 2 / (1 + a * a)), (Lpos(b)[0], Lpos(a)[1]))
    if v > 0:
        cells += 1; worst = v if worst is None else min(worst, v)
    else:
        assert d < 40
        m = (a + b) / 2; stack += [(m, b, d + 1), (a, m, d + 1)]
print("B2' cells", cells, "worst margin", float(worst))
