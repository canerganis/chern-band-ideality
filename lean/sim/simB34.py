from fractions import Fraction as Fr
Y1 = [(0, 0, Fr(17, 36)), (0, 1, Fr(-8, 3)), (1, 0, Fr(-5, 6)), (1, 1, Fr(21, 2)), (1, 2, Fr(16)), (2, 0, Fr(-49, 36)), (2, 1, Fr(-179, 6)), (2, 2, Fr(-64)), (3, 0, Fr(53, 9)), (3, 1, Fr(208, 3)), (3, 2, Fr(80)), (4, 0, Fr(-31, 3)), (4, 1, Fr(-74)), (4, 2, Fr(-32)), (5, 0, Fr(56, 9)), (5, 1, Fr(80, 3))]
U = [(0, 0, Fr(80, 3)), (0, 1, Fr(-32)), (1, 0, Fr(-160, 3)), (1, 1, Fr(80)), (2, 0, Fr(53, 3)), (2, 1, Fr(-64)), (3, 0, Fr(50, 3)), (3, 1, Fr(16)), (4, 0, Fr(-91, 12)), (5, 0, Fr(-1, 12))]
V = [(0, 0, Fr(56, 9)), (2, 0, Fr(-33, 2)), (3, 0, Fr(121, 6)), (4, 0, Fr(-299, 24)), (5, 0, Fr(47, 12)), (6, 0, Fr(-31, 72))]
def lo(p, x, y):
    (x0, x1), (y0, y1) = x, y
    return sum(c * x0**i * y0**j if c > 0 else c * x1**i * y1**j for i, j, c in p)
A0 = Fr(199, 20000)
# log-free bound: L(-tau) <= sum_{n<N} tau^n/(2n+1) + tau^N/((2N+1)(1-tau)), 1-tau = 2A  =>
# A L <= A * sum_{n<N} 1/(2n+1) + 1/(2(2N+1))
for N in [5, 10, 20, 40]:
    Lam0 = A0 * sum(Fr(1, 2 * n + 1) for n in range(N)) + Fr(1, 2 * (2 * N + 1))
    print("B3 N", N, "Lam0", float(Lam0), "Y1 lower", float(lo(Y1, (Fr(0), A0), (Fr(0), Lam0))))
# B4: L(t) <= L(64) <= 1/8 + 7/64 = 15/64 (split at s = 1/8)
for L1 in [Fr(15, 64), Fr(1, 4)]:
    e1 = Fr(2, 65)
    print("B4 L1", float(L1), "U lower", float(lo(U, (Fr(0), e1), (Fr(0), L1))), "V lower", float(lo(V, (Fr(0), e1), (Fr(0), Fr(0)))))
