FATAL ERROR FOUND

The per-model upper bounds in §§0 and 8 are false. This does **not** invalidate any of the five named results. I found no fatal error in Proposition 5.1 or the cubic reduction.

## 1. False upper bounds and scope

**1. FATAL — §0, line 19, and §8, lines 453–459.** The upper bounds apply to optimal values, not arbitrary models.

Consider
\[
h_0=(\sin x,\sin y,1-\cos x-\cos y),\qquad
h_\varepsilon=(1+\varepsilon-\cos x)h_0.
\]
This is a range-2 family with \(|\deg n|=1\). Its normalized map is independent of \(\varepsilon\), so \(T=T_0>0\), whereas
\[
r_\varepsilon=\frac{\varepsilon}{3(2+\varepsilon)}\longrightarrow0.
\]
Consequently \(T/r_\varepsilon\to\infty\). The range-4 Euler family \(-h_\varepsilon h_\varepsilon^T\) likewise has \(T_E/\sqrt{r_E}\to\infty\).

**Repair.** Replace \(T\) and \(T_E\) in both upper laws by their respective infima at prescribed gap ratio. Line 454 already makes this distinction correctly for the complex problem.

**2. FIXABLE — §6, line 421, and §8, line 457.** The Euler upper law requires \(D\ge2\). In fact, **the range-1 Euler class under consideration is empty**.

Fix \(y\) and put
\[
P_y(t)=(1+t^2)H(2\arctan t,y).
\]
This is a quadratic polynomial matrix. Its continuous bottom eigenvector tends to \(n(\pi,y)\) at both ends of the real line.

The proof of Lemma L works unchanged in one variable. After rotating the limiting vector to \(e_3\), the off-diagonal column is affine. If the eigenvector reaches \(-e_3\) at \(t_0\), that column is \((t-t_0)w\). For \(w\ne0\), the two horizontal crossings give the same convex-polynomial contradiction as line 437. For \(w=0\), line 435 applies.

Thus \(n(x,y)\ne-n(\pi,y)\) everywhere. Normalized straight-line interpolation homotopes \(n(x,y)\) to \(n(\pi,y)\), a map factoring through \(S^1\). Hence \(\deg n=0\).

The odd-range argument using \(D-1\) therefore starts at \(D=3\).

**3. FIXABLE — §8, lines 453–455.** The two-band optimization must explicitly impose \(|\deg n|=1\). Otherwise a positive scalar trigonometric polynomial times a constant vector gives \(T=-1\) under the displayed definition.

Also, the cited `proof_Q.md`, line 308, restricts Corollary Q1 to **same-position** models. Restore that hypothesis.

**4. MINOR — §8, lines 453 and 459.** For \(H=h\cdot\sigma\), the lower projector is
\[
P_-=\tfrac12(I-\hat h\cdot\sigma).
\]
Its Bloch vector is \(-\hat h\). The sign leaves the energy and absolute degree unchanged.

**5. FIXABLE — §8, line 463.** The four-band comparison requires a separate definition of the Euler defect. Realification doubles the projector metric, produces a degenerate lowest pair and gives \(|\chi|=1\) from \(|C|=1\). The simple-bottom-band definitions of §1.1 no longer apply. Define the pair gap using \(\lambda_3-\lambda_2\) and normalize the metric integral by \(4\pi|\chi|\). The construction then transfers \(T\) and \(r\). It establishes an achievable linear family, not a general four-band optimality theorem.

## 2. Route B

**6. MINOR — §5, line 375, and §2.1, lines 63–68.** A momentum-dependent scalar shift changes \(W\) and generally \(r_E\), contradicting the introductory invariance statement. Throughout B1–B3, \(\lambda_i\) must denote the shifted eigenvalues, while \(W\) remains the original bandwidth. The estimates work with that convention.

**7. MINOR — §5, line 389.** The displayed equality is inaccurate:
\[
66(0.002008)+164(0.0002)=0.165328,
\]
not \(0.166\). Use \(\le0.166\).

**8. MINOR — §5, line 401.** At \(\rho_1=1.01\),
\[
|m_3|=\frac{201}{20201}=0.009950002475\ldots>0.00995.
\]
Replace the bound by \(0.01\). The subsequent \(0.06\) bound and \(t\le-1/2\) remain valid.

**9. FIXABLE — §0, line 21, and §5, lines 373 and 407.** Radius 3 is not intrinsic to Route B. The variant sketched in G3 actually closes. Choose \(\rho_2\in[2.5,2.65]\) and good-set cutoff \(0.004\). Then
\[
t\ge2(21/29-0.004)^2-1>0.037.
\]
The bad-set measure is at most \(62500D_\rho\). B2 gives the required positive outer estimate with a larger absolute error constant. The middle estimate and interpolation still close. Thus Theorem Q's stated radius suffices for this modified Route B.

**Remaining checks, lines 377–405.** The opposite-point Weyl estimate gives the stated factor \(4\|H_0\|\). The angular averaging yields the advertised constants \(8,4\), hence \(66,164\). The determinant of \(Q\) is \(-p\). The bad-set constants \(458,602\) are valid. The fourth-order interpolation coefficient is at most \(25.184<26\). No uncontrolled \(O(\Sigma(\rho_1-1)^2)\) term survives B3.

Proposition 5.1 follows after the minor corrections above.

## 3. Theorems A and B

**10. FIXABLE — §1.2, line 47.** Failure of convergence \(T_j\to0\) does not imply that the ratio tends to infinity along the entire subsequence. Oscillating sequences invalidate that sentence.

**Repair.** Select a subsequence realizing a finite liminf of \(T_j/\sqrt{r_j}\). Since \(r_j\to0\), that subsequence necessarily satisfies \(T_j\to0\). Apply Theorem A there.

**11. MINOR — §4.2, lines 307 and 314.** Both proofs normalize a seminorm to one without first treating its kernel. The coefficient estimates themselves repair this immediately. Retain the factor \(\|R(P)\|_2\) or \(\|S(P)\|_2\) throughout, including when it is zero.

**12. MINOR — §1.2, line 45, and §4.6, line 357.** The exact numerical evaluations are
\[
K_A=6\,841\,767\,339.5607\ldots,\qquad
c_A=1.20897090485\ldots\times10^{-5}.
\]
Use approximation signs. The claimed conservative \(1.2\times10^{-5}\) is valid.

**Quantifier check, lines 43–49 and 355–365.** No fixed-range assumption enters the contradiction. The map constants are independent of \(d_j\), the polynomial spaces in §4 have fixed dimensions, and
\[
L_j^2\le(4\pi+o(1))d_j^2T_j\to0.
\]
The replacement of \(d_j^2,d_j^3\) by \(d_j^4\) is legitimate. Finally,
\[
0\le d_j^2T_j\le \frac{d_j^2T_j}{\sqrt{r_j}}\to0.
\]
Theorem A therefore contradicts the negation of Theorem B exactly as required.

## 4. Sharpness

**13. FIXABLE — §6, lines 419–421.** A family tending to zero immediately bounds a liminf. A limsup over *prescribed* gap ratios additionally requires coverage of every sufficiently small ratio. The large-\(D\) claim must distinguish the order of the limits.

Here is an independent repair for the \(D^{-2}\) order. Write \(\mathcal T_d\) for the Chebyshev polynomial and multiply the displayed \(h_\rho\) by
\[
F_{d,\rho}(p)=
\frac{\mathcal T_d(1+\rho^2/2)-\mathcal T_d(1-p)}
     {p+\rho^2/2}.
\]
This is a strictly positive polynomial of degree \(d-1\) in \(p\), since \(0\le p\le2\). It preserves \(n\) and \(T\).

Since \(|q|^2-2p=O(p^2)\),
\[
|h_\rho|=(p+\rho^2/2)(1+O(\rho^2))
\]
uniformly. Consequently the modified ratio satisfies
\[
r_d\sim d^2\rho^2/4
\]
for fixed \(d\). Continuity supplies every sufficiently small positive ratio. Applying \(-hh^T\) gives, for every \(D\ge2\),
\[
\frac{c_A}{D^2}
\le\liminf_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\limsup_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\frac{31}{48\lfloor D/2\rfloor^2}.
\]
Thus the order is sharp. The additional \(8/\pi\) claim remains conditional on the cited Theorem 4(c), which I did not independently audit.

**Proposition S, lines 411–415.** I independently checked its limiting constant. The unique south-pole preimage is the origin, with negative local degree. Moreover,
\[
|h_\rho|^2-\rho^4/4=p^2+\rho^2(|q|^2-p)
\]
is nonnegative for sufficiently small \(\rho\), using the quadratic expansion near zero and compactness away from it.

For the energy, the stereographic formula gives
\[
\lim_{\rho\to0}\frac{T}{\rho^2}
=\frac{J}{2\pi},\qquad
J=\int_{\mathbb T^2}|\partial_z(q/p)|^2.
\]
The cancellation \(q=z+O(|z|^3)\), \(p=|z|^2/2+O(|z|^4)\) gives a bounded dominating integrand after division by \(\rho^2\). The half-angle substitution and rational integration give, with \(c=\cos\theta\),
\[
\frac J\pi=\frac1{2048}\int_0^{\pi/2}
\left(184c+76c^3-25c^5+
\frac{292}{1+c}+\frac{292}{(1+c)^2}
-\frac{100}{(1+c)^3}\right)d\theta
=\frac{31}{96}.
\]
Since \(r\sim\rho^2/4\), this yields \(T/r\to31/48\). The rank-one lift gives exactly \(r_E=r^2\).

## 5. Local polynomial lemma

**14. MINOR — §7, line 441.** The isolated-degeneracy extension does not literally have the same proof. The strict inequality \(\mu_2>\mu_1\) may fail at a crossing. Instead use \(t_\pm w\ne0\), so \(e_3\) is not an eigenvector and its zero Rayleigh quotient strictly exceeds \(\mu_1\). In the block-diagonal case, use continuity from the simple region.

**15. FIXABLE — §7, line 449, and §8, line 461.** The qualitative polynomial obstruction does not establish the standalone quantitative estimate
\[
\Delta\lesssim W(d\lambda)^4.
\]
The actual Route B estimate contains \(W d^2\lambda^2T\). The available inequality \(\lambda^2\lesssim T\) goes in the wrong direction to absorb that term into \(Wd^4\lambda^4\). Retain the mixed term and conclude \(\Delta\lesssim Wd^4T^2\).

**Corollary 7.1, lines 443–445.** The cubic reduction has no missing simplicity assumption at infinity. After scalar subtraction, the limiting eigenvector equation gives
\[
\lambda_{\min}(Q_3(e))=0
\]
for every direction, including directions where the cubic coefficient vanishes. Applying this to \(-e\) gives
\[
0=\lambda_{\min}(-Q_3(e))=-\lambda_{\max}(Q_3(e)).
\]
Symmetry forces \(Q_3(e)=0\) identically. The quadratic lemma applies. The quartic example on line 447 establishes minimality under the stated hypotheses.

The map-level proof was checked for consistency with the requested arguments, without a full independent audit of its analytic compactness chain. No files were modified.

Theorem A — **PROVED MODULO Theorem M, including its cited Proposition 5**  
Theorem B — **PROVED MODULO the same map-level input as Theorem A**  
Proposition S — **PROVED**  
Lemma L — **PROVED**  
Corollary 7.1 — **PROVED**


