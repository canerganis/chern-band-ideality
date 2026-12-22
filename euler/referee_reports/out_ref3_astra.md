Translated from Turkish (the language of the original model output) by a Claude Sonnet agent, 22 December 2026. Formulas are unchanged.

NO FATAL ERROR

The revision contains no error that invalidates any of the seven main results. There is a new false claim about the extrema of the Chebyshev factor. In addition, the statements about the necessity of the fourth-degree terms and about the optimal families must be corrected. None of these changes the proved orders.

Line numbers refer to the current `E_proof.md` file. I compared the diff against the two versions. There is no mismatch. I did not modify any file.

## 1. Status of the previous referee findings

The classes below are those from the previous reports.

### Astra

1. **Astra 1, FATAL, lines 17, 19, 468, 470, 474. Correctly fixed.** The upper bounds are now applied to the infima at the stated gap ratio. The counterexample is correct. The scope problem remaining at line 476 is treated separately below.

2. **Astra 2, FIXABLE, lines 41, 430, 432, 460, 462. Correctly fixed.** Corollary 7.2 is valid. The Euler family starts with \(D=2\).

3. **Astra 3, FIXABLE, lines 19, 470, 472. Correctly fixed.** The absolute degree condition and the same position assumption have been restored. The latter is consistent with `proof_Q.md` line 308.

4. **Astra 4, MINOR, lines 470, 476. Correctly fixed.** The Bloch vector of the lower band is \(-\hat h\).

5. **Astra 5, FIXABLE, line 480. Correctly fixed.** The double band gap, the Euler number, the metric normalization and the attainability distinction are correct.

6. **Astra 6, MINOR, lines 65, 70, 377. Correctly fixed.** The shifted eigenvalues and the original \(W\) are clearly separated.

7. **Astra 7, MINOR, line 391. Correctly fixed.** The main computation is \(0.165328\le0.166\). The rounding problem of the numerical summary is below.

8. **Astra 8, MINOR, line 404. Correctly fixed.** \(201/20201<0.01\) is sufficient.

9. **Astra 9, FIXABLE, lines 21, 268, 273, 371, 379, 403, 408, 503. Correctly fixed.** The new Route B closes. The existing radius of Theorem Q is sufficient.

10. **Astra 10, FIXABLE, lines 47, 49. Correctly fixed.** Choosing the subsequence that realizes the finite liminf is correct.

11. **Astra 11, MINOR, lines 309, 316. Correctly fixed.** The zero seminorm cases close with the coefficient formulas.

12. **Astra 12, MINOR, lines 47, 359. Partially still open.** Approximate equality has been used for the final values. The first equality on line 359 still contains rounded terms. Make it \(\approx\) as well.

13. **Astra 13, FIXABLE, lines 420, 426, 428–432. Correctly fixed.** Obtaining all small gap ratios and the order of the limits are correct. The auxiliary claim of the new proof about the locations of the extrema is false. Finding 42 below resolves this.

14. **Astra 14, MINOR, line 452. Correctly fixed.** That the zero Rayleigh quotient is strictly greater than the minimum, together with the continuity argument, is sufficient.

15. **Astra 15, FIXABLE, lines 464, 478. Correctly fixed.** The mixed error term has been retained. The stronger statement that the fourth-degree term is necessary must be corrected separately.

### Neon1

16. **Neon1 1, MINOR, line 91. Correctly fixed.** The oriented area form and the positive area measure have been separated.

17. **Neon1 2, MINOR, line 109. Correctly fixed.** \(p_j\in\mathbb R^2\) and \(\lambda_j>0\) are explicit.

18. **Neon1 3, MINOR, line 119. Correctly fixed.** The translation depends on \(j\), the first target rotation is fixed.

19. **Neon1 4, FIXABLE, lines 129, 266. Correctly fixed.** The reflected center and the variable have been transformed back together. The determinant sign is correct.

20. **Neon1 5, MINOR, line 131. Correctly fixed.** The condition of embedding into the torus is stated for the fixed disk.

21. **Neon1 6, MINOR, line 144. Correctly fixed.** Under the interpretation of the standard left-invariant Riemannian metric, the closed ball of finite radius is compact. Adding the word “Riemannian” makes the statement precise.

22. **Neon1 7, MINOR, line 160. Correctly fixed.** The derivative is now applied to the whole of the composite function.

23. **Neon1 8, MINOR, lines 169, 179. Correctly fixed.** Both \(j_0(\rho)\) and the convergent subsequence of unit vectors are present.

24. **Neon1 9, FIXABLE, line 183. Correctly fixed.** The intermediate ring, the area ratios and the final Poincaré step remove all three deficiencies.

25. **Neon1 10, MINOR, line 183. Correctly fixed.** The uniform bilipschitz equivalence is valid.

26. **Neon1 11, MINOR, line 185. Correctly fixed.** Monotone convergence ensures the finiteness of the final integral.

27. **Neon1 12, MINOR, line 191. Correctly fixed.** The local disk is now inside the domain of definition.

28. **Neon1 13, MINOR, line 197. Correctly fixed.** The roles of the two spheres have been separated. The Taylor expansion on the closed sphere handles both the integration of the remainder terms and the boundary term.

29. **Neon1 14, MINOR, line 199. Correctly fixed.** The Levi Civita derivative is explicit. The spectral result is still used as a classical external input.

### Neon2

30. **Neon2 1, FIXABLE, lines 162, 199, 203. Correctly fixed.** The tangential operator, the six modes and the vanishing of the normal component are correct.

31. **Neon2 2, FIXABLE, line 213. Correctly fixed.** The uniform \(L^2\) bound now comes before the weak convergence conclusion.

32. **Neon2 3, MINOR, line 225. Correctly fixed.** The outer boundary term is \(O(\lambda_j/\rho)\).

33. **Neon2 4, MINOR, line 227. Correctly fixed.** The sign of the middle term and the sequence-form estimate of the boundary term are correct.

34. **Neon2 5, FIXABLE, lines 169, 235, 247. Correctly fixed.** The control needed for every fixed \(B_\rho\) is present.

35. **Neon2 6, MINOR, line 237. Correctly fixed.** The original center is \(c_j+p_j\).

36. **Neon2 7, MINOR, line 268. Correctly fixed.** The radius is exactly \(2.690625\).

37. **Neon2 8, FIXABLE, lines 26, 261, 270, 273. Correctly fixed.** \(C_Q\) has been separated, the extra \(d^{-2}\) has been removed.

38. **Neon2 9, MINOR, lines 309, 316. Correctly fixed.** Same check as Astra 11.

39. **Neon2 10, MINOR, line 357. Correctly fixed.** \(d_j\ge1\) is used at the first place where it is needed.

40. **Neon2 11, MINOR, lines 361, 493. Correctly fixed.** The computations for the two different constant pairs are correctly separated.

41. **Neon2 12, MINOR, lines 365, 367. Correctly fixed.** The positive gap and the two excluded regions are treated explicitly.

## 2. New mathematical findings

### 42. FIXABLE. Line 430. The locations of the extrema of the Chebyshev factor are wrong

Let us write \(a=\rho^2/2\) and \(A=\mathcal T_d(1+a)\).

Choose \(d=2\). At the origin

\[
|g(0,0)|=A-1.
\]

However, at the point \((\pi,\pi)\) we have \(p=2,\ q=0\) and \(\mathcal T_2(-1)=1\). Hence

\[
|g(\pi,\pi)|
=(A-1)\frac{2-a}{2+a}<A-1.
\]

The claim that the minimum is at \(p=0\) is false.

The claim that the maximum is exactly at the level \(\mathcal T_d(1-p)=-1\) is also false in general. Again for \(d=2\) this level is \(p=1\).

Taking \(u=\cos^2(k_x/2)\), \(v=\cos^2(k_y/2)\), direct expansion gives

\[
|q|^2=2p-p^2+
\frac{(1-u)(1-v)(25(u+v)+14uv)}{64}
\]

On the level \(p=1\), since \(uv=1/2\), the maximum is at the point \(u=v=1/\sqrt2\). Along the diagonal

\[
\frac{|q|^2-2p}{p^2}
=-1+\frac{u(25+7u)}{128(1+u)^2}
\]

is negative and strictly decreasing in \(p\). Thus at \(p=1\) the derivative of \(|g|^2\) is negative. This point cannot be a global maximum.

**Repair.** Delete the two location claims. The uniform estimate alone is sufficient.

\[
(1-C\rho^2)B(p)\le |g|\le(1+C\rho^2)B(p),
\qquad B(p)=A-\mathcal T_d(1-p).
\]

Since \(p\) takes the whole of the interval \([0,2]\),

\[
\min B=A-1,\qquad\max B=A+1.
\]

Hence

\[
r_d=
\frac{A-1}{A+1}(1+O(\rho^2))
=\frac{d^2\rho^2}{4}(1+O_d(\rho^2)).
\]

The result does not change.

### 43. FIXABLE. Lines 464, 478. Necessity of the fourth-degree term

Corollary 7.1 shows that the total degree of a wrapping polynomial profile is at least four. It does not show that the homogeneous fourth-degree component cannot be zero.

As a counterexample, with \(r=|z|\) and, from line 458, \(h\), take

\[
P(z)=-(1-r^4+r^6)h(z)h(z)^T
\]

The factor is strictly positive. The lower eigenvector is again exactly \(m\). Nevertheless, the homogeneous fourth-degree component of the matrix is identically zero.

**Repair.** Instead of “Must contain quartic terms”, say that the cubic Taylor polynomial alone cannot realize the required profile and that the fourth-order Taylor remainder is controlled by Bernstein.

The retention of the mixed term is correct. The additional term in Route A also reduces to the same estimate via

\[
d^3\lambda^3\sqrt T
\le\tfrac12(d^4\lambda^4+d^2\lambda^2T)
\]

### 44. FIXABLE. Line 476. Optimal families and the Euler class

There are three separate problems.

1. The Euler number \(\pm2\) belongs to the upper two-dimensional \(n^\perp\) bundle. It cannot be attributed to the one-dimensional lower band.
2. It has not been proved that the Chebyshev families in Section 6 are optimal for every \(d\). In fact, on line 432, the quoted Theorem 4(c) gives a better asymptotic constant for large \(d\).
3. One cannot compare with every Chern model. The counterexample on line 468 shows this directly.

**Repair.** Make the comparison between optimal values. The exact result given by the rank-one transformation is the inequality

\[
T^*_{E,2d}(s)\le T^*_d(\sqrt s)
\]

Describe the families in Section 6 as optimal in order.

### 45. MINOR. Line 400. Rule for integrating over the good set

Multiplying the integral of a pointwise inequality by \(1-D_\rho/\kappa^2\) is not, in general, a valid rule. In particular, a variable error term and negative lower bounds require care.

**Repair.** If on the good set

\[
u^TBu\ge b\Delta-c\Sigma|\delta|^2
\]

then write directly

\[
I\ge b\Delta-
\left(c+\frac{1+b}{\kappa^2}\right)\Sigma D_\rho
\]

For the negative upper bound use the corresponding inequality. The results on lines 402–404 agree with this correct rule.

### 46. MINOR. Lines 359, 391, 492, 493. Rounding and equality signs

My independent computations give

\[
K_A=6841767339.560732\ldots,
\qquad
c_A=1.20897090485\ldots\,10^{-5}.
\]

The rounded square bracket on line 359, however, gives \(6841767600\).

The other values

\[
66(0.002008)+164(0.0004)=0.198128,
\]

\[
128/(49\pi)=0.83150337615\ldots.
\]

The outer circle computation used on line 493 gives

\[
2(21/29-0.004)^2-1
=0.03719727942925\ldots
\]

From this rough computation \(t\ge0.0372\) does not follow directly. \(t>0.037\) is sufficient. With a stronger geometric estimate that uses the unit vector condition, \(t>0.0407\) can be obtained.

**Repair.** Use \(\approx\) for rounded values. In C8, write the safe lower bound as \(0.037\).

### 47. MINOR. Line 480. Scope of the four-band comparison

The realization argument is correct. For the real counterpart of a complex rank-one projector,

\[
\|\partial P_{\mathbb R}\|_F^2
=2\|\partial P_{\mathbb C}\|_{HS}^2.
\]

Hence

\[
T_{\mathbb R}
=\frac{1}{4\pi|\chi|}
\int\operatorname{tr}g_{\mathbb R}-1=T.
\]

Since the spectrum is \((-|h|,-|h|,|h|,|h|)\), the gap ratio is also preserved.

**Repair.** Restrict the last sentence to four-band families with \(|\chi|=1\). This example does not determine the optimal law of the \(|\chi|=2\) sector in four bands.

## 3. Independent check of the new proofs

### 48. Route B, lines 371–412. Valid

**B0.** The weights of the three intervals are, respectively,

\[
b_0=0.00000075,\quad b_1=0.0201,\quad b_2=0.7725.
\]

Thus \(D_i\le KT/b_i\). The corresponding factors are approximately \(1333333.3333,\ 49.75124,\ 1.294498\).

**B1.** The profile distance and the Weyl estimate at antipodal points are correct. Using \(\pi/2<2\) for the angular average gives

\[
\lambda\sup\|H_1\|
\le8\|H_0\|+4\Sigma F+CE
\]

Hence \(66=2+8\cdot8\) and \(164=2\cdot66+8\cdot4\).

The constant part is exactly \(0.165328\).

I also expanded the hidden constants. If we bound the first-order Taylor remainder by \(\rho^2E\), the error in the \(H_0\) estimate is at most \(2.040202E\) and the error in the linear term estimate is at most \(8.08E\). The final bootstrap error is

\[
(66\cdot2.040202+8\cdot8.08+32)E
=231.293332E.
\]

For example, with the choice

\[
T\le\frac{10^{-11}}{1+K}
\]

the coefficient of \(\Sigma\) is smaller than \(0.408087\). Thus, safely,

\[
\Sigma\le463E.
\]

**B2.** Direct computation gives

\[
\operatorname{tr}Q=t+p,\qquad\det Q=-p
\]

The two estimates used for the positive and negative eigenvalues are also correct. In particular, on the middle circle the error remains of order \(O(\Sigma|\delta|^2)\).

**B3.** The error coefficients recomputed for the three circles are below.

\[
\begin{aligned}
\rho_0 &: 8+400(1+1/8)=458,\\
\rho_1 &: 2+400(1+1/2)=602,\\
\rho_2 &: 27.1+62500(1+0.037)=64839.6.
\end{aligned}
\]

On the outer circle \(1/0.037=27.027027\ldots<27.1\). Hence \(65000\) is safe.

On the middle circle

\[
|m_3|\le0.009950002475\ldots,
\qquad t\le-0.9928.
\]

The interpolation remainder is

\[
\frac{0.001^4+1.01^4+2.65^4}{6}
=8.3926850433335\ldots<8.4.
\]

For the old outer circle the corresponding value is also \(25.1838506683\ldots<26\).

With these computations, the following explicit constants, for example, work for Proposition 5.1.

\[
\boxed{
\varepsilon_B=\frac{10^{-11}}{1+K},
\qquad
C_B=17C_0^2+5.66\cdot10^{11}C_0K
}
\]

Here \(C_0>0,\ K\ge0\). In the final estimate I kept the three error coefficients separate. The case \(d\lambda\ge1\) is already covered with the same constant.

### 49. Corollary 7.2, lines 460–462. Valid

The half-angle transformation gives a quadratic matrix multiplied by a positive scalar. Simplicity is preserved. Thanks to global orientability, both limits \(t\to\pm\infty\) are the same vector \(n(\pi,y)\).

After subtracting the scalar, the quadratic leading block is positive semidefinite and the cross column is affine. In the case where the antipode is reached,

\[
v(t)=(t-t_0)w.
\]

In the case \(w=0\), continuity and simplicity give a contradiction. In the case \(w\ne0\), the two horizontal crossings select the same direction \(w^\perp\). It is impossible for a convex quadratic function to take negative values at both ends and a non-negative value in between.

The normalized linear homotopy is defined on the whole torus. Since the final map factors through \(S^1\), its degree is zero.

The proof actually requires only that the range in the \(k_x\) direction be one.

### 50. Section 6, lines 420–432. Sharpness is valid

That the Chebyshev quotient is a polynomial, its degree, its positivity and its Fourier range are correct.

The identity

\[
|h_\rho|^2=(p+a)^2+\rho^2(|q|^2-2p)
\]

and \(|q|^2-2p=O(p^2)\) provide the uniform relative error.

With the correction in finding 42, one obtains more directly

\[
r_d(\rho)=
\tanh^2\!\left(d\,\operatorname{arsinh}(\rho/2)\right)
(1+O(\rho^2))
\]

For fixed \(d\) the desired expansion follows from this.

On a \(1024^2\) grid I independently recomputed the C8 ratios. For \(\rho=0.1,0.05,0.025\) respectively,

\[
\begin{aligned}
d=2 &: 0.992244,\ 0.998056,\ 0.999514,\\
d=3 &: 0.984028,\ 0.995980,\ 0.998994,\\
d=4 &: 0.972708,\ 0.993081,\ 0.998264.
\end{aligned}
\]

These agree with the reported values.

Continuity and the limit at zero ensure that every sufficiently small ratio is attained. Monotonicity is not needed. The choice \(d=\lfloor D/2\rfloor\) also covers odd ranges.

The result

\[
\boxed{
\frac{c_A}{D^2}
\le\liminf_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\limsup_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\frac{31}{48\lfloor D/2\rfloor^2}
}
\]

holds for every fixed \(D\ge2\).

### 51. Lemma 3.3(c), lines 183–185. Valid

Writing \(a_j=2^{k_j}\) and \(x=\rho_j/a_j\in[2,4)\),

\[
\frac{|A_{k_j}|}{|U_j|}
=\frac3{x^2-1}\ge\frac15,
\]

\[
\frac{|R_j|}{|U_j|}
=\frac{3x^2}{4(x^2-1)}\ge\frac34.
\]

Also

\[
\frac{|R_j|}{|Z_j|}
\longrightarrow\frac{3\pi/4}{4-\pi/4}>0.
\]

The bilipschitz transformation can be constructed by combining radial scaling near the inner circle and translation near the outer boundary with a fixed smooth cutoff function. The derivative difference is \(O(|p_j|)\).

The two average comparisons and the final variance estimate are correct. The dyadic tail sum is uniformly convergent. The earlier domain-of-definition error has been completely removed.

### 52. Lemma 3.6, lines 199–203. Valid

The operator of the tangential quadratic form is

\[
A=P_T(-\Delta_{S^2})
=\nabla^*\nabla+I.
\]

The gradient and rotation modes together form the six-dimensional first eigenspace.

In particular,

\[
-\Delta_{S^2}(e_a-y_ay)
=2(e_a-y_ay)-4y_ay.
\]

The last term vanishes in the integral thanks to \(V\cdot y=0\). Weak convergence of the gradients extended by zero is also sufficient. It is not necessary to extend the functions themselves by zero.

Thus

\[
8\pi\tau\ge\int|D_mV|^2
\ge(6-2)\int_{S^2}|V|^2
\]

and the result is correct.

### 53. Lemma 3.7 and Lemma 3.8, lines 209–227. Valid

The new logical order on line 213 is correct. Uniform \(L^2\) boundedness gives weak precompactness. The product term that tends to zero in \(L^1\) is enough to determine the distributional limit.

The possible logarithmic growth in the average term vanishes by

\[
\lambda_j(1+|\log\lambda_j|)\to0
\]

The flux sign and coefficient are correct as

\[
\int_QDf=-4\pi a e_1
\]

Hence \(a^2\le2\pi\tau\).

In Lemma 3.8, in the case \(\tau=0\) the divided boundary term really does tend to zero. What remains is the contradiction \(0=1/2\).

### 54. Sections 0, 1, 3.9 and 4.6, lines 17–29, 41–53, 261–273, 357–367. Valid

I checked the source statement of Theorem Q. The radius obtained with the center and scale bounds is

\[
(3.2-1/8)(7/8)=2.690625>2.65.
\]

With the projector norm conversion,

\[
C_1=\frac{128}{49\pi}(2.4\cdot10^{18})
=1.9956081028\cdot10^{18}.
\]

The alternative lower bound constants computed together with Theorem S are

\[
\begin{aligned}
(8000,6000)&:\quad 1.2609993922\cdot10^{-14},\\
(32.73,192)&:\quad 1.1020768478\cdot10^{-12}.
\end{aligned}
\]

With Theorem M and the second constant pair one obtains \(1.0504391353\cdot10^{-3}\).

The new statements about the variable \(d_j\) are correct. The liminf result at fixed range also follows from the corrected subsequence argument.

### 55. Section 8, lines 468–480. The basic comparison is valid

The norm of the counterexample is

\[
|h_0|^2=1+2(1-\cos x)(1-\cos y).
\]

Therefore the stated minimum, maximum and

\[
r_\varepsilon=\frac{\varepsilon}{3(2+\varepsilon)}
\]

are exactly correct. The rank-one transformation carries the counterexample to the Euler class.

In `proof_unconditional.md`, Theorem U and Corollary U1, in `proof_kappa1.md`, Theorem K and Corollary K1, and in `proof_Q.md`, Corollary Q1 are consistent with the quoted scopes. I did not re-audit the proofs of these sources.

For line 476 the scope correction of finding 44 is needed.

## 4. Final verdicts

1. **Theorem A: PROVED MODULO CITED INPUTS.** The revision is valid. The dependence of Theorem M on Proposition 5 and on the classical analytic inputs continues. The explicit constant is correct.

2. **Theorem B: PROVED MODULO THE SAME INPUTS.** The contradiction argument is valid. The uniform constant is still not effective.

3. **Proposition 5.1: PROVED.** Under the stated map closeness assumption the new Route B closes independently. \(2.65\) is sufficient.

4. **Proposition S: PROVED.** The rank-one transformation of the family verified in the previous review and the new limsup argument are correct.

5. **Corollary 7.1: PROVED.** The cubic reduction is valid. The minimal total polynomial degree is four.

6. **Corollary 7.2: PROVED.** The range-one class is empty. Range two is minimal.

7. **\(D^{-2}\) sharpness: PROVED AFTER LOCAL REPAIR.** The two extremum location claims on line 430 must be removed. The uniform multiplicative estimate completes the proof. The stated order is sharp for every \(D\ge2\). The optimal prefactor remains open.
