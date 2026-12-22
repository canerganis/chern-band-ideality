Translated from Turkish (the language of the original model output) by a Claude Sonnet agent, 22 December 2026. Formulas are unchanged.

NO FATAL ERROR

Line numbers refer to the current `E_proof.md` file. I compared the archive version and the given diff file. Outside the diff, only lines 553 and 554 have been added. These concern the refereeing record. The requested Section 3.10 check is also present in the archive version. I audited it separately. I did not modify any file.

## 1. Status of the third-round findings

The classes below are those from the previous reports.

1. **Astra 42, FIXABLE, line 432. Correctly fixed.** The locations of the extrema are now determined through \(B\). The uniform multiplicative estimate is sufficient.

2. **Astra 43, FIXABLE, lines 466, 480. Correctly fixed.** The total degree and the homogeneous fourth-degree component have been separated. The added counterexample is valid.

3. **Astra 44, FIXABLE, line 478. Correctly fixed.** The Euler class is assigned to the correct bundle. The comparison of the optimal values and the exact infimum inequality are correct.

4. **Astra 45, MINOR, line 402. Correctly fixed.** The contributions of the good and bad sets are correctly separated. All three coefficients are valid.

5. **Astra 46, MINOR, lines 361, 393, 494, 496. Partially fixed.** The rounding problem of the main proof has been removed. Inside C7 and C8 there are still equality signs in front of approximate numbers. Finding 16.

6. **Astra 47, MINOR, line 482. Correctly fixed.** It is clear that the four-band example is limited to \(|\chi|=1\). A small scope problem remains in the last sentence. Finding 20.

7. **Neon 1, FIXABLE, line 432. Essentially correctly fixed.** \(O_d(\rho^2)\) is used in the final expansion. The same notation must also be used in the intermediate expansion.

8. **Neon 2, MINOR, lines 422, 432. Correctly fixed.** The small parameter range and the condition \(\rho_s\to0\) are sufficient. On line 422 the last \(\rho\) notation should be \(\rho_s\).

9. **Neon 3, MINOR, line 402. Correctly fixed.** Same check as Astra 45.

10. **Neon 4, MINOR, line 410. Correctly fixed.** The \(C(K)\) dependence and the use of \(d\ge1\) are stated explicitly.

11. **Neon 5, MINOR, lines 389, 393, 397, 402. Partially wrongly fixed.** The two changes inside B1 are correct. The notation explanation made for B2 conflicts with B3. Finding 13.

12. **Neon 6, MINOR, lines 462, 464. Correctly fixed.** It is sufficient that the range be one in a single coordinate.

## 2. New findings and independent mathematical checks

### 13. MINOR. Lines 397, 402. The \(p\) notation is still contradictory

Line 397 says that throughout B2 and B3, \(p\) is a scalar. Line 402, however,

\[
I(r)=\fint u^TB(p+re^{i\theta})u\,d\theta
\]

uses \(p\) again as a center in this definition.

**Repair.** Name the B2 scalar \(\xi=\sin^2\alpha\sin^2\psi\). In B3 let \(p\) remain the center.

### 14. Lines 389, 393, 397, 402 and 410. Route B is valid

In B1, (i) and (ii) are used together. The constant contributions

\[
66(0.002008)+164(0.0002)=0.165328,
\]

\[
66(0.002008)+164(0.0004)=0.198128.
\]

The new approximate value is correct.

In B2, direct computation gives

\[
\operatorname{tr}Q=t+p,\qquad \det Q=-p
\]

Both eigenvalue estimates are valid.

For B3, let us write the normalized angular measure as \(\mu\) and the bad set as \(A\). For \(b,c\ge0\),

\[
\begin{aligned}
I&\ge b\Delta(1-\mu(A))
-c\Sigma D_\rho-\Sigma\mu(A)\\
&\ge b\Delta-
\left(c+\frac{1+b}{\kappa^2}\right)\Sigma D_\rho.
\end{aligned}
\]

The upper bound is the sign-changed form of the same computation. \(D_\rho/\kappa^2\le1\) is not required.

My independent computations

\[
\begin{aligned}
\rho_0 &: 8+400(1+1/8)=458,\\
\rho_1 &: 2+400(1+1/2)=602,\\
\rho_2 &: 27.1+62500(1+0.037)=64839.6.
\end{aligned}
\]

Hence both \(64840\) and the \(65000\) used afterwards are safe.

Also

\[
2(21/29-0.004)^2-1
=0.03719727942925\ldots,
\]

\[
\frac{0.001^4+1.01^4+2.65^4}{6}
=8.3926850433335\ldots<8.4.
\]

The interpolation coefficients are positive. The total coefficient of \(\Delta\) is at least \(0.537\). Replacing this by \(1/2\) is safe.

As a result of B0 and B1,

\[
\Delta\le
\left(Cd^4\lambda^4+C(K)d^2\lambda^2T\right)W.
\]

\(\lambda^2\le C_0T\) and \(d\ge1\) give the last step. The \(C\) here can remain an absolute constant.

I also recomputed the third-round explicit constants quoted on line 566. For \(C_0>0,\ K\ge0\),

\[
\varepsilon_B=\frac{10^{-11}}{1+K},
\qquad C_B=17C_0^2+5.66\cdot10^{11}C_0K
\]

works. The relevant bootstrap coefficient is smaller than \(0.408087\). When \(\Sigma\le463E\) is used, the coefficient of the mixed term is at most \(5.65583\cdot10^{11}\).

**Verdict.** No mathematical repair is needed for Proposition 5.1.

### 15. MINOR. Lines 422, 432, 433. Uniformity of the Chebyshev expansion

The new argument is correct. Writing \(a=\rho^2/2\),

\[
|h_\rho|^2=(p+a)^2+\rho^2(|q|^2-2p).
\]

Since \(|q|^2-2p=O(p^2)\), the relative error is, uniformly in \(k\) and \(d\), \(O(\rho^2)\).

\(F_{d,\rho}\) is positive, its polynomial degree is \(d-1\), hence the Fourier range of \(g\) is at most \(d\).

Since \(p\) takes the whole of the interval \([0,2]\),

\[
\min B=A-1,\qquad\max B=A+1
\]

is exactly correct. Its consequence is

\[
r_d(\rho)=
\tanh^2\left(d\,\operatorname{arsinh}(\rho/2)\right)
(1+O(\rho^2)).
\]

However,

\[
A-1=\frac{d^2\rho^2}{2}
\left(1+\frac{d^2-1}{12}\rho^2+O_d(\rho^4)\right).
\]

Hence on line 432, in the first \(A-1\) expansion, \(O_d\) must also be written.

In the small parameter range, since

\[
r_d(\rho)\ge d^2\rho^2/8
\]

the equality \(r_d(\rho_s)^2=s\) gives

\[
\rho_s\le\frac{\sqrt8}{d}s^{1/4}\to0
\]

Monotonicity is not needed. The \(\rho=2\) warning is also correct.

Finally, with \(T/\rho^2\to31/192\) and the choice \(d=\lfloor D/2\rfloor\),

\[
\boxed{
\frac{c_A}{D^2}
\le\liminf_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\limsup_{s\downarrow0}\frac{T^*_{E,D}(s)}{\sqrt s}
\le\frac{31}{48\lfloor D/2\rfloor^2}
}
\]

holds for every fixed \(D\ge2\).

**Repair.** Add \(O_d\) to the intermediate expansion. On line 422 write \(T^*_{E,2}(s)\le T_E(\rho_s)\).

### 16. MINOR. Lines 361, 494, 496. Rounding

The main computation is consistent with

\[
K_A=6841767339.560732\ldots,
\qquad
c_A=1.20897090485\ldots\,10^{-5}
\]

In C7, however,

\[
0.165328\ne0.1653,\qquad
128/(49\pi)\ne0.8315.
\]

In C8,

\[
2(21/29-0.004)^2-1\ne0.03720.
\]

Also, the decimal value written for \(m_3(1.01)=201/20201\) is rounded.

**Repair.** In C7 and C8 use \(\approx\) in front of rounded results. \(t>0.037\) and \(1/t\le26.9\) are correct.

### 17. Lines 456, 462, 464, 466, 480. The local lemma and the counterexample are valid

In the added counterexample,

\[
f(r)=1-r^4+r^6.
\]

Writing \(u=r^2\), the minimum of the function \(1-u^2+u^3\) is \(23/27>0\). Hence the lowest eigenvalue is simple and the eigenvector is exactly \(m\).

The homogeneous fourth-degree component of \(hh^T\) is \(r^4e_3e_3^T\), its constant component \(e_3e_3^T\). The fourth-degree component of the product is indeed zero.

Corollary 7.1 gives the necessary lower bound for the total degree.

The strengthening of Corollary 7.2 is also valid. For fixed \(y\) the half-angle transformation gives a matrix polynomial of degree at most two. Thanks to orientation the two limits at infinity are the same. The affine cross column and convexity argument of Lemma L works completely in one dimension. The normalized homotopy is defined on the whole torus.

In fact it is sufficient that the \(k_y\) dependence be continuous.

The mixed error term retained in the role paragraph is correct. The third-degree contribution of Route A also reduces to the same form via

\[
d^3\lambda^3\sqrt T
\le\tfrac12(d^4\lambda^4+d^2\lambda^2T)
\]

**Verdict.** No mathematical repair is needed.

### 18. FIXABLE. Lines 436, 508. Finite gap results and optimality

I independently recomputed the five values for the pure family. The values in the text are correct.

However, in `e3_feasible.py`, on lines 93, 99, 102, an exact equality constraint is not imposed. The optimization uses a penalty term and selects the best result under the condition \(r_E\ge0.99r_0\). Also, the quantity being minimized is \(T_E\).

The realized values in the raw outputs are as follows.

| Target \(r_E\) | Realized \(r_E\) | Search result \(T_E/\sqrt{r_E}\) |
|---:|---:|---:|
| 0.04 | 0.039989 | 0.5129 |
| 0.01 | 0.010046 | 0.5729 |
| 0.01, \(192^2\) | 0.010029 | 0.5704 |
| 0.0025 | 0.002524 | 0.6246 |
| 0.000625 | 0.000627 | 0.6418 |

The sources are, respectively, `out_e3_r0.04.txt` line 52, `out_e3_r0.01.txt` line 84, `out_e3_r0.01_L192.txt` line 52, `out_e3_r0.0025.txt` line 52 and `out_e3_r0.000625_s.txt` line 53.

These results show an improvement near the first two targets. On their own they do not prove the inequality at the exact targets. Nor can it be inferred, merely from their failure to beat the family, that the last two runs did not converge.

More importantly, I found an example that directly breaks the statement that the pure family is the best known value at the two small ratios.

### 19. FIXABLE. Lines 436, 508. A better family at small ratios

Use the same \(p\) and the same rank-one transformation. Change only the coefficient of \(q\).

\[
q_b=(1-b)(\sin x+i\sin y)
+b(\sin x\cos y+i\sin y\cos x).
\]

In the Proposition S family \(b=11/32\). For comparison I took \(b=7/20\).

My independent computations with analytic derivatives and at the same target gap ratios are below.

| \(r_E\) | \(b=11/32\) | \(b=7/20\) |
|---:|---:|---:|
| 0.04 | 0.573187168 | **0.572046401** |
| 0.01 | 0.594252874 | **0.593592552** |
| 0.0025 | 0.610995009 | **0.610641946** |
| 0.000625 | 0.623281632 | **0.623126680** |

The table gives \(T_E/\sqrt{r_E}\). The \(512^2\), \(1024^2\) and \(2048^2\) checks confirm these differences.

**Independent check of the gap ratio.** Let \(a=\rho^2/2\), \(u=(1+\cos x)/2\), \(v=(1+\cos y)/2\), \(t=uv\), \(\beta=2b\) and \(c=1-\beta\).

Direct expansion gives

\[
|q_b|^2-(2p-p^2)=
4(1-u)(1-v)
\big[c^2(u+v)+(1-2\beta^2)t\big]\ge0
\]

Also, for both values of \(b\),

\[
|q_b|^2\le c^2+5t-3t^2.
\]

From these, for \(0<a<1/2\) one obtains

\[
\min|h|^2=a^2,\qquad
\max|h|^2=(2-a)^2+2ac^2
\]

The first equality is attained at the origin, the second at the point \((\pi,\pi/2)\).

Hence choosing the parameter by

\[
s=\frac{a^2}{(2-a)^2+2ac^2}
\]

gives exactly the desired gap ratio. For the two small targets the parameters of the new family are, respectively, \(\rho\approx0.43692707425\) and \(0.31252327112\). The degree remains one in absolute value.

**Check of the energy computation.** With \(w=|h|^2\) and \(N=\sum_i|h\times\partial_i h|^2\), the integrand is \(N/w^2\). Using the known minimum and maximum of \(w\), for \(1/w\) I used a Chebyshev approximation of degree 510. The relative residual is at most

\[
2e^{-2\cdot511\sqrt{s}}\le1.61\cdot10^{-11}.
\]

The resulting trigonometric polynomial has degree at most \(2044\) in each coordinate, so the \(2048^2\) trapezoidal rule integrates it exactly. From this comparison a quadrature error below \(3\cdot10^{-9}\) follows for the normalized energy. I also checked the sum with high-precision integer arithmetic.

The improvements are much larger than the computation error. I still classify this check as a numerical result. I draw no conclusion about the asymptotic optimal constant.

**Repair.** On line 436 and in G5, remove the claim of best known value at the two small ratios. It is correct to say that the E3 runs could not beat the pure family. The simple coefficient change above gives a better result at all four targets. It should not be claimed that the fixed choice \(b=7/20\) improves the asymptotic constant.

### 20. MINOR. Lines 478, 482. Chern comparison and four bands

The exact connection is correct. For every admissible \(h\),

\[
H_E=-hh^T,\qquad
\Delta=\min|h|^2,\qquad W=\max|h|^2.
\]

Hence

\[
r_E=r^2,\qquad T_E=T,\qquad
\boxed{T^*_{E,2d}(s)\le T_d^*(\sqrt s)}.
\]

It is not necessary that the infimum be attained. The Euler number of the upper pair is \(2\deg n\). The statement that the Section 6 families are optimal in order is correct.

In the four-band realification the spectrum is

\[
(-|h|,-|h|,|h|,|h|)
\]

so the gap ratio of the pair is preserved. Also

\[
\|\partial P_{\mathbb R}\|_F^2
=2\|\partial P_{\mathbb C}\|_{HS}^2
\]

and the metric normalization stated with \(|\chi|=1\) gives the same \(T\).

Nevertheless, the statement in the last sentence that the square-root law is specific to three bands is still too broad. The example rules out a universal square-root lower bound for \(|\chi|=1\) in four bands. It does not resolve \(|\chi|=2\) or other sectors in four bands.

**Repair.** Restrict the last sentence to this result in the \(|\chi|=1\) sector only.

### 21. MINOR. Lines 27, 277, 279, 281, 504, 512. Rupflin and Woodward

[Theorem 1.1 and Remark 1.2 in the primary text](https://arxiv.org/pdf/2603.25361v1#page=3) and [Section 5, equation (5.12)](https://arxiv.org/pdf/2603.25361v1#page=19) were checked.

The mathematical transcription on line 279 is correct. Positive genus, degree one, normalized metric, standard coordinates, the weighted \(H^1\) estimate and the scale bound agree with the source. Equation (5.12) is the \(L^2\) estimate after the target rotation has been removed.

The orientation identity

\[
m=\operatorname{diag}(1,-1,-1)\circ\pi\circ\sigma
\]

is correct. The change of scale also gives

\[
\lambda^2\le16\pi^3C_{RW}^2T,
\]

\[
\frac1\pi\int_{B_\rho}|\delta|^2
\le(1+\rho^2)^2C_{RW}^2T
\]

The stated small energy threshold is sufficient.

The alternative support for Theorem B is valid. I did not audit the RW proof itself.

**Repair.** Update the statements on lines 27 and 277 that the source has not been checked, noting that the first author and the person who did the later check are different. Restrict the statement in G9 that all other inputs are model-written to the project files written by the model. Classical external theorems are also used.

### 22. FIXABLE. Lines 495, 510. Scope of the C9 numerical experiment

In `out_e7c_normfixed.txt`, the results between lines 2 and 9 are quoted correctly.

\[
0.29417,\ 0.26434,\ 0.21681,\ 0.17645,\
0.14345,\ 0.11820,\ 0.10199.
\]

These really are monotonically decreasing. In the next entry \(c=0.2097\), grid \(r_E=0.0849\), grid degree \(-1.000\).

Four details must be corrected.

1. In `e7c_range1_normfixed.py`, on line 32, a small diagonal splitting is added to the initial model. The start is not the pure Proposition S model.
2. On line 94 the objective function rewards, besides \(r_E\), the splitting of the upper pair. Lines 102 and 109 carry over to the next stage the last accepted solution instead of the best solution. The reported numbers are values seen in a local search.
3. The archived output does not print the variable `seams_ok` explicitly. If the acceptance condition on the current line 86 is the same, the failure of the seam check can be inferred from the fact that the other two tests pass. The output format of the current script differs from that of the archived run. The impression should not be given that the result was recorded directly.
4. The failure of the seam check does not show actual non-orientability or gap closing. Wrong transport of eigenvector signs at finite resolution is also possible.

The harmonic support of the positive control is correct. For the simple example given, \(r_E=1/9\). At \(c=0\) the control run indeed gives \(0.37207\). However, it does not stay at about \(0.37\) along the whole path. For example, at \(c=0.8\) it is \(0.51889\).

In the old E7b run, in the \(c=0\) entry, the \(0.00662\) is only a grid gap ratio. An open gap on the continuous torus has not been proved. Moreover, the fact that the control stays at degree one while the grid degree of the test drops to zero makes the last sentence, that the experiment does not discriminate at all, too strong.

**Repair.** Label the experiment as `[NUMERICAL]`. Report the single-start local search, the acceptance condition that fails on the grid and the last value of the control. Let the cause of the actual topological transition remain open.

### 23. MINOR. Lines 5, 18, 19, 430, 436, 456, 495, 512, 598, 599. Status labels

* On lines 18 and 456 the `[PROVEN]` is appropriate. The narrowing of the novelty claim is apt.
* On line 430 the `[PROVEN]` is appropriate for the upper bound. The lower bound of the two-sided result additionally relies on Theorem A.
* On line 19 the `[CITED]` covers the Chern results. The Euler results are proved in this note. Separate the labels.
* On line 436 the `[NUMERICAL]` is appropriate, but it is not enough to protect the optimality statements in Findings 18 and 19.
* To C9, explicitly add `[NUMERICAL]`.
* The statement on line 598 that it was checked only once does not agree with the current refereeing record.
* The statement on line 599 that it was not found in literature searches is consistent with the scope of the existing `prior_art_2.md`. It should not be read as a universal originality result.

The new changes have not turned any numerical input into a necessary part of the main proof.

## 3. Final verdicts

1. **Theorem A. PROVED MODULO CITED INPUTS.** The explicit asymptotic constant is correct. The revision does not break the proof.

2. **Theorem B. PROVED MODULO CITED INPUTS.** The alternative support through RW is also valid. The uniform constant is not effective.

3. **Proposition 5.1. PROVED.** The B3 integration rule, all coefficients and the constant dependencies are correct. The notational flaw does not affect the result.

4. **Proposition S. PROVED FROM THE CITED FAMILY RESULT.** The small parameter selection and the limsup are valid. Finite gap optimality is not part of this proposition.

5. **Corollary 7.1. PROVED.** The minimal total polynomial degree is four. The homogeneous fourth-degree component can be zero.

6. **Corollary 7.2. PROVED.** It is sufficient that the range be one in a single coordinate. The minimal box range is two.

7. **\(D^{-2}\) sharpness. PROVED.** The stated two-sided asymptotic bound holds for every fixed \(D\ge2\). The optimal prefactor is open.

8. **Section 8 Chern comparison. PROVED MODULO CITED CHERN RESULTS.** The exact infimum inequality and the comparison of the linear law with the square-root law through optimal values are valid. The four-band example shows realizability for \(|\chi|=1\). It does not decide about the \(|\chi|=2\) sector.
