The lower bounds in Theorems U and U′ survive the comparison. I found one missing hypothesis that makes a standalone corollary false, one incorrect domain in the application of Lemma C2, and an unhandled division by zero in the displayed proof of U′. Each has a local repair. The added nearest-neighbour upper bounds are correct, including for triangular-lattice polynomials with a nonzero sine part.

Below, **App** means `paper/app_unconditional.tex`, **U** means `proof_unconditional.md`, **G** means `proof_general.md`, and **Main** means `paper/main.tex`. All locations are line numbers. I read the files without modifying them.

### A. Errors that change a statement or invalidate a proof step

1. **Corollary U2 loses the hypothesis \(r_j\to0\).** App 282 begins “If \(T_j/r_j\) stays bounded along a subsequence”. Its proof at App 286 immediately uses “\(T_j\le C\,r_j\to0\)”. U 234 has the same opening, but the source’s standing convention at U 23 explicitly says “\(r_j=\min|h_j|\to0\)”. The rewritten convention at App 5 says only “\(r_j=\min|h_j|\)”. Main 129 retains the hypothesis.

   As a standalone corollary, App 282 has a counterexample. Repeat the range-one field
   \[
   h(k)=(\sin k_x,\sin k_y,1+\cos k_x+\cos k_y)
   \]
   and normalize its maximum to one. The south pole has a unique regular preimage at \((\pi,\pi)\), so \(|\deg n|=1\). The gap ratio is \(1/3\), and \(T_j/r_j\) is a finite constant. At every shrinking scale the directions converge locally to a constant. No bubble forms. **Fix:** Start U2 with “Under the hypotheses of Proposition `appU:precise`, in particular \(r_j\to0\) …”. Retain the orientation convention of App 11 and 21 for the displayed profile.

2. **The translated polynomial is tested on the wrong nonzero set.** App 121 adds “On \(\{G\ne0\}\) the direction of \(R\,G(\kappa_1+\cdot)\) is … \(N_\mu\).” U 97 invokes equality “on a dense open set”. The original C2 proof at G 124–126 uses the nonzero set of the polynomial **being factored**. In App 121 that polynomial is \(H(\kappa)=R\,G(\kappa_1+\kappa)\). It can vanish at a point where \(G(\kappa)\ne0\), leaving the asserted direction undefined. **Fix:** Replace the quoted domain by
   \[
   \{H\ne0\}=\{\kappa:G(\kappa_1+\kappa)\ne0\}.
   \]
   This set is dense and open, and App 78 then applies exactly as stated.

3. **The proof of U′ divides by \(a\) before excluding \(a=0\).** App 314 establishes only \(a\ge0\) and \(r_j\le\lambda_j^2(a+o(1))/(2|\mu|^2)\). App 316 then writes the factor \(2|\mu|^2/a\). U 261 contains the same division. The convention for \(a^*(S)=0\) does not cover the case \(a=0<a^*(S)\). **Fix:** Split on \(a\) before App 316. If \(a=0\), then \(r_j/\lambda_j^2\to0\), whereas App 311 with \(A(\mathbf p)=1\) gives
   \[
   \liminf_j T_j/\lambda_j^2\ge 2\pi/(A_{\rm BZ}|\mu|^2)>0.
   \]
   Thus \(T_j/r_j\to\infty\). If \(a>0\), division is legitimate and \(a\le a^*(S)\). This also proves the \(a^*(S)=0\) assertion. The square-lattice proof already treats \(a=0\) at App 264.

### B. Discrepancies with the source that preserve the lower bounds

4. **The finite-liminf reduction was moved.** U 23 fixes \(L=\liminf T_j/r_j\) and selects a subsequence converging to finite \(L\) before the lemmas. App 5 leaves the ratio unrestricted and App 266 performs the selection at the end. This is valid for the proposition. App 103 also states the structure lemma with \(T_j\to0\) alone. Its polynomiality claim still follows by applying App 88–97 to a subsequential analytic limit \(h_\infty\) with \(\max|h_\infty|=1\), using \(\operatorname{ord}_{k_0}h_\infty\) directly. **Fix:** Keep the reordering and restore the lost hypothesis specifically in U2 as in finding 1.

5. **Lemma C2 was extracted as a more general algebraic statement.** G 124 says “\(G=S\cdot B_\mu\)” for the previously constructed blow-up. G 126 obtains the direction hypothesis from (P1). App 78 instead assumes that an arbitrary nonzero polynomial map has direction \(N_\mu\) on \(\{G\ne0\}\). This extraction is valid. In coordinates \(x+iy=\mu\kappa\), the identity \(2xG_3=(x^2+y^2-1)G_1\) forces \(x\mid G_1\), and continuity extends the resulting polynomial factor across \(x=0\). **Fix:** Correct the call site in finding 2. The extracted lemma needs no additional hypothesis.

6. **The square-box extremizer has been normalized correctly, but the parenthesis obscures the change.** U 248 says “attained by \((1-T_d(c))/d^2\) after scaling”. App 321 gives \((1-\mathcal T_d(c))/2\), followed by “that is, \((1-\mathcal T_d(c))/d^2\) after scaling”. These functions have different Hessians. Since \(\operatorname{Hess}c(0)=-I\) and \(\mathcal T_d'(1)=d^2\), the first has Hessian \((d^2/2)I\) and maximum one. The second has Hessian \(I\) and maximum \(2/d^2\). **Fix:** Say explicitly that multiplying the source profile by \(d^2/2\) gives the admissible maximizer.

7. **The new nearest-neighbour paragraph proves both upper bounds.** U 263, 267 and 272 give the values and attaining profiles. App 321 adds the upper-bound argument needed to justify “exact” at Main 210.

   On the square lattice, \(\nabla f(0)=0\) kills both sine coefficients. The Hessian condition and \(f(0)=0\) then give \(f=a(2-\cos u-\cos v)\). Evaluation at \((\pi,\pi)\) gives \(4a\le1\), with equality attainable.

   On the unit triangular lattice, take \(R_1=(1,0)\), \(R_2=(1/2,\sqrt3/2)\), \(R_3=R_1-R_2\). Their three outer products are linearly independent and sum to \(3I/2\). Thus all three cosine coefficients are \(-2a/3\), and the constant is \(2a\). At \((u,v)=(2\pi/3,-2\pi/3)\) and its negative, the cosine sum is \(-3/2\). The two values of \(f\) average to \(3a\), since the sine terms cancel. Hence \(3a\le1\). Attainment follows from
   \[
   3+2\bigl(\cos u+\cos v+\cos(u-v)\bigr)=|1+e^{iu}+e^{iv}|^2.
   \]
   This proves the claimed minimum of the cosine sum and the maximum \(9b/2\) of the witness. **Fix:** None. The use of both \(K\) and \(-K\) is necessary for this proof with unrestricted sine coefficients.

8. **Some source material was omitted, but no required proof step was lost there.** U 131 labels the proposed clustering of all bubble centres “[SKETCH, not used]”. App 160 omits it. U 263–276 contains grid values and numerical slopes largely omitted at App 321. The physical consequence at U 278 is outside this appendix and appears at Main 222–226, including the case where the physical gap ratio tends to zero while \(r_h\) stays bounded below. Conversely, App 297 writes out the \(f_\epsilon\) named at U 242. Its formula agrees with G 236. **Fix:** None for either theorem.

### C. Minor points and reference checks

9. **The prose overstates when the descent loses degree.** App 160 says “the limit loses at least one degree at the critical scale”. U 131 says the same. App 147–155 and U 119–129 prove this only when the next limit **again has constant direction**. A bubble can retain the full degree. For example, the local fields \((2\delta x,2\delta y,x^2+y^2-\delta^2)\) have a quadratic constant-direction limit, and at scale \(\delta\) their bubble numerator is still quadratic. **Fix:** Write “At the critical scale either a bubble appears or the next constant-direction limit has strictly lower degree.” The termination proof already uses this correct alternative.

10. **Two local estimates need more precise wording.** At App 50, U 77 and G 44, “the minimum of \(|s|\) on the two discs” need not be positive on the stated open discs. Choose smaller closed discs compactly contained in the two sign regions. At App 97 and U 69, the last sentence uses \(\lim\tau_j^m/M'_j\) while establishing its existence. The ratio is bounded, so one further extraction suffices. Alternatively, divide the convergent normalized coefficient indexed by \(\alpha^*\) by \(a_{j,\alpha^*}\), whose limit is nonzero.

11. **The four review patches are present.** U 346, 348, 350 and 352 correspond respectively to App 66 (generic coprime combination), App 50–52 (arclength), App 228–230 (pointwise convergence of the domain indicators), and App 21 (conjugate profile after reflection). The two U′ repairs at U 258 and 261 also appear at App 305 and 314, including the constant-factor estimate \(M_j=O(\lambda_j^2)\) needed on a general lattice. The remaining zero-division issue is inherited and identified in finding 3.

12. **The external theorem labels agree in substance.** App 269–294 uses `thm:U` as stated at Main 128–134. App 299–318 uses `thm:Uprime` with the Fourier support, Euclidean metric and cell-area factor of Main 202–207. The latter defines \(r_h\) and then writes \(r_j\) in its conclusion. **Fix:** Set \(r_j=r_{h_j}\) there, as Main 129 does, since Main 95 also uses \(r\) for \(D/W\). The formula cited as `eq:O1` at App 15 agrees with Main 567–568. The adjacent description at Main 566 calls \(w=(n_1+in_2)/(1+n_3)\) the coordinate “from the north pole”, although its pole is the south pole. Correct that description. The appendix uses the formula and pole consistently. The `sec:three` notation reference at App 1 agrees with Main 315–319.


hook: Stop
hook: Stop Completed