### Referee Report on [app_rigidity.tex](paper/app_rigidity.tex)

Comparison against [proof_rigidity.md](proof_rigidity.md) (Sections 1–7, Section 8b patches 1–10), [proof_nband.md](proof_nband.md) (Sections 3, 5, Lemmas 3, 4, L, P, and `[patch]` items), and [main.tex](paper/main.tex).

---

### (A) Errors that change or break the mathematics

1. **Added matrix-norm convention breaks the proof of Lemma `appR:derivs` and the remainder bound in Theorem `thm:D` Step 1, and leaves Lemma `appR:derivs` unproved as stated.** *(Introduced by transcription; latent in [proof_nband.md](proof_nband.md#L67-L69) where Lemma 3 did not name its norm.)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L27) (added beyond both sources): *"On matrices $\|\cdot\|$ is the Hilbert Schmidt norm, except for $H$ and its derivatives, where it is the operator norm."*
     - [app_rigidity.tex](paper/app_rigidity.tex#L197-L200) (Lemma `appR:derivs`, from [proof_nband.md](proof_nband.md#L67-L69) Lemma 3): *"there is $C_\alpha$, depending only on $|\alpha|$, with $\|\partial^\alpha P(k)\|\le C_\alpha(dW/D)^{|\alpha|}$"* and *"with $\|(\zeta-H(k))^{-1}\|\le 4/D$ on $\Gamma$... Each product has norm at most $(4/D)^{m+1}d^{|\alpha|}(W/2)^m$."*
     - [app_rigidity.tex](paper/app_rigidity.tex#L538) (Theorem `thm:D` Step 1, from [proof_nband.md](proof_nband.md#L279)): *"$\|R_j(\kappa)\|\le\lambda_j d^2|\kappa|^2$"*.
     - [app_rigidity.tex](paper/app_rigidity.tex#L548) (Theorem `thm:D` Step 3, from [proof_nband.md](proof_nband.md#L291)): *"$\|(\tilde H_j^{V'V'}-\tilde\varepsilon_j)^{-1}\|$"*.
   - **What is wrong:** Under line 27, none of $(\zeta-H(k))^{-1}$, $\partial^\alpha P(k)$, the Taylor remainder $R_j(\kappa)$, or $(\tilde H_j^{V'V'}-\tilde\varepsilon_j)^{-1}$ is "$H$ or its derivatives", so all carry the Hilbert-Schmidt norm.
     - $\|(\zeta-H(k))^{-1}\|_{\mathrm{HS}}\le 4/D$ is **false** for every $N\ge 2$ (for $N=2$ with $E_1(k_0)=0$, $E_2(k_0)=D$, $E_1(k)=D/4$, $E_2(k)=3D/4$, and $\zeta=D/2\in\Gamma$, the eigenvalues of $(\zeta-H(k))^{-1}$ are $\pm 4/D$, so $\|(\zeta-H(k))^{-1}\|_{\mathrm{HS}}=4\sqrt{2}/D>4/D$; in general it can be as large as $4\sqrt{N}/D$).
     - Consequently, the product bound $(4/D)^{m+1}d^{|\alpha|}(W/2)^m$ fails in Hilbert-Schmidt norm, and the proof establishes $\|\partial^\alpha P(k)\|_{\mathrm{op}}\le C_\alpha(dW/D)^{|\alpha|}$, not the Hilbert-Schmidt bound with $C_\alpha$ independent of $N$. (Converting to Hilbert-Schmidt norm without $N$-dependence requires an additional unstated step, e.g. $\operatorname{rank}(\partial^\alpha P)\le 2^{|\alpha|}$ from locally differentiating $P=\psi\psi^\dagger$, giving $\|\partial^\alpha P\|_{\mathrm{HS}}\le 2^{|\alpha|/2}\|\partial^\alpha P\|_{\mathrm{op}}$.)
     - $\|R_j(\kappa)\|_{\mathrm{HS}}\le\lambda_j d^2|\kappa|^2$ is likewise **false** for large $N$ (it acquires a factor up to $\sqrt{N}$ when $N$ eigenvalues have second derivatives of order $d^2/2$).
   - **Fix:** State in [app_rigidity.tex](paper/app_rigidity.tex#L27) that $\|\cdot\|$ is the operator norm on $H$, its derivatives, its Taylor remainders, its resolvents, and in Lemma `appR:derivs` (and add "(operator norm)" to the statement of Lemma `appR:derivs`; Theorem `thm:D` Step 2 runs at fixed $N$, where operator norm suffices for Arzelà-Ascoli). If a Hilbert-Schmidt bound in Lemma `appR:derivs` is desired, explicitly use operator norm in the contour integral and add the rank bound $\operatorname{rank}(\partial^\alpha P)\le 2^{|\alpha|}$.

2. **Proposition `appR:A0` states $|C|=1$, contradicting line 116 and breaking its own proof for $C=-1$.** *(In both [app_rigidity.tex](paper/app_rigidity.tex#L116-L142) and [proof_nband.md](proof_nband.md#L119-L141).)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L116) ([proof_nband.md](proof_nband.md#L119)): *"This definition [of $\lambda_0$], Proposition~\ref{appR:A0} and Lemma~\ref{appR:lam0} are for $C=+1$; for $C=-1$ without the reflection the operator is $\frac14(-\Delta_A-F)$."*
     - [app_rigidity.tex](paper/app_rigidity.tex#L126) ([proof_nband.md](proof_nband.md#L125)): *"Every smooth $P:\Tor\to\CP^{N-1}$ with $|C|=1$ satisfies $T\ge\lambda_0/\Lambda^2$."*
   - **What is wrong:** With $\lambda_0=\inf\|\nabla_z\sigma\|^2/\|\sigma\|^2$ as defined in \eqref{appR:eq:lam0}, the proof of Proposition `appR:A0` (lines 129–141) fails for $C=-1$ without the reflection: $\sum_l\|\nabla_{\bar z}\sigma_l\|^2=\int e_z=\pi(1+T/2)\ne\pi T/2$, and (F6) gives $\sum\operatorname{ind}_j=-1$. (For $C=-1$, the inequality $T\ge\lambda_0/\Lambda^2$ only holds vacuously because $\lambda_0=0$, while Lemma `appR:lam0` fails without switching to $\frac14(-\Delta_A-F)$.) Stating $|C|=1$ directly contradicts line 116.
   - **Fix:** Replace $|C|=1$ with $C=+1$ in Proposition `appR:A0` ([app_rigidity.tex](paper/app_rigidity.tex#L126)), or state explicitly that for $C=-1$ the quantity $\lambda_0$ is the bottom of $\frac14(-\Delta_A-F)$.

---

### (B) Discrepancies with the source or `main.tex` that do not break the mathematics

3. **Added forward reference to `Lemma~\ref{lem:Q0}(1)` in Lemma `appR:L` mismatches Appendix `app:Q`'s domain and uses an undefined symbol $t$.** *(Added beyond [proof_nband.md](proof_nband.md#L191); `\ref` mismatch with [main.tex](paper/main.tex#L837-L845).)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L178): *"$\Phi$ is holomorphic in $\bar\kappa$ (in an affine chart $Y=\psi/\langle e,\psi\rangle$, $|\partial_\kappa Y|^2\le e_z/t^2=0$ by Lemma~\ref{lem:Q0}(1))"*.
     - [main.tex](paper/main.tex#L837-L844) (Appendix `app:Q`): sets $P$ as a map on $\Tor$ with $C=1$, defines $t=t_e=|\langle e,\psi\rangle|^2$ on line 841, and states Lemma `lem:Q0}(1)` as $|\dz y|^2=|\dz Y|^2\le e_z/t^2$.
   - **What is wrong:** (i) Lemma `appR:L` is on $\R^2$, not $\Tor$ with $C=1$ (though the proof of `lem:Q0}(1)` is purely local, so there is no logical circularity despite Appendix `app:Q` depending on Appendix `app:nband`); (ii) $t$ is not defined in Lemma `appR:L`; (iii) `lem:Q0` uses $\dz$ while Lemma `appR:L` uses $\partial_\kappa$.
   - **Fix:** Replace the citation to `lem:Q0}(1)` with the one-line local identity $\partial_\kappa(\psi/\langle e,\psi\rangle)=Q\partial_\kappa\psi/\langle e,\psi\rangle-\psi\langle e,Q\partial_\kappa\psi\rangle/\langle e,\psi\rangle^2=0$ on $\{|\langle e,\psi\rangle|>0\}$.

4. **`Lemma~\ref{appR:lambda}` relies on the proof (not statement) of `Lemma~\ref{lem:lambdapi}`, and `Lemma~\ref{lem:lambdapi}` omits hypotheses and the formal definition of $\lambda_\pi$.** *(Split of [proof_rigidity.md](proof_rigidity.md#L34-L38) Lemma 0 across [main.tex](paper/main.tex#L663-L668) and [app_rigidity.tex](paper/app_rigidity.tex#L207-L212).)*
   - **Locations and quotes:**
     - [main.tex](paper/main.tex#L663-L664): *"$\lambda_\pi(P)$ is well defined, $\lambda_\pi<\pi$, and $\lambda_\pi\ge 1/\Lambda$."*
     - [app_rigidity.tex](paper/app_rigidity.tex#L208-L211): *"$\lambda_\pi(P)=\min\{\rho\in(0,\pi]:E^*(\rho)\ge\pi\}$, $E^*(\lambda_\pi)=\pi$, every disc of radius at most $\lambda_\pi$ has energy at most $\pi$, and some disc of radius $\lambda_\pi$ has energy exactly $\pi$."* Proof: *"In the proof of Lemma~\ref{lem:lambdapi}, $E^*$ is continuous and nondecreasing..."*
   - **What is wrong:** `lem:lambdapi` does not state its hypotheses ($P:\Tor\to\CP^{N-1}$ smooth, $|C|=1$) or $E^*(\lambda_\pi)=\pi$, and [main.tex](paper/main.tex#L108) only gives an informal verbal definition of $\lambda_\pi$. Thus `appR:lambda` depends on reading the proof of `lem:lambdapi` rather than its statement. (The slight strengthening from "radius $\lambda_\pi$" in [proof_rigidity.md](proof_rigidity.md#L36) to "radius at most $\lambda_\pi$" and attainment in `appR:lambda` is valid.)
   - **Fix:** State the full hypotheses, the definition $\lambda_\pi(P)=\min\{\rho\in(0,\pi]:E^*(\rho)\ge\pi\}$, and the conclusions of `appR:lambda` directly inside `lem:lambdapi` in [main.tex](paper/main.tex#L663-L668).

5. **Claim in Theorem `thm:D` Step 3 asserts a second eigenvalue of $L(\kappa)$ before $m=1$ is excluded.** *(Inherited from [proof_nband.md](proof_nband.md#L289-L291), where the patch was appended inside the proof without editing the Claim.)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L546) ([proof_nband.md](proof_nband.md#L289)): *"Claim: for every $\kappa$, the lowest eigenvalue of $L(\kappa)$ is simple, the next one is at least $\varepsilon$ above it, and $\Phi(\kappa)$ is the projector onto its eigenvector (extended by $0$ on $V'$)."*
     - [app_rigidity.tex](paper/app_rigidity.tex#L548) ([proof_nband.md](proof_nband.md#L291)): *"The case $m=1$ is excluded at the end of this step, using only $|\phi_j^{V'}|\to 0$; the statement about the second eigenvalue is for $m\ge 2$."*
   - **What is wrong:** When $m=1$, $\dim V=1$ and $L(\kappa)$ has no second eigenvalue, so the Claim is ill-formed until $m=1$ is ruled out. The underlying argument is valid.
   - **Fix:** Exclude $m=1$ first (using $|\phi_j^{V'}|\to 0\implies\Phi(\kappa)=|e_1\rangle\langle e_1|$, contradicting Step 2), and then state the Claim for $m\ge 2$.

6. **Lemma `appR:weak` invokes the $H^1\cap L^\infty$ product rule on $U$ before restricting to discs $D\Subset U$.** *(Incomplete propagation of Patch 2 of [proof_rigidity.md](proof_rigidity.md#L363).)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L257) ([proof_rigidity.md](proof_rigidity.md#L102)): *"The product rule holds in $H^1\cap L^\infty$, so $\partial\Phi=(\partial\Phi)\Phi+\Phi(\partial\Phi)$ for $\partial=\dz,\dzb$"*.
     - [app_rigidity.tex](paper/app_rigidity.tex#L265): *"on each open disc $D$ with $\bar D\subset U$, where $\Phi\in H^1(D)\cap L^\infty(D)$ (not on $U$, which may have infinite measure)."*
   - **What is wrong:** When $|U|=\infty$, $\Phi\notin H^1(U)$ since $\|\Phi\|_{L^2(U)}^2=|U|=\infty$; $\Phi$ is only in $H^1_{\mathrm{loc}}(U)\cap L^\infty(U)$. The product rule is local and holds on every disc $D\Subset U$.
   - **Fix:** Change line 257 to *"The product rule holds in $H^1(D)\cap L^\infty(D)$ on every disc $D$ with $\bar D\subset U$"*.

7. **Lemma `appR:derivs` omits $\alpha=0$ from its proof and cites an unstated, unnecessary condition $d\ge 1$.** *(Inherited from [proof_nband.md](proof_nband.md#L67-L69).)*
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L197-L200): *"every multi-index $\alpha$"* ... *"$1\le m\le|\alpha|$. Each product has norm at most $(4/D)^{m+1}d^{|\alpha|}(W/2)^m\le(4/D)(2dW/D)^{|\alpha|}$, because $W/D\ge 1$ and $d\ge 1$."*
   - **What is wrong:** For $\alpha=0$, $1\le m\le|\alpha|$ is empty (though $\|P(k)\|=1$ trivially). Also $d\ge 1$ is neither stated in the lemma nor used in the inequality, since $d$ already carries the exponent $|\alpha|$ (only $2W/D\ge 1$ is used to bound $(2W/D)^m\le(2W/D)^{|\alpha|}$).
   - **Fix:** Dispose of $\alpha=0$ separately ($\|P(k)\|=1$), assume $|\alpha|\ge 1$ in the differentiation, and delete *"and $d\ge 1$"*.

8. **Incomplete `Renamed symbols` list and structural changes from sources.**
   - **Locations and quotes:**
     - [app_rigidity.tex](paper/app_rigidity.tex#L40) omits three renamings that occur in the text: the excess measure $\nu$ of [proof_rigidity.md](proof_rigidity.md#L128) (Lemma 4) is renamed $\nu'$ in [app_rigidity.tex](paper/app_rigidity.tex#L290); the derivative index $\mu$ of [proof_nband.md](proof_nband.md#L79-L99) is renamed $a\in\{x,y\}$ in [app_rigidity.tex](paper/app_rigidity.tex#L69-L91); and the eigenvectors $\varphi_j,\varphi$ of [proof_nband.md](proof_nband.md#L291) become $\phi_j,\phi$ in [app_rigidity.tex](paper/app_rigidity.tex#L548).
     - The Beta$(2,N-2)$ distribution, in the proof of Lemma P in [proof_nband.md](proof_nband.md#L201), is promoted into the statement of Lemma `appR:P` ([app_rigidity.tex](paper/app_rigidity.tex#L190)), matching (I3) of [proof_rigidity.md](proof_rigidity.md#L62).
     - Corollary S2 of [proof_rigidity.md](proof_rigidity.md#L346) is demoted to an unnumbered remark at [app_rigidity.tex](paper/app_rigidity.tex#L505).
   - **Fix:** Add $\nu\to\nu'$, $\mu\to a$, and $\varphi\to\phi$ to line 40 if exact completeness is wanted.

---

### (C) Minor points

9. **Lemma `appR:stokes` Step b states $a_j+b_j=1$ "for almost every $y$" while the next paragraph uses it at a specific regular value $y^*$.** *(Inherited from [proof_rigidity.md](proof_rigidity.md#L206-L212).)*
   - **Locations:** [app_rigidity.tex](paper/app_rigidity.tex#L384) (*"$a_j(y)+b_j(y)=1$ for almost every $y\in\mathcal I\cup\mathcal O$"*) vs [app_rigidity.tex](paper/app_rigidity.tex#L390) (*"a regular value $y^*\in\mathcal O$ ... $b_j(y^*)\ge 0$, hence $a_j(y^*)\le 1$"*).
   - **Fix:** By \ref{appR:cDeg}, $a_j(y)+b_j(y)=1$ holds for *every regular value* $y\in\mathcal I\cup\mathcal O$; replace "for almost every $y$" with "for every regular value $y$" on line 384.

10. **Non-strict inclusion and unnecessary intersection in Lemma `appR:stokes` Steps a and b.** *(Inherited from [proof_rigidity.md](proof_rigidity.md#L198-L212).)*
    - **Locations:** [app_rigidity.tex](paper/app_rigidity.tex#L375) writes $\{|y-A|<|B|/(R-|\kappa_0|)\}\subset\{|y-A|<1/2\}$, where equality holds if $R=|\kappa_0|+2|B|$; line 390 checks $\sigma(\mathcal O\cap\{|y|>\omega_2\})>0$ when only $\sigma(\mathcal O)>0$ is used.
    - **Fix:** Write $\subseteq$ on line 375 and $\sigma(\mathcal O)>0$ on line 390.

11. **Lemma `appR:F`(F5) omits the smoothing argument for Lipschitz continuity across $\{\sigma=0\}$.** *(Inherited from [proof_nband.md](proof_nband.md#L99).)*
    - **Locations:** [app_rigidity.tex](paper/app_rigidity.tex#L78) and [line 91](paper/app_rigidity.tex#L91) prove only $\partial_a|\sigma|^2=2\operatorname{Re}(\sigma^\dagger\nabla_a\sigma)$ (valid on $\{\sigma\ne 0\}$), whereas the same $(|\sigma|^2+\delta^2)^{1/2}$ trick is explicitly written out later in Proposition `appR:A0` ([line 137](paper/app_rigidity.tex#L137)).
    - **Fix:** Add *"applying this to $(|\sigma|^2+\delta^2)^{1/2}$ and letting $\delta\to 0$ gives the Lipschitz and a.e.\ gradient bounds"* on line 91.

12. **Empty-$X_j$ edge case and imprecise reference to "Step 2 of Theorem~\ref{thm:U}".**
    - **Locations:** [app_rigidity.tex](paper/app_rigidity.tex#L363) and [line 395](paper/app_rigidity.tex#L395) do not note that $X_j$ may be empty (if $|w_j|<\omega_j$ on $\Tor\setminus\bar{\mathcal B}_j$, in which case $\partial X_j=\emptyset$ and the term vanishes). [app_rigidity.tex](paper/app_rigidity.tex#L411) refers to *"Step 2 of Theorem~\ref{thm:U}"*, whereas `thm:U` in [main.tex](paper/main.tex#L128-L134) has no numbered steps (Step 2 is in its proof in Appendix `app:U`).
    - **Fix:** Add "(possibly empty)" to $X_j$ on line 363/395, and write *"Step 2 of the proof of Theorem~\ref{thm:U} (Appendix~\ref{app:U})"* on line 411.

13. **Note on [main.tex](paper/main.tex#L647) immediately preceding `\input{app_rigidity}`:** Line 647 says *"The two short lemmas come first"*, while three lemmas (`lem:bernsteinmatrix`, `lem:gradient`, `lem:lambdapi`) actually precede `\input{app_rigidity}`.

---

### Verification of specifically requested items

- **Review patches:** All 10 patches of [proof_rigidity.md](proof_rigidity.md#L358-L375) Section 8b (including Patch 2 on discs $D\Subset U$, Patch 3/10 fixing the Gram-Schmidt order to $p_\Pi u^1,p_\Pi u^2$, Patch 4 restricting $t$ in Cases 2 and 3, Patch 5 for $\ell=\infty$, Patch 6 for $y=y'$, Patch 7 removing "sharp", Patch 8 taking an a.e. convergent subsequence of $\xi_k$) and all 6 `[patch]` items of [proof_nband.md](proof_nband.md#L85-L291) are merged into [app_rigidity.tex](paper/app_rigidity.tex), subject only to the incomplete propagations noted in Findings 2, 5, and 6.
- **Hélein's regularity theorem ([app_rigidity.tex](paper/app_rigidity.tex#L54), [L265–L269](paper/app_rigidity.tex#L265-L269)):** Hypotheses are satisfied on each open disc $D\Subset U$: $\mathcal N\subset\operatorname{Herm}(\C^N)$ is a smooth compact submanifold without boundary under the Hilbert-Schmidt metric; $\Phi\in H^1(D)\cap L^\infty(D)$ takes values in $\mathcal N$ a.e.; for $\xi\in H^1_0(D)\cap L^\infty(D)$ tangent along $\Phi$, $\eta=[\xi,\Phi]\in H^1_0(D)\cap L^\infty(D)$ is properly justified via truncation, mollification, and an a.e.-convergent subsequence; $[[\xi,\Phi],\Phi]=\xi$ holds with the correct sign; and $\operatorname{div}[\Phi,\nabla\Phi]=0$ implies $\int_D\tr(\nabla\Phi\cdot\nabla\xi)=0$.
- **Sacks-Uhlenbeck removable singularity ([app_rigidity.tex](paper/app_rigidity.tex#L55), [L178](paper/app_rigidity.tex#L178)):** Hypotheses of Theorem 3.6 of Sacks-Uhlenbeck (1981) are satisfied in $\varsigma=1/\bar\kappa$ on $\{0<|\varsigma|<1\}$: $\Phi$ is holomorphic in $\varsigma$ into compact Kähler $\CP^{N-1}$ (hence harmonic), its Dirichlet energy on $\{0<|\varsigma|<1\}$ equals $\int_{|\kappa|>1}\tr g\le 2\pi<\infty$ by conformal invariance, and its $C^\infty$ extension over $\varsigma=0$ remains holomorphic by continuity of $\partial_{\bar\varsigma}$.
- **Vitali's convergence theorem ([app_rigidity.tex](paper/app_rigidity.tex#L62), [L475–L477](paper/app_rigidity.tex#L475-L477)):** Hypotheses are satisfied on the finite measure space $\Tor\times G_\epsilon$: $\Psi(\Pi,\psi_j(k))\ge 0$ is Borel measurable, converges a.e. to $\Psi(\Pi,e_\infty)$ (since $P_j\to[e_\infty]$ a.e. and $p_\Pi e_\infty\ne 0$ on $G_\epsilon$), and is uniformly bounded in $L^{3/2}(\Tor\times G_\epsilon)$ because $\int_{\mathrm{Gr}(2,N)}|p_\Pi\psi|^{-3}d\mu_G=B(1/2,N-2)/B(2,N-2)<\infty$ for all $N\ge 3$.
- **Theorem `thm:S` Step 3 for $N\ge 3$ ([app_rigidity.tex](paper/app_rigidity.tex#L464-L493)):** No mathematical error found. The subsequence with $T_j/\lambda_j^2\to\ell<\infty$, $\Phi$, and $e_\infty$ is fixed before choosing the datum, $\eta$, $\epsilon$, and $\Pi_j$; the Gram-Schmidt order $p_\Pi u^1,p_\Pi u^2$ equals $(u^1,u^2)$ at $\Pi^*$; Markov's inequality on $\mathrm{Gr}(2,N)$ and on $G_\epsilon$ leaves positive measure $\ge\frac{\eta\mu_G(G_\epsilon)}{2(1+\eta)}$ for $\Pi_j$; $\bar I_j\in[4\pi^2,\infty)$ converges to $\bar I_\epsilon$ by Vitali; $w_j(k)\to w_\epsilon$ a.e. by joint continuity at $(\Pi_\epsilon,[e_\infty])$ giving $|X_j|\to 0$; and $|B(\Pi_\epsilon)|\to|B(\Pi^*)|$ holds as $\epsilon\to 0$ uniformly over $\Pi_\epsilon\in G_\epsilon$ despite the subsequence depending on $\epsilon$ and $\eta$.
