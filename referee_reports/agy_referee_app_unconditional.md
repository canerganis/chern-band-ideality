### Summary of Verification Checks

- **Review patches merged:** All patches from [proof_unconditional.md](proof_unconditional.md) Section 10b (P1 at L346, P2 at L348, P3 at L350, P4 at L352), the Corollary U1 constraint patch (L232), and the two Section 5b repairs (Items 0 and 3, L258 and L261) are merged into [app_unconditional.tex](paper/app_unconditional.tex) (L66, L50, L228, L21, L274/L278, L305, L314) without introducing errors.
- **Added paragraph in the last remark ([app_unconditional.tex](paper/app_unconditional.tex#L321)):** Checked from scratch. Both upper bounds ($a^* \le 1/4$ for square nearest-neighbour; $a^* \le 1/3$ for unit-lattice-constant triangular nearest-neighbour) are **correct**:
  - *Square:* $f(0)=0$ and $f\ge 0$ force $\nabla f(0)=(b_1,b_2)=0$; $\Hess f(0)=\operatorname{diag}(-a_1,-a_2)=aI$ ($a\ge 0$) and $f(0)=0$ force $f=a(2-\cos u-\cos v)$, whose maximum is $4a\le 1$.
  - *Triangular:* With $R_1=(1,0)$, $R_2=(1/2,\sqrt3/2)$, $R_3=R_1-R_2=(1/2,-\sqrt3/2)$ (up to orthogonal rotation, which preserves both claims), the three symmetric matrices $R_iR_i^T$ form a basis of $\operatorname{Sym}_2(\R)$ and satisfy $\sum_{i=1}^3 R_iR_i^T=\frac32 I$. Since $\nabla^2(\sin(k\cdot R_i))|_{k=0}=0$, $\Hess f(0)=-\sum_i\alpha_i R_iR_i^T=aI$ uniquely forces $\alpha_i=-2a/3$, and $f(0)=0$ forces $a_0=2a$. Writing $f(k)=f_{\rm even}(k)+f_{\rm odd}(k)$ with $f_{\rm even}(k)=2a-(2a/3)\sum_i\cos(k\cdot R_i)$, the points $\pm K$ defined by $K\cdot R_1=2\pi/3$, $K\cdot R_2=-2\pi/3$ (so $K\cdot R_3=4\pi/3$) satisfy $\sum_i\cos(\pm K\cdot R_i)=-3/2$, giving $f_{\rm even}(\pm K)=3a$. Since $f_{\rm odd}(-K)=-f_{\rm odd}(K)$, $\max(f(K),f(-K))\ge (f(K)+f(-K))/2=3a$; $f\le 1$ yields $a\le 1/3$. (Using oddness at $\pm K$ correctly avoids the false claim $\beta_i=0$, which $\nabla f(0)=0$ does not force on the triangular lattice.) Only minor exposition nits appear in (C) below.
- **Other additions beyond the source:** The standalone phrasing of Lemma `appU:C2` (L77–L83), the Wirtinger identities (L41), the explicit $|\alpha|^2+|\beta|^2=1$ and $\lambda>0$ in (S2) (L15, L19), the clarification on taking $\sup$ over $\mathbf p$ after $j\to\infty$ (L241, from source Section 10 item 5), the $h_j\to f\,e_\infty$ and $a$-limit steps in Corollary `appU:U2` (L282, L286), and the $f\ge 0$ qualification in Corollary `appU:U3` (L290) are all correct. One added phrase in Lemma `appU:structure` Step f (L121) has a literal domain shift error (see Finding 1 below).

---

### (A) Errors that change or break the mathematics

None found in [app_unconditional.tex](paper/app_unconditional.tex).

#### Three steps trusted least (and why)

1. **Lemma `appU:limit`, Steps A2 and A5 ([app_unconditional.tex](paper/app_unconditional.tex#L66-L72)) — real-analytic local factorisation and removable singularities into $\hat\C$.**
   - Every subsequent result fails if $h_\infty$ is not $f\,e_\infty$ with $f\ge 0$, yet this lemma leans on two unproved black boxes `(C5)` and `(C2)` applied with compressed steps.
   - In A2, coprimality of $g_a$ and $\sum_i t_i g_i$ is shown in the *real* ring $\R\{x,y\}$, whereas `(C5)` asserts isolated common zeros *after complexification*; this relies on the unstated fact that coprime real power-series germs remain coprime in $\C\{x,y\}$ (which requires pairing non-real irreducible factors with their conjugates). In addition, A2 jumps from "$g$ has no other zero near $k_1$" to "$k_1$ has a neighbourhood containing no other point of $Z_g$" without showing that at a nearby $k_2\ne k_1$ the local gcd $s^{(2)}$ divides into $g$ so that $g(k_2)\ne 0\implies g^{(2)}(k_2)\ne 0$.
   - In A5, `(C2)` is applied to a meromorphic map $\phi=\bar w:D^*\to\hat\C$ whose poles could a priori accumulate at $k_1$; ruling that out requires the meromorphic/spherical Picard argument (post-composing with a Möbius map if 3 values are omitted), stronger than the standard holomorphic-to-$\C$ version.

2. **Lemma `appU:degzero` and Step 2 of Proposition `appU:precise` ([app_unconditional.tex](paper/app_unconditional.tex#L164-L173), [L202-L217](paper/app_unconditional.tex#L202-L217)) — cap surgery, orientation bookkeeping, and degree-zero boundary estimate.**
   - This is the step that eliminates the earlier hypothesis `(P2)` and is sensitive to interacting signs and topological hypotheses.
   - Orientation signs pass through $n\mapsto R_1 n\mapsto w'\mapsto v=1/w'$ (relying on $v$ being the coordinate of the $SO(3)$ rotation $R_x(\pi)$, not a reflection), $\det Dv=-(1+|v|^2)^2\mathcal J/4$, and the cancellation $(+1)-(+1)=0$ for regular values $\mathbf q\in V_{\varepsilon_j}$ in $X_j$. A single sign flip changes the signed count on $X_j$ from $0$ to $2$ and invalidates $\int_{X_j}|\dzb v|^2=\int_{X_j}|\dz v|^2$.
   - The decomposition $Y_j=Y^b_j\cup X_j$ and the Stokes identity on $\Omega_j$ depend on $C^1$ stability of embeddings on $\bar O$, embeddedness of $c_j+\lambda_j\bar O$ in $\Tor$ (and in $\mathrm{BZ}$ for Theorem `thm:Uprime`), and disjointness of $Y_j$ from $c_j+\lambda_j\partial O$ so that $X_j$ and $\Omega_j$ are smooth-boundary surfaces and $w'_j$ has no poles on $\overline{\Omega_j}$.

3. **Proposition `appU:bubble` ([app_unconditional.tex](paper/app_unconditional.tex#L141-L158)) together with Lemma `appU:taylor` item 3 ([app_unconditional.tex](paper/app_unconditional.tex#L87-L98)) — degree drop in the finite descent.**
   - Termination of the descent rests entirely on $c'=0$ forcing $\deg G'\le d_i-1$ at line 155.
   - This requires uniform $C^k$ remainder control $O(\tau_j^{m+1})$ for all $k$ (including $k>m$) in Lemma `appU:taylor`, convergence of $\tau_j^m/M'_j$ along the same subsequence, and the exact threshold choice $a_i=|u-u^i|^2/4\in(0,1]$ to simultaneously forbid $u'=u^i$, $u'=-u^i$, and $u'=u$ (if $u'=-u^i$ were allowed, $c'$ would not vanish and the degree would not drop). It also invokes Lemma `appU:structure` at every intermediate scale $\lambda^i_j\tau_j\to 0$.

---

### (B) Discrepancies with the source or main text that do not break the mathematics

1. **Shifted domain in added phrase of Lemma `appU:structure`, Step f.**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L121) vs. [proof_unconditional.md](proof_unconditional.md#L97).
   - **Appendix:** *"On $\{G\ne0\}$ the direction of $R\,G(\kappa_1+\cdot)$ is $RN(\kappa_1+\cdot)=N_\mu$, so Lemma~\ref{appU:C2} gives $R\,G(\kappa_1+\kappa)=S\,B_\mu$ with a polynomial $S\ge0$."*
   - **Source:** *"Then Lemma C2 of proof_general.md [INHERITED; its proof uses only that the map is a polynomial whose direction is $N_\mu$ on a dense open set] gives $R\cdot G(\kappa_1+\kappa)=S\cdot B_\mu$ with a polynomial $S\ge0$."*
   - **What is wrong:** The added domain $\{G\ne0\}$ omits the translation by $\kappa_1$; at $\kappa\in\{G\ne 0\}$ one can have $G(\kappa_1+\kappa)=0$, where the direction of $R\,G(\kappa_1+\cdot)$ is undefined.
   - **Fix:** Replace `On $\{G\ne0\}$` with `On $\{G(\kappa_1+\cdot)\ne0\}$`.

2. **Mismatch between Theorem `thm:U` in `main.tex` and Corollary `appU:U3` on the sign hypothesis $f\ge 0$.**
   - **Locations:** [main.tex](paper/main.tex#L133) vs. [app_unconditional.tex](paper/app_unconditional.tex#L290) and [proof_unconditional.md](proof_unconditional.md#L238).
   - **Main text (`thm:U`):** *"If the whole sequence satisfies $h_j\to f\,e_\infty$ and $f$ has no zero at which the Hessian is a positive multiple of the identity, then $T_j/r_j\to\infty$."*
   - **Appendix (`appU:U3`):** *"Let $h_j$ be as in (S1) with $r_j\to0$ and $h_j\to f\,e_\infty$, with $f$ and $e_\infty$ as in (S3). If $f$ has no zero at which the Hessian is a positive multiple of the identity, then $T_j/r_j\to\infty$."* (Source L238 also lacked the explicit `with f and e_∞ as in (S3)`.)
   - **What is wrong:** Literally read without carrying $f\ge 0$ from the preceding sentence, the last sentence of `thm:U` in `main.tex` fails if $f\le 0$ (take $f=-\tilde f\le 0$ and $e_\infty=-\tilde e_\infty$ for a bounded-$T/r$ sequence converging to $\tilde f\tilde e_\infty$; then $\Hess f\le 0$ at every zero). Corollary `appU:U3` only proves it under $f\ge 0$ (via (S3)).
   - **Fix:** In [main.tex](paper/main.tex#L133), write *"If the whole sequence satisfies $h_j\to f\,e_\infty$ with $f\ge 0$..."* (or *"no zero at which the Hessian is a nonzero multiple of the identity"* if $f\le 0$ is permitted).

3. **Missing hypotheses / unstated reduction in Lemma `appU:structure` and the preceding remark.**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L100-L103) vs. [proof_unconditional.md](proof_unconditional.md#L71), [L79](proof_unconditional.md#L79).
   - **Appendix:** L100 states *"With $g_j=h_j$, $G=h_\infty$ and $\tau_j=\lambda_j\to0$, Lemma~\ref{appU:taylor} shows that every blow-up limit at scales $\lambda_j\to0$ is a polynomial map, of degree at most $\operatorname{ord}_{k_0}f$ where $k_0=\lim c_j$."* L103 states *"Let $h_j$ be as in (S1) with $T_j\to0$, let $c_j\in\R^2$, $\lambda_j\to0$, and let $G$ be a blow-up limit at $(c_j,\lambda_j)$ (a polynomial map by Lemma~\ref{appU:taylor}, $G\not\equiv0$)."*
   - **Source:** In the source, (S1) and (S3) ($r_j\to 0$, $h_j\to f\,e_\infty$) are standing assumptions for all of Sections 2–5.
   - **What is wrong:** Because the appendix removed (S3) as a standing assumption, L103 assumes neither $r_j\to 0$, nor $h_j\to f\,e_\infty$, nor convergence of $c_j\in\R^2$ (nor $\lambda_j>0$, which sits only in (S4)), yet invokes L100/Lemma `appU:taylor` (which needs $h_j\to h_\infty$ and $c_j\to k_0$ and refers to $\operatorname{ord}_{k_0}f$). The conclusion of L103 still holds by reducing $c_j\bmod 2\pi\Z^2$ and passing to a subsequence with $c_j\to k_0$ and $h_j\to h_\infty$ (by (S1), giving $\operatorname{ord}_{k_0}h_\infty<\infty$), and noting that (i) also yields $S\not\equiv 0$ (omitted in L105 as in source L81).
   - **Fix:** In L100, replace $\operatorname{ord}_{k_0}f$ by $\operatorname{ord}_{k_0}h_\infty$ (or state $h_j\to h_\infty=f\,e_\infty$) and note reduction of $c_j\bmod 2\pi\Z^2$ along a subsequence; in L103, specify $\lambda_j\in(0,1]$ (or $\lambda_j\to 0^+$) and note the same subsequence reduction for applying Lemma `appU:taylor`.

4. **Omitted hypothesis and ambiguous scope in Corollary `appU:U2`.**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L282) vs. [proof_unconditional.md](proof_unconditional.md#L234) and [main.tex](paper/main.tex#L133).
   - **Appendix:** *"If $T_j/r_j$ stays bounded along a subsequence, then on a further subsequence: $h_j\to f\,e_\infty$ as in (S3); ... and $\liminf T_j/r_j\ge1/(\pi a)$. Every bubble datum along such a subsequence is of this kind."*
   - **Source:** In the source, $r_j\to 0$ and $h_j\to f\,e_\infty$ were already fixed in (S1)/(S3) before Corollary U2.
   - **What is wrong:** (a) Unlike Proposition `appU:precise` and Corollary `appU:U3`, Corollary `appU:U2` omits the hypothesis *"Let $h_j$ be as in (S1) with $r_j\to 0$"* (needed both for $T_j\to 0$ and for $\max|h_j|=1$ in the formula $a=\lim 2|\mu|^2|h_j(c_j)|/\lambda_j^2$). (b) In the final sentence, *"such a subsequence"* is ambiguous: it holds for a further subsequence along which $h_j\to f\,e_\infty$, not for an arbitrary subsequence where $T_j/r_j$ is merely bounded (along which $h_j$ need not converge to a single $f\,e_\infty$). (c) Unlike `thm:U` in `main.tex` L133 (`\ge 1/(\pi a) \ge 2/(\pi d^2)`), Corollary `appU:U2` does not state `\ge 2/(\pi d^2)` (already proved in Proposition `appU:precise` item 2).
   - **Fix:** Begin Corollary `appU:U2` with *"Let $h_j$ be as in (S1) with $r_j\to 0$."*, add `$\ge 2/(\pi d^2)$`, and clarify the last sentence to *"Every bubble datum along a further subsequence with $h_j\to f\,e_\infty$ is of this kind."*

5. **Omission of nonvanishing hypothesis $h:\mathrm{BZ}\to\R^3\setminus\{0\}$ in Theorem `thm:Uprime` (main text and appendix).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L301) and [main.tex](paper/main.tex#L203) vs. [proof_unconditional.md](proof_unconditional.md#L246).
   - **Source:** *"h: BZ → R³ \ {0} with h(k) = Σ_{R∈S} c_R e^{ik·R}..."*
   - **Main text & Appendix:** Neither explicitly states $h(k)\ne 0$ for all $k\in\mathrm{BZ}$ (only implicit in $n=h/|h|$ and $|\deg n|=1$).
   - **Fix:** Add `$h:\mathrm{BZ}\to\R^3\setminus\{0\}$` in [main.tex](paper/main.tex#L203) (and optionally L301 of the appendix).

6. **Confusing/inverted parenthetical scaling remark in Remark (2).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L321) vs. [proof_unconditional.md](proof_unconditional.md#L248) and [main.tex](paper/main.tex#L612).
   - **Appendix:** *"and the value is attained by $(1-\Cheb_d(c))/2$, $c=2\cos^2(k_x/2)\cos^2(k_y/2)-1$ (that is, $(1-\Cheb_d(c))/d^2$ after scaling)."*
   - **Source:** *"attained by (1 − T_d(c))/d² after scaling."*
   - **What is wrong:** $(1-\Cheb_d(c))/2$ already has $\max=1$, $f(0)=0$, and $\Hess f(0)=(d^2/2)I$; it is obtained *from* the Appendix B profile $s_d(c)p=(1-\Cheb_d(c))/d^2$ (which has $\max=2/d^2$ and $\Hess(0)=I$) after scaling to maximum $1$. The parenthetical `"that is, (1-\Cheb_d(c))/d^2 after scaling"` reads backwards unless one already knows Appendix B.
   - **Fix:** Replace the parenthetical with *"(the limit profile $(1-\Cheb_d(c))/d^2$ of Appendix~\ref{app:rangeD} scaled to maximum $1$)"*.

7. **Missing unit-lattice-constant specification in `main.tex` for $a^*=1/3$.**
   - **Locations:** [main.tex](paper/main.tex#L210) vs. [app_unconditional.tex](paper/app_unconditional.tex#L321).
   - **Main text:** *"For nearest neighbour hopping only, $a^*=1/4$ on the square lattice (bound $4/\pi$) and $a^*=1/3$ on the triangular lattice (bound $3\sqrt3/(2\pi)\approx0.8270$); these two values are exact."*
   - **Appendix:** Specifies *"(triangular lattice, unit lattice constant)"*.
   - **What is wrong:** Under rescaling $\Lambda\mapsto\ell\Lambda$, $a^*(\ell S)=\ell^2 a^*(S)$, so $a^*=1/4$ and $a^*=1/3$ require unit lattice constant (only the ratio $A_{\rm cell}/(\pi a^*)$ is scale-invariant).
   - **Fix:** Add *"with unit lattice constant"* in [main.tex](paper/main.tex#L210) (and for the square lattice in L321 as well).

8. **Overstated reference to `\eqref{eq:O1}` in (S2).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L13-L15) vs. [main.tex](paper/main.tex#L567-L570).
   - **Appendix:** *"Then for all $j$ $\int_{\Tor}\mathcal J_j=4\pi$, $T_j=\int_{\Tor}e_j\,d^2k$, $e_j\ge0$, which is \eqref{eq:O1}."*
   - **Main text (`\eqref{eq:O1}`):** Displays only $T=\int_{\Tor}e\,d^2k$ and $e=\frac{2}{\pi}\frac{|\dz w|^2}{(1+|w|^2)^2}\ge 0$ (the area identity is stated in prose in L570, not in `\eqref{eq:O1}`).
   - **Fix:** Write *"where the second and third relations are \eqref{eq:O1}."*

9. **Partially mismatched scope sentence at the end of (S1).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L5) vs. [proof_unconditional.md](proof_unconditional.md#L23).
   - **Appendix:** *"Sections~\ref{appU:sec:lemmas} and~\ref{appU:sec:bubble} and Steps~1 to~3 of the proof of Proposition~\ref{appU:precise} use only $T_j\to0$ and $r_j\to0$."*
   - **What is wrong:** Because the appendix moved the `T_j/r_j → L` reduction out of (S1) to L266, this sentence no longer contrasts with anything in (S1), and Lemmas `appU:sign`, `appU:C2`, `appU:taylor`, `appU:structure` in Section `appU:sec:lemmas` do not even assume $r_j\to 0$ (or $T_j\to 0$ for the first three).
   - **Fix:** Either drop the last sentence of (S1) (each lemma now states its own hypotheses) or say that Steps 1–3 of Proposition `appU:precise` do not require boundedness of $T_j/r_j$.

---

### (C) Minor points

1. **Open vs. closed discs and domain in Lemma `appU:sign` (present in both sources and appendix).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L46), [L50](paper/app_unconditional.tex#L50); [proof_unconditional.md](proof_unconditional.md#L75), [L77](proof_unconditional.md#L77); [proof_general.md](proof_general.md#L44).
   - **Issue:** (a) $\hat n_j$ is defined on the open disc $B$, while $s$ is defined on $\bar B$, so *"uniformly on $\{|s|\ge\eta\}$"* should be *"uniformly on $\{k\in B:|s(k)|\ge\eta\}$"*. (b) In the proof, *"Suppose $s>0$ on a disc $B(a,\varrho)\subset B$ and $s<0$ on $B(b,\varrho)\subset B$... For $\eta$ below the minimum of $|s|$ on the two discs"* requires **closed** discs $\overline{B(a,\varrho)},\overline{B(b,\varrho)}\subset B$ so that $\min|s|>0$ is attained. (c) Measurability of $x\mapsto \ell_x$ for Fubini is unstated (it holds because $t_2$ is lower semicontinuous and $t_1$ is Borel measurable).
   - **Fix:** Replace the open discs with closed discs $\overline{B(a,\varrho)},\overline{B(b,\varrho)}\subset B$ and restrict $\{|s|\ge\eta\}$ to $B$.

2. **Compressed local-ring step in Lemma `appU:limit`, Step A2 (present in both source and appendix).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L66); [proof_general.md](proof_general.md#L42).
   - **Issue:** *"Every $k_1$ has a neighbourhood containing no other point of $Z_g$"* does not immediately follow from $g(k_2)\ne 0$ without noting that at $k_2\ne k_1$ the factor $s$ divides the local gcd $s^{(2)}$ at $k_2$, so $g$ is a multiple of $g^{(2)}$ near $k_2$, forcing $g^{(2)}(k_2)\ne 0$.
   - **Fix:** Insert that one-sentence justification.

3. **Redundant boundedness remark at the end of Lemma `appU:taylor` (present in both source and appendix).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L97); [proof_unconditional.md](proof_unconditional.md#L69).
   - **Issue:** The final sentence writes *"$\lim a_{j,\alpha}\tau_j^m/M'_j=(\partial^\alpha G(\kappa_0)/\alpha!)\cdot\lim\tau_j^m/M'_j$, and $\tau_j^m/M'_j\le2/c_1$ is bounded."* Boundedness alone only gives a *further* subsequence; in fact $\lim\tau_j^m/M'_j$ already exists along the subsequence where $\Pi_j/M'_j\to G'$ (divide the convergent $\alpha^*$ coefficient by $a_{j,\alpha^*}\to\partial^{\alpha^*}G(\kappa_0)/\alpha^*!\ne 0$).
   - **Fix:** State that $\tau_j^m/M'_j$ converges along that subsequence by dividing the $\alpha^*$ coefficient by $a_{j,\alpha^*}$ (or say "passing to a further subsequence").

4. **Division by $a$ when $a=0$ in Theorem `thm:Uprime`, Step 3 (present in both source and appendix).**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L316); [proof_unconditional.md](proof_unconditional.md#L261).
   - **Issue:** The display divides by $a$ in $(2|\mu|^2/a)(1-o(1))$ without noting the case $a=0$ (which can occur even when $a^*(S)>0$ and gives $T_j/r_j\to\infty$ directly from $r_j=o(\lambda_j^2)$ as in Proposition `appU:precise`, L264).
   - **Fix:** Add *"for $a>0$ (and $T_j/r_j\to\infty$ if $a=0$)"* before the display.

5. **Square-torus remnants when invoking earlier results in Theorem `thm:Uprime`, Item 1.**
   - **Locations:** [app_unconditional.tex](paper/app_unconditional.tex#L307) referring back to [L113](paper/app_unconditional.tex#L113) and [L129](paper/app_unconditional.tex#L129).
   - **Issue:** L113 writes *"injective modulo $2\pi$"* and L129 writes *"$k^*_j\in[-\pi,\pi]^2$"*; on a general lattice these are *"modulo $2\pi\Lambda^*$"* and a compact fundamental domain of $2\pi\Lambda^*$.
   - **Fix:** Note in Item 1 that $[-\pi,\pi]^2$ and $\bmod\,2\pi$ are replaced by a fundamental domain of $2\pi\Lambda^*$ and $\bmod\,2\pi\Lambda^*$.

6. **Terminology and existence of $\pm K$ in the added triangular-lattice paragraph of Remark (3).**
   - **Location:** [app_unconditional.tex](paper/app_unconditional.tex#L321).
   - **Issue:** (a) *"the cosine part equals $3a$"* refers to $a_0+\sum_{i=1}^3\alpha_i\cos(k\cdot R_i)=2a+a=3a$ (the *even* part; the pure cosine sum without $a_0$ equals $a$). (b) Existence of $\pm K$ is not shown (one sentence: solve $K\cdot R_1=2\pi/3$, $K\cdot R_2=-2\pi/3$, whence $K\cdot R_3=4\pi/3$).
   - **Fix:** Replace *"the cosine part"* with *"the even part $a_0+\sum_i\alpha_i\cos(k\cdot R_i)$"* and give the defining equations $K\cdot R_1=2\pi/3$, $K\cdot R_2=-2\pi/3$.

7. **Minor notation, wording, and section-label slips.**
   - **Incomplete notation list ([app_unconditional.tex](paper/app_unconditional.tex#L1)):** Does not mention that $u,u'$ also replace $e,e'$ in Lemma `appU:structure` (L105, L121, L124), $\omega$ replaces $W$ in Lemma `appU:degzero` (L165), and $y$ replaces $u$ in Step 2 (L223).
   - **Subsection referred to as Section ([app_unconditional.tex](paper/app_unconditional.tex#L1), [L5](paper/app_unconditional.tex#L5)):** `Section~\ref{sec:three}` ([main.tex](paper/main.tex#L315)) and `Sections~\ref{appU:sec:lemmas} and~\ref{appU:sec:bubble}` are `\subsection`s (matches `main.tex` style, but technically subsections).
   - **Imprecise orientation wording ([app_unconditional.tex](paper/app_unconditional.tex#L11), inherited from [proof_unconditional.md](proof_unconditional.md#L29)):** *"$\int_{\Tor}\mathcal J=\pm 4\pi\deg n$. Replace $h_j(k_x,k_y)$ by $h_j(k_x,-k_y)$ for those $j$ where the sign is negative"* means where $\int_{\Tor}\mathcal J_j=-4\pi$.
   - **Function notation clash ([app_unconditional.tex](paper/app_unconditional.tex#L278)):** Writes `r_h(h_i)` for the gap ratio of $h_i$, whereas [main.tex](paper/main.tex#L129) writes `r_{h_j}` (since $r_h$ already carries $h$ as a subscript).
   - **Abuse of notation for the cap ([app_unconditional.tex](paper/app_unconditional.tex#L165), inherited from [proof_unconditional.md](proof_unconditional.md#L135)):** Calls the spherical cap `{|w'|>\omega}` while $w'$ was defined as a function on $\Tor$ rather than a coordinate on $S^2$.
