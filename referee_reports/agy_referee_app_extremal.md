### (A) Errors that change or break the mathematics

None found in [app_extremal.tex](paper/app_extremal.tex). All six patches of the review record in [proof_extremal.md](proof_extremal.md#L307-L316) are merged, and the reworded Remark (1) after Theorem~\ref{thm:F} ([app_extremal.tex](paper/app_extremal.tex#L136)) is mathematically valid (minor defects in it are listed in (B) and (C) below).

#### Three steps trusted least

1. **Step 1 of Theorem~\ref{thm:E} and its localisation in Corollary~\ref{cor:E2}** ([app_extremal.tex](paper/app_extremal.tex#L71-L75), [L108](paper/app_extremal.tex#L108)).
   - The deduction $\hat a, \hat b \in \operatorname{ran}\Pi_\infty$ combines almost-everywhere convergence $\tilde P_j \to \Phi$ on $D_3$ (via Proposition~5(i) and H\'elein's theorem) with the uniform Lipschitz estimate \eqref{appE:eq:41} along radial segments from $c_j$. Any single point of gap closing ($E_{m+1}=E_m$) on a segment in $B_j$ destroys smoothness of $\Pi_j$ and breaks the integration.
   - In Corollary~\ref{cor:E2}, the proof asserts that Theorem~\ref{thm:E} applies "verbatim" with Lemma~\ref{appE:lem:proj} on $\operatorname{int}(B_j)$, while Step 1 ([L71](paper/app_extremal.tex#L71)) extends \eqref{appE:eq:41} to $\partial B_j$ by asserting "continuity of $\Pi_j$ on $B_j$, where the gap is at least $\eta W_j$". That continuity on $\partial B_j$ under a hypothesis stated only on the closed disc $B_j$ requires a missing one-line step: since $H_j$ is smooth on all of $\mathbb{R}^2$, its eigenvalues are continuous on $\mathbb{R}^2$, so $E_{m+1}-E_m \ge \eta W_j > 0$ on $\partial B_j$ implies $E_{m+1}-E_m > 0$ on an open neighbourhood of $B_j$, where the Riesz contour integral is smooth. (In fact Steps 1–4 never use $\partial B_j$, since $R < R_2 < 3$, so extending \eqref{appE:eq:41} to $|k-c_j|=3\lambda_j$ is unnecessary.)

2. **The inherited rigidity interface `(E3a)`–`(E3d)`** ([app_extremal.tex](paper/app_extremal.tex#L14-L20), used in [L48](paper/app_extremal.tex#L48), [L83](paper/app_extremal.tex#L83), [L102](paper/app_extremal.tex#L102)).
   - All four explicit asymptotic constants of Theorem~\ref{thm:E} depend on Theorem~\ref{thm:S} (`(E3d)`) in Step 5 ([L102](paper/app_extremal.tex#L102)); for $N\ge3$, Theorem~\ref{thm:S} rests on the Grassmannian projection selection step in Appendix~\ref{app:nband} and on H\'elein's regularity theorem.
   - In `(E3b)` ([L17](paper/app_extremal.tex#L17)), the verification of the hypotheses of Lemma~3 ([app_rigidity.tex](paper/app_rigidity.tex#L272-L280)) checks weak $H^1(D_4)$ convergence and `$E(\tilde P_j; D_4)\le 2\pi(1+T_j)$ once $4\lambda_j<\pi$`, omitting two small bridge facts that Lemma~3's proof actually uses: (i) strong $L^2(D_{R_2})$ convergence of $\tilde P_j$ to $\Phi$ (follows from weak $H^1$ via Rellich, or from a.e. convergence and $\|\tilde P_j-\Phi\|\le 2$ via dominated convergence), and (ii) uniform boundedness of $E(\tilde P_j; D_4)$ over all $j$, not only for $4\lambda_j<\pi$ (follows by discarding finitely many terms or from smoothness of each $\tilde P_j$).

3. **The newly authored contradiction proof in Remark (1) after Theorem~\ref{thm:F}** ([app_extremal.tex](paper/app_extremal.tex#L136)).
   - Unlike the main theorems, this proof is not in [proof_extremal.md](proof_extremal.md#L205) and was written fresh during transcription. It reaches inside the *proofs* (not merely the statements) of two separate results—Step 3 of Lemma~\ref{lem:G} ([main.tex](paper/main.tex#L791)) and Steps 1–4 of Theorem~\ref{thm:E} ([app_extremal.tex](paper/app_extremal.tex#L71-L100))—at the specific parameter triple $(R_1,R_2,\tau)=(2,5/2,1/16)$. It checks out because $1<2<5/2<3$, $\tau=1/16\in(0,1/8)$, $R^2/(1+R^2)>4/5>3/4$, $|\kappa_0|^2/(1+|\kappa_0|^2)<1/16<1/4$, $R^2<25/4<9$, and $(1-t)w_m \le (1/4)(D_j/8)=D_j/32$, but because it couples internal inequalities from two proofs along a shared subsequence, it is the easiest place for an unstated dependency to slip in.

---

### (B) Discrepancies with the source or `paper/main.tex` that do not break the mathematics

1. **Dangling equation number `(4.1)` in `(E3b)`**
   - **Locations:** [app_extremal.tex](paper/app_extremal.tex#L17) vs. [app_rigidity.tex](paper/app_rigidity.tex#L311-L316) (included in [main.tex](paper/main.tex#L674)).
   - **What is wrong:** [app_extremal.tex](paper/app_extremal.tex#L17) cites `"(the bound (4.1) in the proof of Proposition~5)"`. In [main.tex](paper/main.tex), equations are numbered globally without section prefixes, so no equation `(4.1)` exists; the bound in the proof of Proposition~5 (`\ref{appR:bubble}`) is `\eqref{appR:eq:facts}` in [app_rigidity.tex](paper/app_rigidity.tex#L311).
   - **Fix:** Replace `(the bound (4.1) in the proof of Proposition~5)` with `(equation~\eqref{appR:eq:facts} in the proof of Proposition~\ref{appR:bubble})`.

2. **Restricted domain $R_2 < 4$ in `(E3b)`**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L38) vs. [app_extremal.tex](paper/app_extremal.tex#L17).
   - **Quotes:**
     - Source: `"Lemma 3: for 0 < R₁ < R₂ there are R ∈ (R₁, R₂) and a further subsequence with P̃_j → Φ uniformly on |κ| = R."`
     - Appendix: `"Conclusion: for $0<R_1<R_2<4$ there are $R\in(R_1,R_2)$ and a further subsequence along which $\tilde P_j\to\Phi$ uniformly on the circle $|\kappa|=R$."`
   - **What is wrong:** The appendix adds the upper bound $R_2 < 4$ because it specialises Lemma~3 to $U=D_4$. This actually repairs the source's omission of $U$ and suffices for all applications ($R_2 = 3$, $R_2 < 3$, $R_2 = 5/2$).
   - **Fix:** No mathematical fix needed; optionally note that any $U = D_{R_0}$ with $R_0 > R_2$ would work equally well.

3. **Changed H\'elein dependency statement for `(E3b)`**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L38) vs. [app_extremal.tex](paper/app_extremal.tex#L14).
   - **Quotes:**
     - Source: `"All four rest on Hélein's regularity theorem as cited there."`
     - Appendix: `"(E3a), (E3c) and (E3d) rest on H\'elein's regularity theorem \cite{Helein1991}; the proof of Lemma~3 in (E3b) does not, but its hypothesis that $\Phi$ is smooth is supplied here by (E3a)."`
   - **What is wrong:** Discrepancy with the source, though the appendix statement is more accurate (Lemma~3 in [app_rigidity.tex](paper/app_rigidity.tex#L272-L280) assumes $\Phi$ is smooth and uses only Fatou and Arzel\`a–Ascoli).
   - **Fix:** Keep the appendix wording.

4. **Corollary E1 folded into Remark (2) after Theorem~\ref{thm:E}, and `Theorem~\ref{thm:K}` cited for $D/W$**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L173) vs. [app_extremal.tex](paper/app_extremal.tex#L104) and [main.tex](paper/main.tex#L175-L181), [L222-L226](paper/main.tex#L222-L226).
   - **Quotes:**
     - Source: `"Corollary E1 (two bands). ... Theorem U of proof_unconditional.md gives the sharp 2/(πd²), four times more."`
     - Appendix: `"(2) Two bands. ... Theorem~\ref{thm:U}, with the passage from $r_h$ to $D/W$ in Section~\ref{sec:physical}, gives the lower bound $2/(\pi d^2)$, four times larger (it is not attained at $d=1$, where the exact constant is $31/48$, Theorem~\ref{thm:K})"`
   - **What is wrong:** (a) Corollary E1 is demoted to a remark (matching [main.tex](paper/main.tex#L376)), and the source's false word `"sharp"` for $2/(\pi d^2)$ is rightly corrected. (b) However, `Theorem~\ref{thm:K}` in [main.tex](paper/main.tex#L175-L181) is stated for $r_j = r_{h_j} = \min|h_j|/\max|h_j|$, not for $r = D/W$, and `Section~\ref{sec:physical}` ([main.tex](paper/main.tex#L222-L226)) performs the passage from $r_h$ to $D/W$ only for `Theorem~\ref{thm:U}`, not for `Theorem~\ref{thm:K}`. The constant $31/48$ still holds for $D/W$ at $d=1$ (lower bound via $D/W \le r_h$ as in Section~\ref{sec:physical}; attainment via $h_0=0$ in Theorem~\ref{thm:family}), so the statement is true, but the `\ref` does not match `Theorem~\ref{thm:K}` literally without mentioning the same $r_h$-to-$D/W$ passage.
   - **Fix:** Write `"(it is not attained at $d=1$, where the exact constant is $31/48$ by Theorem~\ref{thm:K} with the same passage from $r_h$ to $D/W$ and $h_0=0$ for attainment)"`.

5. **Source Remark 2 after Theorem~\ref{thm:F} omitted, Remarks 3–4 renumbered, and Remark 4 softened**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L205-L208) vs. [app_extremal.tex](paper/app_extremal.tex#L136).
   - **Quotes:**
     - Source Remark 2: `"2. (M) is not known to be necessary for the linear law. It is the natural sufficient condition: by Remark 3 of Section 2, a is the only route by which an intermediate band can enlarge the gap beyond Wλ²."`
     - Source Remark 4: `"4. Nothing better than q = 0 is known: the trivial bound is a ≤ W(1 − t) ≤ W/4 on the circle. I found no argument giving any q > 0 without a hypothesis on the bands above band 2."`
     - Appendix: omits Source Remark 2 entirely (retaining only `"Theorem~\ref{thm:F} shows that (M) is sufficient; whether (M) holds for all lowest isolated bands with $|C|=1$ is open"` at the end of Remark (3)), renumbers Source Remarks 3 and 4 to (2) and (3), and softens Source Remark 4 to `"Without a hypothesis on the bands above band $2$ the general bound is only $a\le(E_N-E_2)(1-t)\le W/4$ on a circle where $t\ge3/4$, a bound with $T^0$ in place of $T^q$, which gives nothing in the proof above."`
   - **What is wrong:** Non-breaking omission/rewording (and Source Remark 2's target, Remark 3 of Section 2, was itself omitted after Lemma~\ref{lem:G} in [main.tex](paper/main.tex#L796)).
   - **Fix:** If fidelity to the source is wanted, add `"and is not known to be necessary for the linear law"` to Remark (3).

6. **Minor additions and tightenings relative to the source (all mathematically valid)**
   - [app_extremal.tex](paper/app_extremal.tex#L22-L25): adds the explicit trace identity \eqref{appE:eq:tPhi} (source computed it inline in Lemma H, [proof_extremal.md](proof_extremal.md#L115)).
   - [app_extremal.tex](paper/app_extremal.tex#L48): sharpens `$\ge 4/5$` ([proof_extremal.md](proof_extremal.md#L115)) to `$> 4/5$` (true since $R \in (2,3)$).
   - [app_extremal.tex](paper/app_extremal.tex#L67): replaces `"has a subsequence with T_j/r_j bounded"` ([proof_extremal.md](proof_extremal.md#L141)) with `"has a subsequence along which $T_j/r_j$ converges to a limit $L<K$"` (fixes a minor logical looseness in the source).
   - [app_extremal.tex](paper/app_extremal.tex#L73), [L75](paper/app_extremal.tex#L75): puts `$|k-c_j|\,d/(\sqrt2\eta)$` directly into \eqref{appE:eq:41} (source deferred it to Step 2, [L151](proof_extremal.md#L151)), and replaces `"For almost every κ ∈ D₃, P̃_j(κ) ≤ Π_j(c_j + λ_jκ)"` ([L149](proof_extremal.md#L149)) with `"For every $|\kappa|<3$"` (more accurate).
   - [app_extremal.tex](paper/app_extremal.tex#L87): adds explicit verification `$|\kappa_0|<1<R$, so $c_j+\lambda_j\kappa_0\in D_{R\lambda_j}(c_j)$`.
   - [app_extremal.tex](paper/app_extremal.tex#L112): adds `"(and then necessarily $\eta\le1$, since $E_{m+1}-E_m\le E_N-E_1\le W_j$)"` to align with Theorem~\ref{thm:E}'s hypothesis $\eta\in(0,1]$.

---

### (C) Minor points

1. **Missing outer factor of $2$ in two informal lower bounds on the denominator of $\beta$**
   - **Locations:** [app_extremal.tex](paper/app_extremal.tex#L57), [L67](paper/app_extremal.tex#L67), [L136](paper/app_extremal.tex#L136).
   - **What is wrong:** By [L57](paper/app_extremal.tex#L57), the denominator of $\beta(R,\tau)$ is $2(R^2/(1+R^2)-\tau-\omega)$. [L67](paper/app_extremal.tex#L67) says `"the denominator of $\beta$ is at least $1/2-1/8-1/8>0$"` and [L136](paper/app_extremal.tex#L136) says `"its denominator is at least $4/5-1/16-1/8>0$"`. Both omit the outer factor of $2$ (the true lower bounds are $2(1/2-1/8-1/8)=1/2$ and $2(4/5-1/16-1/8)=49/40$); the written inequalities remain literally true only because $2x > x$ for $x>0$.
   - **Fix:** Insert the factor of $2$ in both parentheticals, or write `"the parenthesised factor in the denominator of $\beta$"`.

2. **Miscount (`"the four conditions"`) and omitted `"unit vector"` in Remark (1) after Theorem~\ref{thm:F}**
   - **Location:** [app_extremal.tex](paper/app_extremal.tex#L136).
   - **What is wrong:** The Claim states `"admits $(e,c_0,\rho,c)$ with $\rho\le3\lambda_\pi$, $c\in D_\rho(c_0)$, $t(c)\le1/4$, $\min_{\partial D_\rho(c_0)}t\ge3/4$ and $\max_{\partial D_\rho(c_0)}a\le C'W\lambda_\pi^2$"`—omitting `"unit vector $e$"`—and two sentences later refers to `"the four conditions"` when five conditions were just listed. Also, for $m=2$ the Claim's $C'$ includes the unnecessary term $\max_{R\in[2,5/2]}\beta(R,1/16)/32$ (valid, since $w_2\equiv0$, but makes the unified proof invoke Step 4 even for $m=2$, slightly at odds with the closing sentence `"For $m\ge3$ this uses the conclusion of Step 4"`).
   - **Fix:** Add `"a unit vector $e$"` in the Claim, replace `"the four conditions"` with `"these conditions"`, and optionally insert a factor $\mathbf{1}_{m\ge3}$ (or `8\omega`) in front of $\max\beta/32$.

3. **Reflection reference in Lemma H points to a Hamiltonian-only statement**
   - **Locations:** [app_extremal.tex](paper/app_extremal.tex#L7), [L48](paper/app_extremal.tex#L48).
   - **What is wrong:** The proof of Lemma H ([L48](paper/app_extremal.tex#L48)) writes `"By the reflection of Section~\ref{appE:sec:conv} we may assume $C=1$"`. Lemma H is stated for an arbitrary smooth map $P:\mathbb{T}^2\to\mathbb{CP}^{N-1}$ with no Hamiltonian, whereas [L7](paper/app_extremal.tex#L7) defines the reflection only on $H(k_x,-k_y)$.
   - **Fix:** Mention in [L7](paper/app_extremal.tex#L7) (or [L48](paper/app_extremal.tex#L48)) that the same reflection $P(k_x,k_y)\mapsto P(k_x,-k_y)$ applies directly to any smooth projector map $P:\mathbb{T}^2\to\mathbb{CP}^{N-1}$.

4. **Implicit $m \ge 1$ and minor operator-domain overloading in Lemma~\ref{appE:lem:proj}**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L46-L48), [app_extremal.tex](paper/app_extremal.tex#L28-L39).
   - **What is wrong:** (a) Both files write `"Let $m<N$"` without `$m\ge1$` (implicit from $E_1,\dots,E_m$). (b) In [L31-L39](paper/app_extremal.tex#L31-L39), $A$ and $B$ are restricted to $\operatorname{ran}\Pi^\perp$ and $\operatorname{ran}\Pi$ (essential so that $\|e^{-sA}\|\le e^{-s\gamma/2}$ holds; as an $N\times N$ matrix, $A$ has eigenvalue $0$ on $\operatorname{ran}\Pi$ so $\|e^{-sA}\|=1$), while $X:=\Pi^\perp(\partial\Pi)\Pi$ and $Z:=-\Pi^\perp(\partial H)\Pi$ are first written as $N\times N$ matrices, then composed with $e^{-sA}$ and $e^{sB}$ as maps $\operatorname{ran}\Pi\to\operatorname{ran}\Pi^\perp$, and finally added in $\partial\Pi = X + X^\dagger$ as $N\times N$ matrices.
   - **Fix:** Write `$1\le m<N$` in [L28](paper/app_extremal.tex#L28), and note explicitly in [L31](paper/app_extremal.tex#L31) that $X,Z$ are regarded as maps $\operatorname{ran}\Pi\to\operatorname{ran}\Pi^\perp$ in $AX-XB=Z$ and in the integral.

5. **Implicit $C_M \ge 0$ in Theorem~\ref{thm:F}**
   - **Locations:** [proof_extremal.md](proof_extremal.md#L187), [main.tex](paper/main.tex#L387), [app_extremal.tex](paper/app_extremal.tex#L126), [L132](paper/app_extremal.tex#L132).
   - **What is wrong:** (M) writes `$C_M < \infty$` without `$C_M \ge 0$`. The formulas $1/(2C_M+9d^2/c_N)$ and $(2C_M+9d^2/c_N)^{-1/q}$ require $2C_M+9d^2/c_N > 0$. Since $a\ge0$, $W>0$, $T>0$, any single band with $T\le\delta_M$ forces $C_M\ge0$, and such bands exist for every $N\ge2,d\ge1$ (e.g., Theorem~\ref{thm:family} plus $N-2$ decoupled flat bands), but this non-emptiness is never invoked.
   - **Fix:** State `$0\le C_M<\infty$` (or note at the start of Section~\ref{appE:sec:F} that $C_M\ge0$ without loss of generality).

6. **Unused `\ref{appE:I3}` listed in Remark (3) of Theorem~\ref{thm:E}**
   - **Location:** [app_extremal.tex](paper/app_extremal.tex#L104).
   - **What is wrong:** Remark (3) lists `"and \ref{appE:I1} to \ref{appE:I4}"` as the inputs to the proof of Theorem~\ref{thm:E}, whereas the proof uses only `\ref{appE:I1}`, `\ref{appE:I2}`, and `\ref{appE:I4}` (`\ref{appE:I3}` appears only as an alternative in Remark (1)).
   - **Fix:** Change `"\ref{appE:I1} to \ref{appE:I4}"` to `"\ref{appE:I1}, \ref{appE:I2} and \ref{appE:I4}"`.

7. **Redundant `"Lemma"` in Lemma H header**
   - **Location:** [app_extremal.tex](paper/app_extremal.tex#L44).
   - **What is wrong:** `\begin{lemma}[Lemma H]\label{appE:H}` typesets as `Lemma E.x (Lemma H)`.
   - **Fix:** Use `\begin{lemma}[admissible circles; source Lemma~H]\label{appE:H}` (matching the style of [app_rigidity.tex](paper/app_rigidity.tex#L272)).
