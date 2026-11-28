### (A) Errors that change or break the mathematics

*(Note: Both findings below break the literal mathematical statements where they occur; neither invalidates the proof chain of Theorem~\ref{thm:K} itself, because Proposition~\ref{appK:R} supplies the missing hypotheses in Finding 1 and Finding 2 occurs in an added post-corollary remark. Because Theorem~\ref{thm:K}'s own proof chain has no fatal break, the three least-trusted steps of that chain are listed at the end.)*

1. **Missing hypotheses $f \ge 0$, $f \not\equiv 0$, and $\rho_j > 0$ make `Lemma~\ref{appK:LB}` false as stated.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L26-L29), [app_kappa1.tex](paper/app_kappa1.tex#L38-L47) vs. [proof_kappa1.md](proof_kappa1.md#L39-L49) and [proof_general.md](proof_general.md#L56-L76).
   - **Quotes:**
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L38-L44)): *"Let $h_j\to f\hat z$ with $T_j\to0$, the orientation of \eqref{eq:O1}, $h_j=(\rho_jq_j,f_j)$ and $q_j\to q$. Then $\liminf_j T_j/\rho_j^2 \ge J(q,f)/2\pi$. This holds in every frame in which $h_j\to f\hat z$. In the gauge above, $J(q,f)>0$."*
     - Source ([proof_general.md](proof_general.md#L56), [proof_general.md](proof_general.md#L64), [proof_kappa1.md](proof_kappa1.md#L39)): $f \ge 0$, $\max f = 1$ (fixed beforehand by Lemma A / `(U2)`), and $\rho_j = \|m_j\|_{L^2} > 0$.
   - **What is wrong:** Extracting `(LB)` into a standalone lemma drops $f \ge 0$, $f \not\equiv 0$, and $\rho_j > 0$. Under the stated hypotheses (even with the global convention $\max|h_j| = 1$ from [app_kappa1.tex](paper/app_kappa1.tex#L8)), $f$ may satisfy $f \le 0$ with $\max(-f) = 1$ (e.g., rotating a sequence with $h_j \to g\hat z$, $g \ge 0$, by $\pi$ about the $x$-axis gives $h_j \to (-g)\hat z$). The gauge matrix $\int h_j h_j^{\mathsf T} \to (\int f^2)\hat z\hat z^{\mathsf T}$ still has a simple largest eigenvalue and yields $\|q\|_{L^2} = 1$, $\int fq = 0$, yet $\{f > 0\} = \emptyset$, so $J(q,f) = \int_\emptyset |\dz(q/f)|^2 = 0$, contradicting *"In the gauge above, $J(q,f) > 0$."* In addition, $\rho_j > 0$ (real and nonzero) is needed to divide by $\rho_j^2$ and to write $\dz|h| = (\rho_j^2\dz|q_j|^2 + 2f_j\dz f_j)/(2|h|)$ in line 46, and $f \not\equiv 0$ is needed in line 26 for $(\int f^2)\hat z\hat z^{\mathsf T}$ to have a simple largest eigenvalue.
   - **Fix:** Add "$f \ge 0$, $\max f = 1$" (or "$f \ge 0$, $f \not\equiv 0$") to the "Gauge" paragraph ([app_kappa1.tex](paper/app_kappa1.tex#L26)) and add "$f \ge 0$, $f \not\equiv 0$, $\rho_j > 0$" to the statement of Lemma~\ref{appK:LB} ([app_kappa1.tex](paper/app_kappa1.tex#L39)).

2. **False added statement on arbitrary frames converging to the same limit after Corollary~\ref{appK:K2}.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L383) (added beyond [proof_kappa1.md](proof_kappa1.md#L332)); also echoed in [main.tex](paper/main.tex#L180).
   - **Quotes:**
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L383)): *"In another frame converging to the same limit the transverse profile changes, to first order, by $c\,p_{1/2}$ (Remark~\ref{appK:remR}(1)), which is not odd for $c\ne0$; so without the gauge the optimal profile is unique modulo $c\,p_{1/2}$, and the symmetry refers to the representative with $c=0$."*
     - Source ([proof_kappa1.md](proof_kappa1.md#L332)): *"The constant c is the residual frame freedom (Remark 2 after Proposition R). So the optimal profile at leading order is unique: the pair of proof.md Section 1."*
   - **What is wrong:** The added claim is false for an arbitrary sequence of frames $\hat R_j \to R'$ converging to the same limit $f\hat z$. If the rotation angle $\theta_j \to 0$ between $\hat R_j$ and the gauge frame $R_j$ satisfies $\theta_j \gg \rho_j$ (e.g., $\theta_j = \rho_j^{1/2}$), then the transverse part is $\hat m_j = \rho_j q_j + \theta_j u f_j + O(\theta_j^2)$ ($|u| = 1$), so the $L^2$-normalised transverse profile $\hat q_j = \hat m_j/\|\hat m_j\|_{L^2}$ converges to $(u/\|f\|_{L^2}) f \propto p_{1/2}$. That limit has $\dz\hat q(0) = 0$, cannot be normalised into $\mathcal Q$, and contains no $q_{11/32}$ component at all. A shift $q_{11/32} \mapsto q_{11/32} + c\,p_{1/2}$ occurs only for frames whose deviation from the gauge is $O(\rho_j)$ (equivalently, frames in which $\dz\hat q(k_0) \ne 0$ so that $\tilde q \in \mathcal Q$ is defined).
   - **Fix:** Replace *"In another frame converging to the same limit"* in [app_kappa1.tex](paper/app_kappa1.tex#L383) by *"In another frame differing from the gauge by $O(\rho_j)$ (equivalently, any frame with $h_j \to f\hat z$ in which the normalised transverse limit still satisfies $\dz\hat q(k_0) \ne 0$)"*.

---

### (B) Discrepancies with the source, `main.tex`, or scripts that do not break the proof

3. **Wrong definition of $\Lambda$ attributed to `main.tex`.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L317) vs. [main.tex](paper/main.tex#L108).
   - **Quotes:**
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L317)): *"(In this subsection $\Lambda$ denotes $AL$, not $\max\tr g$.)"*
     - Main text ([main.tex](paper/main.tex#L108)): *"We write $\Lambda^2=\max_k\tr g$"*.
   - **What is wrong:** In `main.tex`, $\Lambda$ is $(\max_k\tr g)^{1/2}$, not $\max\tr g$.
   - **Fix:** Change `not $\max\tr g$` to `not $(\max_k\tr g)^{1/2}$` (and optionally add $\Lambda$ to the notation header at [app_kappa1.tex](paper/app_kappa1.tex#L4)).

4. **Gauge definition restricted to $h_j \to f\hat z$ while Proposition~\ref{appK:R} applies it to $h_j \to f e_\infty$.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L26) and [app_kappa1.tex](paper/app_kappa1.tex#L68) vs. [proof_kappa1.md](proof_kappa1.md#L45).
   - **Quotes:**
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L26)): *"Let $h_j\to f\hat z$ with $T_j\to0$. Let $v_j$ be a unit eigenvector ... so $v_j\to\hat z$ ... Rotate $h_j$ by rotations tending to the identity and taking $v_j$ to $\hat z$."*
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L68)): *"Let $R_j$ be rotations with $R_jv_j=\hat z$ ($v_j$ the gauge eigenvector) and $R_j\to R'$ with $R'e_\infty=\hat z$."*
     - Source ([proof_kappa1.md](proof_kappa1.md#L45)): *"let $e_j$ be the unit eigenvector for the largest eigenvalue of $\int h_j h_j^{\mathsf T}$ with $e_j \to e_\infty$, and rotate so that $e_j = \hat z$."*
   - **What is wrong:** Line 26 copied the $h_j \to f\hat z$ setup from [proof_general.md](proof_general.md#L60), so $v_j$ is only defined when $h_j \to f\hat z$ (with rotations tending to $I$), whereas line 68 invokes $v_j$ when $h_j \to f e_\infty$ (with $R_j \to R' \ne I$).
   - **Fix:** Define $v_j$ in line 26 for $h_j \to f e_\infty$ ($f \ge 0$, $\max f = 1$), with $v_j \to e_\infty$ and $R_j v_j = \hat z$, $R_j \to R'$, $R' e_\infty = \hat z$, as in [proof_kappa1.md](proof_kappa1.md#L45).

5. **Inaccurate dependency summary in the opening paragraph.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L2) vs. [proof_kappa1.md](proof_kappa1.md#L395-L408) and [main.tex](paper/main.tex#L469), [main.tex](paper/main.tex#L561).
   - **Quote ([app_kappa1.tex](paper/app_kappa1.tex#L2)):** *"Dependencies: Lemmas A3, B, B1 and the identities (I2), (I3) of `proof_general.md`; Lemma 1 (the expansion at the start of its proof), Lemma 2 and Proposition 6 of `disp_theory.md`; Theorem U, Corollaries U1 and U2 of `proof_unconditional.md`; Theorem~\ref{thm:family}. Lemma~\ref{appK:A3} and Lemma~\ref{appK:U2} are stated with a pointer and not reproved; the other dependencies listed are proved in Appendix~\ref{app:U} or below."*
   - **What is wrong:** (i) `Theorem~\ref{thm:family}` is included in the list right before *"the other dependencies listed are proved in Appendix~\ref{app:U} or below"*, but it is proved in Appendix~\ref{app:family}, not Appendix~\ref{app:U} or below; (ii) `Proposition 6` of `disp_theory.md` is computer-assisted (`exact_J_A.py`), not proved in Appendix~\ref{app:U} or below; (iii) grouping Lemma~\ref{appK:U2} (which *is* proved in Appendix~\ref{app:U}) with Lemma~\ref{appK:A3} (which is *not* proved anywhere in the paper, only in external `proof_general.md`) obscures which dependency is external.
   - **Fix:** State separately that Lemma~\ref{appK:A3} is external (`proof_general.md`), Lemma~\ref{appK:U2} and Corollary U1 are proved in Appendix~\ref{app:U}, Theorem~\ref{thm:family} in Appendix~\ref{app:family}, Proposition 6 of `disp_theory.md` is computer-assisted (`exact_J_A.py`), and the remaining listed items are proved below.

6. **Redundant $c \in \C$ in Corollary~\ref{appK:K2} under normalisations that already fix the gauge.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L99), [app_kappa1.tex](paper/app_kappa1.tex#L376-L383) vs. [proof_kappa1.md](proof_kappa1.md#L328-L332) and [main.tex](paper/main.tex#L180).
   - **Quotes:**
     - [app_kappa1.tex](paper/app_kappa1.tex#L99): *"The normalisations referred to in Theorem~\ref{thm:K} are: ... the rotations $R_j$ of Proposition~\ref{appK:R}; and the translation and rescalings of this subsection."*
     - [app_kappa1.tex](paper/app_kappa1.tex#L377): *"every limit pair obtained from a subsequence as in Proposition~\ref{appK:R} and Section~\ref{appK:sec:normal} is $p=p_{1/2}=\dots$ and $\tilde q=q_{11/32}+c\,p_{1/2}$ for some $c\in\C$."*
     - [app_kappa1.tex](paper/app_kappa1.tex#L383): *"In the gauge of Proposition~\ref{appK:R}, which is part of the normalisations, $c=0$."*
   - **What is wrong:** Because Proposition~\ref{appK:R} already imposes the gauge $\int fq = 0$, the proof in line 383 forces $c = 0$ for *every* limit pair covered by Corollary~\ref{appK:K2} (and similarly in `main.tex` line 180, *"after the normalisations of Appendix~\ref{app:K}"* already includes the gauge). Stating *"for some $c \in \C$"* in Corollary~\ref{appK:K2} and then immediately proving $c = 0$ under the exact same hypotheses is awkward, though logically true ($0 \in \C$).
   - **Fix:** State $\tilde q = q_{11/32}$ directly in Corollary~\ref{appK:K2} for the gauge of Proposition~\ref{appK:R} (merging the $c = 0$ argument from line 383 into its proof), and remark separately on the $c\,p_{1/2}$ shift for $O(\rho_j)$-perturbed frames.

7. **Imprecise attribution of assertions and hand-checked domain conditions in the description of `exact_J_A.py`.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L201-L206) vs. [exact_J_A.py](exact_J_A.py#L58-L97).
   - **Quote ([app_kappa1.tex](paper/app_kappa1.tex#L206)):** *"(4) It asserts: after rewriting $\arctan(1/\mathsf h)=\pi/2-\arctan\mathsf h$ and $\arctan\mathsf h=\mathsf hL$, no $\pi$ and no arctangent is left; the result is of the form rational in $\mathsf h$ plus rational in $\mathsf h$ times $L$; it equals the closed form above as an identity of rational functions; ..."*
   - **What is wrong:**
     - `exact_J_A.py` line 87 first calls `tot.rewrite(sp.atan)`, then line 90 asserts `not tot.has(sp.pi) and not tot.has(sp.atan)` and line 92 asserts `set(tot.keys()) <= {LS, 1}`; line 92 does **not** directly assert that the coefficients of `1` and `L` are rational in `h` (that follows only from line 97 asserting equality with `closed_form()[k].subs(A, Asub)`, which is explicitly rational in `h` and linear in `L`).
     - In (1) and (2), the script does not assert (and line 206 does not mention) three facts needed by hand for the setup to be valid on $A > 1/2$: $\deg_Y G \le 4$ (used to truncate the expansion in [exact_J_A.py](exact_J_A.py#L59) at $j = 4$), $\alpha > |\beta|$ for $X \in (-1,1)$ (needed for the standard $M_m$ integrals), and $\beta = A + (1-A)X > 0$ on $[-1, 1]$ for $A > 1/2$ (needed so that dividing by $\beta^4$ in line 58–59 produces no pole of $c_4(X)$ on $[-1, 1]$).
   - **Fix:** Add the one-line hand verification of $\deg_Y G \le 4$, $\alpha - \beta = 1 - X > 0$, $\alpha + \beta = 2A(1-X) + (1+X) > 0$, and $\beta > 0$ on $[-1,1]$ for $A > 1/2$; reword (4) to reflect what lines 87–97 actually assert.

8. **Minor omissions/differences in the description of `cert_kappa1.py` and `cert_kappa1_validate.py`.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L331), [app_kappa1.tex](paper/app_kappa1.tex#L349-L354) vs. [cert_kappa1.py](cert_kappa1.py#L231), [cert_kappa1.py](cert_kappa1.py#L242), [cert_kappa1_validate.py](cert_kappa1_validate.py#L22-L23), [cert_kappa1_validate.py](cert_kappa1_validate.py#L71), and [proof_kappa1.md](proof_kappa1.md#L295-L310).
   - **What is wrong:**
     - Line 331 writes *"intersected with the a priori bounds $0 < L_3 \le 1/7$ for $t \ge 0$"*, whereas [cert_kappa1.py](cert_kappa1.py#L231) clamps the lower endpoint at closed $0$ (`max(..., Fr(0))`).
     - Line 352 (*"The analytic inputs used by hand are..."*) omits $L > 0$ and monotonicity of $L$ (used in B2$'$ and B4), identity \eqref{appK:32}, and the argument-reduction identities for $\arctan$ and $\ln$ (all stated earlier in lines 173, 331, 349).
     - Line 354 omits from its summary of `cert_kappa1_validate.py` that $L$ and $L_3$ are computed by numerical quadrature of their defining integrals ([proof_kappa1.md](proof_kappa1.md#L310), [cert_kappa1_validate.py](cert_kappa1_validate.py#L22-L23)) and that $\pi$ and $\ln 2$ enclosures are also checked ([cert_kappa1_validate.py](cert_kappa1_validate.py#L71)).
     - *(Verified correct departures from [proof_kappa1.md](proof_kappa1.md):)* Line 331 properly corrects `proof_kappa1.md` line 295's false claim that *all* enclosures lie on $2^{-160}\Z$ (e.g., `PI_LO/4 + lo` lies on $2^{-162}\Z$ and `M_pos`/`M_neg` use `Fr(1, 7)`), and line 342 properly weakens row B2's "certified" entry from `proof_kappa1.md` line 302's `$E_{\rm II} \ge 0.4807$` to `$E_{\rm II} > 0$` (since `out_cert_kappa1.txt` line 17 rounds `4.807e-01` to nearest rather than downward). Both review-record patches from [out_agy_referee.txt](out_agy_referee.txt) (quantifier in Lemma~\ref{appK:A3} line 50 plus consistent subsequence pass in line 241, and outward-rounded $\Lambda_0 \le 0.026760$, $L_1 \le 0.180806$ in lines 340, 344, 349) are properly merged.
   - **Fix:** Write $0 \le L_3 \le 1/7$ for the clamped box in line 331, add $L > 0$, monotonicity of $L$, \eqref{appK:32}, and the $\arctan$/$\ln$ reductions to line 352, and mention quadrature of $L, L_3$ and the $\pi, \ln 2$ checks in line 354.

9. **Slight quantifier mismatch between `Lemma~\ref{appK:A3}` and `proof_general.md` Lemma A3.**
   - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L50) vs. [proof_general.md](proof_general.md#L192).
   - **Quotes:**
     - Appendix ([app_kappa1.tex](paper/app_kappa1.tex#L50), matching patched [proof_kappa1.md](proof_kappa1.md#L51)): *"On any subsequence, after passing to a further subsequence, one of the following holds. ($\alpha$) ... ($\beta$) ..."*
     - Source ([proof_general.md](proof_general.md#L192)): *"On any subsequence one of the following holds. ($\alpha$) ... ($\beta$) On a further subsequence ..."*
   - **What is wrong:** `app_kappa1.tex` states a slightly weaker form than `proof_general.md` (passing to a further subsequence for $(\alpha)$ as well). Line 241 (*"So, on a further subsequence, ($\alpha$) holds"*) uses it consistently.
   - **Fix:** Optional: match `proof_general.md` verbatim by moving *"after passing to a further subsequence"* into $(\beta)$ only.

10. **Minor presentation mismatch with `main.tex` proof sketch on Proposition~\ref{prop:J}.**
    - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L220) vs. [main.tex](paper/main.tex#L183).
    - **Quotes:** `main.tex` line 183 says *"$\kappa(1/2)=31/48$ follows from the rational coefficients of Proposition~\ref{prop:J}"*, whereas `app_kappa1.tex` line 220 says *"Proposition~\ref{prop:J} (the values $23/40$, $-22/15$, $32/15$) is an independent cross check, not an extra assumption"* (because \eqref{appK:33} at $t = 0$ already gives them by continuity from `exact_J_A.py`).
    - **Fix:** Align wording between the main-text sketch and the appendix (both routes give the same values).

---

### (C) Minor points

11. **Boundary lines $k_x = \pi$ and $k_y = \pi$ omitted in the zero-set check of $p_A$.**
    - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L150-L154) (also in [proof_kappa1.md](proof_kappa1.md#L138-L142)).
    - **What is wrong:** The substitution $\xi = \tan(k_x/2)$, $\eta = \tan(k_y/2)$ is only defined on $(-\pi,\pi)^2$, so deducing the zero set of $p_A$ on $\Tor$ from $2(\xi^2+\eta^2+2A\xi^2\eta^2)/((1+\xi^2)(1+\eta^2))$ omits checking $k_x = \pi$ and $k_y = \pi$.
    - **Fix:** Write $p_A = 2(\sin^2(k_x/2)\cos^2(k_y/2) + \cos^2(k_x/2)\sin^2(k_y/2) + 2A\sin^2(k_x/2)\sin^2(k_y/2))$, which holds everywhere on $\Tor$, or add the one-line check $p_A(\pi, k_y) = (1+\cos k_y) + 2A(1-\cos k_y)$.

12. **Domain slip $\Tor \times K$ where $\mathcal F(0; A)$ is undefined.**
    - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L217) (also in [proof_kappa1.md](proof_kappa1.md#L188)).
    - **What is wrong:** *"Hence $|\mathcal F(k;A)|$ is bounded on $\Tor\times K$"* — at $k = 0$, $p^{(0)} + A\varpi = 0$ so $\mathcal F(0; A)$ is $0/0$.
    - **Fix:** Replace $\Tor \times K$ by $(\Tor \setminus \{0\}) \times K$.

13. **Compressed subsequence logic in Corollary~\ref{appK:K1}.**
    - **Locations:** [app_kappa1.tex](paper/app_kappa1.tex#L373) (also in [proof_kappa1.md](proof_kappa1.md#L326)).
    - **What is wrong:** In the $r_h \ge r_0$ case, the negation of *"$r(h_i) \to 0$ on a subsequence"* is *"$r(h_i) \ge c > 0$ for all sufficiently large $i$"* (not necessarily all $i$), and passing to a subsequence in the first branch does not raise the $\liminf$ only because $r_i$ realises $\liminf_{r\to 0} T^*_1(r)/r$, so $T(h_i)/r_i$ converges along the whole sequence $i$. Also the text mixes $r_h$ (lines 8, 370, 373) with $r(h_i)$ (lines 8, 373).
    - **Fix:** Add *"for all large $i$"*, note that $T(h_i)/r_i \to \liminf_{r\to 0} T^*_1(r)/r$ along the whole sequence $i$, and unify $r_h$ / $r(h_i)$.

14. **Local notation clashes and typos inside `app_kappa1.tex`.**
    - [app_kappa1.tex](paper/app_kappa1.tex#L46): $\dz|h| = (\rho^2\dz|q|^2 + 2f_j\dz f_j)/(2|h|)$ omits the subscript $j$ on $h, \rho, q$ while keeping it on $f_j$ (inherited from [proof_general.md](proof_general.md#L76)).
    - [app_kappa1.tex](paper/app_kappa1.tex#L164) vs. [app_kappa1.tex](paper/app_kappa1.tex#L168): $\alpha, \gamma$ denote the $z^2, \bar z^2$ Taylor coefficients of $\tilde q$ at $0$ in line 164, then the $\sin k_x$ and $\sin k_x\cos k_y$ Fourier coefficients of $q''$ in line 168 (inherited from [proof_kappa1.md](proof_kappa1.md#L152-L156)).
    - [app_kappa1.tex](paper/app_kappa1.tex#L241) and [app_kappa1.tex](paper/app_kappa1.tex#L247-L251): Lemma~\ref{appK:A0} drops the tildes from $\tilde h_j$ (writing $n_j, w_j$) and writes $c_j$ without noting that after line 101's translation by $k_0$, the shifted centre satisfies $c_j \to 0 \ne k_1$ (inherited from [proof_kappa1.md](proof_kappa1.md#L209-L215)).
    - [app_kappa1.tex](paper/app_kappa1.tex#L331): $n$ is used twice in the same sentence, first for the binary reduction exponent ($y = x/2^n$) and immediately after for the series index ($u^{2n+1}/((2n+1)(1-u^2))$) (inherited from [proof_kappa1.md](proof_kappa1.md#L295)).
    - [app_kappa1.tex](paper/app_kappa1.tex#L349): *"The lower bounds in the column 'certified' for B3 and B4 are the printed six decimal values truncated"* — specifically, truncated to 4 significant digits (`0.3923`, `19.22`, `6.206`), not 6 decimals.
    - [app_kappa1.tex](paper/app_kappa1.tex#L385): *"Dependencies, in summary"* lists internal Lemmas~\ref{appK:B1}, \ref{appK:LB}, \ref{appK:L2} and Proposition~\ref{appK:prop5}, while omitting internal Proposition~\ref{appK:R} and Lemmas~\ref{appK:cubic}, \ref{appK:sym}, \ref{appK:closed} (analytic continuation), and \ref{appK:A0}.

---

### Three least-trusted steps in the proof chain of Theorem~\ref{thm:K}

1. **Lemma~\ref{appK:A3} ([app_kappa1.tex](paper/app_kappa1.tex#L49-L53), used in Lemma~\ref{appK:A0} for $A = 0$):** It is neither proved in `paper/main.tex` nor independently refereed ([main.tex](paper/main.tex#L469)). Its proof in [proof_general.md](proof_general.md#L192-L194) delegates to Theorem A Steps 1–2 there and to Steps 3–5 of `proof.md` Theorem 2 (another external file not included in the paper). Any gap in that unrefereed external chain leaves the $A = 0$ two-zero case open.
2. **Symbolic integration with a parameter in [exact_J_A.py](exact_J_A.py#L77-L85) (Lemma~\ref{appK:closed}, $A > 1/2$):** The script relies on sympy's `apart` and `integrate` over $(1, \infty)$ and $(-\infty, \infty)$ with symbolic `h > 0`, without certifying the indefinite integrals by differentiating the antiderivatives (`sp.diff`) and without verifying $\deg_Y G \le 4$ or $\beta > 0$ inside the script. Unlike `cert_kappa1.py` (whose interval arithmetic is elementary and self-contained), a silent bug in sympy's parametric definite integrator would only be detected by the non-rigorous quadrature checks.
3. **Lemma~\ref{appK:U2} ([app_kappa1.tex](paper/app_kappa1.tex#L16-L24), inherited from Appendix~\ref{app:U}):** Proposition~\ref{appK:R} depends critically on the unnormalised $C^\infty$ blow-up $R h_j(c_j + \lambda_j \kappa)/M_j \to S_0 B_\mu(\kappa)$ and the exact scale limit $a = \lim 2 S_0 |\mu|^2 M_j/\lambda_j^2$, which rest on the full chain of [app_unconditional.tex](paper/app_unconditional.tex) (local real-analytic factorisation in Lemma~\ref{appU:limit}, removable singularities in Lemma~\ref{appU:structure}, the finite-degree descent in Proposition~\ref{appU:bubble}, and the signed-count / degree-zero cap estimate in Lemma~\ref{appU:degzero}).
