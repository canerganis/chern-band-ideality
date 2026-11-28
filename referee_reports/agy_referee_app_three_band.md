### (A) Errors that change or break the mathematics

None found in [app_three_band.tex](paper/app_three_band.tex) (either introduced by the transcription or inherited from [proof_three_band.md](proof_three_band.md)).

- All symbolic formulas for $c_1,\dots,c_{11}$, $C_0$, $\varepsilon_0$, $C_w$, $b^*$, $C_1$, $K$, $\mu^2/6$, $\pi\mu^2/12$, and $8\pi/5$ match [proof_three_band.md](proof_three_band.md) and recompute correctly:
  - $1-\cos(2^{-1/2}) = 0.239755\ldots > 0.239$, $1/0.239 = 4.184\ldots < 4.2$ ([app_three_band.tex:L72](paper/app_three_band.tex#L72)).
  - $4(3/2)^{1/2} = \sqrt{24} = 4.89898\ldots < 5$, $4(3/2)^{1/2}+3/4 = 5.64898\ldots < 6$, $(3/2)^{1/2} = 1.22474\ldots < 5/4$, $19/16 < 5/4$, $16/13 < 2$, $(1+3u/4)^2 \le 1 + (105/64)u < 1+2u$ for $0\le u\le 1/4$, and $(1-u)^{-2} \le 1 + 4.5u = 1 + 1.5\lambda^2 \le 1 + 2\lambda^2$ for $u=\lambda^2/3\le 1/3$ ([app_three_band.tex:L139-L182](paper/app_three_band.tex#L139-L182)).
  - At $(\mu,\kappa)=(0.3,4)$: $c_1=0.45$, $c_2=2.95$, $c_3=1.275$, $c_4=2.45$, $c_5=0.25875$, $c_6=37/30$, $c_7=821/600$, $\varepsilon_0=\sqrt{300/821}=0.60449\ldots$, $c_8=2.3467640625$, $c_9=2.7$, $c_{10}=9.18046265625$, $c_{11}=20.22972671875$, $C_0 = 4c_{11}+\frac{5}{8}c_7\mu^2 = 80.995875625$.
  - $W_0(1,2)=12$ exactly (attained at $(\pi,\pi)$); $0.7267256\times 12^2 = 104.648\ldots\approx 104.65$; $0.4511653\times 6.01335^2 = 16.3143\ldots\approx 16.314$ ([app_three_band.tex:L257](paper/app_three_band.tex#L257)).
  - $\int_0^\infty X^2(1+X)^{-5}\,dX = 1/12$ and $\int_{|x|<2} 2(1+|x|^2)^{-2}\,d^2x = 8\pi/5 > \pi$ ([app_three_band.tex:L29](paper/app_three_band.tex#L29), [app_three_band.tex:L277](paper/app_three_band.tex#L277)).
- Both review patches of [out_agy_referee_three.txt](out_agy_referee_three.txt) that concern the transcribed sections (Finding 6: $2m/0=+\infty$ in $C_w$, and the Lemma 9 part of Finding 4: $\rho_3\in(0,\min(\rho_1,\pi/2)]$) are merged correctly at [app_three_band.tex:L63](paper/app_three_band.tex#L63), [app_three_band.tex:L264](paper/app_three_band.tex#L264), and [app_three_band.tex:L279](paper/app_three_band.tex#L279). (Findings 1–3, the Corollary 5 part of Finding 4, and Finding 5 concern Corollary 5 of the source, which is excluded from this appendix and replaced in the main text by Corollary~\ref{cor:three} at [main.tex:L346-L355](paper/main.tex#L346-L355).)
- Every `\ref` to [main.tex](paper/main.tex) (`sec:setting`, `thm:three`, `lem:3interl`, `lem:3char`, `lem:3rho0`, `lem:3lattice`, `lem:3sign`, `lem:3vec`, `lem:lambdapi`, `cor:three`) matches the target statement in [main.tex](paper/main.tex) (including distinguishing `Theorem~\ref{thm:three}(a)` from `proof of Theorem~\ref{thm:three}(a)` where $C=-1$ and the $k=0$ spectrum $\{-\rho,0,\rho\}$ are stated only in the proof at [main.tex:L750-L754](paper/main.tex#L750-L754)).

#### Three steps trusted least (and why)

1. **Chart cancellations and uniform $X$-power bookkeeping in Lemma~\ref{appT:lem:neck}, Steps 3–6 ([app_three_band.tex:L144-L209](paper/app_three_band.tex#L144-L209); [proof_three_band.md:L255-L307](proof_three_band.md#L255-L307)).**
   This is the longest coupled inequality chain (11 constants $c_1,\dots,c_{11}$ plus $C_0,\varepsilon_0$). The limiting value $\mu^2/6$ hinges on two exact cancellations ($\bar q\,\dzb|q|^2 - |q|^2\gamma = \bar q^2\chi$ in $\dzb U_2$, and $\mu|q|^2 - 2m\gamma = O(\lambda^4)$ in $\dzb U_3$) and on every error term in $\mathcal{N}-\mathcal{N}_0$ scaling at most as $\rho^2(1+X)^2$ uniformly over $X=\lambda^2/\rho^2\in(0,\infty)$ so that $\Delta^2\ge (1+X)^2/4$ cancels $(1+X)^2$ in Step 6. Although every algebra step and constant checked out on recomputation, any undetected sign or factor slip in $M$, $r_3$, or $r_4$ would silently change $\mu^2/6$ or break uniformity as $X\to\infty$.
2. **Far-region uniform $C^1$ convergence in Lemma~\ref{appT:lem:far} combined with the order of limits in the proof of Theorem~\ref{thm:three}(b) ([app_three_band.tex:L93-L106](paper/app_three_band.tex#L93-L106), [app_three_band.tex:L222-L236](paper/app_three_band.tex#L222-L236); [proof_three_band.md:L201-L213](proof_three_band.md#L201-L213), [proof_three_band.md:L313-L326](proof_three_band.md#L313-L326)).**
   The proof avoids estimating $|\dzb a|^2+|\dzb b|^2$ near $k=0$ directly and instead infers $I<\infty$ from \eqref{appT:eq:limsup} via $L=\limsup J/\rho^2<\infty$ and monotone convergence, while relying on joint real analyticity of $E_2(k;\rho)$ on an open neighborhood of $K_\varepsilon\times\{0\}$—including the three nonzero zeros of $q$ where $D_0>0$ strictly depends on $\kappa>1$—to apply \eqref{appT:eq:dens} on $K_\varepsilon$. Both arguments hold (and an independent local check shows $|\dzb a|^2+|\dzb b|^2=O(1)$ as $k\to 0$), but this interface between the two charts $V/N$ and $V/(\rho\bar q)$ is where a subtle boundary/regularity failure would hide.
3. **Rescaled Riesz-projector $C^1$ convergence and concentration-function bound in Lemma~\ref{appT:lem:bubble} ([app_three_band.tex:L263-L282](paper/app_three_band.tex#L263-L282); [proof_three_band.md:L340-L346](proof_three_band.md#L340-L346)).**
   One paragraph chains four ingredients: $C^1$ convergence $\tilde H_\rho\to L$ on $|x|\le 3$, spectral separation across $|\zeta|=1/2$ via (K2) and resolvent differentiation under (K5), scaling invariance of $\tr g\,d^2k$ on the embedded disc $|k|<2\rho$, and the step $\mathcal{E}_P(Kr)\ge\mathcal{E}_P(2\rho)\ge\pi\implies \lambda_\pi\le Kr$. In particular, the appendix never checks whether $Kr\le\pi$ so that the disc of radius $Kr$ embeds in $\Tor$ (see Finding 8 below; an auxiliary check shows $\rho_1 < 1/2$ and $W_0\ge 2\sqrt{2}$, so $Kr < 2.1 < \pi$ holds for all $\mu>0,\kappa>1,0<\rho\le\rho_1$).

---

### (B) Discrepancies with the source that do not break the mathematics

1. **Recomputed numerical values attributed to the source in Remark (2).**
   - Locations: [app_three_band.tex:L220](paper/app_three_band.tex#L220) vs. [proof_three_band.md:L309](proof_three_band.md#L309) and [proof_three_band.md:L384-L390](proof_three_band.md#L384-L390).
   - Source ([proof_three_band.md:L309](proof_three_band.md#L309)): `"The constant C₀ is crude (above 35 for μ = 0.3, κ = 4, where the measured supremum of |e_z̄ − e_core|/ρ² is 0.018)."`
   - Appendix ([app_three_band.tex:L220](paper/app_three_band.tex#L220)): `"Two remarks from the source. ... (2) $C_0$ is crude (about $81$ for $\mu=0.3$, $\kappa=4$, where $\varepsilon_0\approx0.604$; the largest value of $|e_{\bar z}-e_{\mathrm{core}}|/\rho^2$ sampled on a polar grid in $0<|k|\le1$ is about $0.0182$; numerical, not used)."`
   - What is wrong: The appendix introduces these as `"Two remarks from the source"`, but `about 81` and `\varepsilon_0\approx 0.604` are not in the source (the source wrote `"above 35"` and did not state $\varepsilon_0$ at $(0.3,4)$). The numbers themselves are correct ($C_0(0.3,4)=80.9959$, $\varepsilon_0(0.3,4)=0.60449$, and `0.0182` on $0<|k|\le 1$ matches Check D at [proof_three_band.md:L388](proof_three_band.md#L388)).
   - Fix: Change `"Two remarks from the source."` to `"Remarks."` (or explicitly note that $81$ and $0.604$ are direct evaluations of the formulas above).

2. **Inaccurate dependency list (inherited in part from the source, and modified inconsistently).**
   - Locations: [app_three_band.tex:L284](paper/app_three_band.tex#L284) vs. [proof_three_band.md:L434-L437](proof_three_band.md#L434-L437).
   - Source ([proof_three_band.md:L434-L435](proof_three_band.md#L434-L435)): `Proposition 2: Lemmas 1, 2, 4, 5, 6 and the bounds (B1), (B2).` `Theorem 3: ... Lemma 8 (which uses Lemma 1, Lemma 6 and the identity (4.1), itself a consequence of Lemma 2), cited (K6).`
   - Appendix ([app_three_band.tex:L284](paper/app_three_band.tex#L284)): `Proposition~\ref{appT:prop:flat}: Lemmas~\ref{lem:3interl}, \ref{lem:3char}, \ref{lem:3rho0}, \ref{lem:3lattice}, \ref{lem:3sign}, \ref{lem:3vec} and (B1), (B2).` `Theorem~\ref{thm:three}(b): ... \ref{appT:lem:neck} (which uses Lemmas~\ref{lem:3interl}, \ref{lem:3vec} and \eqref{appT:eq:s2}, a consequence of Lemma~\ref{lem:3char}), and (K6).` `Lemma~\ref{appT:lem:bubble}: Theorem~\ref{thm:three}(a), Lemma~\ref{lem:3char}, (K2), (K5) and the scaling invariance of $\tr g\,d^2k$.`
   - What is wrong:
     - In both files, `Lemma~\ref{appT:lem:neck}` (Lemma 8) is listed as using `Lemma~\ref{lem:3interl}` (Lemma 1), which is never directly invoked in its proof (only indirectly inside `Lemma~\ref{lem:3vec}`), while its actual direct dependencies `Lemma~\ref{appT:lem:elem}`, `(K3)`, `Theorem~\ref{thm:three}(a)` (for simplicity of $E_2$ at [app_three_band.tex:L135](paper/app_three_band.tex#L135)), and `\eqref{appT:eq:dens}` are omitted.
     - Both files omit the $k=0$ spectrum from the proof of `Theorem~\ref{thm:three}(a)` (Theorem 1) from `Proposition~\ref{appT:prop:flat}`'s dependencies (invoked at [app_three_band.tex:L70](paper/app_three_band.tex#L70) / [proof_three_band.md:L169](proof_three_band.md#L169)). (The appendix does rightly add `Lemma~\ref{lem:3rho0}` to `Proposition~\ref{appT:prop:flat}` and `Theorem~\ref{thm:three}(a)` to `Lemma~\ref{appT:lem:bubble}`, fixing omissions in the source.)
     - `Lemma~\ref{appT:lem:bubble}` also uses `\eqref{appT:eq:dens}` ([app_three_band.tex:L279](paper/app_three_band.tex#L279)), not listed in line 284.
   - Fix: Update [app_three_band.tex:L284](paper/app_three_band.tex#L284) so each result lists its exact direct dependencies (`appT:lem:neck`: `Theorem~\ref{thm:three}(a)`, `(K3)`, `Lemma~\ref{appT:lem:elem}`, `Lemma~\ref{lem:3vec}`, `\eqref{appT:eq:s2}`, `\eqref{appT:eq:dens}`; `appT:prop:flat`: add the $k=0$ spectrum from the proof of `Theorem~\ref{thm:three}(a)`; `appT:lem:bubble`: add `\eqref{appT:eq:dens}`).

3. **Steps and material added beyond the source (all checked and mathematically correct).**
   The appendix makes the following additions/reorganizations relative to [proof_three_band.md](proof_three_band.md):
   - [app_three_band.tex:L22](paper/app_three_band.tex#L22): adds the proof of scaling invariance of $\tr g\,d^2k$ and of $\tr g = \frac12\sum_{i=x,y}\tr((\partial_i P)^2)$ (replacing the citation to `(N4)` of `proof_nband.md` at [proof_three_band.md:L342](proof_three_band.md#L342)). Valid.
   - [app_three_band.tex:L24-L27](paper/app_three_band.tex#L24-L27): lifts eq. (4.1) ([proof_three_band.md:L171-L173](proof_three_band.md#L171-L173)) into Section 1 and adds `Since $N_{E_2}\ge 0$ (Lemma~\ref{lem:3vec})`. Valid (since $\rho>0$ is fixed at L9).
   - [app_three_band.tex:L31-L49](paper/app_three_band.tex#L31-L49): extracts (5.0) and (B1)–(B4) ([proof_three_band.md:L187-L189](proof_three_band.md#L187-L189), [proof_three_band.md:L229-L237](proof_three_band.md#L229-L237)) into `Lemma~\ref{appT:lem:elem}` before `Proposition~\ref{appT:prop:flat}` (removing the forward reference at [proof_three_band.md:L175](proof_three_band.md#L175)). Valid.
   - [app_three_band.tex:L72](paper/app_three_band.tex#L72), [L78](paper/app_three_band.tex#L78), [L97](paper/app_three_band.tex#L97), [L120](paper/app_three_band.tex#L120), [L135](paper/app_three_band.tex#L135), [L139](paper/app_three_band.tex#L139), [L169](paper/app_three_band.tex#L169), [L177](paper/app_three_band.tex#L177), [L252](paper/app_three_band.tex#L252), [L271-L279](paper/app_three_band.tex#L271-L279): adds intermediate justifications (notably `and $c>0$` at L252, `16/13\le 2` at L139, all entries of $\tilde H_\rho$ including $-\kappa m/\rho$ at L271, and the polynomial-identity clarification for `Lemma~\ref{lem:3char}` at L275). All valid.
   - [app_three_band.tex:L212-L218](paper/app_three_band.tex#L212-L218): adds a reference block repeating $c_1,\dots,c_{11}, C_0, \varepsilon_0$. Matches the proof verbatim.
   - [app_three_band.tex:L261](paper/app_three_band.tex#L261), [L282](paper/app_three_band.tex#L282): renames $Q$ ([proof_three_band.md:L340](proof_three_band.md#L340)) to $\mathcal{E}_P$, connects it to $E^*$ of `Lemma~\ref{lem:lambdapi}` ([main.tex:L669](paper/main.tex#L669)), and deduces $\lambda_\pi \le Kr$. Valid.
   - Fix: None needed for mathematical validity (beyond Finding 1 above regarding the attribution in L220).

---

### (C) Minor points

4. **Stale comment at top of file.**
   - Location: [app_three_band.tex:L5](paper/app_three_band.tex#L5) vs. [main.tex:L757](paper/main.tex#L757).
   - What is wrong: Line 5 says `% To be \input in place of the placeholder at the end of Appendix app:three.`, whereas [main.tex:L757](paper/main.tex#L757) already contains `\input{app_three_band}` and no placeholder remains.
   - Fix: Delete line 5 or change it to `% Input at the end of Appendix app:three in main.tex.`

5. **Slightly loose phrasing in Remark (1) after Lemma~\ref{appT:lem:neck}.**
   - Locations: [app_three_band.tex:L220](paper/app_three_band.tex#L220) and [proof_three_band.md:L309](proof_three_band.md#L309).
   - Text: `"$M$ is the leading part of $(2m/\bar q)\,\dzb(1-t)$, the derivative of the factor $1-t=N/(N+\rho^2)$ in the third component"`.
   - What is wrong: Strictly, $(2m/\bar q)\,\dzb(1-t)$ is the term produced by differentiating the factor $1-t$ in $U_3 = (2m/\bar q)(1-t)$, not the derivative of $1-t$ itself. (Inherited from [proof_three_band.md:L309](proof_three_band.md#L309).)
   - Fix: Write `"$M$ is the leading part of $(2m/\bar q)\,\dzb(1-t)$, the term from differentiating the factor $1-t=N/(N+\rho^2)$ in the third component"`.

6. **Compressed justification for equality in $\liminf_{k\to 0} 2m/D_0 = \mu$.**
   - Locations: [app_three_band.tex:L78](paper/app_three_band.tex#L78) and [proof_three_band.md:L177](proof_three_band.md#L177).
   - Text: `"And $b^*\ge\liminf_{k\to0}2m/D_0=\mu$, because $2m\ge\mu|k|^2(1-|k|^2/12)$ and $D_0\le|k|^2+(\kappa-1)\mu^2|k|^4/2$."`
   - What is wrong: The two cited inequalities prove $\liminf_{k\to 0} 2m/D_0 \ge \mu$; equality also uses the upper bound $2m/D_0 \le 2m/|q|^2 \le \mu/(1-|k|^2/3)$ from the previous sentence. Only $\ge \mu$ is needed for the next step. (Present in both files.)
   - Fix: Write `"$b^*\ge\liminf_{k\to0}2m/D_0\ge\mu$"` (or cite the previous sentence's upper bound as well).

7. **Unstated reason for $W(\rho)>0$ on all of $(0,\rho_1]$ in Corollary~\ref{appT:cor:ratio}.**
   - Locations: [app_three_band.tex:L252](paper/app_three_band.tex#L252) and [proof_three_band.md:L336](proof_three_band.md#L336).
   - Text: `"So $W(\rho)$ is continuous in $\rho$, and $W(\rho)>0$."`
   - What is wrong: Item 1 showed $W(\rho)\to W_0>0$, which gives positivity only for small $\rho$, whereas Item 2 uses $W(\rho)>0$ on all of $(0,\rho_1]$ without stating why (e.g., $W(\rho)\ge E_3-E_1 \ge 2D = 2\rho > 0$ by Theorem~\ref{thm:three}(a)). (Present in both files.)
   - Fix: Add `"($W(\rho)\ge 2D=2\rho>0$ by Theorem~\ref{thm:three}(a))"`.

8. **Embedding radius of $Kr$ in Lemma~\ref{appT:lem:bubble} and domain of $\mathcal{E}_P(R)$.**
   - Locations: [app_three_band.tex:L261](paper/app_three_band.tex#L261), [L279](paper/app_three_band.tex#L279), [L282](paper/app_three_band.tex#L282); [proof_three_band.md:L340-L346](proof_three_band.md#L340-L346); [main.tex:L669](paper/main.tex#L669).
   - What is wrong: The proof explicitly constrains $\rho_3 \le \pi/2$ so that $|k|<2\rho$ embeds in $\Tor$, and then applies monotonicity of $\mathcal{E}_P$ to conclude $\mathcal{E}_P(Kr)\ge\mathcal{E}_P(2\rho)\ge\pi$, without clarifying whether $\mathcal{E}_P(R)$ is taken over discs in $\R^2$ (with periodic $P$) or metric balls in $\Tor$, or noting that $Kr<\pi$. (In fact, AM-GM gives $\rho_1 \le ((\kappa+3)c_\kappa)^{-1/2} < 1/2$ and $W_0\ge 2\sqrt{2}$ at $(\pi/2,\pi/2)$, so $2\rho_1 < 1 < \pi$ and $Kr < 2.1 < \pi$ always; also $\lambda_\pi < \pi$ by `Lemma~\ref{lem:lambdapi}`, so $\lambda_\pi \le Kr$ would hold trivially if $Kr\ge\pi$.) (Present in both files.)
   - Fix: Specify in [app_three_band.tex:L261](paper/app_three_band.tex#L261) that the integral in $\mathcal{E}_P(R)$ is over the disc $\{k\in\R^2:|k-c|<R\}$ with $P$ viewed as $2\pi$-periodic (matching `Lemma~\ref{lem:lambdapi}`), or additionally take $\rho_3$ small enough that $Kr\le\pi$.

9. **Open neighborhood of $K_\varepsilon$ left implicit when applying \eqref{appT:eq:dens} in Lemma~\ref{appT:lem:far}.**
   - Locations: [app_three_band.tex:L16](paper/app_three_band.tex#L16), [L97](paper/app_three_band.tex#L97), [L101](paper/app_three_band.tex#L101); [proof_three_band.md:L205-L209](proof_three_band.md#L205-L209).
   - What is wrong: \eqref{appT:eq:dens} is stated for $u$ smooth and nonzero `"on an open set"`, whereas Step 1–3 only states smoothness/nonvanishing of $u=V/N$ on the compact set $K_\varepsilon$ (including its boundary $|k|=\varepsilon$). The open set containing $K_\varepsilon\times\{0\}$ in Step 1 actually contains $W\times[-\rho',\rho']$ for an open set $W\supset K_\varepsilon$ on which $N>0$ for small $\rho$, so the argument is valid, only slightly compressed. (Present in both files.)
   - Fix: Mention in Step 1 that the open set contains $W\times[-\rho',\rho']$ for an open neighborhood $W\supset K_\varepsilon$ (on which $N>0$ for small $\rho$).

10. **Implicit torus domain for $k\ne 0$ and $\Tor$ vs. $\Tor\setminus\{0\}$.**
    - Locations: [app_three_band.tex:L61](paper/app_three_band.tex#L61), [L64](paper/app_three_band.tex#L64), [L87](paper/app_three_band.tex#L87) vs. [proof_three_band.md:L165-L166](proof_three_band.md#L165-L166), [L191](proof_three_band.md#L191) and [main.tex:L332](paper/main.tex#L332), [L336](paper/main.tex#L336).
    - What is wrong: `k\ne 0` in $\sup_{k\ne 0}$ means $k\in\Tor\setminus\{0\}$ (or $[-\pi,\pi]^2\setminus\{0\}$, where $m>0$ everywhere), left implicit; and [main.tex:L332](paper/main.tex#L332) writes $\int_{\Tor}$ while [app_three_band.tex:L87](paper/app_three_band.tex#L87) and [proof_three_band.md:L191](proof_three_band.md#L191) write $\int_{\Tor\setminus\{0\}}$ (equivalent up to a null set).
    - Fix: Optionally clarify $k\in\Tor\setminus\{0\}$ in Proposition~\ref{appT:prop:flat} (harmless as written).
