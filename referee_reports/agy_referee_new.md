### Verdicts

- [proof_extremal_reduction.md](proof_extremal_reduction.md) **Lemma 1**: **proven** (the stated implications hold; however, placing $\delta^2 \le 1/2$ as a blanket hypothesis makes (iii) unusable as stated at bad points in Theorem F′).
- [proof_extremal_reduction.md](proof_extremal_reduction.md) **Theorem F′** (under (Q) and Theorem R): **fixable gap** (minor/trivial fixes only; all analytic estimates, thresholds, density bound, and arithmetic in Steps 1–4 check out).
- [proof_extremal_reduction.md](proof_extremal_reduction.md) **Hypothesis (Q)**: **open, plausible** (not refuted; see Finding 12).
- [proof_uncertainty.md](proof_uncertainty.md) **Theorem V(a)** (given Lemma 0 and Theorem R): **proven**.
- [proof_uncertainty.md](proof_uncertainty.md) **Theorem V(b)** (given Proposition 5 and Theorem S): **fixable gap** (one-line omission of the (N3) orientation reduction for sequences with mixed $C_j = \pm 1$; all analytic steps and constants check out).

---

### Fatal findings

None.

---

### Minor findings and fixable gaps

#### `proof_extremal_reduction.md`

1. **Lemma 1(iii) invoked outside its stated hypothesis** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L37-L43), [L87-L95](proof_extremal_reduction.md#L87-L95).
   - *What is wrong:* Lemma 1 states `assume δ² ≤ 1/2` globally before parts (i)–(iii). Step 3 of Theorem F′ invokes Lemma 1(iii) (`|v| ≤ W`) on the bad set (`‖P − L‖ ≥ 1/16`), where $\delta^2$ can exceed $1/2$ (up to $1$, where $t'$ is undefined).
   - *Fix:* Move `assume δ² ≤ 1/2` and the definition of $t'$ to parts (i)–(ii) only; part (iii) follows unconditionally from $0 \le M \le W$.

2. **Matrix norm mismatch in body text** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L23), [L69](proof_extremal_reduction.md#L69).
   - *What is wrong:* Line 23 declares `‖·‖ on matrices is the Hilbert Schmidt norm` alongside `‖ΔH(k)‖ ≤ d²W`, which is false for the Hilbert–Schmidt norm (only $\|\Delta H\|_{\mathrm{op}} \le d^2 W$ holds by (E1); $\|\Delta H\|_{\mathrm{HS}}$ can be $\sqrt{N} d^2 W$). Already noted in Review Patch 1 ([L122](proof_extremal_reduction.md#L122)), but body text is unpatched.
   - *Fix:* Patch line 23 and Step 1 in place to specify $\|\Delta H\|_{\mathrm{op}} \le d^2 W$ and Hilbert–Schmidt norm for $P - L$.

3. **Missing orientation reduction (N3) and $C_Q > 0$ requirement in Theorem F′** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L27), [L65-L67](proof_extremal_reduction.md#L65-L67).
   - *What is wrong:* (a) Theorem F′ assumes $|C| = 1$, while (Q) specifies orientation (N3) ($C = +1$); the proof in line 67 reflects $H \mapsto -H$ for the highest band but omits the (N3) reflection $(k_x, k_y) \mapsto (k_x, -k_y)$ for $C = -1$. (b) (Q) states `C_Q < ∞` without `C_Q > 0`, making `1/(2·10⁴·C_Q)` divide by zero if $C_Q = 0$ (though $C_Q > 0$ is forced for bands).
   - *Fix:* Add "if $C = -1$, apply reflection (N3)" in line 67, and state $0 < C_Q < \infty$ in (Q).

4. **Unjustified unused inequality for $\delta^2$** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L75).
   - *What is wrong:* `tr((P − L)(1 − p_Π)) ≤ ‖P − L‖` is unjustified as written (Hilbert–Schmidt Cauchy–Schwarz gives $\sqrt{N-2}\|P-L\|$; the inequality only holds via $\delta^2 \le \|P-L\|^2/2$ and $\delta^2 \le 1$, or rank-1 operator-norm bound). It is unused.
   - *Fix:* Delete `tr((P − L)(1 − p_Π)) ≤ ‖P − L‖` and keep only $\delta^2 \le \|P - L\|^2/2$.

5. **Imprecise scope of "bad set" measure bound** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L85).
   - *What is wrong:* `The bad set has measure at most 256·I` only holds for $\mathrm{bad} \cap D_{3.2\lambda}(c^*)$, not globally on $T^2$ or $\mathbb{R}^2$. Only points in $B \cup A \subset D_{3.2\lambda}(c^*)$ are used.
   - *Fix:* Write `|bad ∩ D_{3.2λ}(c*)| ≤ 256·I`.

6. **Incomplete body text in Remark 1 and Remark 2** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L107-L108).
   - *What is wrong:* (a) Remark 1 claims `(Q) is used only through the integral I`, ignoring (Q2) (already corrected in Patch 2, [L123](proof_extremal_reduction.md#L123), whose proof that (Q1) implies (Q2) after shrinking $\delta_Q$ is valid). (b) Remark 2 for $(Q_q)$ omits that the threshold $\delta'$ must be changed to $\min(\delta_Q, 1, (2\cdot 10^4 C_Q)^{-1/q})$ so that both $T \le T^q$ (using $T \le 1$) and $5216 C_Q T^q \le 1/2$ hold.
   - *Fix:* Apply Patch 2 in place and specify the threshold $\min(\delta_Q, 1, (2\cdot 10^4 C_Q)^{-1/q})$ in Remark 2.

7. **Wrong holomorphy convention in Section 4 and stale header** — [proof_extremal_reduction.md](proof_extremal_reduction.md#L3), [L114](proof_extremal_reduction.md#L114).
   - *What is wrong:* Line 114 writes `[λ : z : Gz²]` for an ideal map in orientation (N3), where ideal maps are holomorphic in $\bar{z}$ (fixed in Patch 4, [L125](proof_extremal_reduction.md#L125)). Line 3 still reads `Review record: none yet.` despite lines 118–125.
   - *Fix:* Replace `z` by `z̄` in line 114 and update line 3.

#### `proof_uncertainty.md`

8. **Missing (N3) orientation reduction in Proof of (b)** — [proof_uncertainty.md](proof_uncertainty.md#L37-L43).
   - *What is wrong:* Theorem V assumes $|C| = 1$, so a sequence $P_j$ in (b) can have mixed signs $C_j = \pm 1$. Section 2 applies Proposition 5 and $\tilde{F}_j = \operatorname{tr} g(\tilde{P}_j) - 4e_z(\tilde{P}_j)$ directly without reducing each $P_j$ to $C_j = +1$ (Section 1 only stated the reduction for a single map $P$).
   - *Fix:* Start Section 2 with: "By applying the reflection (N3) to each $P_j$ with $C_j = -1$ (which leaves $T_j$, $\lambda_j$, and $\int F_j^2$ unchanged), assume $C_j = +1$ for all $j$."

9. **Sign error in Remark 1 when $C = -1$** — [proof_uncertainty.md](proof_uncertainty.md#L61).
   - *What is wrong:* Remark 1 asserts `liminf T_j·max F_j ≥ 1/π` as the analogue of Theorem S (`liminf TΛ² ≥ 1/π`). Without fixing $C_j = +1$, a map with $C_j = -1$ can have $F_j < 0$ everywhere, giving $T_j \max F_j \le 0$.
   - *Fix:* Replace `max F_j` with `max |F_j|` (or `max(C_j F_j)`).

10. **Undefined average notation $\langle \cdot \rangle$ and missing smoothness qualifier in parenthetical** — [proof_uncertainty.md](proof_uncertainty.md#L11), [L13](proof_uncertainty.md#L13).
    - *What is wrong:* Line 11 uses $\langle F^2 \rangle / \langle F \rangle^2$ without explicitly writing $\langle f \rangle := (4\pi^2)^{-1}\int_{T^2} f \, d^2k$ (with this definition, $\langle F \rangle = C/(2\pi)$ and $\langle F^2 \rangle/\langle F \rangle^2 = \int_{T^2} F^2 d^2k$ is exact). Line 13 says `whose Bloch projector is periodic in k` without adding `and smooth`.
    - *Fix:* Define $\langle \cdot \rangle$ explicitly in line 11 and add `smooth and` in line 13.

11. **Unapplied review patches in body text** — [proof_uncertainty.md](proof_uncertainty.md#L3), [L19](proof_uncertainty.md#L19), [L21](proof_uncertainty.md#L21), [L63](proof_uncertainty.md#L63), [L68](proof_uncertainty.md#L68), [L93](proof_uncertainty.md#L93).
    - *What is wrong:* The main body still contains `Review record: none yet.` (L3), the false `free bubble (T = s²/(2π))` (L19, L63), the invalid Landau-level argument for $c'_N \to 0$ (L21), the wrong grid spacing `ρ/40` (L68), and `below 0.6655, by the table` (L93, superseded by `≤ 0.606` in Patch 3).
    - *Fix:* Apply Patches 1–3 ([L87-L89](proof_uncertainty.md#L87-L89)) directly into the body and update L3 and L93.

---

### Item-by-item verification notes

- **Lemma 1 ([proof_extremal_reduction.md](proof_extremal_reduction.md#L37-L57)):** Under the repo's physics inner-product convention (antilinear in 1st slot, linear in 2nd), $\hat{a} = e^{i\theta}(-\bar{\beta}\varphi + \bar{\alpha}\chi) \perp \hat{b} = \alpha\varphi + \beta\chi$, the cross terms are $+2\operatorname{Re}(\bar{\alpha}\beta M_{\varphi\chi})$ in $\langle \hat{b}, M\hat{b}\rangle$ and $-2\operatorname{Re}(\bar{\alpha}\beta M_{\varphi\chi})$ in $\langle \hat{a}, M\hat{a}\rangle$, giving $+4\operatorname{Re}(\bar{\alpha}\beta M_{\varphi\chi})$ in $v$. $M \ge 0$ gives $|M_{\varphi\chi}| = |\langle M^{1/2}\varphi, M^{1/2}\chi\rangle| \le (mX)^{1/2}$. $\chi \in \Pi \implies \langle \chi, \psi\rangle = \langle \chi, p_\Pi\psi\rangle = 0 \implies X \ge D$. Cases (i) and (ii) check out.
- **Theorem F′ ([proof_extremal_reduction.md](proof_extremal_reduction.md#L63-L103)):**
  - Mean value formula: checked via Green's identity and $u(x) = |x-c|^2$ ($\Delta u = 4$, $(2\pi)^{-1}\int_{D_\rho} \log(\rho/r)\cdot 4\, d^2x = \rho^2$); sign and constant $1/4$ in (3.1) are exact.
  - Thresholds: on $B \subset D_{\lambda/4}(0)$, $t_L \le 4/53 < 1/13$, $t' \le 928/6643 < 1/4$; on $A \subset \{2.5\lambda \le |k| \le 3.2\lambda\}$, $t_L \ge 1225/1481 > 0.82$, $t' \ge 0.7575 > 3/4$.
  - Density $\nu$: $\operatorname{supp}\nu \subset \{2.725\lambda \le |k-c^*| \le 2.975\lambda\} \subset A \subset D_{3.2\lambda}(c^*)$; max arc length of $\partial D_\rho(y) \cap D_r(c^*)$ ($r = \lambda/8 < \rho = 2.85\lambda$) is $2\rho\arcsin(r/\rho) \le \pi r = \pi\lambda/8$, giving $\nu \le 4/(\pi\rho\lambda) = 4/(2.85\pi\lambda^2) \approx 0.4468/\lambda^2 < 1/(2\lambda^2)$.
  - Arithmetic: $16384/\pi \approx 5215.19 \le 5216$, $32/\pi \approx 10.19 \le 11$, $3/4 + 64 = 64.75 \le 65$, $55 + 2608 + 65 = 2728$, $1 - 5216/20000 = 0.7392 \ge 1/2$, $16 \times 2728 = 43648$, $16 \times 9/4 = 36$. Patch 3's embedded-disc comparison $c_N(\pi/3.2)^2 \approx 0.964 c_N > c_N/(36 d^2) > c$ also holds ($d \ge 1$ since $|C|=1$).
- **Finding 12 — Plausibility of (Q):** No counterexample found; (Q) is plausible and sharp in the exponent $T^{1/2}$:
  1. For $\Phi(\kappa) = [\hat{a} + \bar{\kappa}\hat{b}]: S^2 \to \mathbb{C}P^{N-1}$, $\Phi^* T\mathbb{C}P^{N-1} \cong \mathcal{O}(2) \oplus \mathcal{O}(1)^{\oplus(N-2)}$ has global holomorphic sections of complex dimension $3 + 2(N-2) = 2N - 1$, equal to the dimension of the space of line maps; hence on $S^2$ there are no non-integrable linearized $\partial_\kappa$-zero modes (for $N=2$ this underlies Bernand-Mantel–Muratov–Simon / Topping / Hirsch–Zemas $H^1$ quantitative rigidity).
  2. Non-antiholomorphic perturbations on $D_{3.2}$ are controlled directly by $\int_{D_{3.2}} e_z \le \pi T/2$. Antiholomorphic perturbations of degree $\ge 2$ in the normal direction ($\sum_{n \ge 2} c_n \bar{\kappa}^n$) or $\ge 3$ in-plane correspond to angular modes $e^{-im\theta}$ ($m \ge 1$) in the outer chart $w_3 = f/\bar{\kappa}$ (resp. $v = 1/w$), whose minimum cutoff energy over $R \le |\kappa| \le \pi/\lambda$ is $\ge \pi m R^{2m}|c|^2$ with no logarithmic loss as $\lambda \to 0$.
  3. Logarithmic ($m = 0$) slow rotations of the background across $1 \le |\kappa| \le \pi/\lambda$ (or $r_0 \le |\kappa| \le 1$) cost $T \sim A^2/\log(1/\lambda)$, but vary by only $O(A/\log(1/\lambda))$ on $D_{3.2}$, giving squared $L^2(D_{3.2})$ distance to the best line $O(A^2/(\log(1/\lambda))^2) \ll T$.
  4. Radial stretches $w = (r/\lambda)^{1-\alpha} e^{-i\theta}$ on $\lambda \le r \le 1$ give $T \sim \alpha^2 + \lambda^{2-2\alpha}$ and squared $L^2(D_{3.2})$ distance $\sim \alpha^2 \lesssim T$; cut-off conics $[1 : \bar{\kappa} : \varepsilon\bar{\kappa}^2]$ give distance squared $\sim \varepsilon^2$ and $T \sim \varepsilon^2 + \lambda^2$.
  5. Tiny spikes of radius $r \ll 1$ and amplitude $h$ have squared $L^2(D_{3.2})$ distance $O(h^2 r^2) \ll h^2/\log(1/r) \lesssim T$.
- **Theorem V ([proof_uncertainty.md](proof_uncertainty.md#L13-L58)):**
  - Identity: for $T^2 = [0, 2\pi)^2$ and $|C| = 1$, $\langle F \rangle = 2\pi C / (4\pi^2) = C/(2\pi)$, $\langle F^2 \rangle / \langle F \rangle^2 = \int_{T^2} F^2 d^2k = 1 + \sigma_F^2$.
  - Part (a): $\int_D F \ge \pi(1-2T) \ge \pi/2 > 0$, $\int_{T^2} F^2 \ge \int_D F^2 \ge (\pi/2)^2/(\pi\lambda^2) = \pi/(4\lambda^2)$, and Theorem R gives $T\int F^2 \ge \pi c_N/4$.
  - Part (b): After fixing $C_j = +1$ (Finding 8), signed vague convergence (2.1), rescaling $\int_{D_R} \tilde{F}_j^2 d^2\kappa = \lambda_j^2 \int_{D_{R\lambda_j}(c_j)} F_j^2 d^2k$, weak $L^2(D_R)$ compactness and limit identification via $C_c(D_R)$, weak lower semicontinuity, $\int_{\mathbb{R}^2} 4(1+|\kappa|^2)^{-4} d^2\kappa = 8\pi \int_0^\infty \rho(1+\rho^2)^{-4} d\rho = 4\pi/3$, and $\liminf(a_j b_j) \ge (\liminf a_j)(\liminf b_j)$ (both liminfs strictly positive, avoiding $0\cdot\infty$) are all valid.
