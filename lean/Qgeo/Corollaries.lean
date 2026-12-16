import Mathlib

/-!
# Corollaries of `qgeo/paper/main.tex` as deductions from their parent statements

Each theorem here takes the parent statements of the paper as hypotheses (real inequalities
between named real quantities, with the sign and range conditions the deduction needs) and proves
the corollary as printed. Nothing here proves a parent; the parents stay on paper.

Conventions. A statement "liminf_j u_j ≥ c" for a real sequence is written in the equivalent form
`∀ δ > 0, ∀ᶠ j in atTop, c - δ ≤ u j` (this avoids the junk value of `Filter.liminf` on unbounded
sequences). For a class of bands or maps we use an arbitrary type `B` with real functions on it
(`T`, `r`, `Λ²`, ...). Infima over a class are `sInf (T '' {b | r b = ρ})`; since Lean puts
`sInf ∅ = 0` while the paper's convention is `+∞`, nonemptiness is stated where it is used.
-/

open Real Filter Topology Set

namespace Qgeo.Corollaries

/-! ## 1. `lem:gradient` (main.tex 692 to 697): the sum of squares and the "Hence" -/

/-- main.tex 696: from `|Q∂_xψ|, |Q∂_yψ| ≤ dW/(2D)` the sum of the squares, `tr g`, is at most
`d²W²/(2D²)`. On paper: the two first order bounds (perturbation theory and Bernstein). -/
theorem gradient_sum_sq {d W D ax ay : ℝ} (hD : 0 < D) (hx0 : 0 ≤ ax) (hy0 : 0 ≤ ay)
    (hx : ax ≤ d * W / (2 * D)) (hy : ay ≤ d * W / (2 * D)) :
    ax ^ 2 + ay ^ 2 ≤ d ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  calc ax ^ 2 + ay ^ 2 ≤ (d * W / (2 * D)) ^ 2 + (d * W / (2 * D)) ^ 2 :=
        add_le_add (pow_le_pow_left₀ hx0 hx 2) (pow_le_pow_left₀ hy0 hy 2)
    _ = d ^ 2 * W ^ 2 / (2 * D ^ 2) := by field_simp; ring

/-- main.tex 693: `d²W²/(2D²) = d²/(2r²)` with `r = D/W`. -/
theorem gradient_ratio_form {d W D : ℝ} (hW : 0 < W) (hD : 0 < D) :
    d ^ 2 * W ^ 2 / (2 * D ^ 2) = d ^ 2 / (2 * (D / W) ^ 2) := by
  field_simp

/-- main.tex 693, "Hence `Λ² ≤ d²/(2r²)`": a pointwise bound `tr g(k) ≤ d²W²/(2D²)` at every `k`
gives the bound for `Λ² = max_k tr g` (written as the supremum over the torus, here any nonempty
index type `K`), with `r = D/W`. On paper: the pointwise bound itself. -/
theorem gradient_hence {K : Type*} [Nonempty K] (trg : K → ℝ) {d W D : ℝ} (hW : 0 < W)
    (hD : 0 < D) (hpt : ∀ k, trg k ≤ d ^ 2 * W ^ 2 / (2 * D ^ 2)) :
    (⨆ k, trg k) ≤ d ^ 2 / (2 * (D / W) ^ 2) := by
  rw [← gradient_ratio_form hW hD]
  exact ciSup_le hpt

theorem gradient_hence_nonvacuous :
    (∀ _k : Unit, (fun _ : Unit => (1 : ℝ) / 2) _k ≤ (1 : ℝ) ^ 2 * 1 ^ 2 / (2 * 1 ^ 2)) ∧
    ((1 : ℝ) / 2 ≤ 1 / 2 ∧ (0 : ℝ) < 1) := by
  refine ⟨fun _ => by norm_num, by norm_num, by norm_num⟩

/-! ## 2. `cor:R2` (main.tex 279 to 286, proof 706) -/

/-- `cor:R2`, first statement: Theorem `thm:R` (`T ≥ c_N λ_π²`, main.tex 275) and Lemma
`lem:lambdapi` (`λ_π ≥ 1/Λ`, main.tex 700) give `T ≥ c_N/Λ²`. -/
theorem corR2_first {T c lam Lam : ℝ} (hc : 0 < c) (hLam : 0 < Lam)
    (hR : c * lam ^ 2 ≤ T) (hlam : 1 / Lam ≤ lam) : c / Lam ^ 2 ≤ T := by
  calc c / Lam ^ 2 = c * (1 / Lam) ^ 2 := by field_simp
    _ ≤ c * lam ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlam 2) hc.le
    _ ≤ T := hR

/-- `cor:R2`, second statement (main.tex 282): `T ≥ c_N/Λ²` and `Λ² ≤ d²/(2r²)`
(`lem:gradient`) give `T ≥ (2c_N/d²) r²`. -/
theorem corR2_second {T c Lsq d r : ℝ} (hc : 0 < c) (hr : 0 < r) (hd : 0 < d) (hL : 0 < Lsq)
    (h1 : c / Lsq ≤ T) (hg : Lsq ≤ d ^ 2 / (2 * r ^ 2)) : 2 * c / d ^ 2 * r ^ 2 ≤ T := by
  calc 2 * c / d ^ 2 * r ^ 2 = c / (d ^ 2 / (2 * r ^ 2)) := by field_simp
    _ ≤ c / Lsq := div_le_div_of_nonneg_left hc.le hL hg
    _ ≤ T := h1

/-- `cor:R2` from its three parents: `thm:R`, `lem:lambdapi`, `lem:gradient`. -/
theorem corR2 {T c lam Lam d r : ℝ} (hc : 0 < c) (hLam : 0 < Lam) (hr : 0 < r) (hd : 0 < d)
    (hR : c * lam ^ 2 ≤ T) (hlam : 1 / Lam ≤ lam) (hg : Lam ^ 2 ≤ d ^ 2 / (2 * r ^ 2)) :
    2 * c / d ^ 2 * r ^ 2 ≤ T :=
  corR2_second hc hr hd (by positivity) (corR2_first hc hLam hR hlam) hg

theorem corR2_nonvacuous :
    ∃ T c lam Lam d r : ℝ, 0 < c ∧ 0 < Lam ∧ 0 < r ∧ 0 < d ∧ c * lam ^ 2 ≤ T ∧
      1 / Lam ≤ lam ∧ Lam ^ 2 ≤ d ^ 2 / (2 * r ^ 2) :=
  ⟨1, 1, 1, 1, 1, 1 / 2, by norm_num⟩

/-! ## 3. `prop:logbound`, second display (main.tex 288 to 293), and the log form in
`cor:three` (main.tex 389) -/

/-- The `x log x` step of `prop:logbound`. Parent: `T ≥ c₀/(Λ² log(2πeΛ²))` (main.tex 289) and
`Λ² ≤ d²/(2r²)` (`lem:gradient`). The deduction needs `2πeΛ² > 1` (so that the log is positive
and `x ↦ x log(2πe x)` is increasing on `[Λ², d²/(2r²)]`); this is not stated at line 289, see
`logbound_hence_of_lambdapi` for where the paper supplies it and `logbound_needs_range` for the
failure without it. Neither `r ≤ 1` nor `d ≥ 1` is needed. -/
theorem logbound_hence {T c0 Lsq d r : ℝ} (hc : 0 < c0) (hr : 0 < r) (hd : 0 < d)
    (hL : 1 < 2 * π * exp 1 * Lsq)
    (hP : c0 / (Lsq * log (2 * π * exp 1 * Lsq)) ≤ T) (hg : Lsq ≤ d ^ 2 / (2 * r ^ 2)) :
    2 * c0 * r ^ 2 / (d ^ 2 * log (π * exp 1 * d ^ 2 / r ^ 2)) ≤ T := by
  have hpe : 0 < 2 * π * exp 1 := by positivity
  have hLpos : 0 < Lsq := by
    by_contra h
    push_neg at h
    nlinarith
  set X := d ^ 2 / (2 * r ^ 2) with hX
  have hlog1 : 0 < log (2 * π * exp 1 * Lsq) := Real.log_pos hL
  have hmono : 2 * π * exp 1 * Lsq ≤ 2 * π * exp 1 * X :=
    mul_le_mul_of_nonneg_left hg hpe.le
  have hlog2 : log (2 * π * exp 1 * Lsq) ≤ log (2 * π * exp 1 * X) :=
    Real.log_le_log (by linarith) hmono
  have hXpos : 0 < X := lt_of_lt_of_le hLpos hg
  have hprod : Lsq * log (2 * π * exp 1 * Lsq) ≤ X * log (2 * π * exp 1 * X) :=
    mul_le_mul hg hlog2 hlog1.le hXpos.le
  have hstep : c0 / (X * log (2 * π * exp 1 * X)) ≤ c0 / (Lsq * log (2 * π * exp 1 * Lsq)) :=
    div_le_div_of_nonneg_left hc.le (mul_pos hLpos hlog1) hprod
  have harg : 2 * π * exp 1 * X = π * exp 1 * d ^ 2 / r ^ 2 := by
    rw [hX]; field_simp
  have hlog3 : 0 < log (π * exp 1 * d ^ 2 / r ^ 2) := by
    rw [← harg]; exact lt_of_lt_of_le hlog1 hlog2
  have heq : c0 / (X * log (2 * π * exp 1 * X)) =
      2 * c0 * r ^ 2 / (d ^ 2 * log (π * exp 1 * d ^ 2 / r ^ 2)) := by
    rw [harg, hX]
    field_simp
  rw [← heq]
  exact hstep.trans hP

/-- The missing range condition is supplied by Lemma `lem:lambdapi` (main.tex 700):
`1/Λ ≤ λ_π < π` gives `πΛ > 1`, hence `2πeΛ² > 2e/π > 1`. So `prop:logbound` holds as printed,
with parents `T ≥ c₀/(Λ² log(2πeΛ²))`, `lem:lambdapi` and `lem:gradient`. -/
theorem logbound_hence_of_lambdapi {T c0 lam Lam d r : ℝ} (hc : 0 < c0) (hr : 0 < r)
    (hd : 0 < d) (hLam : 0 < Lam) (hlam : 1 / Lam ≤ lam) (hlampi : lam < π)
    (hP : c0 / (Lam ^ 2 * log (2 * π * exp 1 * Lam ^ 2)) ≤ T)
    (hg : Lam ^ 2 ≤ d ^ 2 / (2 * r ^ 2)) :
    2 * c0 * r ^ 2 / (d ^ 2 * log (π * exp 1 * d ^ 2 / r ^ 2)) ≤ T := by
  have h0 : 1 / Lam < π := lt_of_le_of_lt hlam hlampi
  have h1 : 1 < π * Lam := (div_lt_iff₀ hLam).mp h0
  have h2 : 1 < (π * Lam) ^ 2 := by nlinarith
  have h3 : π * (2 * π * exp 1 * Lam ^ 2) = 2 * exp 1 * (π * Lam) ^ 2 := by ring
  have he := Real.exp_one_gt_d9
  have hpi := Real.pi_lt_d2
  have h4 : π * 1 < π * (2 * π * exp 1 * Lam ^ 2) := by
    rw [h3]; nlinarith
  have hL : 1 < 2 * π * exp 1 * Lam ^ 2 := lt_of_mul_lt_mul_left h4 Real.pi_pos.le
  exact logbound_hence hc hr hd hL hP hg

/-- `cor:three`, last sentence (main.tex 389): the case `d = 1`, `T ≥ 2c₀r²/log(πe/r²)`. -/
theorem corThree_log {T c0 lam Lam r : ℝ} (hc : 0 < c0) (hr : 0 < r)
    (hLam : 0 < Lam) (hlam : 1 / Lam ≤ lam) (hlampi : lam < π)
    (hP : c0 / (Lam ^ 2 * log (2 * π * exp 1 * Lam ^ 2)) ≤ T)
    (hg : Lam ^ 2 ≤ 1 / (2 * r ^ 2)) :
    2 * c0 * r ^ 2 / log (π * exp 1 / r ^ 2) ≤ T := by
  have := logbound_hence_of_lambdapi (d := 1) hc hr one_pos hLam hlam hlampi hP
    (by simpa using hg)
  simpa using this

theorem logbound_nonvacuous :
    ∃ T c0 lam Lam d r : ℝ, 0 < c0 ∧ 0 < r ∧ 0 < d ∧ 0 < Lam ∧ 1 / Lam ≤ lam ∧ lam < π ∧
      c0 / (Lam ^ 2 * log (2 * π * exp 1 * Lam ^ 2)) ≤ T ∧ Lam ^ 2 ≤ d ^ 2 / (2 * r ^ 2) := by
  refine ⟨1, 1, 1, 1, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by linarith [Real.pi_gt_three], ?_, by norm_num⟩
  have h : (1 : ℝ) < 2 * π * exp 1 * 1 ^ 2 := by
    nlinarith [Real.pi_gt_three, Real.exp_one_gt_d9]
  have hl : 0 < log (2 * π * exp 1 * 1 ^ 2) := Real.log_pos h
  have hl2 : 1 ≤ log (2 * π * exp 1 * 1 ^ 2) := by
    have he1 : log (exp 1) = 1 := Real.log_exp 1
    have hle : exp 1 ≤ 2 * π * exp 1 * 1 ^ 2 := by
      nlinarith [Real.pi_gt_three, Real.exp_pos 1]
    calc (1 : ℝ) = log (exp 1) := he1.symm
      _ ≤ log (2 * π * exp 1 * 1 ^ 2) := Real.log_le_log (Real.exp_pos 1) hle
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Without `2πeΛ² > 1` the "Hence" of `prop:logbound` fails, at values where every expression is
defined and nonzero: `Λ² = e⁻²/(2π)` (so `log(2πeΛ²) = -1` and the parent bound is negative),
`T = 0`, `c₀ = d = 1`, `r = 1/2`. The paper's setting excludes such `Λ²` (see
`logbound_hence_of_lambdapi`), so this is an unstated range condition, not a false statement. -/
theorem logbound_needs_range :
    ∃ T c0 Lsq d r : ℝ, 0 < c0 ∧ 0 < r ∧ 0 < d ∧ 0 < Lsq ∧
      log (2 * π * exp 1 * Lsq) = -1 ∧
      c0 / (Lsq * log (2 * π * exp 1 * Lsq)) ≤ T ∧ Lsq ≤ d ^ 2 / (2 * r ^ 2) ∧
      ¬ (2 * c0 * r ^ 2 / (d ^ 2 * log (π * exp 1 * d ^ 2 / r ^ 2)) ≤ T) := by
  have hpi := Real.pi_gt_three
  have hLdef : 2 * π * exp 1 * (exp (-2) / (2 * π)) = exp (-1) := by
    have : exp 1 * exp (-2) = exp (-1) := by rw [← Real.exp_add]; norm_num
    field_simp
    linarith [this]
  have hlog : log (2 * π * exp 1 * (exp (-2) / (2 * π))) = -1 := by
    rw [hLdef, Real.log_exp]
  have hsmall : exp (-2) / (2 * π) ≤ 1 / 2 := by
    have : exp (-2) < 1 := by
      simp
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨0, 1, exp (-2) / (2 * π), 1, 1 / 2, by norm_num, by norm_num, by norm_num,
    by positivity, hlog, ?_, ?_, ?_⟩
  · rw [hlog]
    have hpos : 0 < exp (-2) / (2 * π) := by positivity
    have heq : (1 : ℝ) / (exp (-2) / (2 * π) * -1) = -(1 / (exp (-2) / (2 * π))) := by ring
    rw [heq]
    have := one_div_pos.2 hpos
    linarith
  · have : (1 : ℝ) ^ 2 / (2 * (1 / 2) ^ 2) = 2 := by norm_num
    rw [this]; linarith
  · push_neg
    have harg : 1 < π * exp 1 * 1 ^ 2 / (1 / 2) ^ 2 := by
      have h4 : π * exp 1 * 1 ^ 2 / (1 / 2) ^ 2 = 4 * π * exp 1 := by ring
      rw [h4]
      nlinarith [Real.exp_one_gt_d9]
    have := Real.log_pos harg
    positivity

/-! ## 4. `cor:R3` (main.tex 315 to 319, proof 706) -/

/-- `cor:R3`, uniform form. Parents: the first statement of `cor:R2`, `T ≥ c_N/Λ²` for every band
of the class (main.tex 280), and Theorem `thm:D` (main.tex 322): for every `ε > 0` there is
`δ > 0` with `T ≤ δ → rΛ ≤ ε`. Here `B` is the class of extremal isolated bands with `|C| = 1` of
`N` band models of range `d`. The proof is direct (no sequences). On paper: `thm:D`, `thm:R`. -/
theorem corR3 {B : Type*} (T r Lam : B → ℝ) {cN : ℝ} (hc : 0 < cN) (hT : ∀ b, 0 ≤ T b)
    (hr : ∀ b, 0 < r b) (hLam : ∀ b, 0 < Lam b) (hR2 : ∀ b, cN / Lam b ^ 2 ≤ T b)
    (hD : ∀ ε > 0, ∃ δ > 0, ∀ b, T b ≤ δ → r b * Lam b ≤ ε) :
    ∀ M : ℝ, ∃ rM > 0, ∀ b, r b ≤ rM → M * r b ^ 2 ≤ T b := by
  intro M
  rcases le_or_gt M 0 with hM | hM
  · exact ⟨1, one_pos, fun b _ => by nlinarith [sq_nonneg (r b), hT b]⟩
  set ε := min 1 (cN / M) with hε
  have hεpos : 0 < ε := lt_min one_pos (div_pos hc hM)
  obtain ⟨δ, hδ, hDδ⟩ := hD ε hεpos
  refine ⟨min 1 (δ / M), lt_min one_pos (div_pos hδ hM), fun b hb => ?_⟩
  have hb1 : r b ≤ 1 := hb.trans (min_le_left _ _)
  have hb2 : r b ≤ δ / M := hb.trans (min_le_right _ _)
  have hrb := hr b
  have hLb := hLam b
  by_cases hTb : T b ≤ δ
  · have h1 := hDδ b hTb
    have hsq : (r b * Lam b) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ cN / M := min_le_right _ _
    have hεε : ε ^ 2 ≤ ε := by nlinarith
    have hMc : M * (cN / M) = cN := by field_simp
    have hkey : M * r b ^ 2 * Lam b ^ 2 ≤ cN := by
      calc M * r b ^ 2 * Lam b ^ 2 = M * (r b * Lam b) ^ 2 := by ring
        _ ≤ M * ε := mul_le_mul_of_nonneg_left (hsq.trans hεε) hM.le
        _ ≤ M * (cN / M) := mul_le_mul_of_nonneg_left hε2 hM.le
        _ = cN := hMc
    have : M * r b ^ 2 ≤ cN / Lam b ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; exact hkey
    exact this.trans (hR2 b)
  · push_neg at hTb
    have h1 : r b ^ 2 ≤ r b := by nlinarith
    have h2 : M * r b ≤ δ := by
      have := mul_le_mul_of_nonneg_left hb2 hM.le
      rwa [mul_div_cancel₀ _ hM.ne'] at this
    nlinarith

/-- `cor:R3`, sequence form (main.tex 316 and 706): along every sequence of such bands with
`r_j → 0`, `T_j/r_j² → ∞`. -/
theorem corR3_seq {B : Type*} (T r Lam : B → ℝ) {cN : ℝ} (hc : 0 < cN) (hT : ∀ b, 0 ≤ T b)
    (hr : ∀ b, 0 < r b) (hLam : ∀ b, 0 < Lam b) (hR2 : ∀ b, cN / Lam b ^ 2 ≤ T b)
    (hD : ∀ ε > 0, ∃ δ > 0, ∀ b, T b ≤ δ → r b * Lam b ≤ ε)
    (s : ℕ → B) (hs : Tendsto (fun j => r (s j)) atTop (𝓝 0)) :
    Tendsto (fun j => T (s j) / r (s j) ^ 2) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  obtain ⟨rM, hrM, h⟩ := corR3 T r Lam hc hT hr hLam hR2 hD M
  filter_upwards [hs.eventually (gt_mem_nhds hrM)] with j hj
  rw [le_div_iff₀ (by have := hr (s j); positivity)]
  exact h _ hj.le

/-- Non-vacuity for `corR3` and `corR3_seq`: the class `B = {t : ℝ // 0 < t}` with `T = t²`,
`r = t²`, `Λ = 1/t`, `c_N = 1`. Then `c_N/Λ² = T` (equality), `thm:D` holds with `δ = ε²`
(`rΛ = t`), and `t_j = 1/(j+1)` is a sequence of the class with `r_j → 0`. -/
theorem corR3_nonvacuous :
    let B := {t : ℝ // 0 < t}
    let T : B → ℝ := fun b => b.1 ^ 2
    let r : B → ℝ := fun b => b.1 ^ 2
    let Lam : B → ℝ := fun b => 1 / b.1
    (0 : ℝ) < 1 ∧ (∀ b, 0 ≤ T b) ∧ (∀ b, 0 < r b) ∧ (∀ b, 0 < Lam b) ∧
      (∀ b, 1 / Lam b ^ 2 ≤ T b) ∧
      (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ b, T b ≤ δ → r b * Lam b ≤ ε) ∧
      (∃ s : ℕ → B, Tendsto (fun j => r (s j)) atTop (𝓝 0)) := by
  intro B T r Lam
  refine ⟨one_pos, fun b => sq_nonneg _, fun b => by have := b.2; simp only [r]; positivity,
    fun b => by have := b.2; simp only [Lam]; positivity, fun b => ?_,
    fun ε hε => ⟨ε ^ 2, by positivity, fun b hb => ?_⟩, ?_⟩
  · have := b.2
    have he : (1 : ℝ) / (1 / b.1) ^ 2 = b.1 ^ 2 := by field_simp
    simp only [T, Lam]
    rw [he]
  · have hb0 := b.2
    have hval : r b * Lam b = b.1 := by
      simp only [r, Lam]; field_simp
    rw [hval]
    simp only [T] at hb
    nlinarith
  · refine ⟨fun j => ⟨1 / ((j : ℝ) + 1), by positivity⟩, ?_⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa [r] using this

/-! ## 5. `cor:S1` (main.tex 309 to 311, proof 706) -/

/-- `cor:S1`. Parents: Theorem `thm:S`, second display (main.tex 305), in the form "along every
sequence with `T_j → 0`, for every `δ > 0` eventually `T_jΛ_j² ≥ 1/π - δ`", and `lem:gradient`,
`Λ² ≤ d²/(2r²)`. `B` is the class of isolated bands with `|C| = 1` of `N` band models of range `d`
with orbitals at the same position; `T ≥ 0` (main.tex 121) and `r > 0`. Conclusion as printed:
for every `ε > 0` there is `r_ε > 0` with `T ≥ (2/(πd²) - ε) r²` whenever `r ≤ r_ε`. -/
theorem corS1 {B : Type*} (T r Lsq : B → ℝ) {d : ℝ} (hd : 0 < d) (hT : ∀ b, 0 ≤ T b)
    (hr : ∀ b, 0 < r b)
    (hS : ∀ s : ℕ → B, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ T (s j) * Lsq (s j))
    (hg : ∀ b, Lsq b ≤ d ^ 2 / (2 * r b ^ 2)) :
    ∀ ε > 0, ∃ rε > 0, ∀ b, r b ≤ rε → (2 / (π * d ^ 2) - ε) * r b ^ 2 ≤ T b := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨ε, hε, hbad⟩ := hcon
  have key : ∀ j : ℕ, ∃ b, r b ≤ 1 / ((j : ℝ) + 1) ∧ T b < (2 / (π * d ^ 2) - ε) * r b ^ 2 :=
    fun j => hbad _ (by positivity)
  choose s hs1 hs2 using key
  set c := 2 / (π * d ^ 2) - ε with hc
  rcases le_or_gt c 0 with hc0 | hc0
  · have h0 := hs2 0
    have : c * r (s 0) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 (sq_nonneg _)
    linarith [hT (s 0)]
  have hup : ∀ j, T (s j) ≤ c * (1 / ((j : ℝ) + 1)) ^ 2 := by
    intro j
    have h1 : r (s j) ^ 2 ≤ (1 / ((j : ℝ) + 1)) ^ 2 :=
      pow_le_pow_left₀ (hr _).le (hs1 j) 2
    nlinarith [hs2 j]
  have hlim : Tendsto (fun j : ℕ => c * (1 / ((j : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul c
    simpa using this
  have hT0 : Tendsto (fun j => T (s j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => hT _) hup
  obtain ⟨j, hj⟩ := (hS s hT0 (ε * d ^ 2 / 4) (by positivity)).exists
  have hrj := hr (s j)
  have hchain : 1 / π - ε * d ^ 2 / 4 ≤ T (s j) * (d ^ 2 / (2 * r (s j) ^ 2)) :=
    hj.trans (mul_le_mul_of_nonneg_left (hg _) (hT _))
  have hlow : (2 / (π * d ^ 2) - ε / 2) * r (s j) ^ 2 ≤ T (s j) := by
    calc (2 / (π * d ^ 2) - ε / 2) * r (s j) ^ 2
        = (1 / π - ε * d ^ 2 / 4) * (2 * r (s j) ^ 2 / d ^ 2) := by
          field_simp; ring
      _ ≤ (T (s j) * (d ^ 2 / (2 * r (s j) ^ 2))) * (2 * r (s j) ^ 2 / d ^ 2) :=
          mul_le_mul_of_nonneg_right hchain (by positivity)
      _ = T (s j) := by field_simp
  have hpos : 0 < ε * r (s j) ^ 2 := by positivity
  have := hs2 j
  nlinarith

/-- `cor:S1`, "In particular" (main.tex 310): `liminf_{r→0} T/r² ≥ 2/(πd²)`, in the form: along
every sequence of bands of the class with `r_j → 0`, for every `ε > 0`, eventually
`T_j/r_j² ≥ 2/(πd²) - ε`. -/
theorem corS1_liminf {B : Type*} (T r Lsq : B → ℝ) {d : ℝ} (hd : 0 < d) (hT : ∀ b, 0 ≤ T b)
    (hr : ∀ b, 0 < r b)
    (hS : ∀ s : ℕ → B, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ T (s j) * Lsq (s j))
    (hg : ∀ b, Lsq b ≤ d ^ 2 / (2 * r b ^ 2))
    (s : ℕ → B) (hs : Tendsto (fun j => r (s j)) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ j in atTop, 2 / (π * d ^ 2) - ε ≤ T (s j) / r (s j) ^ 2 := by
  intro ε hε
  obtain ⟨rε, hrε, h⟩ := corS1 T r Lsq hd hT hr hS hg ε hε
  filter_upwards [hs.eventually (gt_mem_nhds hrε)] with j hj
  rw [le_div_iff₀ (by have := hr (s j); positivity)]
  exact h _ hj.le

/-- Non-vacuity for `corS1` and `corS1_liminf`: the class `B = {b : ℝ // 0 < b}` with `r = b`, `Λ² = 1/(2b²)`,
`T = 2b²/π`, `d = 1`. Then `TΛ² = 1/π` exactly and `Λ² = d²/(2r²)` (equality in the gradient
bound), and the conclusion holds with equality at `ε = 0`. -/
theorem corS1_nonvacuous :
    let B := {b : ℝ // 0 < b}
    let T : B → ℝ := fun b => 2 * b.1 ^ 2 / π
    let r : B → ℝ := fun b => b.1
    let Lsq : B → ℝ := fun b => 1 / (2 * b.1 ^ 2)
    (∀ b, 0 ≤ T b) ∧ (∀ b, 0 < r b) ∧
      (∀ s : ℕ → B, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
        ∀ δ > 0, ∀ᶠ j in atTop, 1 / π - δ ≤ T (s j) * Lsq (s j)) ∧
      (∀ b, Lsq b ≤ (1 : ℝ) ^ 2 / (2 * r b ^ 2)) ∧
      (∃ s : ℕ → B, Tendsto (fun j => r (s j)) atTop (𝓝 0)) := by
  intro B T r Lsq
  refine ⟨fun b => by have := b.2; positivity, fun b => b.2, fun s _ δ hδ => ?_,
    fun b => by simp [Lsq, r], ⟨fun j => ⟨1 / ((j : ℝ) + 1), by positivity⟩,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩⟩
  refine Eventually.of_forall fun j => ?_
  have hb := (s j).2
  have : T (s j) * Lsq (s j) = 1 / π := by
    simp only [T, Lsq]; field_simp
  rw [this]; linarith

/-! ## 6. `cor:three` (main.tex 380 to 389) -/

/-- `T₃(ρ)`: infimum of `T` over the bands `b` of the class with `r b = ρ`. -/
noncomputable def Tinf {B : Type*} (cls : B → Prop) (T r : B → ℝ) (ρ : ℝ) : ℝ :=
  sInf (T '' {b | cls b ∧ r b = ρ})

/-- `cor:three` (a), main.tex 383: Corollary `cor:R2` with `N = 3`, `d = 1`
(`T ≥ (2c₃/1²) r²` for every band of the class) gives `T₃(ρ) ≥ 2c₃ρ²`. The class must be
nonempty at `ρ` (the paper's infimum of an empty set is `+∞`). -/
theorem corThree_a {B : Type*} (cls : B → Prop) (T r : B → ℝ) {c3 : ℝ}
    (hR2 : ∀ b, cls b → 2 * c3 / (1 : ℝ) ^ 2 * r b ^ 2 ≤ T b) {ρ : ℝ}
    (hne : ∃ b, cls b ∧ r b = ρ) : 2 * c3 * ρ ^ 2 ≤ Tinf cls T r ρ := by
  obtain ⟨b0, hb0⟩ := hne
  unfold Tinf
  apply le_csInf (Set.Nonempty.image T (⟨b0, hb0⟩ : {b | cls b ∧ r b = ρ}.Nonempty))
  rintro _ ⟨b, ⟨hb, hrb⟩, rfl⟩
  have := hR2 b hb
  rw [hrb] at this
  simpa using this

/-- `cor:three` (b), main.tex 384: Theorem `thm:three`(c) (for `ρ ≤ r₀` some member of the class
has `D/W = ρ` and `T ≤ C₁ρ²`) gives `T₃(ρ) ≤ C₁ρ²`; `T ≥ 0` gives the lower bound of the set. -/
theorem corThree_b {B : Type*} (cls : B → Prop) (T r : B → ℝ) (hT : ∀ b, 0 ≤ T b) {C1 r0 : ℝ}
    (h3c : ∀ ρ ∈ Ioc 0 r0, ∃ b, cls b ∧ r b = ρ ∧ T b ≤ C1 * ρ ^ 2) :
    ∀ ρ ∈ Ioc 0 r0, Tinf cls T r ρ ≤ C1 * ρ ^ 2 := by
  intro ρ hρ
  obtain ⟨b, hb, hrb, hTb⟩ := h3c ρ hρ
  unfold Tinf
  have hbdd : BddBelow (T '' {b | cls b ∧ r b = ρ}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨b', _, rfl⟩
    exact hT b'
  have hmem : T b ∈ T '' {b | cls b ∧ r b = ρ} :=
    Set.mem_image_of_mem T (show b ∈ {b | cls b ∧ r b = ρ} from ⟨hb, hrb⟩)
  exact (csInf_le hbdd hmem).trans hTb

/-- `cor:three`, "In particular" (main.tex 386): `2c₃ρ² ≤ T₃(ρ) ≤ C₁ρ²` on `(0, r₀]`; here
nonemptiness comes from `thm:three`(c) itself, so no extra hypothesis is needed. -/
theorem corThree {B : Type*} (cls : B → Prop) (T r : B → ℝ) (hT : ∀ b, 0 ≤ T b) {c3 C1 r0 : ℝ}
    (hR2 : ∀ b, cls b → 2 * c3 / (1 : ℝ) ^ 2 * r b ^ 2 ≤ T b)
    (h3c : ∀ ρ ∈ Ioc 0 r0, ∃ b, cls b ∧ r b = ρ ∧ T b ≤ C1 * ρ ^ 2) :
    ∀ ρ ∈ Ioc 0 r0, 2 * c3 * ρ ^ 2 ≤ Tinf cls T r ρ ∧ Tinf cls T r ρ ≤ C1 * ρ ^ 2 := by
  intro ρ hρ
  obtain ⟨b, hb, hrb, _⟩ := h3c ρ hρ
  exact ⟨corThree_a cls T r hR2 ⟨b, hb, hrb⟩, corThree_b cls T r hT h3c ρ hρ⟩

/-- Non-vacuity for `corThree`: `B = ℝ`, the class `b > 0`, `r = b`, `T = b²`, `c₃ = 1/2`,
`C₁ = 1`, `r₀ = 1`; equality in both bounds. -/
theorem corThree_nonvacuous :
    (∀ b : ℝ, 0 ≤ b ^ 2) ∧
      (∀ b : ℝ, 0 < b → 2 * (1 / 2 : ℝ) / (1 : ℝ) ^ 2 * b ^ 2 ≤ b ^ 2) ∧
      (∀ ρ ∈ Ioc (0 : ℝ) 1, ∃ b : ℝ, 0 < b ∧ b = ρ ∧ b ^ 2 ≤ 1 * ρ ^ 2) := by
  refine ⟨fun b => sq_nonneg b, fun b _ => by norm_num, fun ρ hρ => ⟨ρ, hρ.1, rfl, by simp⟩⟩

/-! ## 7. `T*(r)/r`: "Consequently" of `thm:U` (main.tex 145), "Hence" of `thm:family`
(main.tex 169), "Consequently ... the limit exists" of `thm:K` (main.tex 193) -/

/-- `T*(ρ) = inf {T(b) : r_h(b) = ρ}` over a class `B` of maps (main.tex 130). -/
noncomputable def Tstar {B : Type*} (T rh : B → ℝ) (ρ : ℝ) : ℝ :=
  sInf (T '' {b | rh b = ρ})

/-- From a sequence lower bound to a bound on `T*`. Parent (`thm:U` with `κ₀ = 2/(πd²)`, or
`thm:K` with `κ₀ = 31/48`): along every sequence of maps of the class with `r_{h_j} → 0`, for
every `δ > 0`, eventually `T_j/r_j ≥ κ₀ - δ`. With `T ≥ 0`, `r_h > 0` and a nonempty class at
every small `ρ`, it gives `T*(ρ)/ρ ≥ κ₀ - δ` for small `ρ`, that is `κ⁻ = liminf T*(ρ)/ρ ≥ κ₀`. -/
theorem lower_of_seq {B : Type*} (T rh : B → ℝ) (hT : ∀ b, 0 ≤ T b) (hrh : ∀ b, 0 < rh b)
    (κ0 : ℝ)
    (hK : ∀ s : ℕ → B, Tendsto (fun j => rh (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, κ0 - δ ≤ T (s j) / rh (s j))
    (hne : ∃ r1 > 0, ∀ ρ ∈ Ioc 0 r1, ∃ b, rh b = ρ) :
    ∀ δ > 0, ∃ r2 > 0, ∀ ρ ∈ Ioc 0 r2, κ0 - δ ≤ Tstar T rh ρ / ρ := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨δ, hδ, hbad⟩ := hcon
  obtain ⟨r1, hr1, hne'⟩ := hne
  have key : ∀ j : ℕ, ∃ b, rh b ≤ 1 / ((j : ℝ) + 1) ∧ T b / rh b < κ0 - δ := by
    intro j
    obtain ⟨ρ, ⟨hρ0, hρ⟩, hlt⟩ := hbad (min r1 (1 / ((j : ℝ) + 1))) (by positivity)
    have hρr1 : ρ ≤ r1 := hρ.trans (min_le_left _ _)
    have hne2 : (T '' {b | rh b = ρ}).Nonempty := by
      obtain ⟨b, hb⟩ := hne' ρ ⟨hρ0, hρr1⟩
      exact ⟨T b, b, hb, rfl⟩
    have hlt' : sInf (T '' {b | rh b = ρ}) < (κ0 - δ) * ρ := by
      have := (div_lt_iff₀ hρ0).mp hlt
      exact this
    obtain ⟨x, ⟨b, hb, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne2 hlt'
    have hb' : rh b = ρ := hb
    refine ⟨b, ?_, ?_⟩
    · rw [hb']; exact hρ.trans (min_le_right _ _)
    · rw [hb', div_lt_iff₀ hρ0]; exact hx
  choose s hs1 hs2 using key
  have hlim : Tendsto (fun j => rh (s j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => (hrh _).le) hs1
  obtain ⟨j, hj⟩ := (hK s hlim δ hδ).exists
  exact absurd (hs2 j) (not_lt.mpr hj)

/-- The family of `thm:family` takes every small value of `r_h` at a small `ρ`: from continuity
of `ρ ↦ r_h(ρ)` on `(0, ρ₁]` and `ρ²/8 ≤ r_h(ρ) ≤ ρ²/2` there (the form
`r_h(ρ) = (ρ²/4)(1 + O(ρ²))` of main.tex 169 on a small interval), every `r ∈ (0, ρ₁²/8]` is
`r_h(ρ)` for some `ρ ∈ (0, ρ₁]` with `ρ² ≤ 8r`. -/
theorem family_hits {B : Type*} (rh : B → ℝ) (fam : ℝ → B) {ρ1 : ℝ} (hρ1 : 0 < ρ1)
    (hcont : ContinuousOn (fun ρ => rh (fam ρ)) (Ioc 0 ρ1))
    (hsand : ∀ ρ ∈ Ioc 0 ρ1, ρ ^ 2 / 8 ≤ rh (fam ρ) ∧ rh (fam ρ) ≤ ρ ^ 2 / 2) :
    ∀ r ∈ Ioc 0 (ρ1 ^ 2 / 8), ∃ ρ ∈ Ioc 0 ρ1, rh (fam ρ) = r ∧ ρ ^ 2 ≤ 8 * r := by
  intro r ⟨hr0, hr⟩
  set a := Real.sqrt (2 * r) with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = 2 * r := Real.sq_sqrt (by linarith)
  have haρ : a ≤ ρ1 := by nlinarith
  have hsub : Icc a ρ1 ⊆ Ioc 0 ρ1 := fun x hx => ⟨lt_of_lt_of_le ha0 hx.1, hx.2⟩
  have hfa : rh (fam a) ≤ r := by
    have := (hsand a ⟨ha0, haρ⟩).2; rw [ha2] at this; linarith
  have hfb : r ≤ rh (fam ρ1) := by
    have := (hsand ρ1 ⟨hρ1, le_rfl⟩).1; linarith
  obtain ⟨ρ, hρ, hρr0⟩ := intermediate_value_Icc haρ (hcont.mono hsub) ⟨hfa, hfb⟩
  have hρr : rh (fam ρ) = r := hρr0
  refine ⟨ρ, hsub hρ, hρr, ?_⟩
  have := (hsand ρ (hsub hρ)).1
  rw [hρr] at this
  linarith

/-- The "Hence `κ⁺₁ ≤ 31/48`" of `thm:family` (main.tex 169), for a general limit value `κ₁`.
Parents: the family `ρ ↦ fam ρ` of the class, `r_h` continuous with `ρ²/8 ≤ r_h ≤ ρ²/2` on
`(0, ρ₁]`, and `T(ρ)/r_h(ρ) → κ₁` as `ρ → 0⁺`. Conclusion: `T*(r)/r ≤ κ₁ + δ` for small `r`,
that is `κ⁺ = limsup T*(r)/r ≤ κ₁`. -/
theorem upper_of_family {B : Type*} (T rh : B → ℝ) (hT : ∀ b, 0 ≤ T b) (κ1 : ℝ)
    (fam : ℝ → B) {ρ1 : ℝ} (hρ1 : 0 < ρ1)
    (hcont : ContinuousOn (fun ρ => rh (fam ρ)) (Ioc 0 ρ1))
    (hsand : ∀ ρ ∈ Ioc 0 ρ1, ρ ^ 2 / 8 ≤ rh (fam ρ) ∧ rh (fam ρ) ≤ ρ ^ 2 / 2)
    (hlim : Tendsto (fun ρ => T (fam ρ) / rh (fam ρ)) (𝓝[>] 0) (𝓝 κ1)) :
    ∀ δ > 0, ∃ r2 > 0, ∀ r ∈ Ioc 0 r2, Tstar T rh r / r ≤ κ1 + δ := by
  intro δ hδ
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), T (fam ρ) / rh (fam ρ) < κ1 + δ :=
    hlim.eventually (gt_mem_nhds (by linarith))
  obtain ⟨η, hη, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hη0 : (0 : ℝ) < η := hη
  refine ⟨min (ρ1 ^ 2 / 8) (η ^ 2 / 16), by positivity, fun r ⟨hr0, hr⟩ => ?_⟩
  obtain ⟨ρ, hρ, hρr, hρ8⟩ := family_hits rh fam hρ1 hcont hsand r
    ⟨hr0, hr.trans (min_le_left _ _)⟩
  have hr' : r ≤ η ^ 2 / 16 := hr.trans (min_le_right _ _)
  have hρη : ρ < η := by nlinarith [hρ.1]
  have hval : T (fam ρ) / rh (fam ρ) < κ1 + δ := hsub ⟨hρ.1, hρη⟩
  have hinf : Tstar T rh r ≤ T (fam ρ) :=
    csInf_le ⟨0, by rintro _ ⟨b, _, rfl⟩; exact hT b⟩ ⟨fam ρ, hρr, rfl⟩
  calc Tstar T rh r / r ≤ T (fam ρ) / r := div_le_div_of_nonneg_right hinf hr0.le
    _ = T (fam ρ) / rh (fam ρ) := by rw [hρr]
    _ ≤ κ1 + δ := hval.le

/-- `thm:K`, "Consequently `lim_{r→0} T*₁(r)/r = 31/48`; the limit exists" (main.tex 193).
Parents: Theorem `thm:K` (sequence lower bound `31/48`, main.tex 191) and Theorem `thm:family`
(the family and `T(ρ)/r_h(ρ) → 31/48`, main.tex 169). `B` is the class of range one maps with
`|deg n| = 1`. -/
theorem thmK_consequence {B : Type*} (T rh : B → ℝ) (hT : ∀ b, 0 ≤ T b) (hrh : ∀ b, 0 < rh b)
    (hK : ∀ s : ℕ → B, Tendsto (fun j => rh (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 31 / 48 - δ ≤ T (s j) / rh (s j))
    (fam : ℝ → B) {ρ1 : ℝ} (hρ1 : 0 < ρ1)
    (hcont : ContinuousOn (fun ρ => rh (fam ρ)) (Ioc 0 ρ1))
    (hsand : ∀ ρ ∈ Ioc 0 ρ1, ρ ^ 2 / 8 ≤ rh (fam ρ) ∧ rh (fam ρ) ≤ ρ ^ 2 / 2)
    (hlim : Tendsto (fun ρ => T (fam ρ) / rh (fam ρ)) (𝓝[>] 0) (𝓝 (31 / 48))) :
    Tendsto (fun r => Tstar T rh r / r) (𝓝[>] 0) (𝓝 (31 / 48)) := by
  have hne : ∃ r1 > 0, ∀ ρ ∈ Ioc 0 r1, ∃ b, rh b = ρ := by
    refine ⟨ρ1 ^ 2 / 8, by positivity, fun ρ hρ => ?_⟩
    obtain ⟨σ, _, hσ, _⟩ := family_hits rh fam hρ1 hcont hsand ρ hρ
    exact ⟨fam σ, hσ⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨r2, hr2, hlow⟩ := lower_of_seq T rh hT hrh (31 / 48) hK hne (ε / 2) (by positivity)
  obtain ⟨r3, hr3, hup⟩ := upper_of_family T rh hT (31 / 48) fam hρ1 hcont hsand hlim (ε / 2)
    (by positivity)
  refine ⟨min r2 r3, lt_min hr2 hr3, fun x hx hdist => ?_⟩
  have hx0 : 0 < x := hx
  rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hdist
  have h1 := hlow x ⟨hx0, (hdist.trans_le (min_le_left _ _)).le⟩
  have h2 := hup x ⟨hx0, (hdist.trans_le (min_le_right _ _)).le⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The printed form `r_h(ρ) = (ρ²/4)(1 + O(ρ²))` (main.tex 169), written as
`|r_h(ρ) - ρ²/4| ≤ Kρ⁴` on `(0, ρ₁]`, gives the sandwich `ρ²/8 ≤ r_h ≤ ρ²/2` on a smaller interval. -/
theorem sandwich_of_asymp {B : Type*} (rh : B → ℝ) (fam : ℝ → B) {ρ1 K : ℝ} (hρ1 : 0 < ρ1)
    (hK0 : 0 ≤ K) (hasym : ∀ ρ ∈ Ioc 0 ρ1, |rh (fam ρ) - ρ ^ 2 / 4| ≤ K * ρ ^ 4) :
    ∃ ρ2 > 0, ρ2 ≤ ρ1 ∧
      ∀ ρ ∈ Ioc 0 ρ2, ρ ^ 2 / 8 ≤ rh (fam ρ) ∧ rh (fam ρ) ≤ ρ ^ 2 / 2 := by
  refine ⟨min ρ1 (min 1 (1 / (8 * K + 1))), by positivity, min_le_left _ _, fun ρ hρ => ?_⟩
  have hρ0 := hρ.1
  have hρ1' : ρ ≤ ρ1 := hρ.2.trans (min_le_left _ _)
  have hρle1 : ρ ≤ 1 := hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρK : ρ ≤ 1 / (8 * K + 1) := hρ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρK' : ρ * (8 * K + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hρK
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hKr : 8 * K * ρ ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hsq hK0]
  have hK4 : K * ρ ^ 4 ≤ ρ ^ 2 / 8 := by
    have : K * ρ ^ 4 = (8 * K * ρ ^ 2) * (ρ ^ 2 / 8) := by ring
    rw [this]
    have : 0 ≤ ρ ^ 2 / 8 := by positivity
    nlinarith
  have h := abs_le.mp ((hasym ρ ⟨hρ0, hρ1'⟩).trans hK4)
  constructor <;> nlinarith [h.1, h.2]

/-- `thmK_consequence` with the printed asymptotic form of `thm:family` as hypothesis: `r_h`
continuous on `(0, ρ₁]` and `|r_h(ρ) - ρ²/4| ≤ Kρ⁴` there. -/
theorem thmK_consequence_asymp {B : Type*} (T rh : B → ℝ) (hT : ∀ b, 0 ≤ T b)
    (hrh : ∀ b, 0 < rh b)
    (hK : ∀ s : ℕ → B, Tendsto (fun j => rh (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 31 / 48 - δ ≤ T (s j) / rh (s j))
    (fam : ℝ → B) {ρ1 K : ℝ} (hρ1 : 0 < ρ1) (hK0 : 0 ≤ K)
    (hcont : ContinuousOn (fun ρ => rh (fam ρ)) (Ioc 0 ρ1))
    (hasym : ∀ ρ ∈ Ioc 0 ρ1, |rh (fam ρ) - ρ ^ 2 / 4| ≤ K * ρ ^ 4)
    (hlim : Tendsto (fun ρ => T (fam ρ) / rh (fam ρ)) (𝓝[>] 0) (𝓝 (31 / 48))) :
    Tendsto (fun r => Tstar T rh r / r) (𝓝[>] 0) (𝓝 (31 / 48)) := by
  obtain ⟨ρ2, hρ2, hρ21, hsand⟩ := sandwich_of_asymp rh fam hρ1 hK0 hasym
  exact thmK_consequence T rh hT hrh hK fam hρ2
    (hcont.mono (Ioc_subset_Ioc_right hρ21)) hsand hlim

/-- `thm:U`, "Consequently `κ⁻_d ≥ 2/(πd²)`" (main.tex 145), in the ε form of
`lower_of_seq`. Nonemptiness of the class of range `d` at small `r` is a hypothesis (it holds by
`thm:family`, whose maps have range one ≤ `d`). -/
theorem thmU_consequence {B : Type*} (T rh : B → ℝ) (hT : ∀ b, 0 ≤ T b) (hrh : ∀ b, 0 < rh b)
    {d : ℝ}
    (hU : ∀ s : ℕ → B, Tendsto (fun j => rh (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 2 / (π * d ^ 2) - δ ≤ T (s j) / rh (s j))
    (hne : ∃ r1 > 0, ∀ ρ ∈ Ioc 0 r1, ∃ b, rh b = ρ) :
    ∀ δ > 0, ∃ r2 > 0, ∀ ρ ∈ Ioc 0 r2, 2 / (π * d ^ 2) - δ ≤ Tstar T rh ρ / ρ :=
  lower_of_seq T rh hT hrh _ hU hne

/-- Model data for the non-vacuity of section 7: `B = ℝ`, `r_h(b) = b²/4` for `b ≠ 0` (and `1` at
`b = 0`), `T = κ·r_h`, `fam = id`. -/
noncomputable def rhM (b : ℝ) : ℝ := if b = 0 then 1 else b ^ 2 / 4

theorem rhM_pos (b : ℝ) : 0 < rhM b := by
  unfold rhM; split_ifs with h
  · exact one_pos
  · have : 0 < b ^ 2 := by positivity
    positivity

/-- All hypotheses of `thmK_consequence` hold together for the model data with `κ = 31/48`
(and in the same way for any `κ ≥ 0`, e.g. `2/(πd²)` in `thmU_consequence`). -/
theorem thmK_nonvacuous :
    let T : ℝ → ℝ := fun b => 31 / 48 * rhM b
    (∀ b, 0 ≤ T b) ∧ (∀ b, 0 < rhM b) ∧
      (∀ s : ℕ → ℝ, Tendsto (fun j => rhM (s j)) atTop (𝓝 0) →
        ∀ δ > 0, ∀ᶠ j in atTop, 31 / 48 - δ ≤ T (s j) / rhM (s j)) ∧
      ContinuousOn (fun ρ => rhM (id ρ)) (Ioc 0 1) ∧
      (∀ ρ ∈ Ioc (0 : ℝ) 1, ρ ^ 2 / 8 ≤ rhM (id ρ) ∧ rhM (id ρ) ≤ ρ ^ 2 / 2) ∧
      Tendsto (fun ρ => T (id ρ) / rhM (id ρ)) (𝓝[>] 0) (𝓝 (31 / 48)) ∧
      (∀ ρ ∈ Ioc (0 : ℝ) 1, |rhM (id ρ) - ρ ^ 2 / 4| ≤ 0 * ρ ^ 4) ∧
      (∃ r1 > (0 : ℝ), ∀ ρ ∈ Ioc 0 r1, ∃ b, rhM b = ρ) := by
  intro T
  have hTr : ∀ b, T b / rhM b = 31 / 48 := fun b => by
    simp only [T]; field_simp [(rhM_pos b).ne']
  refine ⟨fun b => by have := rhM_pos b; simp only [T]; positivity, rhM_pos,
    fun s _ δ hδ => Eventually.of_forall fun j => by rw [hTr]; linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have : EqOn (fun ρ : ℝ => rhM (id ρ)) (fun ρ => ρ ^ 2 / 4) (Ioc 0 1) := by
      intro ρ hρ
      simp [rhM, hρ.1.ne']
    exact (ContinuousOn.congr (by fun_prop) this)
  · intro ρ hρ
    have hρ0 : ρ ≠ 0 := hρ.1.ne'
    simp only [id, rhM, hρ0, ite_false]
    have : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    constructor <;> linarith
  · simp only [id, hTr]
    exact tendsto_const_nhds
  · intro ρ hρ
    simp [rhM, hρ.1.ne']
  · refine ⟨1, one_pos, fun ρ hρ => ⟨2 * Real.sqrt ρ, ?_⟩⟩
    have hs : 0 < Real.sqrt ρ := Real.sqrt_pos.2 hρ.1
    have hs2 : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hρ.1.le
    have hne : 2 * Real.sqrt ρ ≠ 0 := by positivity
    simp only [rhM, hne, ite_false]
    rw [mul_pow, hs2]
    ring

/-! ## 8. Constants in lines 141 to 230 -/

theorem gradient_sum_sq_nonvacuous :
    (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 * 1 / (2 * 1) ∧
      (1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2 = 1 ^ 2 * 1 ^ 2 / (2 * 1 ^ 2) := by
  norm_num

theorem moreover_const_nonvacuous :
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ^ 2 / 2 ∧ 2 / (π * 1 ^ 2) = 1 / (π * (1 / 2)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have := Real.pi_pos
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `thm:U`, "Moreover" (main.tex 146): `1/(πa) ≥ 2/(πd²)` whenever `0 < a ≤ d²/2` (the Bernstein
bound `a ≤ a*(S) = d²/2`, main.tex 223). -/
theorem moreover_const {a d : ℝ} (ha : 0 < a) (had : a ≤ d ^ 2 / 2) :
    2 / (π * d ^ 2) ≤ 1 / (π * a) := by
  have hd : 0 < d ^ 2 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

/-- `thm:rangeD` (main.tex 181): the two ends differ by the factor `31π/96`, and
`1.0144 < 31π/96 < 1.0145` (printed `≈ 1.0145`); also `2/(πd²) < 31/(48d²)`. -/
theorem rangeD_ratio {d : ℝ} (hd : 0 < d) :
    (31 / (48 * d ^ 2)) / (2 / (π * d ^ 2)) = 31 * π / 96 ∧
      1.0144 < 31 * π / 96 ∧ 31 * π / 96 < 1.0145 ∧ 2 / (π * d ^ 2) < 31 / (48 * d ^ 2) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  refine ⟨by field_simp; ring, by linarith, by linarith, ?_⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg d, mul_pos hd hd]

/-- `thm:larged`(a) at `m = 1` with `J₁ = 31π/96` (`prop:J`) is the bound `31/(48d²)` of
`thm:rangeD` (main.tex 205 and 211). -/
theorem larged_m1 (d : ℝ) : 2 * (31 * π / 96) / (π * (d - 1 + 1) ^ 2) = 31 / (48 * d ^ 2) := by
  have := Real.pi_pos.ne'
  rw [sub_add_cancel]
  rcases eq_or_ne d 0 with h | h
  · subst h; simp
  · field_simp; ring

/-- main.tex 211: with the numerical value `J₂ = 1.003393`, the bound (a) with `m = 2`,
`2J₂/(π(d-1)²)`, is below `31/(48d²)` exactly for the integers `d ≥ 183` (among `d ≥ 2`). -/
theorem larged_m2_threshold (d : ℕ) (hd : 2 ≤ d) :
    2 * 1.003393 / (π * ((d : ℝ) - 1) ^ 2) < 31 / (48 * (d : ℝ) ^ 2) ↔ 183 ≤ d := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (0 : ℝ) < ((d : ℝ) - 1) ^ 2 := by nlinarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have hle : (d : ℝ) ≤ 182 := by exact_mod_cast Nat.lt_succ_iff.mp hlt
    nlinarith [mul_nonneg (sub_nonneg.2 hdR) (sub_nonneg.2 hle),
      mul_nonneg (sub_nonneg.2 hp2.le) (sq_nonneg ((d : ℝ) - 1))]
  · intro h
    have hge : (183 : ℝ) ≤ d := by exact_mod_cast h
    nlinarith [mul_nonneg (sub_nonneg.2 hge) (sub_nonneg.2 hge), sub_nonneg.2 hge,
      mul_nonneg (sub_nonneg.2 hp1.le) (sq_nonneg ((d : ℝ) - 1))]

/-! ## 9. `thm:larged`(c) from (a), (b) and the lower bound (main.tex 205 to 207) -/

/-- `thm:larged`(c): `d²κ⁺_d → 2/π` and `d²κ⁻_d → 2/π`. Parents: `thm:U`
(`κ⁻_d ≥ 2/(πd²)`), `κ⁻_d ≤ κ⁺_d`, `thm:larged`(a) (`κ⁺_d ≤ 2J_m/(π(d-m+1)²)` for `1 ≤ m ≤ d`)
and `J_m → 1` from (b). The numbers `κ±_d` are taken real (they are finite by these bounds). -/
theorem larged_c (κm κp J : ℕ → ℝ)
    (hU : ∀ d : ℕ, 1 ≤ d → 2 / (π * (d : ℝ) ^ 2) ≤ κm d)
    (hmp : ∀ d : ℕ, 1 ≤ d → κm d ≤ κp d)
    (ha : ∀ m d : ℕ, 1 ≤ m → m ≤ d → κp d ≤ 2 * J m / (π * ((d : ℝ) - m + 1) ^ 2))
    (hJ : Tendsto J atTop (𝓝 1)) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * κp d) atTop (𝓝 (2 / π)) ∧
      Tendsto (fun d : ℕ => (d : ℝ) ^ 2 * κm d) atTop (𝓝 (2 / π)) := by
  have hpi := Real.pi_pos
  -- lower bound: `2/π ≤ d²κ⁻_d ≤ d²κ⁺_d` for `d ≥ 1`
  have hlowm : ∀ d : ℕ, 1 ≤ d → 2 / π ≤ (d : ℝ) ^ 2 * κm d := by
    intro d hd
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have h := mul_le_mul_of_nonneg_left (hU d hd) (sq_nonneg (d : ℝ))
    have : (d : ℝ) ^ 2 * (2 / (π * (d : ℝ) ^ 2)) = 2 / π := by
      field_simp
    linarith
  have hmp' : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ^ 2 * κm d ≤ (d : ℝ) ^ 2 * κp d := fun d hd =>
    mul_le_mul_of_nonneg_left (hmp d hd) (sq_nonneg _)
  -- upper bound: for each `b' > 2/π`, eventually `d²κ⁺_d < b'`
  have hupp : ∀ b' > 2 / π, ∀ᶠ d : ℕ in atTop, (d : ℝ) ^ 2 * κp d < b' := by
    intro b' hb'
    have hJc : Tendsto (fun m => 2 / π * J m) atTop (𝓝 (2 / π * 1)) := hJ.const_mul _
    rw [mul_one] at hJc
    obtain ⟨m, hm⟩ :=
      ((hJc.eventually (gt_mem_nhds hb')).and (eventually_ge_atTop 1)).exists
    have hm1 : 1 ≤ m := hm.2
    have hm2 : 2 / π * J m < b' := hm.1
    have hratio : Tendsto (fun d : ℕ => ((d : ℝ) / ((d : ℝ) - m + 1)) ^ 2) atTop (𝓝 1) := by
      have h0 : Tendsto (fun d : ℕ => ((m : ℝ) - 1) / (d : ℝ)) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h1 : Tendsto (fun d : ℕ => 1 - ((m : ℝ) - 1) / (d : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h2 : Tendsto (fun d : ℕ => ((d : ℝ) - m + 1) / (d : ℝ)) atTop (𝓝 1) := by
        refine h1.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with d hd
        have : (d : ℝ) ≠ 0 := by positivity
        field_simp
        ring
      have h3 := (h2.inv₀ one_ne_zero).pow 2
      simp only [inv_div, inv_one, one_pow] at h3
      exact h3
    have hF : Tendsto (fun d : ℕ => 2 / π * J m * ((d : ℝ) / ((d : ℝ) - m + 1)) ^ 2) atTop
        (𝓝 (2 / π * J m)) := by
      simpa using hratio.const_mul (2 / π * J m)
    filter_upwards [hF.eventually (gt_mem_nhds hm2), eventually_ge_atTop m] with d hd hdm
    have hdmR : (m : ℝ) ≤ d := by exact_mod_cast hdm
    have hpos : (0 : ℝ) < (d : ℝ) - m + 1 := by linarith
    have hle := mul_le_mul_of_nonneg_left (ha m d hm1 hdm) (sq_nonneg (d : ℝ))
    have heq : (d : ℝ) ^ 2 * (2 * J m / (π * ((d : ℝ) - m + 1) ^ 2)) =
        2 / π * J m * ((d : ℝ) / ((d : ℝ) - m + 1)) ^ 2 := by
      field_simp
    linarith
  constructor
  · refine tendsto_order.2 ⟨fun a' ha' => ?_, hupp⟩
    filter_upwards [eventually_ge_atTop 1] with d hd
    linarith [hlowm d hd, hmp' d hd]
  · refine tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with d hd
      linarith [hlowm d hd]
    · filter_upwards [hupp b' hb', eventually_ge_atTop 1] with d h hd
      linarith [hmp' d hd]

/-- Non-vacuity for `larged_c`: `κ⁻_d = κ⁺_d = 2/(πd²)` (`2/π` at `d = 0`), `J_m = 1`. -/
theorem larged_c_nonvacuous :
    let κ : ℕ → ℝ := fun d => 2 / (π * (d : ℝ) ^ 2)
    (∀ d : ℕ, 1 ≤ d → 2 / (π * (d : ℝ) ^ 2) ≤ κ d) ∧ (∀ d : ℕ, 1 ≤ d → κ d ≤ κ d) ∧
      (∀ m d : ℕ, 1 ≤ m → m ≤ d → κ d ≤ 2 * (fun _ => (1 : ℝ)) m / (π * ((d : ℝ) - m + 1) ^ 2)) ∧
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := by
  intro κ
  refine ⟨fun d _ => le_rfl, fun d _ => le_rfl, fun m d hm hmd => ?_, tendsto_const_nhds⟩
  have hpi := Real.pi_pos
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmdR : (m : ℝ) ≤ d := by exact_mod_cast hmd
  have hpos : (0 : ℝ) < (d : ℝ) - m + 1 := by linarith
  simp only [κ]
  rw [mul_one, div_le_div_iff₀ (by have : (0 : ℝ) < d := by linarith
                                   positivity) (by positivity)]
  have : ((d : ℝ) - m + 1) ^ 2 ≤ (d : ℝ) ^ 2 := by
    apply pow_le_pow_left₀ hpos.le; linarith
  nlinarith

end Qgeo.Corollaries

#print axioms Qgeo.Corollaries.gradient_sum_sq
#print axioms Qgeo.Corollaries.gradient_hence
#print axioms Qgeo.Corollaries.corR2
#print axioms Qgeo.Corollaries.logbound_hence
#print axioms Qgeo.Corollaries.logbound_hence_of_lambdapi
#print axioms Qgeo.Corollaries.corThree_log
#print axioms Qgeo.Corollaries.logbound_needs_range
#print axioms Qgeo.Corollaries.corR3
#print axioms Qgeo.Corollaries.corR3_seq
#print axioms Qgeo.Corollaries.corS1
#print axioms Qgeo.Corollaries.corS1_liminf
#print axioms Qgeo.Corollaries.corThree
#print axioms Qgeo.Corollaries.lower_of_seq
#print axioms Qgeo.Corollaries.upper_of_family
#print axioms Qgeo.Corollaries.thmK_consequence
#print axioms Qgeo.Corollaries.thmU_consequence
#print axioms Qgeo.Corollaries.sandwich_of_asymp
#print axioms Qgeo.Corollaries.thmK_consequence_asymp
#print axioms Qgeo.Corollaries.gradient_hence_nonvacuous
#print axioms Qgeo.Corollaries.gradient_sum_sq_nonvacuous
#print axioms Qgeo.Corollaries.moreover_const_nonvacuous
#print axioms Qgeo.Corollaries.moreover_const
#print axioms Qgeo.Corollaries.rangeD_ratio
#print axioms Qgeo.Corollaries.larged_m1
#print axioms Qgeo.Corollaries.larged_m2_threshold
#print axioms Qgeo.Corollaries.larged_c
#print axioms Qgeo.Corollaries.corR2_nonvacuous
#print axioms Qgeo.Corollaries.logbound_nonvacuous
#print axioms Qgeo.Corollaries.corR3_nonvacuous
#print axioms Qgeo.Corollaries.corS1_nonvacuous
#print axioms Qgeo.Corollaries.corThree_nonvacuous
#print axioms Qgeo.Corollaries.thmK_nonvacuous
#print axioms Qgeo.Corollaries.larged_c_nonvacuous
