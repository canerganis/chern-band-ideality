import Qgeo.SymMain

/-!
# `J(q_b, p⁽⁰⁾)` for every `b`, and why `reduced_bound` needs its hypothesis at `A = 0`

`p⁽⁰⁾ = p_0 = 1 - cos k_x cos k_y`. Where `p⁽⁰⁾ ≠ 0` the density is
`|∂_z(q_b/p⁽⁰⁾)|² = G(0, b, X, Y)/(1 - XY)⁴` (`X = cos k_x`, `Y = cos k_y`, from `Qgeo.Jdens_eq`).
For fixed `k_x` with `X ≠ 0` this is a combination of `1/(1 - XY)^m`, `m = 1, …, 4`, and a constant,
with coefficients rational in `X²`. `Qgeo.intInv` gives the `k_y` integral:
`π((1 - 2b + 2b²)|sin k_x| + 2b²)/(4(1 + |sin k_x|)²)`. With
`∫₀^π dx/(1 + sin x) = 2` and `∫₀^π dx/(1 + sin x)² = 4/3` this gives
`J(q_b, p⁽⁰⁾) = π(1/3 - 2b/3 + 2b²)`.

* `J_qb_A0`: the value, for every real `b` (at `b = 1/2` it is `J_A0`, see `J_qb_A0_half`).
* `scaled_A0`: `(p̄/π) J(q_b, p⁽⁰⁾) = 2/3 - 4b/3 + 4b²`.
* `value_one_sixth`, `not_forall_bound_A0`: at `b = 1/6` the product is `5/9 < 31/48`, so the
  conclusion of `reduced_bound` fails at `A = 0` for some `q̃ ∈ 𝒬`; its hypothesis `h0` is needed.
* `inf_qb_A0`: `5/9` is the minimum over the family `q_b`, attained at `b = 1/6`.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-- The density at `A = 0` for general `b`. -/
def Eb (b : ℝ) (k : ℝ × ℝ) : ℝ :=
  Qgeo.Gf 0 b (Real.cos k.1) (Real.cos k.2) / (1 - Real.cos k.1 * Real.cos k.2) ^ 4

/-- `1/(1 - X cos y)^m`. -/
def Rf (X : ℝ) (m : ℕ) (y : ℝ) : ℝ := 1 / (1 - X * Real.cos y) ^ m

/-- The partial fraction coefficients, as functions of `T = X²`. -/
def cf0 (b T : ℝ) : ℝ := (T - 1) ^ 4 * (2 * b - 1) / (4 * T ^ 2)
def cf1 (b T : ℝ) : ℝ := (T - 1) ^ 3 * (2 * b - 1) / T ^ 2
def cf2 (b T : ℝ) : ℝ := (T - 1) ^ 2 * (T * b ^ 2 - 2 * T * b + T + 12 * b - 6) / (4 * T ^ 2)
def cf3 (b T : ℝ) : ℝ := (T - 1) * (T * b ^ 2 - 2 * T * b + T + 4 * b - 2) / (2 * T ^ 2)
def cf4 (b T : ℝ) : ℝ := (T * b ^ 2 - 2 * T * b + T + 2 * b - 1) / (4 * T ^ 2)

theorem continuous_Gf0 (b : ℝ) :
    Continuous fun k : ℝ × ℝ => Qgeo.Gf 0 b (Real.cos k.1) (Real.cos k.2) := by
  unfold Qgeo.Gf Qgeo.reNf Qgeo.pXY; fun_prop

theorem measurable_Eb (b : ℝ) : Measurable (Eb b) := by
  unfold Eb
  exact (continuous_Gf0 b).measurable.div
    (by fun_prop : Continuous fun k : ℝ × ℝ => (1 - Real.cos k.1 * Real.cos k.2) ^ 4).measurable

theorem Gf0_nonneg (b x y : ℝ) : 0 ≤ Qgeo.Gf 0 b (Real.cos x) (Real.cos y) := by
  unfold Qgeo.Gf
  have h1 : 0 ≤ 1 - Real.cos x ^ 2 := by nlinarith [Real.cos_sq_le_one x]
  have h2 : 0 ≤ 1 - Real.cos y ^ 2 := by nlinarith [Real.cos_sq_le_one y]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg h1 h2) (sq_nonneg _))

theorem Eb_nonneg (b : ℝ) (k : ℝ × ℝ) : 0 ≤ Eb b k := by
  unfold Eb
  have h := pA0_nonneg k.1 k.2
  rw [pA0_eq] at h
  exact div_nonneg (Gf0_nonneg b k.1 k.2) (pow_nonneg h 4)

theorem dens_b {b x y : ℝ} (hp : pA 0 x y ≠ 0) :
    ‖dz (fun x y => qb b x y / (pA 0 x y : ℂ)) x y‖ ^ 2 = Eb b (x, y) := by
  have h := Qgeo.Jdens_eq 0 b x y hp
  unfold Qgeo.Jdens at h
  change ‖dz (fun x y => qb b x y / (pA 0 x y : ℂ)) x y‖ ^ 2 = _ at h
  rw [h]
  have : Qgeo.pXY 0 (Real.cos x) (Real.cos y) = 1 - Real.cos x * Real.cos y := by
    unfold Qgeo.pXY; ring
  rw [this]
  rfl

/-! ## The `k_y` integral -/

theorem integral_comb {f4 f3 f2 f1 : ℝ → ℝ} (h4 : Continuous f4) (h3 : Continuous f3)
    (h2 : Continuous f2) (h1 : Continuous f1) (c0 c1 c2 c3 c4 : ℝ) :
    ∫ y in (-π)..π, ((((c0 * f4 y + c1 * f3 y) + c2 * f2 y) + c3 * f1 y) + c4) =
      c0 * (∫ y in (-π)..π, f4 y) + c1 * (∫ y in (-π)..π, f3 y)
        + c2 * (∫ y in (-π)..π, f2 y) + c3 * (∫ y in (-π)..π, f1 y) + c4 * (2 * π) := by
  rw [intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  · simp only [smul_eq_mul]; ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem inner_b (b : ℝ) {x : ℝ} (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    ∫ y in (-π)..π, Eb b (x, y) =
      π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2) / (4 * (1 + |Real.sin x|) ^ 2) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = Real.cos x := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S, S = |Real.sin x| := ⟨_, rfl⟩
  rw [← hSdef]
  have hX0 : X ≠ 0 := by rw [hXdef]; exact hc
  have hS0 : 0 < S := by rw [hSdef]; exact abs_pos.2 hs
  have hS : S ^ 2 = 1 ^ 2 - X ^ 2 := by rw [hSdef, hXdef, sq_abs, Real.sin_sq]; ring
  have hab : |X| < 1 := by
    rw [abs_lt]
    have h1 : X ^ 2 < 1 := by nlinarith
    constructor <;> nlinarith
  have hw : ∀ y, 0 < 1 - X * Real.cos y := fun y => Qgeo.w_pos hab y
  obtain ⟨-, i1⟩ := Qgeo.intInv hab hS0 hS 1 le_rfl (by norm_num)
  obtain ⟨-, i2⟩ := Qgeo.intInv hab hS0 hS 2 (by norm_num) (by norm_num)
  obtain ⟨-, i3⟩ := Qgeo.intInv hab hS0 hS 3 (by norm_num) (by norm_num)
  obtain ⟨-, i4⟩ := Qgeo.intInv hab hS0 hS 4 (by norm_num) (by norm_num)
  have hRc : ∀ m : ℕ, Continuous (Rf X m) := fun m => by
    show Continuous fun y => 1 / (1 - X * Real.cos y) ^ m
    have hd : Continuous fun y => (1 - X * Real.cos y) ^ m := by fun_prop
    exact continuous_const.div hd fun y => pow_ne_zero _ (hw y).ne'
  have hfun : (fun y => Eb b (x, y)) = fun y =>
      (((cf0 b (X ^ 2) * Rf X 4 y + cf1 b (X ^ 2) * Rf X 3 y) + cf2 b (X ^ 2) * Rf X 2 y)
        + cf3 b (X ^ 2) * Rf X 1 y) + cf4 b (X ^ 2) := by
    funext y
    have := (hw y).ne'
    simp only [Eb, Rf, ← hXdef, cf0, cf1, cf2, cf3, cf4]
    unfold Qgeo.Gf Qgeo.reNf Qgeo.pXY
    field_simp
    ring
  rw [hfun, integral_comb (hRc 4) (hRc 3) (hRc 2) (hRc 1)]
  have e : ∀ m : ℕ, ∫ y in (-π)..π, Rf X m y = ∫ y in (-π)..π, 1 / (1 - X * Real.cos y) ^ m :=
    fun m => rfl
  rw [e, e, e, e, i1, i2, i3, i4]
  have hX2' : X ^ 2 = 1 - S ^ 2 := by linarith
  simp only [Qgeo.Mp]
  rw [hX2']
  have hS1 : 1 - S ^ 2 ≠ 0 := by rw [← hX2']; positivity
  have h1S : 1 + S ≠ 0 := by positivity
  have hS0' : S ≠ 0 := hS0.ne'
  simp only [cf0, cf1, cf2, cf3, cf4, one_pow, sub_sub_cancel]
  field_simp
  ring

/-! ## The `k_x` integral -/

theorem int_one_sin_sq : ∫ x in (0 : ℝ)..π, 1 / (1 + |Real.sin x|) ^ 2 = 4 / 3 := by
  have hcongr : Set.EqOn (fun x => 1 / (1 + |Real.sin x|) ^ 2) (fun x => 1 / (1 + Real.sin x) ^ 2)
      (Set.uIcc 0 π) := by
    intro x hx
    rw [Set.uIcc_of_le pi_pos.le] at hx
    simp only [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
  rw [intervalIntegral.integral_congr hcongr]
  have hpos : ∀ x ∈ Set.uIcc 0 π, 0 < 1 + Real.sin x := by
    intro x hx
    rw [Set.uIcc_of_le pi_pos.le] at hx
    linarith [Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2]
  have hderiv : ∀ x ∈ Set.uIcc 0 π,
      HasDerivAt (fun x => -Real.cos x * (2 + Real.sin x) / (3 * (1 + Real.sin x) ^ 2))
        (1 / (1 + Real.sin x) ^ 2) x := by
    intro x hx
    have h0 := (hpos x hx).ne'
    have hn : HasDerivAt (fun y => -Real.cos y * (2 + Real.sin y))
        (-(-Real.sin x) * (2 + Real.sin x) + -Real.cos x * Real.cos x) x :=
      (Real.hasDerivAt_cos x).neg.mul ((Real.hasDerivAt_sin x).const_add 2)
    have hd : HasDerivAt (fun y => 3 * (1 + Real.sin y) ^ 2)
        (3 * ((2 : ℕ) * (1 + Real.sin x) ^ (2 - 1) * Real.cos x)) x :=
      (((Real.hasDerivAt_sin x).const_add 1).pow 2).const_mul 3
    have h := hn.div hd (by positivity)
    convert h using 1
    have hc2 : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := Real.cos_sq' x
    field_simp
    ring_nf
    simp only [hc2]
    ring
  have hden : ContinuousOn (fun x => (1 + Real.sin x) ^ 2) (Set.uIcc 0 π) :=
    ((continuous_const.add Real.continuous_sin).pow 2).continuousOn
  have hint : IntervalIntegrable (fun x => 1 / (1 + Real.sin x) ^ 2) volume 0 π :=
    (continuousOn_const.div hden fun x hx => pow_ne_zero 2 (hpos x hx).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  norm_num

theorem int_sym {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ x, f (-x) = f x) :
    ∫ x in (-π)..π, f x = 2 * ∫ x in (0 : ℝ)..π, f x := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hf.intervalIntegrable _ _)
    (hf.intervalIntegrable _ _)]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
  simp only [he, neg_zero] at h
  rw [← h]
  ring

theorem outer_b (b : ℝ) :
    ∫ x in (-π)..π,
        π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2) / (4 * (1 + |Real.sin x|) ^ 2)
      = π * (1 / 3 - 2 * b / 3 + 2 * b ^ 2) := by
  have hd1 : Continuous fun x => 1 + |Real.sin x| := by fun_prop
  have hd2 : Continuous fun x => (1 + |Real.sin x|) ^ 2 := by fun_prop
  have hc1 : Continuous fun x => 1 / (1 + |Real.sin x|) :=
    continuous_const.div hd1 fun x => (by positivity : (0 : ℝ) < 1 + |Real.sin x|).ne'
  have hc2 : Continuous fun x => 1 / (1 + |Real.sin x|) ^ 2 :=
    continuous_const.div hd2 fun x => (by positivity : (0 : ℝ) < (1 + |Real.sin x|) ^ 2).ne'
  have hfun : (fun x =>
      π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2) / (4 * (1 + |Real.sin x|) ^ 2))
      = fun x => π * (1 - 2 * b + 2 * b ^ 2) / 4 * (1 / (1 + |Real.sin x|))
          + π * (2 * b - 1) / 4 * (1 / (1 + |Real.sin x|) ^ 2) := by
    funext x
    have : (0 : ℝ) < 1 + |Real.sin x| := by positivity
    field_simp
    ring
  have s1 := int_sym hc1 (fun x => by simp only [Real.sin_neg, abs_neg])
  have s2 := int_sym hc2 (fun x => by simp only [Real.sin_neg, abs_neg])
  rw [int_one_sin] at s1
  rw [int_one_sin_sq] at s2
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, s1, s2]
  · ring
  · exact (continuous_const.mul hc1).intervalIntegrable _ _
  · exact (continuous_const.mul hc2).intervalIntegrable _ _

/-! ## The value -/

/-- **`J(q_b, p⁽⁰⁾) = π(1/3 - 2b/3 + 2b²)`** for every real `b`. -/
theorem J_qb_A0 (b : ℝ) :
    J (qb b) (pA 0) = ENNReal.ofReal (π * (1 / 3 - 2 * b / 3 + 2 * b ^ 2)) := by
  unfold J
  have hB : MeasurableSet {k : ℝ × ℝ | 0 < pA 0 k.1 k.2} := by
    have hcont : Continuous fun k : ℝ × ℝ => pA 0 k.1 k.2 := by unfold pA; fun_prop
    exact measurableSet_lt measurable_const hcont.measurable
  have hsq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  have step1 : ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2},
      ENNReal.ofReal (‖dz (fun x y => qb b x y / (pA 0 x y : ℂ)) k.1 k.2‖ ^ 2)
      = ∫⁻ k in square, ENNReal.ofReal (Eb b k) := by
    rw [← lintegral_inter_add_sdiff (fun k => ENNReal.ofReal (Eb b k)) square hB]
    have e1 : ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2},
        ENNReal.ofReal (‖dz (fun x y => qb b x y / (pA 0 x y : ℂ)) k.1 k.2‖ ^ 2)
        = ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2}, ENNReal.ofReal (Eb b k) :=
      setLIntegral_congr_fun (hsq.inter hB) fun k hk => by
        rw [dens_b (ne_of_gt hk.2)]
    have e2 : ∫⁻ k in square \ {k | 0 < pA 0 k.1 k.2}, ENNReal.ofReal (Eb b k) = 0 := by
      rw [setLIntegral_congr_fun (hsq.diff hB) (g := fun _ => 0) ?_, lintegral_zero]
      intro k hk
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hk
      have h0 : pA 0 k.1 k.2 = 0 := le_antisymm hk.2 (pA0_nonneg _ _)
      rw [pA0_eq] at h0
      simp [Eb, h0]
    rw [e1, e2, add_zero]
  rw [step1]
  have hprod : (volume.restrict square : Measure (ℝ × ℝ))
      = (volume.restrict (Set.Icc (-π) π)).prod (volume.restrict (Set.Icc (-π) π)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  rw [hprod, lintegral_prod _ ((measurable_Eb b).ennreal_ofReal.aemeasurable)]
  have hq : 0 ≤ 1 - 2 * b + 2 * b ^ 2 := by nlinarith [sq_nonneg (1 - b), sq_nonneg b]
  have hinner : ∀ᵐ x ∂(volume.restrict (Set.Icc (-π) π)),
      ∫⁻ y in Set.Icc (-π) π, ENNReal.ofReal (Eb b (x, y))
        = ENNReal.ofReal (π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2)
            / (4 * (1 + |Real.sin x|) ^ 2)) := by
    have hae : ∀ᵐ x ∂(volume : Measure ℝ),
        x ∉ ({x : ℝ | Real.sin x = 0} ∪ {x | Real.cos x = 0}) :=
      measure_eq_zero_iff_ae_notMem.mp null_bad
    refine ae_restrict_of_ae (hae.mono fun x hx => ?_)
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hx
    have hw : ∀ y, 0 < 1 - Real.cos x * Real.cos y := by
      have hab : |Real.cos x| < 1 := by
        rw [abs_lt]
        have : Real.cos x ^ 2 < 1 := by
          have := Real.sin_sq_add_cos_sq x
          have : 0 < Real.sin x ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx.1))
          linarith
        constructor <;> nlinarith
      exact fun y => Qgeo.w_pos hab y
    have hcont : Continuous fun y => Eb b (x, y) := by
      show Continuous fun y =>
        Qgeo.Gf 0 b (Real.cos x) (Real.cos y) / (1 - Real.cos x * Real.cos y) ^ 4
      have h1 : Continuous fun y : ℝ => Qgeo.Gf 0 b (Real.cos x) (Real.cos y) := by
        unfold Qgeo.Gf Qgeo.reNf Qgeo.pXY; fun_prop
      exact h1.div (by fun_prop) fun y => pow_ne_zero _ (hw y).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (ae_of_all _ fun y => Eb_nonneg b (x, y))]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      inner_b b hx.1 hx.2]
  rw [lintegral_congr_ae hinner]
  have hc : Continuous fun x =>
      π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2) / (4 * (1 + |Real.sin x|) ^ 2) := by
    have hn : Continuous fun x =>
        π * ((1 - 2 * b + 2 * b ^ 2) * |Real.sin x| + 2 * b ^ 2) := by fun_prop
    have hd : Continuous fun x => 4 * (1 + |Real.sin x|) ^ 2 := by fun_prop
    exact hn.div hd fun x => (by positivity : (0 : ℝ) < 4 * (1 + |Real.sin x|) ^ 2).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (ae_of_all _ fun x => div_nonneg (mul_nonneg pi_pos.le
      (add_nonneg (mul_nonneg hq (abs_nonneg _)) (by positivity))) (by positivity))]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    outer_b]

/-- Consistency with `J_A0`: at `b = 1/2` the formula gives `π/2`. -/
theorem J_qb_A0_half : J (qb (1 / 2)) (pA 0) = ENNReal.ofReal (π / 2) := by
  rw [J_qb_A0]
  congr 1
  ring

/-- `(p̄/π) J(q_b, p⁽⁰⁾) = 2/3 - 4b/3 + 4b²`. -/
theorem scaled_A0 (b : ℝ) :
    ENNReal.ofReal (pbar (pA 0) / π) * J (qb b) (pA 0)
      = ENNReal.ofReal (2 / 3 - 4 * b / 3 + 4 * b ^ 2) := by
  rw [J_qb_A0, pbar_pA, show max (2 : ℝ) (4 * 0) = 2 by norm_num,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have := pi_pos.ne'
  field_simp
  ring

/-- **The counterexample**: `(p̄/π) J(q_{1/6}, p⁽⁰⁾) = 5/9`. -/
theorem value_one_sixth :
    ENNReal.ofReal (pbar (pA 0) / π) * J (qb (1 / 6)) (pA 0) = ENNReal.ofReal (5 / 9) := by
  rw [scaled_A0]
  congr 1
  norm_num

/-- **The hypothesis `h0` of `reduced_bound` cannot be dropped**: at `A = 0` the bound `31/48`
fails for `q_{1/6} ∈ 𝒬`. -/
theorem not_forall_bound_A0 :
    ¬ ∀ q ∈ Q, ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pA 0) / π) * J q (pA 0) := by
  intro h
  have h1 := h (qb (1 / 6)) (qb_mem_Q _)
  rw [value_one_sixth] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
  norm_num at h2

/-- **The minimum over the family `q_b`** at `A = 0` is `5/9`, attained at `b = 1/6`. -/
theorem inf_qb_A0 (b : ℝ) :
    ENNReal.ofReal (5 / 9) ≤ ENNReal.ofReal (pbar (pA 0) / π) * J (qb b) (pA 0) := by
  rw [scaled_A0]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (b - 1 / 6)]

#print axioms J_qb_A0
#print axioms value_one_sixth
#print axioms not_forall_bound_A0
#print axioms inf_qb_A0

end Qgeo.Sym
