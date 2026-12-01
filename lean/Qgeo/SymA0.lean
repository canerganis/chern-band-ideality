import Qgeo.SymPos

/-!
# `A = 0`: the value `J(q_{1/2}, p⁽⁰⁾) = π/2` (Lemma `appK:A0`, Step 4) and the bound `≥ 1`

`p⁽⁰⁾ = p_0 = 1 - cos k_x cos k_y`. Where `p⁽⁰⁾ ≠ 0`,
`|∂_z(q_{1/2}/p⁽⁰⁾)|² = (cos k_x - cos k_y)²/(16 (1 - cos k_x cos k_y)²)`
(from `Qgeo.Jdens_eq` and the polynomial identity `16 G = (X - Y)² (1 - XY)²` at `A = 0`, `b = 1/2`).
This is bounded by `1/16`. The `k_y` integral is `2π/(16(1 + |sin k_x|))` (from `Qgeo.intInv`,
`α = 1`, `β = cos k_x`), and `∫_{-π}^{π} dk_x/(1 + |sin k_x|) = 4` (antiderivative
`-cos x/(1 + sin x)` on `[0, π]`). So `J = π/2`. No polar coordinates and no improper integral, as
in the paper's Step 4.

`bound_A0`: with the conclusion of Steps 1 and 2 of Lemma `appK:A0` as a hypothesis
(`∇q̃(π, π) = 0`, which those steps derive from the sequence of maps and which is not formalized
here), `(p̄/π) J(q̃, p⁽⁰⁾) ≥ 1`. Step 3 is replaced by the symmetry average of `SymAvg.lean`.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-- The density at `A = 0`, `b = 1/2`. -/
def E0 (k : ℝ × ℝ) : ℝ :=
  (Real.cos k.1 - Real.cos k.2) ^ 2 / (16 * (1 - Real.cos k.1 * Real.cos k.2) ^ 2)

theorem measurable_E0 : Measurable E0 := by
  unfold E0
  exact (by fun_prop : Continuous fun k : ℝ × ℝ => (Real.cos k.1 - Real.cos k.2) ^ 2).measurable.div
    (by fun_prop : Continuous fun k : ℝ × ℝ =>
      16 * (1 - Real.cos k.1 * Real.cos k.2) ^ 2).measurable

theorem Gf_A0 (X Y : ℝ) : Qgeo.Gf 0 (1 / 2) X Y = (X - Y) ^ 2 * (1 - X * Y) ^ 2 / 16 := by
  unfold Qgeo.Gf Qgeo.reNf Qgeo.pXY; ring

theorem pA0_eq (x y : ℝ) : pA 0 x y = 1 - Real.cos x * Real.cos y := by
  unfold pA; ring

theorem dens_A0 {x y : ℝ} (hp : pA 0 x y ≠ 0) :
    ‖dz (fun x y => qb (1 / 2) x y / (pA 0 x y : ℂ)) x y‖ ^ 2 = E0 (x, y) := by
  have h := Qgeo.Jdens_eq 0 (1 / 2) x y hp
  unfold Qgeo.Jdens at h
  change ‖dz (fun x y => qb (1 / 2) x y / (pA 0 x y : ℂ)) x y‖ ^ 2 = _ at h
  rw [h, Gf_A0]
  have hw : 1 - Real.cos x * Real.cos y ≠ 0 := by rwa [← pA0_eq]
  have : Qgeo.pXY 0 (Real.cos x) (Real.cos y) = 1 - Real.cos x * Real.cos y := by
    unfold Qgeo.pXY; ring
  rw [this]
  unfold E0
  field_simp

/-! ## The `k_y` integral -/

theorem inner_A0 {x : ℝ} (hs : Real.sin x ≠ 0) (hc : Real.cos x ≠ 0) :
    ∫ y in (-π)..π, E0 (x, y) = π / (8 * (1 + |Real.sin x|)) := by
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
  have hfun : (fun y => E0 (x, y)) = fun y =>
      ((1 - X ^ 2) ^ 2 / (16 * X ^ 2) * (1 / (1 - X * Real.cos y) ^ 2)
        + -(2 * (1 - X ^ 2)) / (16 * X ^ 2) * (1 / (1 - X * Real.cos y) ^ 1))
        + 1 / (16 * X ^ 2) := by
    funext y
    have := (hw y).ne'
    simp only [E0, ← hXdef]
    field_simp
    ring
  have hd2 : Continuous fun y => (1 - X * Real.cos y) ^ 2 := by fun_prop
  have hd1 : Continuous fun y => (1 - X * Real.cos y) ^ 1 := by fun_prop
  have hc2 : Continuous fun y => 1 / (1 - X * Real.cos y) ^ 2 := by
    apply Continuous.div continuous_const hd2
    intro y; exact pow_ne_zero 2 (hw y).ne'
  have hc1 : Continuous fun y => 1 / (1 - X * Real.cos y) ^ 1 := by
    apply Continuous.div continuous_const hd1
    intro y; exact pow_ne_zero 1 (hw y).ne'
  rw [hfun, intervalIntegral.integral_add, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, i1, i2,
    intervalIntegral.integral_const]
  · have hX2' : X ^ 2 = 1 - S ^ 2 := by linarith
    have hS1 : 1 - S ^ 2 ≠ 0 := by rw [← hX2']; positivity
    have h1S : 1 + S ≠ 0 := by positivity
    simp only [Qgeo.Mp, smul_eq_mul, show (1 : ℝ) ^ 2 = 1 by norm_num, hX2', sub_sub_cancel]
    field_simp
    ring
  · exact (continuous_const.mul hc2).intervalIntegrable _ _
  · exact (continuous_const.mul hc1).intervalIntegrable _ _
  · exact ((continuous_const.mul hc2).add (continuous_const.mul hc1)).intervalIntegrable _ _
  · exact continuous_const.intervalIntegrable _ _

/-! ## The `k_x` integral -/

theorem int_one_sin : ∫ x in (0 : ℝ)..π, 1 / (1 + |Real.sin x|) = 2 := by
  have hcongr : Set.EqOn (fun x => 1 / (1 + |Real.sin x|)) (fun x => 1 / (1 + Real.sin x))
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
      HasDerivAt (fun x => -Real.cos x / (1 + Real.sin x)) (1 / (1 + Real.sin x)) x := by
    intro x hx
    have h0 := (hpos x hx).ne'
    have hc : HasDerivAt (fun y => -Real.cos y) (-(-Real.sin x)) x := (Real.hasDerivAt_cos x).neg
    have h := hc.div ((Real.hasDerivAt_sin x).const_add 1) h0
    convert h using 1
    field_simp
    linear_combination (-1 : ℝ) * Real.sin_sq_add_cos_sq x
  have hden : ContinuousOn (fun x => 1 + Real.sin x) (Set.uIcc 0 π) :=
    (continuous_const.add Real.continuous_sin).continuousOn
  have hint : IntervalIntegrable (fun x => 1 / (1 + Real.sin x)) volume 0 π :=
    (continuousOn_const.div hden fun x hx => (hpos x hx).ne').intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  norm_num

theorem outer_A0 : ∫ x in (-π)..π, π / (8 * (1 + |Real.sin x|)) = π / 2 := by
  have hd : Continuous fun x => 1 + |Real.sin x| := by fun_prop
  have hc : Continuous fun x => 1 / (1 + |Real.sin x|) := by
    apply Continuous.div continuous_const hd
    intro x; exact (by positivity : (0 : ℝ) < 1 + |Real.sin x|).ne'
  have hfun : (fun x => π / (8 * (1 + |Real.sin x|))) = fun x => π / 8 * (1 / (1 + |Real.sin x|)) := by
    funext x; field_simp
  rw [hfun, intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  have hneg : ∫ x in (-π)..0, 1 / (1 + |Real.sin x|) = ∫ x in (0 : ℝ)..π, 1 / (1 + |Real.sin x|) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π)
      (fun x => 1 / (1 + |Real.sin x|))
    simp only [Real.sin_neg, abs_neg, neg_zero] at this
    exact this.symm
  rw [hneg, int_one_sin]
  ring

/-! ## The value -/

theorem null_bad : volume ({x : ℝ | Real.sin x = 0} ∪ {x | Real.cos x = 0}) = 0 := by
  apply measure_union_null
  · apply Set.Countable.measure_zero
    refine (Set.countable_range (fun n : ℤ => (n : ℝ) * π)).mono ?_
    intro x hx
    exact (Real.sin_eq_zero_iff.mp hx)
  · apply Set.Countable.measure_zero
    refine (Set.countable_range (fun n : ℤ => (2 * (n : ℝ) + 1) * π / 2)).mono ?_
    intro x hx
    obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.mp hx
    exact ⟨n, hn.symm⟩

theorem pA0_nonneg (x y : ℝ) : 0 ≤ pA 0 x y := by
  rw [pA0_eq]
  have h1 := abs_le.mp (abs_cos_le_one x)
  have h2 := abs_le.mp (abs_cos_le_one y)
  nlinarith [mul_nonneg (sub_nonneg.2 h1.2) (sub_nonneg.2 h2.2),
    mul_nonneg (neg_le_iff_add_nonneg.mp h1.1) (neg_le_iff_add_nonneg.mp h2.1)]

/-- **Lemma `appK:A0`, Step 4**: `J(q_{1/2}, p⁽⁰⁾) = π/2`. -/
theorem J_A0 : J (qb (1 / 2)) (pA 0) = ENNReal.ofReal (π / 2) := by
  unfold J
  have hB : MeasurableSet {k : ℝ × ℝ | 0 < pA 0 k.1 k.2} := by
    have hcont : Continuous fun k : ℝ × ℝ => pA 0 k.1 k.2 := by unfold pA; fun_prop
    exact measurableSet_lt measurable_const hcont.measurable
  have hsq : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
  -- the density is `E0` on `{p⁽⁰⁾ > 0}`, and `E0 = 0` elsewhere on the square
  have step1 : ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2},
      ENNReal.ofReal (‖dz (fun x y => qb (1 / 2) x y / (pA 0 x y : ℂ)) k.1 k.2‖ ^ 2)
      = ∫⁻ k in square, ENNReal.ofReal (E0 k) := by
    rw [← lintegral_inter_add_sdiff (fun k => ENNReal.ofReal (E0 k)) square hB]
    have e1 : ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2},
        ENNReal.ofReal (‖dz (fun x y => qb (1 / 2) x y / (pA 0 x y : ℂ)) k.1 k.2‖ ^ 2)
        = ∫⁻ k in square ∩ {k | 0 < pA 0 k.1 k.2}, ENNReal.ofReal (E0 k) :=
      setLIntegral_congr_fun (hsq.inter hB) fun k hk => by
        rw [dens_A0 (ne_of_gt hk.2)]
    have e2 : ∫⁻ k in square \ {k | 0 < pA 0 k.1 k.2}, ENNReal.ofReal (E0 k) = 0 := by
      rw [setLIntegral_congr_fun (hsq.diff hB) (g := fun _ => 0) ?_, lintegral_zero]
      intro k hk
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_lt] at hk
      have h0 : pA 0 k.1 k.2 = 0 := le_antisymm hk.2 (pA0_nonneg _ _)
      rw [pA0_eq] at h0
      simp [E0, h0]
    rw [e1, e2, add_zero]
  rw [step1]
  -- Tonelli
  have hprod : (volume.restrict square : Measure (ℝ × ℝ))
      = (volume.restrict (Set.Icc (-π) π)).prod (volume.restrict (Set.Icc (-π) π)) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]; rfl
  rw [hprod, lintegral_prod _ (measurable_E0.ennreal_ofReal.aemeasurable)]
  -- the inner integral, for almost every `k_x`
  have hinner : ∀ᵐ x ∂(volume.restrict (Set.Icc (-π) π)),
      ∫⁻ y in Set.Icc (-π) π, ENNReal.ofReal (E0 (x, y))
        = ENNReal.ofReal (π / (8 * (1 + |Real.sin x|))) := by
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
    have hcont : Continuous fun y => E0 (x, y) := by
      unfold E0
      have hd : Continuous fun y : ℝ => 16 * (1 - Real.cos x * Real.cos y) ^ 2 := by fun_prop
      exact (by fun_prop : Continuous fun y : ℝ => (Real.cos x - Real.cos y) ^ 2).div
        hd fun y => mul_ne_zero (by norm_num) (pow_ne_zero _ (hw y).ne')
    rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
      (ae_of_all _ fun y => by unfold E0; positivity)]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
      inner_A0 hx.1 hx.2]
  rw [lintegral_congr_ae hinner]
  have hd : Continuous fun x => 8 * (1 + |Real.sin x|) := by fun_prop
  have hc : Continuous fun x => π / (8 * (1 + |Real.sin x|)) := by
    apply Continuous.div continuous_const hd
    intro x; exact (by positivity : (0 : ℝ) < 8 * (1 + |Real.sin x|)).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (ae_of_all _ fun x => by positivity)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [pi_pos]),
    outer_A0]

/-- **The reduced bound at `A = 0`**, given the conclusion of Steps 1 and 2 of Lemma `appK:A0`
(`∇q̃(π, π) = 0`): `(p̄/π) J(q̃, p⁽⁰⁾) ≥ 1`. -/
theorem bound_A0 {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (hx : deriv (fun s => q s π) π = 0) (hy : deriv (fun s => q π s) π = 0) :
    ENNReal.ofReal 1 ≤ ENNReal.ofReal (pbar (pA 0) / π) * J q (pA 0) := by
  obtain ⟨b, hb, hb2⟩ := exists_qb_le 0 hq
  rw [hb2 hx hy, J_A0] at hb
  refine le_trans ?_ (by gcongr :
    ENNReal.ofReal (pbar (pA 0) / π) * ENNReal.ofReal (π / 2)
      ≤ ENNReal.ofReal (pbar (pA 0) / π) * J q (pA 0))
  rw [pbar_pA, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq
  congr 1
  have := pi_pos.ne'
  norm_num

end Qgeo.Sym
