import Qgeo.SymA0Value

/-!
# `A = 0`: the reduced integral diverges unless `q̃` and `∂_z̄ q̃` vanish at `k₁ = (π, π)`

Paper: `qgeo/paper/app_kappa1.tex`, Lemma `appK:A0`, Step 2 (lines 249 to 259), the two cases
that concern only the reduced integral `J(q̃, p⁽⁰⁾)`, `p⁽⁰⁾ = p_0 = 1 - cos k_x cos k_y`.

* `J_A0_top_of_ne` (line 251): `RangeOne q`, `q(π, π) ≠ 0` ⟹ `J(q, p⁽⁰⁾) = ∞`.
* `J_A0_top_of_dzb` (line 253, subcase `β₁ ≠ 0`): `RangeOne q`, `q(π, π) = 0`,
  `∂_z̄ q(π, π) ≠ 0` ⟹ `J(q, p⁽⁰⁾) = ∞`.
* `A0_vanish`: if `J(q, p⁽⁰⁾) < ∞`, then `q(π, π) = 0` and `∂_z̄ q(π, π) = 0`.
* `bound_A0_dz`: `Qgeo.Sym.bound_A0` with its hypothesis `∇q̃(π, π) = 0` weakened to
  `∂_z q̃(π, π) = 0`; `reduced_bound_dz`: the same for `Qgeo.Sym.reduced_bound`.
* `not_forall_bound_A0_one`, `dz_qb_pi`: the remaining hypothesis cannot be dropped
  (`q_{1/6}` has `∂_z q_{1/6}(π, π) = -2/3` and `(p̄/π) J = 5/9 < 1`).

What stays on paper: the subcase `q̃(k₁) = 0`, `β₁ = 0`, `α₁ = ∂_z q̃(k₁) ≠ 0` of Step 2
(lines 253 to 257). There `J` is finite (the family `q_b` shows it: `q_b(k₁) = 0`,
`∂_z̄ q_b(k₁) = 0`, `∂_z q_b(k₁) = 2b - 1`, `J(q_b, p⁽⁰⁾) < ∞`, lemmas `qb_pi`, `dzb_qb_pi`, `dz_qb_pi`),
and the paper excludes it with the contour argument on the sequence of maps (Step 1, `T_j/r_j → ∞`).
That is exactly the hypothesis `∂_z q̃(π, π) = 0` left in `bound_A0_dz`.

Proof (not the paper's Laurent expansion, the same idea made quantitative). Near `k₁` write
`s = π - k_x`, `t = π - k_y`, `X = 1 + cos k_x`, `Y = 1 + cos k_y`, `u = sin k_x`, `v = sin k_y`.
The numerator `N = 2 p² ∂_z(q/p)` (`NumV` of `CubicAlg.lean`) splits exactly (identities checked by
`linear_combination`, only inputs `sin² + cos² = 1`, `i² = -1`; cofactors from sympy,
`scratchpad/a0div/gen.py`, not part of the proof):
* `N = q(k₁)(u - i v) + X g₁ + Y g₂ + u v g₃`;
* if `q(k₁) = 0`: `N = -β (u - i v)² + (terms in X u, X v, Y u, Y v, X², XY, Y²)`, `β = ∂_z̄ q(k₁)`.
On the triangle `{0 < s ≤ δ, 0 ≤ t ≤ s}` (inside the square, at its corner): `0 < p ≤ s²`,
`u ≥ s/2`, `|v| ≤ s`, `0 ≤ X, Y ≤ s²/2`, so `|∂_z(q/p)|² ≥ c/s²`, and `∫ c/s²` over the triangle
is `∫₀^δ c/s ds = ∞`.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-! ## The algebra at `k₁ = (π, π)` -/

section Alg


def dv1X (d : Fin 9 → ℂ) (u v X Y : ℂ) : ℂ :=
  X*d 1*Complex.I*v + X*d 7*Complex.I + Y*d 6 - Y*d 7*Complex.I + d 0*Complex.I*v - 2*d 1*Complex.I*v + d 3*Complex.I*v + d 4*Complex.I*u*v + d 4
    + d 5*Complex.I - d 6 - d 7*Complex.I + d 8*Complex.I*u + d 8*v
def dv1Y (d : Fin 9 → ℂ) (u v _X Y : ℂ) : ℂ :=
  -Y*d 2*u - Y*d 6 - d 0*u + 2*d 2*u - d 3*u - d 4 - d 5*Complex.I - d 5*u*v + d 6 + d 7*Complex.I - d 8*Complex.I*u
    - d 8*v
def dv1uv (d : Fin 9 → ℂ) (_u _v _X _Y : ℂ) : ℂ := -d 4*Complex.I + d 5 + d 6*Complex.I - d 7

/-- The remainder when `q(k₁) ≠ 0`: weight at least two. -/
def dvRem1 (d : Fin 9 → ℂ) (u v X Y : ℂ) : ℂ :=
  X * dv1X d u v X Y + Y * dv1Y d u v X Y + u * v * dv1uv d u v X Y

theorem dv_num1 (d : Fin 9 → ℂ) (cx sx cy sy : ℂ) (hx : sx ^ 2 + cx ^ 2 = 1)
    (hy : sy ^ 2 + cy ^ 2 = 1) :
    NumV d 0 0 0 cx sx cy sy
      = (d 0 - d 1 - d 2 + d 3) * (sx - Complex.I * sy) + dvRem1 d sx sy (1 + cx) (1 + cy) := by
  simp only [NumV, T9v, dX, dY, Matrix.cons_val, pNv, pNxv, pNyv, dvRem1, dv1X, dv1Y, dv1uv]
  linear_combination (-cy^2*d 6 - cy*d 4 - cy*d 8*sy) * hx
    + (cx^2*d 7*Complex.I + cx*d 5*Complex.I + cx*d 8*Complex.I*sx) * hy

def dv2Xu (d : Fin 9 → ℂ) (_u v _X _Y : ℂ) : ℂ := d 4*Complex.I*v + d 8*Complex.I
def dv2Xv (d : Fin 9 → ℂ) (_u _v _X _Y : ℂ) : ℂ := -d 1*Complex.I + d 2*Complex.I + d 8
def dv2Yu (d : Fin 9 → ℂ) (_u v _X _Y : ℂ) : ℂ := -d 1 + d 2 - d 5*v - d 8*Complex.I
def dv2Yv (d : Fin 9 → ℂ) (_u _v _X _Y : ℂ) : ℂ := -d 8
def dv2XX (d : Fin 9 → ℂ) (_u v _X _Y : ℂ) : ℂ := d 1*Complex.I*v + d 4/2 + d 5*Complex.I/2 - d 6/2 + d 7*Complex.I/2
def dv2XY (d : Fin 9 → ℂ) (_u _v _X _Y : ℂ) : ℂ := d 6 - d 7*Complex.I
def dv2YY (d : Fin 9 → ℂ) (u _v _X _Y : ℂ) : ℂ := -d 2*u - d 4/2 - d 5*Complex.I/2 - d 6/2 + d 7*Complex.I/2

/-- The remainder when `q(k₁) = 0`: weight at least three. -/
def dvRem2 (d : Fin 9 → ℂ) (u v X Y : ℂ) : ℂ :=
  X * u * dv2Xu d u v X Y + X * v * dv2Xv d u v X Y + Y * u * dv2Yu d u v X Y
    + Y * v * dv2Yv d u v X Y + X ^ 2 * dv2XX d u v X Y + X * Y * dv2XY d u v X Y
    + Y ^ 2 * dv2YY d u v X Y

theorem dv_num2 (d : Fin 9 → ℂ) (cx sx cy sy : ℂ) (h0 : d 0 = d 1 + d 2 - d 3)
    (hx : sx ^ 2 + cx ^ 2 = 1) (hy : sy ^ 2 + cy ^ 2 = 1) :
    NumV d 0 0 0 cx sx cy sy
      = -(((d 6 - d 4) + Complex.I * (d 7 - d 5)) / 2) * (sx - Complex.I * sy) ^ 2
        + dvRem2 d sx sy (1 + cx) (1 + cy) := by
  simp only [NumV, T9v, dX, dY, Matrix.cons_val, pNv, pNxv, pNyv, dvRem2, dv2Xu, dv2Xv, dv2Yu,
    dv2Yv, dv2XX, dv2XY, dv2YY]
  rw [h0]
  linear_combination
    (-cy^2*d 6 - cy*d 4 - cy*d 8*sy - d 4/2 - d 5*Complex.I/2 + d 6/2 + d 7*Complex.I/2) * hx
    + (cx^2*d 7*Complex.I + cx*d 5*Complex.I + cx*d 8*Complex.I*sx - d 4*Complex.I^2/2 - d 5*Complex.I^3/2 + d 6*Complex.I^2/2 + d 7*Complex.I^3/2) * hy
    + (cy^2*d 4/2 + cy^2*d 5*Complex.I/2 - cy^2*d 6/2 - cy^2*d 7*Complex.I/2 - d 4/2 - d 5*Complex.I/2 + d 5*sx*sy
        + d 6/2 + d 7*Complex.I/2 - d 7*sx*sy) * Complex.I_sq

end Alg

/-! ## Values at `k₁` -/

theorem dv_T9_pi (d : Fin 9 → ℂ) : T9 d π π = d 0 - d 1 - d 2 + d 3 := by
  simp only [T9, Real.cos_pi, Real.sin_pi, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_zero]
  ring

theorem dv_dz_pi (d : Fin 9 → ℂ) :
    dz (T9 d) π π = ((d 6 - d 4) - Complex.I * (d 7 - d 5)) / 2 := by
  rw [dz_T9, T9_dX_pi, T9_dY_pi]

theorem dv_dzb_pi (d : Fin 9 → ℂ) :
    dzb (T9 d) π π = ((d 6 - d 4) + Complex.I * (d 7 - d 5)) / 2 := by
  rw [dzb_T9, T9_dX_pi, T9_dY_pi]

/-! ## Elementary bounds -/

theorem dv_bdd (g : ℝ × ℝ → ℂ) (hg : Continuous g) :
    ∃ C, 0 ≤ C ∧ ∀ k ∈ square, ‖g k‖ ≤ C := by
  have hK : IsCompact square := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun k hk => (hC k hk).trans (le_max_left _ _)⟩

theorem dv_term {m g : ℂ} {M C : ℝ} (hm : ‖m‖ ≤ M) (hg : ‖g‖ ≤ C) (_hC : 0 ≤ C) :
    ‖m * g‖ ≤ M * C := by
  rw [norm_mul]; exact mul_le_mul hm hg (norm_nonneg _) ((norm_nonneg _).trans hm)

theorem dv_norm3 (a b c : ℂ) : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 := norm_add_le (a + b) c
  have h2 := norm_add_le a b
  linarith

theorem dv_norm7 (a b c d e f g : ℂ) :
    ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_add_le (a + b + c + d + e + f) g
  have h2 := norm_add_le (a + b + c + d + e) f
  have h3 := norm_add_le (a + b + c + d) e
  have h4 := norm_add_le (a + b + c) d
  have h5 := norm_add_le (a + b) c
  have h6 := norm_add_le a b
  linarith

theorem dv_norm_w (a b : ℝ) : |a| ≤ ‖(a : ℂ) - Complex.I * (b : ℂ)‖ := by
  have h := Complex.abs_re_le_norm ((a : ℂ) - Complex.I * (b : ℂ))
  simpa using h

theorem dv_norm_X (x : ℝ) : ‖(1 : ℂ) + (Real.cos x : ℂ)‖ = 1 + Real.cos x := by
  rw [show (1 : ℂ) + (Real.cos x : ℂ) = ((1 + Real.cos x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.neg_one_le_cos x])]

theorem dv_norm_sin (x : ℝ) : ‖(Real.sin x : ℂ)‖ = |Real.sin x| := by
  rw [Complex.norm_real, Real.norm_eq_abs]

theorem dv_sc (x : ℝ) : (Real.sin x : ℂ) ^ 2 + (Real.cos x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.sin_sq_add_cos_sq x

theorem dv_pN (x y : ℝ) :
    pN 0 0 0 x y = (1 + Real.cos x) + (1 + Real.cos y) - (1 + Real.cos x) * (1 + Real.cos y) := by
  simp only [pN, pA]; ring

theorem dv_delta {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ B * δ ≤ a / 2 := by
  refine ⟨min 1 (a / (2 * (B + 1))), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
  have h1 : min 1 (a / (2 * (B + 1))) ≤ a / (2 * (B + 1)) := min_le_right _ _
  calc B * min 1 (a / (2 * (B + 1))) ≤ B * (a / (2 * (B + 1))) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ a / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith

/-! ## The triangle at the corner `(π, π)` and the divergent integral -/

/-- `{0 < s ≤ δ, 0 ≤ t ≤ s}` with `s = π - k_x`, `t = π - k_y`. -/
def dvTri (δ : ℝ) : Set (ℝ × ℝ) := {k | π - δ ≤ k.1 ∧ k.1 < π ∧ k.1 ≤ k.2 ∧ k.2 ≤ π}

theorem measurableSet_dvTri (δ : ℝ) : MeasurableSet (dvTri δ) := by
  show MeasurableSet ({k : ℝ × ℝ | π - δ ≤ k.1} ∩ ({k | k.1 < π} ∩ ({k | k.1 ≤ k.2} ∩
    {k | k.2 ≤ π})))
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)))

theorem dv_inv_top {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∫⁻ x in Set.Ico (π - δ) π, ENNReal.ofReal (c / (π - x)) = ⊤ := by
  by_contra h
  have hm : Measurable fun x : ℝ => c / (π - x) :=
    measurable_const.div (measurable_const.sub measurable_id)
  have h1 : IntegrableOn (fun x : ℝ => c / (π - x)) (Set.Ico (π - δ) π) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ico
      fun x hx => div_nonneg hc.le (sub_pos.2 hx.2).le)]
    exact lt_top_iff_ne_top.2 h
  have h2 : IntegrableOn (fun x : ℝ => (x - π)⁻¹) (Set.Ico (π - δ) π) := by
    refine IntegrableOn.congr_fun (Integrable.const_mul h1 (-1 / c)) (fun x hx => ?_)
      measurableSet_Ico
    have hne : π - x ≠ 0 := (sub_pos.2 hx.2).ne'
    have hc0 : c ≠ 0 := hc.ne'
    show -1 / c * (c / (π - x)) = (x - π)⁻¹
    rw [show x - π = -(π - x) by ring, inv_neg, div_mul_div_comm, mul_comm (-1 : ℝ) c,
      mul_div_mul_left _ _ hc0, neg_div, one_div]
  have hint : IntervalIntegrable (fun x : ℝ => (x - π)⁻¹) volume (π - δ) π :=
    (intervalIntegrable_iff_integrableOn_Ico_of_le (by linarith)).2 h2
  rcases intervalIntegrable_sub_inv_iff.1 hint with h | h
  · linarith
  · exact h Set.right_mem_uIcc

theorem dv_tri_top {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∫⁻ k in dvTri δ, ENNReal.ofReal (c / (π - k.1) ^ 2) = ⊤ := by
  have hf : Measurable fun k : ℝ × ℝ => ENNReal.ofReal (c / (π - k.1) ^ 2) := by fun_prop
  rw [← lintegral_indicator (measurableSet_dvTri δ), Measure.volume_eq_prod,
    lintegral_prod _ ((hf.indicator (measurableSet_dvTri δ)).aemeasurable)]
  have inner : ∀ x : ℝ,
      ∫⁻ y, (dvTri δ).indicator (fun k => ENNReal.ofReal (c / (π - k.1) ^ 2)) (x, y)
        = (Set.Ico (π - δ) π).indicator (fun x => ENNReal.ofReal (c / (π - x))) x := by
    intro x
    by_cases hx : x ∈ Set.Ico (π - δ) π
    · rw [Set.indicator_of_mem hx]
      have : (fun y => (dvTri δ).indicator (fun k => ENNReal.ofReal (c / (π - k.1) ^ 2)) (x, y))
          = (Set.Icc x π).indicator (fun _ => ENNReal.ofReal (c / (π - x) ^ 2)) := by
        funext y
        by_cases hy : y ∈ Set.Icc x π
        · rw [Set.indicator_of_mem (show (x, y) ∈ dvTri δ from ⟨hx.1, hx.2, hy.1, hy.2⟩),
            Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (show (x, y) ∉ dvTri δ from
              fun h => hy ⟨h.2.2.1, h.2.2.2⟩),
            Set.indicator_of_notMem hy]
      have hpos : 0 < π - x := sub_pos.2 hx.2
      rw [this, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (div_nonneg hc.le (sq_nonneg _))]
      congr 1
      rw [div_mul_eq_mul_div, div_eq_div_iff (pow_pos hpos 2).ne' hpos.ne']
      ring
    · rw [Set.indicator_of_notMem hx]
      have : (fun y => (dvTri δ).indicator (fun k => ENNReal.ofReal (c / (π - k.1) ^ 2)) (x, y))
          = fun _ => 0 := by
        funext y
        exact Set.indicator_of_notMem (show (x, y) ∉ dvTri δ from fun h => hx ⟨h.1, h.2.1⟩) _
      rw [this, lintegral_zero]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Ico]
  exact dv_inv_top hc hδ

/-- Facts on the triangle, with `s = π - k_x`. -/
theorem dv_tri_facts {δ x y : ℝ} (hδ1 : δ ≤ 1) (h : (x, y) ∈ dvTri δ) :
    0 < π - x ∧ π - x ≤ 1 ∧ π - x ≤ δ ∧ (π - x) / 2 ≤ Real.sin x ∧ |Real.sin x| ≤ π - x ∧
      |Real.sin y| ≤ π - x ∧ 0 ≤ 1 + Real.cos x ∧ 1 + Real.cos x ≤ (π - x) ^ 2 / 2 ∧
      0 ≤ 1 + Real.cos y ∧ 1 + Real.cos y ≤ (π - x) ^ 2 / 2 ∧ 0 < 1 + Real.cos x := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hs0 : 0 < π - x := sub_pos.2 h2
  have hs1 : π - x ≤ 1 := by linarith
  have ht0 : 0 ≤ π - y := by linarith
  have hts : π - y ≤ π - x := by linarith
  have hsinx : Real.sin x = Real.sin (π - x) := (Real.sin_pi_sub x).symm
  have hcosx : 1 + Real.cos x = 1 - Real.cos (π - x) := by rw [Real.cos_pi_sub]; ring
  have hcosy : 1 + Real.cos y = 1 - Real.cos (π - y) := by rw [Real.cos_pi_sub]; ring
  refine ⟨hs0, hs1, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsinx]
    have hm := Real.mul_le_sin hs0.le (by linarith [Real.pi_gt_three])
    have hpi : 1 / 2 ≤ 2 / π := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  · rw [hsinx]
    exact Real.abs_sin_le_abs.trans (le_of_eq (abs_of_pos hs0))
  · rw [← Real.sin_pi_sub y]
    exact Real.abs_sin_le_abs.trans (by rw [abs_of_nonneg ht0]; exact hts)
  · linarith [Real.neg_one_le_cos x]
  · rw [hcosx]; exact one_sub_cos_le (π - x)
  · linarith [Real.neg_one_le_cos y]
  · rw [hcosy]
    have h5 := one_sub_cos_le (π - y)
    have h6 : (π - y) ^ 2 ≤ (π - x) ^ 2 := pow_le_pow_left₀ ht0 hts 2
    linarith
  · rw [hcosx]; exact one_sub_cos_pos hs0.ne' (by rw [abs_of_pos hs0]; exact hs1)

theorem dv_tri_sub {δ : ℝ} (hδ1 : δ ≤ 1) : dvTri δ ⊆ Spos 0 0 0 := by
  rintro ⟨x, y⟩ h
  obtain ⟨hs0, hs1, -, -, -, -, -, hX, hY0, -, hXp⟩ := dv_tri_facts hδ1 h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpi := Real.pi_gt_three
  refine ⟨⟨⟨by linarith, h2.le⟩, by linarith, h4⟩, ?_⟩
  show 0 < pN 0 0 0 x y
  rw [dv_pN]
  have hX1 : 1 + Real.cos x ≤ 1 / 2 := by nlinarith
  nlinarith

theorem dv_p_le {δ x y : ℝ} (hδ1 : δ ≤ 1) (h : (x, y) ∈ dvTri δ) :
    pN 0 0 0 x y ≤ (π - x) ^ 2 := by
  obtain ⟨-, -, -, -, -, -, hX0, hX, hY0, hY, -⟩ := dv_tri_facts hδ1 h
  rw [dv_pN]
  nlinarith [mul_nonneg hX0 hY0]

/-! ## The pointwise lower bound and the divergence -/

theorem dv_pt {N L R : ℂ} {s p a B : ℝ} {n : ℕ} (hn : n ≤ 3) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hN : N = L + R) (hL : a * s ^ n ≤ ‖L‖) (hR : ‖R‖ ≤ B * s ^ (n + 1))
    (hBs : B * s ≤ a / 2) (hp0 : 0 < p) (hp : p ≤ s ^ 2) (ha : 0 < a) :
    (a / 4) ^ 2 / s ^ 2 ≤ ‖N / (2 * (p : ℂ) ^ 2)‖ ^ 2 := by
  have h1 : ‖L‖ - ‖R‖ ≤ ‖N‖ := by
    rw [hN]
    have := norm_sub_norm_le L (-R)
    rw [sub_neg_eq_add, norm_neg] at this
    exact this
  have hsn : 0 ≤ s ^ n := by positivity
  have h2 : B * s ^ (n + 1) ≤ a / 2 * s ^ n := by
    have := mul_le_mul_of_nonneg_right hBs hsn
    calc B * s ^ (n + 1) = B * s * s ^ n := by ring
      _ ≤ a / 2 * s ^ n := this
  have h3 : s ^ 3 ≤ s ^ n := pow_le_pow_of_le_one hs0.le hs1 hn
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ a / 2)
  have hN' : a / 2 * s ^ 3 ≤ ‖N‖ := by linarith
  have hnorm : ‖N / (2 * (p : ℂ) ^ 2)‖ ^ 2 = ‖N‖ ^ 2 / (4 * p ^ 4) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0,
      Complex.norm_two, div_pow]
    ring
  rw [hnorm]
  have hp4 : p ^ 4 ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ hp0.le hp 4
  calc (a / 4) ^ 2 / s ^ 2 = (a / 2 * s ^ 3) ^ 2 / (4 * (s ^ 2) ^ 4) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    _ ≤ ‖N‖ ^ 2 / (4 * p ^ 4) := by
        apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hN' 2)
          (by positivity) (by linarith)

/-- The divergence, given a split `N = L + R` with `‖L‖ ≥ a s^n`, `‖R‖ ≤ B s^(n+1)` on the
triangle. -/
theorem dv_top_of {d : Fin 9 → ℂ} {a B δ : ℝ} {n : ℕ} (hn : n ≤ 3) (ha : 0 < a) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hBδ : B * δ ≤ a / 2) (hB : 0 ≤ B)
    (h : ∀ x y : ℝ, (x, y) ∈ dvTri δ → ∃ L R : ℂ,
      NumV d 0 0 0 (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y) = L + R ∧
        a * (π - x) ^ n ≤ ‖L‖ ∧ ‖R‖ ≤ B * (π - x) ^ (n + 1)) :
    J (T9 d) (pA 0) = ⊤ := by
  rw [← pN_zero, J_T9]
  have hpt : ∀ k ∈ dvTri δ, ENNReal.ofReal ((a / 4) ^ 2 / (π - k.1) ^ 2)
      ≤ ENNReal.ofReal (‖dzq d 0 0 0 k.1 k.2‖ ^ 2) := by
    rintro ⟨x, y⟩ hk
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨hs0, hs1, hsδ, -⟩ := dv_tri_facts hδ1 hk
    obtain ⟨L, R, hN, hL, hR⟩ := h x y hk
    have hp0 : 0 < pN 0 0 0 x y := (dv_tri_sub hδ1 hk).2
    have hp := dv_p_le hδ1 hk
    have hBs : B * (π - x) ≤ a / 2 := (mul_le_mul_of_nonneg_left hsδ hB).trans hBδ
    show (a / 4) ^ 2 / (π - x) ^ 2 ≤ ‖dzq d 0 0 0 x y‖ ^ 2
    rw [dzq_eq_NumV]
    simp only [Complex.ofReal_zero]
    exact dv_pt hn hs0 hs1 hN hL hR hBs hp0 hp ha
  apply top_unique
  calc ⊤ = ∫⁻ k in dvTri δ, ENNReal.ofReal ((a / 4) ^ 2 / (π - k.1) ^ 2) :=
        (dv_tri_top (by positivity) hδ0).symm
    _ ≤ ∫⁻ k in dvTri δ, ENNReal.ofReal (‖dzq d 0 0 0 k.1 k.2‖ ^ 2) :=
        setLIntegral_mono (measurable_dens d 0 0 0) hpt
    _ ≤ ∫⁻ k in Spos 0 0 0, ENNReal.ofReal (‖dzq d 0 0 0 k.1 k.2‖ ^ 2) :=
        lintegral_mono_set (dv_tri_sub hδ1)

/-- Case `q(k₁) ≠ 0`. -/
theorem dv_top1 {d : Fin 9 → ℂ} (hc : d 0 - d 1 - d 2 + d 3 ≠ 0) : J (T9 d) (pA 0) = ⊤ := by
  obtain ⟨C1, hC1, b1⟩ := dv_bdd (fun k : ℝ × ℝ => dv1X d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv1X; fun_prop)
  obtain ⟨C2, hC2, b2⟩ := dv_bdd (fun k : ℝ × ℝ => dv1Y d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv1Y; fun_prop)
  obtain ⟨C3, hC3, b3⟩ := dv_bdd (fun k : ℝ × ℝ => dv1uv d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv1uv; fun_prop)
  have hc0 := norm_pos_iff.2 hc
  have ha : 0 < ‖d 0 - d 1 - d 2 + d 3‖ / 2 := by positivity
  have hB : 0 ≤ C1 + C2 + C3 := by positivity
  obtain ⟨δ, hδ0, hδ1, hBδ⟩ := dv_delta ha hB
  refine dv_top_of (n := 1) (by norm_num) ha hδ0 hδ1 hBδ hB ?_
  intro x y hk
  obtain ⟨hs0, hs1, -, hsx, hsx', hsy, hX0, hX, hY0, hY, -⟩ := dv_tri_facts hδ1 hk
  have hk' : (x, y) ∈ square := (dv_tri_sub hδ1 hk).1
  have g1 := b1 _ hk'
  have g2 := b2 _ hk'
  have g3 := b3 _ hk'
  simp only at g1 g2 g3
  refine ⟨_, _, dv_num1 d _ _ _ _ (dv_sc x) (dv_sc y), ?_, ?_⟩
  · rw [norm_mul, pow_one]
    have hw := dv_norm_w (Real.sin x) (Real.sin y)
    have hw' : (π - x) / 2 ≤ ‖(Real.sin x : ℂ) - Complex.I * (Real.sin y : ℂ)‖ :=
      hsx.trans ((le_abs_self _).trans hw)
    have := mul_le_mul_of_nonneg_left hw' (norm_nonneg (d 0 - d 1 - d 2 + d 3))
    linarith
  · unfold dvRem1
    refine (dv_norm3 _ _ _).trans ?_
    have hXn : ‖(1 : ℂ) + (Real.cos x : ℂ)‖ ≤ (π - x) ^ 2 / 2 := by rw [dv_norm_X]; exact hX
    have hYn : ‖(1 : ℂ) + (Real.cos y : ℂ)‖ ≤ (π - x) ^ 2 / 2 := by rw [dv_norm_X]; exact hY
    have huv : ‖(Real.sin x : ℂ) * (Real.sin y : ℂ)‖ ≤ (π - x) * (π - x) := by
      rw [norm_mul, dv_norm_sin, dv_norm_sin]
      exact mul_le_mul hsx' hsy (abs_nonneg _) hs0.le
    have e1 := dv_term hXn g1 hC1
    have e2 := dv_term hYn g2 hC2
    have e3 := dv_term huv g3 hC3
    have hsq : (π - x) ^ (1 + 1) = (π - x) ^ 2 := by ring
    rw [hsq]
    nlinarith [mul_nonneg (sq_nonneg (π - x)) hC1, mul_nonneg (sq_nonneg (π - x)) hC2]

theorem dv_m3 {a b s : ℝ} (ha : a ≤ s ^ 2 / 2) (hb : b ≤ s) (hb0 : 0 ≤ b) (hs : 0 < s) :
    a * b ≤ s ^ 3 := by
  have h1 : a * b ≤ s ^ 2 / 2 * s := mul_le_mul ha hb hb0 (by positivity)
  have h2 : 0 < s ^ 3 := pow_pos hs 3
  have h3 : s ^ 2 / 2 * s = s ^ 3 / 2 := by ring
  linarith

theorem dv_m4 {a b s : ℝ} (ha : a ≤ s ^ 2 / 2) (hb : b ≤ s ^ 2 / 2) (hb0 : 0 ≤ b) (hs : 0 < s)
    (hs1 : s ≤ 1) : a * b ≤ s ^ 3 := by
  have h1 : a * b ≤ s ^ 2 / 2 * (s ^ 2 / 2) := mul_le_mul ha hb hb0 (by positivity)
  have h2 : s ^ 4 ≤ s ^ 3 := pow_le_pow_of_le_one hs.le hs1 (by norm_num)
  have h3 : s ^ 2 / 2 * (s ^ 2 / 2) = s ^ 4 / 4 := by ring
  have h4 : 0 < s ^ 4 := pow_pos hs 4
  linarith

/-- Case `q(k₁) = 0`, `∂_z̄ q(k₁) ≠ 0`. -/
theorem dv_top2 {d : Fin 9 → ℂ} (h0 : d 0 = d 1 + d 2 - d 3)
    (hb : ((d 6 - d 4) + Complex.I * (d 7 - d 5)) / 2 ≠ 0) : J (T9 d) (pA 0) = ⊤ := by
  obtain ⟨C1, hC1, b1⟩ := dv_bdd (fun k : ℝ × ℝ => dv2Xu d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2Xu; fun_prop)
  obtain ⟨C2, hC2, b2⟩ := dv_bdd (fun k : ℝ × ℝ => dv2Xv d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2Xv; fun_prop)
  obtain ⟨C3, hC3, b3⟩ := dv_bdd (fun k : ℝ × ℝ => dv2Yu d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2Yu; fun_prop)
  obtain ⟨C4, hC4, b4⟩ := dv_bdd (fun k : ℝ × ℝ => dv2Yv d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2Yv; fun_prop)
  obtain ⟨C5, hC5, b5⟩ := dv_bdd (fun k : ℝ × ℝ => dv2XX d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2XX; fun_prop)
  obtain ⟨C6, hC6, b6⟩ := dv_bdd (fun k : ℝ × ℝ => dv2XY d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2XY; fun_prop)
  obtain ⟨C7, hC7, b7⟩ := dv_bdd (fun k : ℝ × ℝ => dv2YY d (Real.sin k.1 : ℂ) (Real.sin k.2 : ℂ)
    (1 + (Real.cos k.1 : ℂ)) (1 + (Real.cos k.2 : ℂ))) (by unfold dv2YY; fun_prop)
  have hb0 := norm_pos_iff.2 hb
  have ha : 0 < ‖((d 6 - d 4) + Complex.I * (d 7 - d 5)) / 2‖ / 4 := by positivity
  have hB : 0 ≤ C1 + C2 + C3 + C4 + C5 + C6 + C7 := by positivity
  obtain ⟨δ, hδ0, hδ1, hBδ⟩ := dv_delta ha hB
  refine dv_top_of (n := 2) (by norm_num) ha hδ0 hδ1 hBδ hB ?_
  intro x y hk
  obtain ⟨hs0, hs1, -, hsx, hsx', hsy, hX0, hX, hY0, hY, -⟩ := dv_tri_facts hδ1 hk
  have hk' : (x, y) ∈ square := (dv_tri_sub hδ1 hk).1
  have g1 := b1 _ hk'
  have g2 := b2 _ hk'
  have g3 := b3 _ hk'
  have g4 := b4 _ hk'
  have g5 := b5 _ hk'
  have g6 := b6 _ hk'
  have g7 := b7 _ hk'
  simp only at g1 g2 g3 g4 g5 g6 g7
  refine ⟨_, _, dv_num2 d _ _ _ _ h0 (dv_sc x) (dv_sc y), ?_, ?_⟩
  · rw [norm_mul, norm_neg, norm_pow]
    have hw := dv_norm_w (Real.sin x) (Real.sin y)
    have hw' : (π - x) / 2 ≤ ‖(Real.sin x : ℂ) - Complex.I * (Real.sin y : ℂ)‖ :=
      hsx.trans ((le_abs_self _).trans hw)
    have hw2 : ((π - x) / 2) ^ 2 ≤ ‖(Real.sin x : ℂ) - Complex.I * (Real.sin y : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hw' 2
    have := mul_le_mul_of_nonneg_left hw2
      (norm_nonneg (((d 6 - d 4) + Complex.I * (d 7 - d 5)) / 2))
    nlinarith
  · unfold dvRem2
    refine (dv_norm7 _ _ _ _ _ _ _).trans ?_
    set s := π - x with hs
    have hXn : ‖(1 : ℂ) + (Real.cos x : ℂ)‖ ≤ s ^ 2 / 2 := by rw [dv_norm_X]; exact hX
    have hYn : ‖(1 : ℂ) + (Real.cos y : ℂ)‖ ≤ s ^ 2 / 2 := by rw [dv_norm_X]; exact hY
    have hun : ‖(Real.sin x : ℂ)‖ ≤ s := by rw [dv_norm_sin]; exact hsx'
    have hvn : ‖(Real.sin y : ℂ)‖ ≤ s := by rw [dv_norm_sin]; exact hsy
    have m1 : ‖(1 + (Real.cos x : ℂ)) * (Real.sin x : ℂ)‖ ≤ s ^ 3 := by
      rw [norm_mul]; exact dv_m3 hXn hun (norm_nonneg _) hs0
    have m2 : ‖(1 + (Real.cos x : ℂ)) * (Real.sin y : ℂ)‖ ≤ s ^ 3 := by
      rw [norm_mul]; exact dv_m3 hXn hvn (norm_nonneg _) hs0
    have m3 : ‖(1 + (Real.cos y : ℂ)) * (Real.sin x : ℂ)‖ ≤ s ^ 3 := by
      rw [norm_mul]; exact dv_m3 hYn hun (norm_nonneg _) hs0
    have m4 : ‖(1 + (Real.cos y : ℂ)) * (Real.sin y : ℂ)‖ ≤ s ^ 3 := by
      rw [norm_mul]; exact dv_m3 hYn hvn (norm_nonneg _) hs0
    have m5 : ‖(1 + (Real.cos x : ℂ)) ^ 2‖ ≤ s ^ 3 := by
      rw [norm_pow, sq]; exact dv_m4 hXn hXn (norm_nonneg _) hs0 hs1
    have m6 : ‖(1 + (Real.cos x : ℂ)) * (1 + (Real.cos y : ℂ))‖ ≤ s ^ 3 := by
      rw [norm_mul]; exact dv_m4 hXn hYn (norm_nonneg _) hs0 hs1
    have m7 : ‖(1 + (Real.cos y : ℂ)) ^ 2‖ ≤ s ^ 3 := by
      rw [norm_pow, sq]; exact dv_m4 hYn hYn (norm_nonneg _) hs0 hs1
    have e1 := dv_term m1 g1 hC1
    have e2 := dv_term m2 g2 hC2
    have e3 := dv_term m3 g3 hC3
    have e4 := dv_term m4 g4 hC4
    have e5 := dv_term m5 g5 hC5
    have e6 := dv_term m6 g6 hC6
    have e7 := dv_term m7 g7 hC7
    have hcube : s ^ (2 + 1) = s ^ 3 := by ring
    rw [hcube]
    linarith

/-! ## Lemma `appK:A0`, Step 2: the two cases on the reduced integral -/

/-- **Lemma `appK:A0`, Step 2, case `q̃(k₁) ≠ 0`** (`app_kappa1.tex`, line 251):
`J(q̃, p⁽⁰⁾) = ∞` for every range one `q̃` with `q̃(π, π) ≠ 0`. -/
theorem J_A0_top_of_ne {q : ℝ → ℝ → ℂ} (hq : RangeOne q) (h : q π π ≠ 0) :
    J q (pA 0) = ⊤ := by
  obtain ⟨d, rfl⟩ := (rangeOne_iff q).1 hq
  rw [dv_T9_pi] at h
  exact dv_top1 h

/-- **Lemma `appK:A0`, Step 2, case `q̃(k₁) = 0`, `β₁ ≠ 0`** (`app_kappa1.tex`, line 253, where
`β₁ = ∂_z̄ q̃(k₁)` is the `ζ̄` coefficient): `J(q̃, p⁽⁰⁾) = ∞`. -/
theorem J_A0_top_of_dzb {q : ℝ → ℝ → ℂ} (hq : RangeOne q) (h0 : q π π = 0)
    (h1 : dzb q π π ≠ 0) : J q (pA 0) = ⊤ := by
  obtain ⟨d, rfl⟩ := (rangeOne_iff q).1 hq
  rw [dv_T9_pi] at h0
  rw [dv_dzb_pi] at h1
  exact dv_top2 (by linear_combination h0) h1

/-- **Corollary**: if `J(q̃, p⁽⁰⁾) < ∞`, then `q̃(π, π) = 0` and `∂_z̄ q̃(π, π) = 0`
(`app_kappa1.tex`, lines 251 and 253, without the subcase `β₁ = 0`, `α₁ ≠ 0`). -/
theorem A0_vanish {q : ℝ → ℝ → ℂ} (hq : RangeOne q) (hJ : J q (pA 0) ≠ ⊤) :
    q π π = 0 ∧ dzb q π π = 0 := by
  have h0 : q π π = 0 := by
    by_contra h
    exact hJ (J_A0_top_of_ne hq h)
  refine ⟨h0, ?_⟩
  by_contra h
  exact hJ (J_A0_top_of_dzb hq h0 h)

/-- **`bound_A0` with the weaker hypothesis `∂_z q̃(π, π) = 0`**: for `q̃ ∈ 𝒬`,
`(p̄/π) J(q̃, p⁽⁰⁾) ≥ 1` (`app_kappa1.tex`, Lemma `appK:A0`, Steps 2 to 5, lines 249 to 280).
The hypothesis is the conclusion of the subcase `β₁ = 0`, `α₁ ≠ 0` of Step 2 (lines 253 to 257,
the contour argument with the maps), which stays on paper. -/
theorem bound_A0_dz {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) (hz : dz q π π = 0) :
    ENNReal.ofReal 1 ≤ ENNReal.ofReal (pbar (pA 0) / π) * J q (pA 0) := by
  by_cases hJ : J q (pA 0) = ⊤
  · have hne : ENNReal.ofReal (pbar (pA 0) / π) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (div_pos (by rw [pbar_pA]; norm_num) pi_pos)).ne'
    rw [hJ, ENNReal.mul_top hne]
    exact le_top
  · obtain ⟨-, hb⟩ := A0_vanish hq.1 hJ
    unfold dz at hz
    unfold dzb at hb
    have hx : deriv (fun s => q s π) π = 0 := by linear_combination hz + hb
    have hy' : Complex.I * deriv (fun s => q π s) π = 0 := by linear_combination hb - hz
    have hy := (mul_eq_zero.1 hy').resolve_left Complex.I_ne_zero
    exact bound_A0 hq hx hy

/-- **`reduced_bound` with `h0` weakened to `A = 0 → ∂_z q̃(π, π) = 0`**. -/
theorem reduced_bound_dz {A : ℝ} (hA : 0 ≤ A) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q)
    (h0 : A = 0 → dz q π π = 0) :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pA A) / π) * J q (pA A) := by
  rcases hA.lt_or_eq with h | h
  · exact bound_pos h hq
  · subst h
    exact le_trans (ENNReal.ofReal_le_ofReal (by norm_num)) (bound_A0_dz hq (h0 rfl))

/-! ## The family `q_b` at `k₁`, and the remaining hypothesis cannot be dropped -/

theorem qb_pi (b : ℝ) : qb b π π = 0 := by
  simp [qb]

theorem dz_qb_pi (b : ℝ) : dz (qb b) π π = 2 * (b : ℂ) - 1 := by
  rw [qb_eq_T9, dv_dz_pi]
  simp only [qbc, Matrix.cons_val]
  push_cast
  linear_combination (-(2 * (b : ℂ) - 1) / 2) * Complex.I_sq

theorem dzb_qb_pi (b : ℝ) : dzb (qb b) π π = 0 := by
  rw [qb_eq_T9, dv_dzb_pi]
  simp only [qbc, Matrix.cons_val]
  push_cast
  linear_combination ((2 * (b : ℂ) - 1) / 2) * Complex.I_sq

/-- `∂_z q_{1/6}(π, π) = -2/3 ≠ 0`. -/
theorem dz_qb_one_sixth : dz (qb (1 / 6)) π π = -2 / 3 := by
  rw [dz_qb_pi]; norm_num

/-- **The hypothesis `∂_z q̃(π, π) = 0` of `bound_A0_dz` cannot be dropped**: `q_{1/6} ∈ 𝒬`
gives `(p̄/π) J = 5/9 < 1` (`Qgeo.Sym.value_one_sixth`); it has `∂_z q_{1/6}(π, π) = -2/3`. -/
theorem not_forall_bound_A0_one :
    ¬ ∀ q ∈ Q, ENNReal.ofReal 1 ≤ ENNReal.ofReal (pbar (pA 0) / π) * J q (pA 0) := by
  intro h
  have h1 := h (qb (1 / 6)) (qb_mem_Q _)
  rw [value_one_sixth] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h1
  norm_num at h2

/-! ## Instances: the hypotheses are satisfiable -/

/-- `1 - cos k_x + sin k_x + i sin k_y ∈ 𝒬`, value `2` at `k₁`. -/
def dvEx1 : Fin 9 → ℂ := ![1, -1, 0, 0, 1, Complex.I, 0, 0, 0]

theorem dvEx1_mem : T9 dvEx1 ∈ Q := by
  refine ⟨(rangeOne_iff _).2 ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · simp only [T9, dvEx1, Matrix.cons_val, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
      Complex.ofReal_zero]
    ring
  · rw [dz_T9, T9_dX_zero, T9_dY_zero]
    simp only [dvEx1, Matrix.cons_val]
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [dzb_T9, T9_dX_zero, T9_dY_zero]
    simp only [dvEx1, Matrix.cons_val]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq

theorem dvEx1_pi : T9 dvEx1 π π ≠ 0 := by
  rw [dv_T9_pi]
  simp only [dvEx1, Matrix.cons_val]
  norm_num

/-- Instance for `J_A0_top_of_ne` (in `𝒬`). -/
theorem dvEx1_top : J (T9 dvEx1) (pA 0) = ⊤ := J_A0_top_of_ne dvEx1_mem.1 dvEx1_pi

/-- `q_{1/2} + sin k_x (1 - cos k_y) - i sin k_y (1 - cos k_x) ∈ 𝒬`: zero at `k₁`,
`∂_z = 0`, `∂_z̄ = -2` there. -/
def dvEx2 : Fin 9 → ℂ := ![0, 0, 0, 0, 3 / 2, -Complex.I / 2, -1 / 2, 3 * Complex.I / 2, 0]

theorem dvEx2_mem : T9 dvEx2 ∈ Q := by
  refine ⟨(rangeOne_iff _).2 ⟨_, rfl⟩, ?_, ?_, ?_⟩
  · simp only [T9, dvEx2, Matrix.cons_val, Real.cos_zero, Real.sin_zero, Complex.ofReal_one,
      Complex.ofReal_zero]
    ring
  · rw [dz_T9, T9_dX_zero, T9_dY_zero]
    simp only [dvEx2, Matrix.cons_val]
    linear_combination (-1 / 2 : ℂ) * Complex.I_sq
  · rw [dzb_T9, T9_dX_zero, T9_dY_zero]
    simp only [dvEx2, Matrix.cons_val]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq

theorem dvEx2_pi : T9 dvEx2 π π = 0 := by
  rw [dv_T9_pi]
  simp only [dvEx2, Matrix.cons_val]
  ring

theorem dvEx2_dzb : dzb (T9 dvEx2) π π = -2 := by
  rw [dv_dzb_pi]
  simp only [dvEx2, Matrix.cons_val]
  linear_combination (1 : ℂ) * Complex.I_sq

theorem dvEx2_dz : dz (T9 dvEx2) π π = 0 := by
  rw [dv_dz_pi]
  simp only [dvEx2, Matrix.cons_val]
  linear_combination (-1 : ℂ) * Complex.I_sq

/-- Instance for `J_A0_top_of_dzb` (in `𝒬`). -/
theorem dvEx2_top : J (T9 dvEx2) (pA 0) = ⊤ :=
  J_A0_top_of_dzb dvEx2_mem.1 dvEx2_pi (by rw [dvEx2_dzb]; norm_num)

/-- `dvEx2` satisfies the hypotheses of `bound_A0_dz` but not those of `bound_A0`
(`∂_x q̃(π, π) = -2`). -/
theorem dvEx2_bound : ENNReal.ofReal 1 ≤ ENNReal.ofReal (pbar (pA 0) / π) * J (T9 dvEx2) (pA 0) :=
  bound_A0_dz dvEx2_mem dvEx2_dz

theorem dvEx2_not_old : deriv (fun s => T9 dvEx2 s π) π ≠ 0 := by
  rw [(hasDerivAt_T9_x _ _ _).deriv, T9_dX_pi]
  simp only [dvEx2, Matrix.cons_val]
  norm_num

/-- Instance for `A0_vanish`: `q_{1/2}`, `J = π/2 < ∞`. -/
theorem dv_half_finite : J (qb (1 / 2)) (pA 0) ≠ ⊤ := by
  rw [J_A0]; exact ENNReal.ofReal_ne_top

theorem dv_half_vanish : qb (1 / 2) π π = 0 ∧ dzb (qb (1 / 2)) π π = 0 :=
  A0_vanish (qb_mem_Q _).1 dv_half_finite

/-- Instance for `bound_A0_dz` and `reduced_bound_dz` (`A = 0`): `q_{1/2}`. -/
theorem dv_half_dz : dz (qb (1 / 2)) π π = 0 := by
  rw [dz_qb_pi]; norm_num

theorem dv_half_reduced :
    ENNReal.ofReal (31 / 48) ≤ ENNReal.ofReal (pbar (pA 0) / π) * J (qb (1 / 2)) (pA 0) :=
  reduced_bound_dz le_rfl (qb_mem_Q _) fun _ => dv_half_dz

end Qgeo.Sym

#print axioms Qgeo.Sym.J_A0_top_of_ne
#print axioms Qgeo.Sym.J_A0_top_of_dzb
#print axioms Qgeo.Sym.A0_vanish
#print axioms Qgeo.Sym.bound_A0_dz
#print axioms Qgeo.Sym.reduced_bound_dz
#print axioms Qgeo.Sym.not_forall_bound_A0_one
#print axioms Qgeo.Sym.dz_qb_pi
#print axioms Qgeo.Sym.dzb_qb_pi
#print axioms Qgeo.Sym.dvEx1_top
#print axioms Qgeo.Sym.dvEx2_top
#print axioms Qgeo.Sym.dvEx2_bound
#print axioms Qgeo.Sym.dv_half_reduced
