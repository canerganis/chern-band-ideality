import Mathlib

/-!
# Theorem F′ (reduction to (Q)): the finite, non-analytic parts

Source: `qgeo/paper/main.tex`, statement of (Q) and Theorem `thm:Fprime` (lines 432 to 446),
Appendix `app:Fprime` (lines 852 to 873): Lemma `lem:Q1` (lines 856 to 861) and Steps 1 to 4
of the proof (lines 863 to 871), and the referee list of constants (line 873).
More detail of the same proof: `qgeo/proof_extremal_reduction.md`, Sections 2 and 3.

Contents.
* Part 1. Lemma Q1 (pointwise lemma), for a symmetric operator on a complex inner product
  space: `lemma_Q1` (all three parts), with `lemma_Q1_iii` separately.
* Part 2. Step 4: `step4`.
* Part 3. Every numeric fact of Steps 2 to 4 and the referee list, and the elementary steps
  (thresholds for `t_L` and `t'`, disc inclusions, density of `ν`, arc length, Chebyshev
  arithmetic, the left and right estimates of Step 3, the assembly into the Step 4 display,
  the final constant, and the embedded disc case).

What is *not* here (analytic): the mean value inequality of Step 1, `|Δu| ≤ ‖ΔH‖_op ≤ d²W`,
the averaging over `c ∈ B` (integration), the Chebyshev inequality itself, (Q), Theorem R,
and the two projector inequalities `2δ² ≤ ‖P − L‖²`, `|t − t_L| ≤ ‖P − L‖` of Step 2.
They enter below as hypotheses.
-/

namespace Qgeo.FprimeConst

open Real ComplexConjugate

/-! ## Part 3a. Numeric facts (referee list, main.tex line 873, and Steps 2 to 4) -/

/-- main.tex l.873 and l.867: `t_L ≤ 4/53` on `B`; the value of `(1/16)/(s² + 1/16)` at
`s = 7/8`. -/
theorem num_tL_inner : (1 / 16 : ℝ) / (49 / 64 + 1 / 16) = 4 / 53 := by norm_num

/-- main.tex l.873: `t_L ≥ 1225/1481` on the annulus; the value of `6.25/(s² + 6.25)` at
`s = 8/7`. -/
theorem num_tL_outer : (6.25 : ℝ) / (64 / 49 + 6.25) = 1225 / 1481 := by norm_num

/-- main.tex l.873: `1225/1481 > 0.82`. -/
theorem num_1225_1481 : (0.82 : ℝ) < 1225 / 1481 := by norm_num

/-- Good point inside `B` (main.tex l.867, proof_extremal_reduction.md l.79):
`(4/53 + 1/16)·(512/511) < 1/4`. -/
theorem num_good_inner : ((4 : ℝ) / 53 + 1 / 16) * (512 / 511) < 1 / 4 := by norm_num

/-- Good point on the annulus (main.tex l.867): `1225/1481 − 1/16 > 3/4`, and also
`0.82 − 1/16 > 3/4` as in the source. -/
theorem num_good_outer : (3 : ℝ) / 4 < 1225 / 1481 - 1 / 16 ∧ (3 : ℝ) / 4 < 0.82 - 1 / 16 := by
  norm_num

/-- Bad threshold `1/16`: Chebyshev constant `16² = 256`, and `δ² ≤ (1/16)²/2 = 1/512`
(main.tex l.867, l.869). -/
theorem num_cheb : (16 : ℝ) ^ 2 = 256 ∧ (1 / 16 : ℝ) ^ 2 / 2 = 1 / 512 := by norm_num

/-- `|B| = π(λ/8)² = πλ²/64` and `256·64 = 16384` (main.tex l.869). -/
theorem num_256_64 : (256 : ℝ) * 64 = 16384 ∧ (1 / 2 : ℝ) * 64 = 32 := by norm_num

/-- main.tex l.873: `16384/π < 5216`. Needs `π > 3.1412`; uses `π > 3.1415`. -/
theorem num_16384_div_pi : 16384 / π < 5216 := by
  rw [div_lt_iff₀ pi_pos]
  have h := pi_gt_d4
  norm_num at h ⊢
  linarith

/-- main.tex l.873: `32/π < 11`. -/
theorem num_32_div_pi : 32 / π < 11 := by
  rw [div_lt_iff₀ pi_pos]
  linarith [pi_gt_three]

/-- main.tex l.873: `3·(1/2)·(1/2) + (1/2)·(1/2)·256 = 64.75 < 65` (right side of Step 3). -/
theorem num_64_75 :
    (3 : ℝ) * (1 / 2) * (1 / 2) + (1 / 2) * (1 / 2) * 256 = 64.75 ∧ (64.75 : ℝ) < 65 := by
  norm_num

/-- main.tex l.869 to l.873: `5·11 = 55`, `5216/2 = 2608`, `55 + 2608 + 65 = 2728`,
`16·2728 = 43648`, `16·9/4 = 36`. -/
theorem num_constants :
    (5 : ℝ) * 11 = 55 ∧ (5216 : ℝ) / 2 = 2608 ∧ (55 : ℝ) + 2608 + 65 = 2728 ∧
      (16 : ℝ) * 2728 = 43648 ∧ (16 : ℝ) * (9 / 4) = 36 := by
  norm_num

/-- main.tex l.873: `64.75 < 65`. -/
theorem num_64_75_lt_65 : (64.75 : ℝ) < 65 := by norm_num

/-- main.tex l.869: `5·11 = 55` (`5W·mean_B δ² ≤ 55 C_Q W T`). -/
theorem num_5_11 : (5 : ℝ) * 11 = 55 := by norm_num

/-- main.tex l.869: `5216/2 = 2608` (`(W/2)β₁ ≤ 2608 C_Q W T`). -/
theorem num_5216_half : (5216 : ℝ) / 2 = 2608 := by norm_num

/-- main.tex l.873: `55 + 2608 + 65 = 2728`. -/
theorem num_sum_2728 : (55 : ℝ) + 2608 + 65 = 2728 := by norm_num

/-- main.tex l.873: `16·2728 = 43648`. -/
theorem num_16_2728 : (16 : ℝ) * 2728 = 43648 := by norm_num

/-- main.tex l.871: `16·(9/4) = 36` (the coefficient of `d²/c_N`). -/
theorem num_16_9_4 : (16 : ℝ) * (9 / 4) = 36 := by norm_num

/-- main.tex l.871: with `T ≤ 1/(2·10⁴ C_Q)` the bracket `1 − 5216 C_Q T` is at least `1/2`;
numerically `1 − 5216/(2·10⁴) ≥ 1/2`. -/
theorem num_bracket : (1 / 2 : ℝ) ≤ 1 - 5216 / (2 * 10 ^ 4) := by norm_num

/-- main.tex l.871: `ρ² = (2.85λ)² ≤ 9λ²`. -/
theorem num_rho_sq : (2.85 : ℝ) ^ 2 ≤ 9 := by norm_num

/-- Radii (main.tex l.867, l.869): support of `ν` in the annulus
(`2.7 ≤ 2.85 − 1/8`, `2.85 + 1/8 ≤ 3`), annulus in `{2.5λ ≤ |k| ≤ 3.2λ}`
(`2.5 ≤ 2.7 − 1/8`, `3 + 1/8 ≤ 3.2`), and `B ⊂ D_{λ/4}(0)` (`1/8 + 1/8 = 1/4`). -/
theorem num_radii :
    (2.7 : ℝ) ≤ 2.85 - 1 / 8 ∧ (2.85 : ℝ) + 1 / 8 ≤ 3 ∧ (2.5 : ℝ) ≤ 2.7 - 1 / 8 ∧
      (3 : ℝ) + 1 / 8 ≤ 3.2 ∧ (1 / 8 : ℝ) + 1 / 8 = 1 / 4 := by
  norm_num

/-- Density constant (main.tex l.869, proof_extremal_reduction.md l.83):
`4/(π·2.85) ≤ 1/2`. -/
theorem num_density : 4 / (π * 2.85) ≤ 1 / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pi_gt_three]

/-! ## Part 3b. Elementary steps with the analytic inputs as hypotheses -/

/-- Step 2, inner disc (main.tex l.867, referee l.873): if `|k| ≤ λ/4` and `s ≥ 7/8`, then
`t_L(k) = |k|²/(s²λ² + |k|²) ≤ 4/53`. Here `κ = |k|`, `l = λ`. -/
theorem tL_inner (l s κ : ℝ) (hl : 0 < l) (hs : 7 / 8 ≤ s) (hκ : 0 ≤ κ) (hk : κ ≤ l / 4) :
    κ ^ 2 / (s ^ 2 * l ^ 2 + κ ^ 2) ≤ 4 / 53 := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hs2 : 49 / 64 ≤ s ^ 2 := by nlinarith
  have hk2 : κ ^ 2 ≤ l ^ 2 / 16 := by nlinarith
  have hden : 0 < s ^ 2 * l ^ 2 + κ ^ 2 := by positivity
  rw [div_le_div_iff₀ hden (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right hs2 hl2.le]

/-- Step 2, annulus (main.tex l.867, referee l.873): if `|k| ≥ 2.5λ` and `0 < s ≤ 8/7`, then
`t_L(k) ≥ 1225/1481`. -/
theorem tL_outer (l s κ : ℝ) (hl : 0 < l) (hs0 : 0 < s) (hs : s ≤ 8 / 7) (hk : 2.5 * l ≤ κ) :
    1225 / 1481 ≤ κ ^ 2 / (s ^ 2 * l ^ 2 + κ ^ 2) := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hs2 : s ^ 2 ≤ 64 / 49 := by nlinarith
  have hk2 : 6.25 * l ^ 2 ≤ κ ^ 2 := by nlinarith
  have hden : 0 < s ^ 2 * l ^ 2 + κ ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num) hden]
  nlinarith [mul_le_mul_of_nonneg_right hs2 hl2.le]

/-- Step 2 (main.tex l.863, l.867): `|c*| ≤ λ/8` and `|k − c*| ≤ λ/8` give `|k| ≤ λ/4`
(`B ⊂ D_{λ/4}(0)`). -/
theorem inner_disc_incl (l : ℝ) (c k : ℂ) (hc : ‖c‖ ≤ l / 8) (hk : ‖k - c‖ ≤ l / 8) :
    ‖k‖ ≤ l / 4 := by
  have h := norm_add_le (k - c) c
  rw [sub_add_cancel] at h
  linarith

/-- Step 2 (main.tex l.867): with `|c*| ≤ λ/8`, the annulus
`{2.7λ ≤ |k − c*| ≤ 3λ}` lies in `{2.5λ ≤ |k| ≤ 3.2λ}`. -/
theorem annulus_incl (l : ℝ) (hl : 0 ≤ l) (c k : ℂ) (hc : ‖c‖ ≤ l / 8)
    (hk1 : 2.7 * l ≤ ‖k - c‖) (hk2 : ‖k - c‖ ≤ 3 * l) : 2.5 * l ≤ ‖k‖ ∧ ‖k‖ ≤ 3.2 * l := by
  have h1 := norm_add_le (k - c) c
  rw [sub_add_cancel] at h1
  have h2 := norm_sub_le k c
  constructor <;> linarith

/-- Step 3 (main.tex l.869): with `ρ = 2.85λ`, a point `k` on a circle `∂D_ρ(c)` with
`c ∈ B = D_{λ/8}(c*)` lies in the annulus `{2.7λ ≤ |k − c*| ≤ 3λ}`; so `supp ν ⊂ A`. -/
theorem support_nu_incl (l : ℝ) (hl : 0 ≤ l) (cstar c k : ℂ) (hc : ‖c - cstar‖ ≤ l / 8)
    (hk : ‖k - c‖ = 2.85 * l) : 2.7 * l ≤ ‖k - cstar‖ ∧ ‖k - cstar‖ ≤ 3 * l := by
  have e : k - cstar = (k - c) + (c - cstar) := by ring
  have h1 := norm_add_le (k - c) (c - cstar)
  have h2 := norm_sub_le (k - cstar) (c - cstar)
  rw [← e] at h1
  have e2 : k - cstar - (c - cstar) = k - c := by ring
  rw [e2] at h2
  constructor <;> linarith

/-- Step 2 (main.tex l.867): good points. If `‖P − L‖ = n < 1/16`, `2δ² ≤ n²` and
`|t − t_L| ≤ n`, then `δ² < 1/512` (so `δ² ≤ 1/2`, Lemma Q1 applies), and `t' = t/(1 − δ²)`
satisfies `t' < 1/4` where `t_L ≤ 4/53` and `t' > 3/4` where `t_L ≥ 1225/1481`. -/
theorem good_point (n δ2 t tL : ℝ) (hn0 : 0 ≤ n) (hn : n < 1 / 16) (hδ0 : 0 ≤ δ2)
    (hδ : 2 * δ2 ≤ n ^ 2) (ht : |t - tL| ≤ n) :
    δ2 < 1 / 512 ∧ (tL ≤ 4 / 53 → t / (1 - δ2) < 1 / 4) ∧
      (1225 / 1481 ≤ tL → 3 / 4 < t / (1 - δ2)) := by
  have hn2 : n ^ 2 < 1 / 256 := by nlinarith
  have hδ' : δ2 < 1 / 512 := by linarith
  have ht' := abs_le.mp ht
  have hpos : 0 < 1 - δ2 := by linarith
  refine ⟨hδ', fun h => ?_, fun h => ?_⟩
  · rw [div_lt_iff₀ hpos]
    linarith [ht'.2]
  · rw [lt_div_iff₀ hpos]
    linarith [ht'.1]

/-- Step 3, density of `ν` (main.tex l.869, proof_extremal_reduction.md l.83): with arc length
at most `πλ/8`, `ν ≤ (πλ/8)/(2πρ·π(λ/8)²) = 4/(πρλ)`. -/
theorem density_formula (l ρ : ℝ) (hl : 0 < l) (hρ : 0 < ρ) :
    (π * l / 8) / (2 * π * ρ * (π * (l / 8) ^ 2)) = 4 / (π * ρ * l) := by
  have hπ : π ≠ 0 := pi_ne_zero
  have hl' : l ≠ 0 := hl.ne'
  have hρ' : ρ ≠ 0 := hρ.ne'
  field_simp
  ring

/-- Step 3 (main.tex l.869): at `ρ = 2.85λ`, `4/(πρλ) ≤ 1/(2λ²)`, i.e. `ν ≤ 1/(2λ²)`. -/
theorem density_bound (l : ℝ) (hl : 0 < l) : 4 / (π * (2.85 * l) * l) ≤ 1 / (2 * l ^ 2) := by
  have hπ := pi_gt_three
  have hl2 : 0 < l ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hπ.le hl2.le]

/-- Arc length bound for `ν` (main.tex l.873, proof_extremal_reduction.md l.83): a circle of
radius `ρ` meets a disc of radius `r ≤ ρ` in an arc of chord at most `2r`, whose length
`2ρ·arcsin(r/ρ)` is at most `πr`. -/
theorem arc_bound (r ρ : ℝ) (hr : 0 ≤ r) (hρ : 0 < ρ) (hrρ : r ≤ ρ) :
    2 * ρ * arcsin (r / ρ) ≤ π * r := by
  have h1 : r / ρ ≤ 1 := (div_le_one hρ).mpr hrρ
  have h0 : 0 ≤ r / ρ := div_nonneg hr hρ.le
  have hx0 : 0 ≤ arcsin (r / ρ) := arcsin_nonneg.mpr h0
  have hs := mul_le_sin hx0 (arcsin_le_pi_div_two _)
  rw [sin_arcsin (by linarith) h1] at hs
  have hπ := pi_pos
  have hπ' : π ≠ 0 := pi_ne_zero
  have hρ' : ρ ≠ 0 := hρ.ne'
  have key : arcsin (r / ρ) ≤ π / 2 * (r / ρ) := by
    have e : 2 / π * arcsin (r / ρ) * (π / 2) = arcsin (r / ρ) := by field_simp
    calc arcsin (r / ρ) = 2 / π * arcsin (r / ρ) * (π / 2) := e.symm
      _ ≤ r / ρ * (π / 2) := by gcongr
      _ = π / 2 * (r / ρ) := by ring
  calc 2 * ρ * arcsin (r / ρ) ≤ 2 * ρ * (π / 2 * (r / ρ)) := by gcongr
    _ = π * r := by field_simp

/-- Step 3 (main.tex l.869, proof_extremal_reduction.md l.89): with `β₁ = |bad ∩ B|/|B|`,
`|bad ∩ B| ≤ 256·I`, `|B| = π(λ/8)²` and `I ≤ C_Q λ² T` (Q1), `β₁ ≤ 5216 C_Q T`. -/
theorem beta1_bound (l CQ T I β1 : ℝ) (hl : 0 < l) (hCQ : 0 < CQ) (hT : 0 ≤ T)
    (hI : I ≤ CQ * l ^ 2 * T) (hβ : β1 * (π * (l / 8) ^ 2) ≤ 256 * I) :
    β1 ≤ 5216 * CQ * T := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hπ := pi_gt_d4
  norm_num at hπ
  have h1 : β1 * π * l ^ 2 ≤ 16384 * CQ * T * l ^ 2 := by nlinarith
  have h2 : β1 * π ≤ 16384 * CQ * T := le_of_mul_le_mul_right h1 hl2
  have h3 : 16384 * CQ * T ≤ 5216 * CQ * T * π := by nlinarith [mul_nonneg hCQ.le hT]
  exact le_of_mul_le_mul_right (by linarith) pi_pos

/-- Step 3 (main.tex l.869, proof_extremal_reduction.md l.91): with `δ² ≤ ‖P − L‖²/2`,
`mean_B δ² ≤ (I/2)/|B| ≤ 11 C_Q T`. -/
theorem mean_delta_bound (l CQ T I m : ℝ) (hl : 0 < l) (hCQ : 0 < CQ) (hT : 0 ≤ T)
    (hI : I ≤ CQ * l ^ 2 * T) (hm : m * (π * (l / 8) ^ 2) ≤ I / 2) : m ≤ 11 * CQ * T := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hπ := pi_gt_three
  have h1 : m * π * l ^ 2 ≤ 32 * CQ * T * l ^ 2 := by nlinarith
  have h2 : m * π ≤ 32 * CQ * T := le_of_mul_le_mul_right h1 hl2
  have h3 : 32 * CQ * T ≤ 11 * CQ * T * π := by nlinarith [mul_nonneg hCQ.le hT]
  exact le_of_mul_le_mul_right (by linarith) pi_pos

/-- Step 3, pointwise lower envelope (main.tex l.869, proof_extremal_reduction.md l.89).
`e = 0` at good points, `e = 1` at bad points. From Lemma Q1 (ii) at good points of `B`
(`v ≥ D/4 − 10Wδ²`) and (iii) everywhere (`|v| ≤ W`), with `v = 2u`:
`u ≥ (D/8)(1 − e) − 5Wδ² − (W/2)e`. Averaging over `B` gives the paper's lower bound. -/
theorem envelope_lower (u D W δ2 e : ℝ) (hW : 0 ≤ W) (hδ : 0 ≤ δ2) (he : e = 0 ∨ e = 1)
    (hgood : e = 0 → D / 4 - 10 * W * δ2 ≤ 2 * u) (hiii : |2 * u| ≤ W) :
    D / 8 * (1 - e) - 5 * W * δ2 - W / 2 * e ≤ u := by
  have h3 := abs_le.mp hiii
  rcases he with rfl | rfl
  · have := hgood rfl
    linarith
  · nlinarith [mul_nonneg hW hδ]

/-- Step 3, pointwise upper envelope (main.tex l.869, proof_extremal_reduction.md l.95):
from Lemma Q1 (i) at good points of the annulus and (iii), `u ≤ 3Wδ² + (W/2)e`. -/
theorem envelope_upper (u W δ2 e : ℝ) (hW : 0 ≤ W) (hδ : 0 ≤ δ2) (he : e = 0 ∨ e = 1)
    (hgood : e = 0 → 2 * u ≤ 6 * W * δ2) (hiii : |2 * u| ≤ W) :
    u ≤ 3 * W * δ2 + W / 2 * e := by
  have h3 := abs_le.mp hiii
  rcases he with rfl | rfl
  · have := hgood rfl
    linarith
  · nlinarith [mul_nonneg hW hδ]

/-- Step 3, left side (main.tex l.869): from the averaged envelope
`mean_B u ≥ (D/8)(1 − β₁) − 5W·mean_B δ² − (W/2)β₁`, `β₁ ≤ 5216 C_Q T` and
`mean_B δ² ≤ 11 C_Q T`: `mean_B u ≥ (D/8)(1 − 5216 C_Q T) − 55 C_Q W T − 2608 C_Q W T`. -/
theorem step3_left (D W CQ T β1 m meanu : ℝ) (hD : 0 ≤ D) (hW : 0 ≤ W)
    (hβ : β1 ≤ 5216 * CQ * T) (hm : m ≤ 11 * CQ * T)
    (hmean : D / 8 * (1 - β1) - 5 * W * m - W / 2 * β1 ≤ meanu) :
    D / 8 * (1 - 5216 * CQ * T) - 55 * CQ * W * T - 2608 * CQ * W * T ≤ meanu := by
  nlinarith [mul_le_mul_of_nonneg_left hβ hD, mul_le_mul_of_nonneg_left hm hW,
    mul_le_mul_of_nonneg_left hβ hW]

/-- Step 3, right side (main.tex l.869, proof_extremal_reduction.md l.95): from
`∫u dν ≤ 3W ∫_good δ² dν + (W/2) ν(bad)`, `∫_good δ² dν ≤ (1/(2λ²))(I/2)`,
`ν(bad) ≤ (1/(2λ²))·256 I` and `I ≤ C_Q λ² T`: `∫u dν ≤ 64.75 C_Q W T ≤ 65 C_Q W T`. -/
theorem step3_right (W l I CQ T J νbad intu : ℝ) (hW : 0 ≤ W) (hl : 0 < l) (hCQ : 0 ≤ CQ)
    (hT : 0 ≤ T) (hI : I ≤ CQ * l ^ 2 * T) (hJ : J ≤ 1 / (2 * l ^ 2) * (I / 2))
    (hν : νbad ≤ 1 / (2 * l ^ 2) * (256 * I)) (hint : intu ≤ 3 * W * J + W / 2 * νbad) :
    intu ≤ 65 * CQ * W * T := by
  have hl2 : 0 < l ^ 2 := by positivity
  have e1 : 3 * W * J ≤ 3 * W * (1 / (2 * l ^ 2) * (I / 2)) :=
    mul_le_mul_of_nonneg_left hJ (by linarith)
  have e2 : W / 2 * νbad ≤ W / 2 * (1 / (2 * l ^ 2) * (256 * I)) :=
    mul_le_mul_of_nonneg_left hν (by linarith)
  have key : W * I / l ^ 2 ≤ CQ * W * T := by
    rw [div_le_iff₀ hl2]
    nlinarith [mul_le_mul_of_nonneg_left hI hW]
  have eq : 3 * W * (1 / (2 * l ^ 2) * (I / 2)) + W / 2 * (1 / (2 * l ^ 2) * (256 * I)) =
      64.75 * (W * I / l ^ 2) := by
    have hl' : l ≠ 0 := hl.ne'
    field_simp
    ring
  have hpos : 0 ≤ CQ * W * T := mul_nonneg (mul_nonneg hCQ hW) hT
  nlinarith

/-- Step 3, assembly (main.tex l.869 to l.871): the mean value inequality averaged over `B`,
`mean_B u ≤ ∫u dν + d²Wρ²/4`, with the two sides of Step 3 gives the display
`(D/8)(1 − 5216 C_Q T) ≤ 2728 C_Q W T + d²Wρ²/4` (`55 + 2608 + 65 = 2728`). -/
theorem step3_assembly (D W CQ T d ρ meanu intu : ℝ)
    (hmv : meanu ≤ intu + d ^ 2 * W * ρ ^ 2 / 4)
    (hL : D / 8 * (1 - 5216 * CQ * T) - 55 * CQ * W * T - 2608 * CQ * W * T ≤ meanu)
    (hR : intu ≤ 65 * CQ * W * T) :
    D / 8 * (1 - 5216 * CQ * T) ≤ 2728 * CQ * W * T + d ^ 2 * W * ρ ^ 2 / 4 := by
  linarith

/-- Step 4 input (main.tex l.871): `ρ = 2.85λ` and Theorem R (`c_N λ² ≤ T`, `c_N > 0`) give
`ρ² ≤ 9λ² ≤ 9T/c_N`. -/
theorem rho_sq_bound (l T cN : ℝ) (hcN : 0 < cN) (hR : cN * l ^ 2 ≤ T) :
    (2.85 * l) ^ 2 ≤ 9 * T / cN := by
  rw [le_div_iff₀ hcN]
  have h : (2.85 * l) ^ 2 ≤ 9 * l ^ 2 := by nlinarith [sq_nonneg l]
  nlinarith [mul_le_mul_of_nonneg_left h hcN.le]

/-! ## Part 2. Step 4 -/

/-- **Step 4** (main.tex l.871, proof_extremal_reduction.md l.97 to l.103). From the display
`(D/8)(1 − 5216 C_Q T) ≤ 2728 C_Q W T + d²Wρ²/4`, `T ≤ 1/(2·10⁴ C_Q)` and
`ρ² ≤ 9T/c_N` (from `ρ = 2.85λ`, `ρ² ≤ 9λ²` and Theorem R), conclude
`r = D/W ≤ (43648 C_Q + 36 d²/c_N)·T`. -/
theorem step4 (D W CQ cN T d ρ : ℝ) (hD : 0 ≤ D) (hW : 0 < W) (hCQ : 0 < CQ) (hcN : 0 < cN)
    (hT : T ≤ 1 / (2 * 10 ^ 4 * CQ)) (hρ : ρ ^ 2 ≤ 9 * T / cN)
    (hdisp : D / 8 * (1 - 5216 * CQ * T) ≤ 2728 * CQ * W * T + d ^ 2 * W * ρ ^ 2 / 4) :
    D / W ≤ (43648 * CQ + 36 * d ^ 2 / cN) * T := by
  have h1 : CQ * T ≤ 1 / (2 * 10 ^ 4) := by
    rw [le_div_iff₀ (by positivity)] at hT
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have hbr : 1 / 2 ≤ 1 - 5216 * CQ * T := by nlinarith
  have h2 : D / 16 ≤ D / 8 * (1 - 5216 * CQ * T) := by nlinarith
  have hdW : 0 ≤ d ^ 2 * W := mul_nonneg (sq_nonneg d) hW.le
  have h3 : d ^ 2 * W * ρ ^ 2 / 4 ≤ d ^ 2 * W * (9 * T / cN) / 4 := by
    have := mul_le_mul_of_nonneg_left hρ hdW
    linarith
  have e3 : d ^ 2 * W * (9 * T / cN) / 4 = 9 / 4 * (d ^ 2 * W * T / cN) := by ring
  have h4 : D ≤ 43648 * CQ * W * T + 36 * (d ^ 2 * W * T / cN) := by linarith
  rw [div_le_iff₀ hW]
  have e : (43648 * CQ + 36 * d ^ 2 / cN) * T * W =
      43648 * CQ * W * T + 36 * (d ^ 2 * W * T / cN) := by ring
  rw [e]
  exact h4

/-- Steps 3 and 4 chained (main.tex l.869 to l.871): the elementary pieces above fit together.
Inputs are the analytic facts of Steps 1 to 3 as hypotheses: Theorem R `c_N λ² ≤ T`, (Q1)
`I ≤ C_Q λ² T`, Chebyshev `β₁|B| ≤ 256 I`, `mean_B δ²·|B| ≤ I/2`, the averaged envelopes,
the bounds through the density `ν ≤ 1/(2λ²)`, and the averaged mean value inequality with
`ρ = 2.85λ`. Conclusion: `D/W ≤ (43648 C_Q + 36 d²/c_N) T`. -/
theorem steps3_4_chain (l D W CQ cN T d I β1 m meanu intu J νbad : ℝ) (hl : 0 < l)
    (hD : 0 ≤ D) (hW : 0 < W) (hCQ : 0 < CQ) (hcN : 0 < cN) (hR : cN * l ^ 2 ≤ T)
    (hTs : T ≤ 1 / (2 * 10 ^ 4 * CQ)) (hI : I ≤ CQ * l ^ 2 * T)
    (hβ : β1 * (π * (l / 8) ^ 2) ≤ 256 * I) (hm : m * (π * (l / 8) ^ 2) ≤ I / 2)
    (hmean : D / 8 * (1 - β1) - 5 * W * m - W / 2 * β1 ≤ meanu)
    (hJ : J ≤ 1 / (2 * l ^ 2) * (I / 2)) (hν : νbad ≤ 1 / (2 * l ^ 2) * (256 * I))
    (hint : intu ≤ 3 * W * J + W / 2 * νbad)
    (hmv : meanu ≤ intu + d ^ 2 * W * (2.85 * l) ^ 2 / 4) :
    D / W ≤ (43648 * CQ + 36 * d ^ 2 / cN) * T := by
  have hT : 0 ≤ T := le_trans (by positivity) hR
  have hb := beta1_bound l CQ T I β1 hl hCQ hT hI hβ
  have hmd := mean_delta_bound l CQ T I m hl hCQ hT hI hm
  have hL := step3_left D W CQ T β1 m meanu hD hW.le hb hmd hmean
  have hRt := step3_right W l I CQ T J νbad intu hW.le hl hCQ.le hT hI hJ hν hint
  have hdisp := step3_assembly D W CQ T d (2.85 * l) meanu intu hmv hL hRt
  exact step4 D W CQ cN T d (2.85 * l) hD hW hCQ hcN hTs (rho_sq_bound l T cN hcN hR) hdisp

/-! ## Part 3c. Opening and closing of the proof, embedded disc case -/

/-- Opening of the proof (main.tex l.863): if `T > δ'` then `T > δ' r`, since `0 ≤ r ≤ 1`
(and `δ' > 0`). -/
theorem large_T (T r δ' : ℝ) (hδ : 0 < δ') (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hT : δ' < T) :
    δ' * r < T := by
  nlinarith

/-- **Theorem F′, constant assembly** (main.tex l.440 to l.446 with l.863): if
`T ≤ δ' = min(δ_Q, 1/(2·10⁴C_Q))` implies `r ≤ (43648 C_Q + 36d²/c_N) T` (Steps 1 to 4),
then `T ≥ c·r` with `c = min(δ_Q, 1/(2·10⁴ C_Q), 1/(43648 C_Q + 36 d²/c_N))`. -/
theorem Fprime_constant (T r δQ CQ cN d : ℝ) (hδQ : 0 < δQ) (hCQ : 0 < CQ) (hcN : 0 < cN)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hsteps : T ≤ min δQ (1 / (2 * 10 ^ 4 * CQ)) → r ≤ (43648 * CQ + 36 * d ^ 2 / cN) * T) :
    min δQ (min (1 / (2 * 10 ^ 4 * CQ)) (1 / (43648 * CQ + 36 * d ^ 2 / cN))) * r ≤ T := by
  have hK : 0 < 43648 * CQ + 36 * d ^ 2 / cN := by
    have := div_nonneg (by positivity : (0 : ℝ) ≤ 36 * d ^ 2) hcN.le
    linarith
  have ha : 0 < 1 / (2 * 10 ^ 4 * CQ) := by positivity
  have hb : 0 < 1 / (43648 * CQ + 36 * d ^ 2 / cN) := one_div_pos.mpr hK
  set c := min δQ (min (1 / (2 * 10 ^ 4 * CQ)) (1 / (43648 * CQ + 36 * d ^ 2 / cN))) with hc
  have hc0 : 0 < c := lt_min hδQ (lt_min ha hb)
  have hcδ : c ≤ min δQ (1 / (2 * 10 ^ 4 * CQ)) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hcb : c ≤ 1 / (43648 * CQ + 36 * d ^ 2 / cN) := (min_le_right _ _).trans (min_le_right _ _)
  by_cases h : T ≤ min δQ (1 / (2 * 10 ^ 4 * CQ))
  · have hr := hsteps h
    calc c * r ≤ 1 / (43648 * CQ + 36 * d ^ 2 / cN) * r := mul_le_mul_of_nonneg_right hcb hr0
      _ ≤ 1 / (43648 * CQ + 36 * d ^ 2 / cN) * ((43648 * CQ + 36 * d ^ 2 / cN) * T) :=
          mul_le_mul_of_nonneg_left hr hb.le
      _ = T := by rw [one_div, inv_mul_cancel_left₀ hK.ne']
  · push Not at h
    have : c * r ≤ c := mul_le_of_le_one_right hc0.le hr1
    linarith

/-- Embedded disc case (main.tex l.854): if `3.2λ ≥ π`, Theorem R (`T ≥ c_N λ²`) gives
`T ≥ c_N (π/3.2)² r`; this is at least `c·r` provided `1/(43648 C_Q + 36d²/c_N) ≤ c_N(π/3.2)²`,
which holds for `d ≥ 1` (the range `d` of main.tex l.98 to l.100 is a positive integer for a
nonconstant `H`, so this holds automatically; main.tex l.854 leaves the comparison implicit). -/
theorem embedded_const (CQ cN d : ℝ) (hCQ : 0 < CQ) (hcN : 0 < cN) (hd : 1 ≤ d) :
    1 / (43648 * CQ + 36 * d ^ 2 / cN) ≤ cN * (π / 3.2) ^ 2 := by
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hq : 0 < 36 * d ^ 2 / cN := by positivity
  have hK : 36 * d ^ 2 / cN ≤ 43648 * CQ + 36 * d ^ 2 / cN := by linarith
  have h1 : 1 / (43648 * CQ + 36 * d ^ 2 / cN) ≤ 1 / (36 * d ^ 2 / cN) :=
    one_div_le_one_div_of_le hq hK
  have h2 : 1 / (36 * d ^ 2 / cN) = cN / (36 * d ^ 2) := by
    rw [one_div_div]
  have h3 : cN / (36 * d ^ 2) ≤ cN / 36 :=
    div_le_div_of_nonneg_left hcN.le (by norm_num) (by linarith)
  have hπ := pi_gt_three
  have h4 : (3 / 3.2 : ℝ) ≤ π / 3.2 := by
    apply div_le_div_of_nonneg_right hπ.le (by norm_num)
  have h5 : ((3 : ℝ) / 3.2) ^ 2 ≤ (π / 3.2) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) h4 2
  have h6 : cN / 36 ≤ cN * (π / 3.2) ^ 2 := by
    have : (1 : ℝ) / 36 ≤ (π / 3.2) ^ 2 := by
      have : (1 : ℝ) / 36 ≤ ((3 : ℝ) / 3.2) ^ 2 := by norm_num
      linarith
    have := mul_le_mul_of_nonneg_left this hcN.le
    linarith
  linarith

/-- Embedded disc case, full (main.tex l.854): `T ≥ c_N λ²` (Theorem R), `3.2λ ≥ π`,
`0 ≤ r ≤ 1`, `d ≥ 1` give `T ≥ c·r` with the constant `c` of Theorem F′. -/
theorem embedded_case (T l r δQ CQ cN d : ℝ) (hδQ : 0 < δQ) (hCQ : 0 < CQ) (hcN : 0 < cN)
    (hd : 1 ≤ d) (hl : 0 ≤ l) (hR : cN * l ^ 2 ≤ T) (hπl : π ≤ 3.2 * l) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    min δQ (min (1 / (2 * 10 ^ 4 * CQ)) (1 / (43648 * CQ + 36 * d ^ 2 / cN))) * r ≤ T := by
  have hc := embedded_const CQ cN d hCQ hcN hd
  have hcle : min δQ (min (1 / (2 * 10 ^ 4 * CQ)) (1 / (43648 * CQ + 36 * d ^ 2 / cN))) ≤
      cN * (π / 3.2) ^ 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans hc
  have hpl : π / 3.2 ≤ l := by
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hsq : (π / 3.2) ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (by positivity) hpl 2
  have h1 : cN * (π / 3.2) ^ 2 ≤ cN * l ^ 2 := mul_le_mul_of_nonneg_left hsq hcN.le
  have hc0 : 0 ≤ cN * (π / 3.2) ^ 2 := by positivity
  have h2 : cN * (π / 3.2) ^ 2 * r ≤ cN * (π / 3.2) ^ 2 := mul_le_of_le_one_right hc0 hr1
  have h3 := mul_le_mul_of_nonneg_right hcle hr0
  linarith

/-! ## Part 1. Lemma Q1 (pointwise lemma, main.tex l.856 to l.861) -/

section LemmaQ1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The out of plane part `η = (1 − p_Π)ψ` for the plane `Π = span(â, b̂)` with orthonormal
basis `(â, b̂)`: `p_Π ψ = ⟨â,ψ⟩â + ⟨b̂,ψ⟩b̂`. -/
noncomputable def outOfPlane (a b ψ : E) : E := ψ - (⟪a, ψ⟫ • a + ⟪b, ψ⟫ • b)

/-- `v = ⟨b̂, M b̂⟩ − ⟨â, M â⟩` (real part; it is real for symmetric `M`). -/
noncomputable def vdiff (M : E →ₗ[ℂ] E) (a b : E) : ℝ := (⟪b, M b⟫).re - (⟪a, M a⟫).re

lemma inner_self_of_norm_one {u : E} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hu]
  simp

/-- `η = (1 − p_Π)ψ` is orthogonal to the plane: `⟨â, η⟩ = ⟨b̂, η⟩ = 0`. -/
theorem outOfPlane_orth (a b ψ : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    ⟪a, outOfPlane a b ψ⟫ = 0 ∧ ⟪b, outOfPlane a b ψ⟫ = 0 := by
  have haa := inner_self_of_norm_one (E := E) ha
  have hbb := inner_self_of_norm_one (E := E) hb
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  unfold outOfPlane
  constructor <;>
  · simp only [inner_sub_right, inner_add_right, inner_smul_right, haa, hbb, hab, hba]
    ring

/-- Expansion of the form `q(z) = ⟨z, M z⟩` on `c₁x + c₂y` (`M` symmetric). -/
lemma form_expand (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (c₁ c₂ : ℂ) (x y : E) :
    (⟪c₁ • x + c₂ • y, M (c₁ • x + c₂ • y)⟫).re =
      Complex.normSq c₁ * (⟪x, M x⟫).re + Complex.normSq c₂ * (⟪y, M y⟫).re
        + 2 * (conj c₁ * c₂ * ⟪x, M y⟫).re := by
  have hyx : ⟪y, M x⟫ = conj ⟪x, M y⟫ := by
    rw [← hM y x]
    exact (inner_conj_symm (M y) x).symm
  have key : ⟪c₁ • x + c₂ • y, M (c₁ • x + c₂ • y)⟫ =
      (Complex.normSq c₁ : ℂ) * ⟪x, M x⟫ + (Complex.normSq c₂ : ℂ) * ⟪y, M y⟫
        + (conj c₁ * c₂ * ⟪x, M y⟫ + conj (conj c₁ * c₂ * ⟪x, M y⟫)) := by
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, hyx, map_mul, starRingEnd_self_apply]
    ring
  rw [key]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re]
  ring

/-- Cauchy Schwarz for the positive semidefinite form of a symmetric `M`:
`|⟨x, M y⟩|² ≤ ⟨x, M x⟩⟨y, M y⟩`. -/
lemma form_cs (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (hM0 : ∀ z, 0 ≤ (⟪z, M z⟫).re) (x y : E) :
    Complex.normSq ⟪x, M y⟫ ≤ (⟪x, M x⟫).re * (⟪y, M y⟫).re := by
  have h : ∀ t : ℝ, 0 ≤ (Complex.normSq ⟪x, M y⟫ * (⟪x, M x⟫).re) * (t * t)
      + (2 * Complex.normSq ⟪x, M y⟫) * t + (⟪y, M y⟫).re := by
    intro t
    have h0 := hM0 (((t : ℂ) * ⟪x, M y⟫) • x + (1 : ℂ) • y)
    rw [form_expand M hM] at h0
    have e1 : Complex.normSq ((t : ℂ) * ⟪x, M y⟫) = t * t * Complex.normSq ⟪x, M y⟫ := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
    have e2 : (conj ((t : ℂ) * ⟪x, M y⟫) * 1 * ⟪x, M y⟫).re = t * Complex.normSq ⟪x, M y⟫ := by
      rw [mul_one, map_mul, Complex.conj_ofReal, mul_assoc, Complex.re_ofReal_mul,
        ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [e1, e2, Complex.normSq_one] at h0
    nlinarith [h0]
  have hd := discrim_le_zero h
  rw [discrim] at hd
  have hn : 0 ≤ Complex.normSq ⟪x, M y⟫ := Complex.normSq_nonneg _
  have hP := hM0 x
  have hX := hM0 y
  by_contra hcon
  push Not at hcon
  have hPX : 0 ≤ (⟪x, M x⟫).re * (⟪y, M y⟫).re := mul_nonneg hP hX
  have hZ : 0 < Complex.normSq ⟪x, M y⟫ := lt_of_le_of_lt hPX hcon
  have := mul_lt_mul_of_pos_left hcon hZ
  nlinarith

/-- `⟨ψ − η, M(ψ − η)⟩ = ⟨η, M η⟩` when `M ψ = 0` and `M` is symmetric. -/
lemma form_sub_kernel (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (ψ η : E) (hMψ : M ψ = 0) :
    ⟪ψ - η, M (ψ - η)⟫ = ⟪η, M η⟫ := by
  rw [map_sub, hMψ, zero_sub, inner_neg_right, inner_sub_left, ← hM ψ η, hMψ, inner_zero_left]
  ring

/-- The scalar core of Lemma Q1. `x = |⟨â,ψ⟩|²`, `y = |⟨b̂,ψ⟩|²`, `x + y = 1 − δ²`,
`P = ⟨φ', Mφ'⟩ ≤ Wδ²`, `X = ⟨χ', Mχ'⟩ ≥ 0`, `C² ≤ xyPX` (Cauchy Schwarz) and the identity
`(x + y)² v = (y − x)(P − X) + 4C`. -/
lemma q1_real (x y P X C W D e v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y = 1 - e)
    (he : e ≤ 1 / 2) (hP0 : 0 ≤ P) (hP : P ≤ W * e) (hX0 : 0 ≤ X) (hC : C ^ 2 ≤ x * y * P * X)
    (hv : (x + y) ^ 2 * v = (y - x) * (P - X) + 4 * C) :
    (3 / 4 ≤ y / (1 - e) → v ≤ 6 * W * e) ∧
      (y / (1 - e) ≤ 1 / 4 → D * (x + y) ≤ X → D / 4 - 10 * W * e ≤ v) := by
  have hs0 : 0 < x + y := by linarith
  have hs2 : 1 / 2 ≤ x + y := by linarith
  have hpos : 0 < 1 - e := by linarith
  have hPX : 0 ≤ P * X := mul_nonneg hP0 hX0
  have hxy : 4 * (x * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have hC2 : 16 * C ^ 2 ≤ 4 * (x + y) ^ 2 * (P * X) := by
    nlinarith [mul_le_mul_of_nonneg_right hxy hPX]
  constructor
  · intro ht
    rw [le_div_iff₀ hpos] at ht
    have hA : 4 * C ≤ (x + y) * (X / 2 + 2 * P) := by
      have h1 : 4 * (P * X) ≤ (X / 2 + 2 * P) ^ 2 := by nlinarith [sq_nonneg (X / 2 - 2 * P)]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (x + y))
      have hsq : (4 * C) ^ 2 ≤ ((x + y) * (X / 2 + 2 * P)) ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hs0.le (by linarith))).2
    have hyx1 : (x + y) / 2 ≤ y - x := by linarith
    have hyx2 : y - x ≤ x + y := by linarith
    have hmain : (x + y) ^ 2 * v ≤ 3 * (x + y) * P := by
      rw [hv]
      nlinarith [mul_le_mul_of_nonneg_right hyx2 hP0, mul_le_mul_of_nonneg_right hyx1 hX0]
    have h5 : (x + y) * v ≤ 3 * P := by
      have : (x + y) * ((x + y) * v) ≤ (x + y) * (3 * P) := by
        calc (x + y) * ((x + y) * v) = (x + y) ^ 2 * v := by ring
          _ ≤ 3 * (x + y) * P := hmain
          _ = (x + y) * (3 * P) := by ring
      exact le_of_mul_le_mul_left this hs0
    have h6 : (x + y) * (v - 6 * P) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 hP0]
    have h7 : v - 6 * P ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hs0 hc]
    linarith
  · intro ht hgapX
    rw [div_le_iff₀ hpos] at ht
    have hB : -((x + y) * (X / 4 + 4 * P)) ≤ 4 * C := by
      have h1 : 4 * (P * X) ≤ (X / 4 + 4 * P) ^ 2 := by nlinarith [sq_nonneg (X / 4 - 4 * P)]
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (x + y))
      have hsq : (4 * C) ^ 2 ≤ ((x + y) * (X / 4 + 4 * P)) ^ 2 := by nlinarith
      exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hs0.le (by linarith))).1
    have hxy1 : (x + y) / 2 ≤ x - y := by linarith
    have hxy2 : x - y ≤ x + y := by linarith
    have hmain : (x + y) * (X / 4 - 5 * P) ≤ (x + y) ^ 2 * v := by
      rw [hv]
      nlinarith [mul_le_mul_of_nonneg_right hxy2 hP0, mul_le_mul_of_nonneg_right hxy1 hX0]
    have h1 : X / 4 - 5 * P ≤ (x + y) * v := by
      have : (x + y) * (X / 4 - 5 * P) ≤ (x + y) * ((x + y) * v) := by
        calc (x + y) * (X / 4 - 5 * P) ≤ (x + y) ^ 2 * v := hmain
          _ = (x + y) * ((x + y) * v) := by ring
      exact le_of_mul_le_mul_left this hs0
    have h7 : 0 ≤ (x + y) * (v - D / 4 + 10 * P) := by
      nlinarith [mul_le_mul_of_nonneg_left hs2 hP0]
    have h8 : 0 ≤ v - D / 4 + 10 * P := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hs0 (by linarith : 0 < -(v - D / 4 + 10 * P))]
    linarith

/-- Lemma Q1 (iii) (main.tex l.857): `|v| ≤ W` for every `δ`, from `0 ≤ M ≤ W` and unit
`â, b̂`. -/
theorem lemma_Q1_iii (M : E →ₗ[ℂ] E) (W : ℝ) (hM0 : ∀ x, 0 ≤ (⟪x, M x⟫).re)
    (hMW : ∀ x, (⟪x, M x⟫).re ≤ W * ‖x‖ ^ 2) (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    |vdiff M a b| ≤ W := by
  have h1 := hM0 a
  have h2 := hM0 b
  have h3 := hMW a
  have h4 := hMW b
  rw [ha, one_pow, mul_one] at h3
  rw [hb, one_pow, mul_one] at h4
  unfold vdiff
  rw [abs_le]
  constructor <;> linarith

/-- Lemma Q1 (i), (ii) with `α = ⟨â,ψ⟩`, `β = ⟨b̂,ψ⟩` as variables. -/
lemma lemma_Q1_core (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (W D : ℝ)
    (hM0 : ∀ x, 0 ≤ (⟪x, M x⟫).re) (hMW : ∀ x, (⟪x, M x⟫).re ≤ W * ‖x‖ ^ 2)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hMψ : M ψ = 0)
    (hgap : ∀ x, D * (‖x‖ ^ 2 - ‖⟪ψ, x⟫‖ ^ 2) ≤ (⟪x, M x⟫).re)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0)
    (α β : ℂ) (hα : ⟪a, ψ⟫ = α) (hβ : ⟪b, ψ⟫ = β)
    (hδ : ‖ψ - (α • a + β • b)‖ ^ 2 ≤ 1 / 2) :
    (3 / 4 ≤ Complex.normSq β / (1 - ‖ψ - (α • a + β • b)‖ ^ 2) →
        vdiff M a b ≤ 6 * W * ‖ψ - (α • a + β • b)‖ ^ 2) ∧
      (Complex.normSq β / (1 - ‖ψ - (α • a + β • b)‖ ^ 2) ≤ 1 / 4 →
        D / 4 - 10 * W * ‖ψ - (α • a + β • b)‖ ^ 2 ≤ vdiff M a b) := by
  have haa := inner_self_of_norm_one (E := E) ha
  have hbb := inner_self_of_norm_one (E := E) hb
  have hψψ := inner_self_of_norm_one (E := E) hψ
  have hba : ⟪b, a⟫ = 0 := inner_eq_zero_symm.mp hab
  have hψa : ⟪ψ, a⟫ = conj α := by rw [← hα, inner_conj_symm]
  have hψb : ⟪ψ, b⟫ = conj β := by rw [← hβ, inner_conj_symm]
  -- F1: ‖η‖² = 1 − |α|² − |β|²
  have hF1c : ⟪ψ - (α • a + β • b), ψ - (α • a + β • b)⟫ = 1 - conj α * α - conj β * β := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, haa, hbb, hab, hba, hψψ, hψa, hψb, hα, hβ]
    ring
  have hF1 : ‖ψ - (α • a + β • b)‖ ^ 2 = 1 - Complex.normSq α - Complex.normSq β := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ψ - (α • a + β • b))
    rw [hF1c, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at h
    have h2 : ((‖ψ - (α • a + β • b)‖ ^ 2 : ℝ) : ℂ) =
        ((1 - Complex.normSq α - Complex.normSq β : ℝ) : ℂ) := by
      push_cast
      exact h.symm
    exact Complex.ofReal_injective h2
  -- the vector χ' ⊥ ψ in the plane
  have hχψ : ⟪ψ, (-(conj β)) • a + (conj α) • b⟫ = 0 := by
    simp only [inner_add_right, inner_smul_right, hψa, hψb]
    ring
  have hχc : ⟪(-(conj β)) • a + (conj α) • b, (-(conj β)) • a + (conj α) • b⟫ =
      conj α * α + conj β * β := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, haa, hbb,
      hab, hba, map_neg, starRingEnd_self_apply]
    ring
  have hχn : ‖(-(conj β)) • a + (conj α) • b‖ ^ 2 = Complex.normSq α + Complex.normSq β := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((-(conj β)) • a + (conj α) • b)
    rw [hχc, ← Complex.normSq_eq_conj_mul_self, ← Complex.normSq_eq_conj_mul_self] at h
    have h2 : ((‖(-(conj β)) • a + (conj α) • b‖ ^ 2 : ℝ) : ℂ) =
        ((Complex.normSq α + Complex.normSq β : ℝ) : ℂ) := by
      push_cast
      exact h.symm
    exact Complex.ofReal_injective h2
  have hX_gap : D * (Complex.normSq α + Complex.normSq β) ≤
      (⟪(-(conj β)) • a + (conj α) • b, M ((-(conj β)) • a + (conj α) • b)⟫).re := by
    have h := hgap ((-(conj β)) • a + (conj α) • b)
    rw [hχn, hχψ, norm_zero] at h
    have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h0, sub_zero] at h
    exact h
  -- P = q(p_Π ψ) = q(η)
  have hPη : ⟪α • a + β • b, M (α • a + β • b)⟫ =
      ⟪ψ - (α • a + β • b), M (ψ - (α • a + β • b))⟫ := by
    have h := form_sub_kernel M hM ψ (ψ - (α • a + β • b)) hMψ
    rwa [sub_sub_cancel] at h
  have hP0 : 0 ≤ (⟪α • a + β • b, M (α • a + β • b)⟫).re := hM0 _
  have hPW : (⟪α • a + β • b, M (α • a + β • b)⟫).re ≤ W * ‖ψ - (α • a + β • b)‖ ^ 2 := by
    rw [hPη]
    exact hMW _
  have hX0 : 0 ≤ (⟪(-(conj β)) • a + (conj α) • b, M ((-(conj β)) • a + (conj α) • b)⟫).re :=
    hM0 _
  -- the identity
  have hid : (((Complex.normSq α + Complex.normSq β) ^ 2 : ℝ) : ℂ) * (⟪b, M b⟫ - ⟪a, M a⟫) =
      ((Complex.normSq β - Complex.normSq α : ℝ) : ℂ) *
          (⟪α • a + β • b, M (α • a + β • b)⟫ -
            ⟪(-(conj β)) • a + (conj α) • b, M ((-(conj β)) • a + (conj α) • b)⟫)
        + ((2 : ℝ) : ℂ) * (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫
          + conj α * conj β * ⟪(-(conj β)) • a + (conj α) • b, M (α • a + β • b)⟫) := by
    push_cast
    rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, map_neg, starRingEnd_self_apply]
    ring
  have hre := congrArg Complex.re hid
  simp only [Complex.re_ofReal_mul, Complex.sub_re, Complex.add_re] at hre
  have hsym : conj α * conj β * ⟪(-(conj β)) • a + (conj α) • b, M (α • a + β • b)⟫ =
      conj (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫) := by
    rw [map_mul, map_mul, inner_conj_symm, hM _ _]
  rw [hsym, Complex.conj_re] at hre
  -- Cauchy Schwarz
  have hcs := form_cs M hM hM0 (α • a + β • b) ((-(conj β)) • a + (conj α) • b)
  have hC : (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫).re ^ 2 ≤
      Complex.normSq α * Complex.normSq β *
        (⟪α • a + β • b, M (α • a + β • b)⟫).re *
        (⟪(-(conj β)) • a + (conj α) • b, M ((-(conj β)) • a + (conj α) • b)⟫).re := by
    have e := Complex.normSq_apply (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫)
    rw [Complex.normSq_mul, Complex.normSq_mul] at e
    have hab0 : 0 ≤ Complex.normSq α * Complex.normSq β :=
      mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have := mul_le_mul_of_nonneg_left hcs hab0
    nlinarith [mul_self_nonneg
      (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫).im]
  have hcore := q1_real (Complex.normSq α) (Complex.normSq β)
    (⟪α • a + β • b, M (α • a + β • b)⟫).re
    (⟪(-(conj β)) • a + (conj α) • b, M ((-(conj β)) • a + (conj α) • b)⟫).re
    (α * β * ⟪α • a + β • b, M ((-(conj β)) • a + (conj α) • b)⟫).re W D
    (‖ψ - (α • a + β • b)‖ ^ 2) (vdiff M a b) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (by rw [hF1]; ring) hδ hP0 hPW hX0 hC
    (by unfold vdiff; linear_combination hre)
  exact ⟨hcore.1, fun ht => hcore.2 ht hX_gap⟩

/-- **Lemma Q1** (pointwise lemma, main.tex l.856 to l.861; proof_extremal_reduction.md
Lemma 1). `M` is a symmetric operator on a complex inner product space (for `ℂ^N`, a Hermitian
`N × N` matrix). The Loewner order is unfolded as quadratic forms:
`0 ≤ M` is `0 ≤ ⟨x, Mx⟩`, `M ≤ W` is `⟨x, Mx⟩ ≤ W‖x‖²`, and `M ≥ D(1 − |ψ⟩⟨ψ|)` is
`D(‖x‖² − |⟨ψ,x⟩|²) ≤ ⟨x, Mx⟩`. `ψ` is a unit vector with `Mψ = 0`; `(â, b̂)` is an
orthonormal basis of `Π`; `η = (1 − p_Π)ψ` (`outOfPlane`), `δ = |η|`,
`v = ⟨b̂, Mb̂⟩ − ⟨â, Mâ⟩` (`vdiff`). If `δ² ≤ 1/2` and `t' = |⟨b̂,ψ⟩|²/(1 − δ²)`, then
(i) `t' ≥ 3/4 → v ≤ 6Wδ²`; (ii) `t' ≤ 1/4 → v ≥ D/4 − 10Wδ²`; and (iii) `|v| ≤ W` for every
`δ`. -/
theorem lemma_Q1 (M : E →ₗ[ℂ] E) (hM : M.IsSymmetric) (W D : ℝ)
    (hM0 : ∀ x, 0 ≤ (⟪x, M x⟫).re) (hMW : ∀ x, (⟪x, M x⟫).re ≤ W * ‖x‖ ^ 2)
    (ψ : E) (hψ : ‖ψ‖ = 1) (hMψ : M ψ = 0)
    (hgap : ∀ x, D * (‖x‖ ^ 2 - ‖⟪ψ, x⟫‖ ^ 2) ≤ (⟪x, M x⟫).re)
    (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫ = 0) :
    (‖outOfPlane a b ψ‖ ^ 2 ≤ 1 / 2 →
      (3 / 4 ≤ ‖⟪b, ψ⟫‖ ^ 2 / (1 - ‖outOfPlane a b ψ‖ ^ 2) →
          vdiff M a b ≤ 6 * W * ‖outOfPlane a b ψ‖ ^ 2) ∧
        (‖⟪b, ψ⟫‖ ^ 2 / (1 - ‖outOfPlane a b ψ‖ ^ 2) ≤ 1 / 4 →
          D / 4 - 10 * W * ‖outOfPlane a b ψ‖ ^ 2 ≤ vdiff M a b)) ∧
      |vdiff M a b| ≤ W := by
  refine ⟨fun hδ => ?_, lemma_Q1_iii M W hM0 hMW a b ha hb⟩
  have h := lemma_Q1_core M hM W D hM0 hMW ψ hψ hMψ hgap a b ha hb hab ⟪a, ψ⟫ ⟪b, ψ⟫ rfl rfl
    hδ
  rw [Complex.sq_norm]
  exact h

/-- Step 1 (main.tex l.865): `2u = v` for `M = H − E₁`: shifting by a multiple of the identity
does not change `v` (unit `â, b̂`). -/
theorem vdiff_shift (H : E →ₗ[ℂ] E) (E1 : ℝ) (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    vdiff (H - (E1 : ℂ) • LinearMap.id) a b = vdiff H a b := by
  have haa := inner_self_of_norm_one (E := E) ha
  have hbb := inner_self_of_norm_one (E := E) hb
  unfold vdiff
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    inner_smul_right, haa, hbb, Complex.sub_re, mul_one]
  ring

end LemmaQ1

end Qgeo.FprimeConst

#print axioms Qgeo.FprimeConst.lemma_Q1
#print axioms Qgeo.FprimeConst.step4
#print axioms Qgeo.FprimeConst.steps3_4_chain
#print axioms Qgeo.FprimeConst.rho_sq_bound
#print axioms Qgeo.FprimeConst.num_32_div_pi
#print axioms Qgeo.FprimeConst.tL_inner
#print axioms Qgeo.FprimeConst.tL_outer
#print axioms Qgeo.FprimeConst.Fprime_constant
#print axioms Qgeo.FprimeConst.embedded_case
#print axioms Qgeo.FprimeConst.step3_assembly
#print axioms Qgeo.FprimeConst.step3_right
#print axioms Qgeo.FprimeConst.beta1_bound
#print axioms Qgeo.FprimeConst.good_point
#print axioms Qgeo.FprimeConst.num_16384_div_pi
#print axioms Qgeo.FprimeConst.arc_bound
