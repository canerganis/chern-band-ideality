import Qgeo.PartA
import Qgeo.BoxBound

/-!
# Region B2: `1/2 < A ≤ 1`, end to end

app_kappa1.tex, proof of Proposition `appK:prop5`, Step 3 item (B2) and the B2 row of the table
in Step 4: `E_II(t, L₃(t)) > 0` for `t ∈ [0, 1]`, hence `Δ_II > 0` and `κ(A) > 31/48` for
`1/2 < A ≤ 1`.

The certificate uses one cell, `t ∈ [0, 1]` and `M ∈ [L₃(1), 1/7]`. Here the cell is
`M ∈ [0, 1/7]`, which needs only the a priori bounds `0 ≤ L₃(t) ≤ 1/7` for `t ≥ 0` (proved
below from the integral) and no enclosure of `arctan` or `π`. The corner bound on that cell is
`0.476 > 0` (the certificate's cell gives `0.4807`).
-/

noncomputable section

namespace Qgeo

open intervalIntegral

/-- `E_II` as a list of monomials `(i, j, c)` = `c tⁱ Mʲ`. -/
def EIIlist : List (ℕ × ℕ × ℚ) :=
  [(0, 0, (4463/7200)), (0, 1, (5/96)), (1, 0, (923/3600)), (1, 1, (-47/480)),
   (2, 0, (527/7200)), (2, 1, (-109/480)), (2, 2, (-1/4)), (3, 0, (-2/75)), (3, 1, (67/480)),
   (3, 2, (-1/2)), (4, 0, (-17/1800)), (4, 1, (17/120)), (4, 2, (1/4)), (5, 0, (1/75)),
   (5, 1, (-17/120)), (5, 2, 1), (6, 0, (-1/100)), (6, 1, (1/30)), (6, 2, (1/4)),
   (7, 1, (1/10)), (7, 2, (-1/2)), (8, 2, (-1/4))]

theorem evalP_EIIlist (t M : ℝ) : evalP EIIlist t M = EII t M := by
  simp only [EIIlist, evalP]
  push_cast
  unfold EII
  ring

theorem loP_EIIlist_pos : 0 < loP EIIlist 0 1 0 (1 / 7) := by
  norm_num [EIIlist, loP]

/-- (B2) on the cell `[0, 1] × [0, 1/7]`. -/
theorem EII_pos {t M : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hM0 : 0 ≤ M) (hM1 : M ≤ 1 / 7) :
    0 < EII t M := by
  rw [← evalP_EIIlist]
  have h := loP_le EIIlist (x0 := 0) (x1 := 1) (y0 := 0) (y1 := 1 / 7) (x := t) (y := M)
    (by norm_num) (by simpa using ht0) (by simpa using ht1) (by norm_num) (by simpa using hM0)
    (by push_cast; linarith)
  have h2 : (0 : ℝ) < (loP EIIlist 0 1 0 (1 / 7) : ℚ) := by exact_mod_cast loP_EIIlist_pos
  linarith

/-- `L₃(t) ≥ 0` for `t ≥ 0`. -/
theorem L3_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ L3 t := by
  unfold L3
  apply integral_nonneg zero_le_one
  intro s _
  have : 0 < 1 + t * s ^ 2 := by positivity
  positivity

/-- `L₃(t) ≤ 1/7` for `t ≥ 0`. -/
theorem L3_le {t : ℝ} (ht : 0 ≤ t) : L3 t ≤ 1 / 7 := by
  have h : ∫ s in (0 : ℝ)..1, s ^ 6 = 1 / 7 := by rw [integral_pow]; norm_num
  rw [← h]
  unfold L3
  apply integral_mono_on zero_le_one (L3_integrable (by linarith))
    ((continuous_pow 6).intervalIntegrable _ _)
  intro s hs
  have hpos : 0 < 1 + t * s ^ 2 := by positivity
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (pow_nonneg hs.1 6) (mul_nonneg ht (sq_nonneg s))]

/-- Step 1 of the proof of Proposition `appK:prop5`: with `j₂ > 0`,
`4 j₂ (j₀ - c) - j₁² > 0` gives `j₀ - j₁²/(4 j₂) > c`. -/
theorem lt_sub_div_of {a b d c : ℝ} (hd : 0 < d) (h : 0 < 4 * d * (a - c) - b ^ 2) :
    c < a - b ^ 2 / (4 * d) := by
  have : b ^ 2 / (4 * d) < a - c := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- **Region B2.** `κ(A) > 31/48` for `1/2 < A ≤ 1`. -/
theorem kappa_B2 {A : ℝ} (h1 : 1 / 2 < A) (h2 : A ≤ 1) : 31 / 48 < κ A := by
  have hA0 : A ≠ 0 := by intro h; rw [h] at h1; norm_num at h1
  have hApos : 0 < A := by linarith
  have ht0 : 2 * A - 1 ≠ 0 := by intro h; linarith
  have htpos : 0 < 2 * A - 1 := by linarith
  have ht1 : 2 * A - 1 ≤ 1 := by linarith
  have hL : L (2 * A - 1) = Lpoly (2 * A - 1) (L3 (2 * A - 1)) := L_eq (by linarith)
  have hM0 := L3_nonneg htpos.le
  have hM1 := L3_le htpos.le
  -- `j₂ > 0`: `A j₂ = ρ̂₂(t) - A² σ̂₂ t L₃ ≥ ρ̂₂(t) > 0` since `σ̂₂ = 4(A-1) ≤ 0`.
  have hj2 : 0 < j2 A := by
    have h := aj2 A (L3 (2 * A - 1)) hA0 ht0
    rw [← hL, ← j2_eq] at h
    have hpos : 0 < A * j2 A := by
      rw [h]
      unfold rho2 sig2
      have e1 : 0 ≤ A ^ 2 * (1 - A) * (2 * A - 1) * L3 (2 * A - 1) := by
        have : 0 ≤ 1 - A := by linarith
        positivity
      nlinarith [sq_nonneg (2 * A - 1), pow_pos htpos 3]
    exact pos_of_mul_pos_right hpos hApos.le
  -- `Δ_II > 0` from `A² Δ_II = t E_II(t, L₃(t))`.
  have hD : 0 < DII A (L (2 * A - 1)) := by
    have h := DII_eq A (L3 (2 * A - 1)) hA0 ht0
    rw [← hL] at h
    have hE := EII_pos htpos.le ht1 hM0 hM1
    have : 0 < A ^ 2 * DII A (L (2 * A - 1)) := by rw [h]; positivity
    exact pos_of_mul_pos_right this (sq_nonneg A)
  -- `A Φ(A) > 31/192`.
  have hΦ : 31 / (192 * A) < Φ A := by
    unfold Φ
    rw [j0_eq, j1_eq]
    rw [j2_eq] at hj2 ⊢
    exact lt_sub_div_of hj2 hD
  -- `κ(A) = 4A Φ(A)` for `A ≥ 1/2`.
  unfold κ
  rw [max_eq_right (by linarith)]
  have e : 4 * A * (31 / (192 * A)) = 31 / 48 := by field_simp; ring
  rw [← e]
  exact mul_lt_mul_of_pos_left hΦ (by linarith)

end Qgeo
