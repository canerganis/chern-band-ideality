import Mathlib

/-!
# `∫ dy / (α - β cos y)^m` for `m = 1, …, 4`, `α > |β|`

With `S = √(α² - β²)`:
`∫₀^π dy/(α - β cos y)^m = π Mp_m / S`, where `Mp_1 = 1`, `Mp_2 = α/S²`,
`Mp_3 = (2α² + β²)/(2S⁴)`, `Mp_4 = α(2α² + 3β²)/(2S⁶)` (`S² = α² - β²`); these are `S M_m` with
the `M_m` of the proof of Lemma `appK:closed` (item (1) of what `exact_J_A.py` certifies).

Proof: an antiderivative that is smooth on all of `ℝ`,
`F_m(y) = (Mp_m/S) Θ(y) + sin y Q_m(cos y)/(α - β cos y)^(m-1)`,
`Θ(y) = y + 2 arctan((S - (α-β)) sin y / ((α-β+S) + (α-β-S) cos y))`, `Θ' = S/(α - β cos y)`.
-/

noncomputable section

namespace Qgeo

open Real intervalIntegral

variable {α β S : ℝ}

/-- `Θ(y) = y + 2 arctan(...)`: a smooth antiderivative of `S/(α - β cos y)`. -/
def Th (α β S y : ℝ) : ℝ :=
  y + 2 * arctan ((S - (α - β)) * sin y / ((α - β + S) + (α - β - S) * cos y))

theorem w_pos (hab : |β| < α) (y : ℝ) : 0 < α - β * cos y := by
  have h1 := abs_le.mp (abs_cos_le_one y)
  have h2 := abs_lt.mp hab
  rcases le_total 0 β with hb | hb
  · nlinarith
  · nlinarith

theorem Th_den_pos (hab : |β| < α) (hS0 : 0 < S) (y : ℝ) :
    0 < (α - β + S) + (α - β - S) * cos y := by
  have h1 := abs_le.mp (abs_cos_le_one y)
  have h2 := abs_lt.mp hab
  rcases le_total 0 (α - β - S) with h | h
  · nlinarith
  · nlinarith

theorem Th_hasDerivAt (hab : |β| < α) (hS0 : 0 < S) (hS : S ^ 2 = α ^ 2 - β ^ 2) (y : ℝ) :
    HasDerivAt (Th α β S) (S / (α - β * cos y)) y := by
  have hD := Th_den_pos hab hS0 y
  have hw := w_pos hab y
  have hd : 0 < α - β := by have := abs_lt.mp hab; linarith
  set a := α - β + S
  set e := α - β - S
  have hg : HasDerivAt (fun y => (S - (α - β)) * sin y / (a + e * cos y))
      (((S - (α - β)) * cos y * (a + e * cos y) - (S - (α - β)) * sin y * (e * -sin y))
        / (a + e * cos y) ^ 2) y := by
    have h1 := ((hasDerivAt_sin y).const_mul (S - (α - β)))
    have h2 := ((hasDerivAt_cos y).const_mul e).const_add a
    exact h1.div h2 hD.ne'
  have hT := ((hasDerivAt_id y).add (hg.arctan.const_mul 2))
  refine hT.congr_deriv ?_
  have hs : sin y ^ 2 = 1 - cos y ^ 2 := sin_sq y
  have key1 : (a + e * cos y) ^ 2 + ((S - (α - β)) * sin y) ^ 2
      = a ^ 2 + 2 * a * e * cos y + e ^ 2 := by
    have : S - (α - β) = -e := by simp only [e]; ring
    rw [this]; ring_nf; rw [hs]; ring
  have key2 : (S - (α - β)) * cos y * (a + e * cos y) - (S - (α - β)) * sin y * (e * -sin y)
      = -e * (a * cos y + e) := by
    have : S - (α - β) = -e := by simp only [e]; ring
    rw [this]; ring_nf; rw [hs]; ring
  have key3 : a ^ 2 + 2 * a * e * cos y + e ^ 2 = 4 * (α - β) * (α - β * cos y) := by
    simp only [a, e]; linear_combination (2 - 2 * cos y) * hS
  have key4 : a ^ 2 - e ^ 2 = 4 * S * (α - β) := by simp only [a, e]; ring
  have hden : 0 < a ^ 2 + 2 * a * e * cos y + e ^ 2 := by rw [key3]; positivity
  show 1 + 2 * (1 / (1 + ((S - (α - β)) * sin y / (a + e * cos y)) ^ 2) *
      (((S - (α - β)) * cos y * (a + e * cos y) - (S - (α - β)) * sin y * (e * -sin y)) /
        (a + e * cos y) ^ 2)) = S / (α - β * cos y)
  rw [key2]
  have hD2 : (a + e * cos y) ^ 2 ≠ 0 := by positivity
  have e1 : 1 + ((S - (α - β)) * sin y / (a + e * cos y)) ^ 2
      = (a ^ 2 + 2 * a * e * cos y + e ^ 2) / (a + e * cos y) ^ 2 := by
    rw [← key1]; field_simp
  rw [e1, key3]
  have hw' := hw.ne'
  have hd' := hd.ne'
  have h1 : 1 / (4 * (α - β) * (α - β * cos y) / (a + e * cos y) ^ 2)
      * (-e * (a * cos y + e) / (a + e * cos y) ^ 2)
      = -e * (a * cos y + e) / (4 * (α - β) * (α - β * cos y)) := by
    rw [one_div_div, div_mul_div_comm, mul_comm ((a + e * cos y) ^ 2), mul_div_mul_right _ _ hD2]
  rw [h1]
  have P : 4 * (α - β) * (α - β * cos y) - 2 * (e * (a * cos y + e)) = 4 * (α - β) * S := by
    simp only [a, e]; linear_combination (2 * cos y - 2) * hS
  calc 1 + 2 * (-e * (a * cos y + e) / (4 * (α - β) * (α - β * cos y)))
      = (4 * (α - β) * (α - β * cos y) - 2 * (e * (a * cos y + e)))
        / (4 * (α - β) * (α - β * cos y)) := by
          have hQ : 4 * (α - β) * (α - β * cos y) ≠ 0 := by positivity
          rw [eq_div_iff hQ]
          have := div_mul_cancel₀ (-e * (a * cos y + e)) hQ
          linear_combination 2 * this
    _ = S / (α - β * cos y) := by
          rw [P, mul_div_mul_left S _ (by positivity : (4 : ℝ) * (α - β) ≠ 0)]

/-- Reduction step: if `(cQ - (1-c²)Q')(α - βc) - kβ(1-c²)Q = 1 - Mp (α - βc)^k` at
`c = cos y`, then `sin y Q(cos y)/(α - β cos y)^k` has derivative
`1/(α - β cos y)^(k+1) - Mp/(α - β cos y)`. -/
theorem red_hasDerivAt (hab : |β| < α) (k : ℕ) (hk : 1 ≤ k) (Mp : ℝ) (Q Q' : ℝ → ℝ) (y : ℝ)
    (hQd : HasDerivAt (fun y => Q (cos y)) (Q' (cos y) * -sin y) y)
    (hpoly : (cos y * Q (cos y) - (1 - cos y ^ 2) * Q' (cos y)) * (α - β * cos y)
      - k * β * (1 - cos y ^ 2) * Q (cos y) = 1 - Mp * (α - β * cos y) ^ k) :
    HasDerivAt (fun y => sin y * Q (cos y) / (α - β * cos y) ^ k)
      (1 / (α - β * cos y) ^ (k + 1) - Mp / (α - β * cos y)) y := by
  have hw := w_pos hab y
  have hwd : HasDerivAt (fun y => α - β * cos y) (β * sin y) y := by
    have := ((hasDerivAt_cos y).const_mul β).const_sub α
    simpa using this
  have hf := ((hasDerivAt_sin y).mul hQd).div (hwd.pow k) (pow_pos hw k).ne'
  refine hf.congr_deriv ?_
  have hs : sin y ^ 2 = 1 - cos y ^ 2 := sin_sq y
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Pi.pow_apply, Pi.mul_apply]
  have hw' := hw.ne'
  set w := α - β * cos y
  have e : (cos y * Q (cos y) + sin y * (Q' (cos y) * -sin y)) * w ^ (j + 1)
      - sin y * Q (cos y) * (((j + 1 : ℕ) : ℝ) * w ^ j * (β * sin y))
      = w ^ j * ((cos y * Q (cos y) - sin y ^ 2 * Q' (cos y)) * w
        - ((j + 1 : ℕ) : ℝ) * β * sin y ^ 2 * Q (cos y)) := by ring
  rw [e, hs, hpoly]
  field_simp
  ring

/-- `∫₀^π dy/(α - β cos y)^m = π Mp/S` and `∫_{-π}^π … = 2π Mp/S`, given the reduction step. -/
theorem int_inv_pow (hab : |β| < α) (hS0 : 0 < S) (hS : S ^ 2 = α ^ 2 - β ^ 2) (m : ℕ)
    (Mp : ℝ) (Q : ℝ → ℝ)
    (hQ : ∀ y, HasDerivAt (fun y => sin y * Q (cos y) / (α - β * cos y) ^ (m - 1))
      (1 / (α - β * cos y) ^ m - Mp / (α - β * cos y)) y) :
    (∫ y in (0 : ℝ)..π, 1 / (α - β * cos y) ^ m) = π * Mp / S ∧
    (∫ y in (-π)..π, 1 / (α - β * cos y) ^ m) = 2 * π * Mp / S := by
  set F : ℝ → ℝ := fun y => Mp / S * Th α β S y + sin y * Q (cos y) / (α - β * cos y) ^ (m - 1)
  have hF : ∀ y, HasDerivAt F (1 / (α - β * cos y) ^ m) y := by
    intro y
    have hw := (w_pos hab y).ne'
    refine (((Th_hasDerivAt hab hS0 hS y).const_mul (Mp / S)).add (hQ y)).congr_deriv ?_
    field_simp
    ring
  have hcont : Continuous fun y => 1 / (α - β * cos y) ^ m :=
    continuous_const.div ((continuous_const.sub (continuous_const.mul continuous_cos)).pow m)
      (fun y => (pow_pos (w_pos hab y) m).ne')
  have hTh : ∀ y, sin y = 0 → Th α β S y = y := by
    intro y hy; simp [Th, hy]
  constructor
  · rw [integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hcont.intervalIntegrable _ _)]
    simp only [F, hTh π sin_pi, hTh 0 sin_zero, sin_pi, sin_zero]
    field_simp
    ring
  · rw [integral_eq_sub_of_hasDerivAt (fun y _ => hF y) (hcont.intervalIntegrable _ _)]
    simp only [F, hTh π sin_pi, hTh (-π) (by simp), sin_pi, sin_neg, sin_pi, neg_zero]
    field_simp
    ring

/-- `Mp m α β = S M_m`. -/
def Mp (m : ℕ) (α β : ℝ) : ℝ :=
  match m with
  | 0 => 0
  | 1 => 1
  | 2 => α / (α ^ 2 - β ^ 2)
  | 3 => (2 * α ^ 2 + β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 2)
  | 4 => α * (2 * α ^ 2 + 3 * β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 3)
  | _ => 0

theorem S2_pos (hab : |β| < α) : 0 < α ^ 2 - β ^ 2 := by
  have := abs_lt.mp hab; nlinarith

/-- `∫₀^π dy/(α - β cos y)^m = π Mp_m/S` and `∫_{-π}^π … = 2π Mp_m/S` for `m = 1, 2, 3, 4`. -/
theorem intInv (hab : |β| < α) (hS0 : 0 < S) (hS : S ^ 2 = α ^ 2 - β ^ 2) (m : ℕ)
    (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    (∫ y in (0 : ℝ)..π, 1 / (α - β * cos y) ^ m) = π * Mp m α β / S ∧
    (∫ y in (-π)..π, 1 / (α - β * cos y) ^ m) = 2 * π * Mp m α β / S := by
  have h2 := (S2_pos hab).ne'
  interval_cases m
  · apply int_inv_pow hab hS0 hS 1 (Mp 1 α β) (fun _ => 0)
    intro y
    have hw := (w_pos hab y).ne'
    simp only [mul_zero, zero_div, Mp]
    convert hasDerivAt_const y (0 : ℝ) using 1
    field_simp; ring
  · apply int_inv_pow hab hS0 hS 2 _ (fun _ => β / (α ^ 2 - β ^ 2))
    intro y
    have hQd : HasDerivAt (fun y => (fun _ : ℝ => β / (α ^ 2 - β ^ 2)) (cos y))
        ((fun _ : ℝ => (0 : ℝ)) (cos y) * -sin y) y := by
      simpa using hasDerivAt_const y (β / (α ^ 2 - β ^ 2))
    exact red_hasDerivAt hab 1 le_rfl (Mp 2 α β) (fun _ : ℝ => β / (α ^ 2 - β ^ 2))
      (fun _ : ℝ => (0 : ℝ)) y hQd (by simp only [Mp]; field_simp; ring)
  · let Q : ℝ → ℝ := fun c => β * (4 * α ^ 2 - β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 2)
        - 3 * α * β ^ 2 / (2 * (α ^ 2 - β ^ 2) ^ 2) * c
    let Q' : ℝ → ℝ := fun _ => -(3 * α * β ^ 2 / (2 * (α ^ 2 - β ^ 2) ^ 2))
    apply int_inv_pow hab hS0 hS 3 _ Q
    intro y
    have hQd : HasDerivAt (fun y => Q (cos y)) (Q' (cos y) * -sin y) y := by
      have := ((hasDerivAt_cos y).const_mul (3 * α * β ^ 2 / (2 * (α ^ 2 - β ^ 2) ^ 2))).const_sub
        (β * (4 * α ^ 2 - β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 2))
      convert this using 1; simp only [Q']; ring
    exact red_hasDerivAt hab 2 (by norm_num) (Mp 3 α β) Q Q' y hQd
      (by simp only [Mp, Q, Q']; field_simp; ring)
  · let Q : ℝ → ℝ := fun c =>
        β * (18 * α ^ 4 - 5 * α ^ 2 * β ^ 2 + 2 * β ^ 4) / (6 * (α ^ 2 - β ^ 2) ^ 3)
        - α * β ^ 2 * (9 * α ^ 2 + β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 3) * c
        + β ^ 3 * (11 * α ^ 2 + 4 * β ^ 2) / (6 * (α ^ 2 - β ^ 2) ^ 3) * c ^ 2
    let Q' : ℝ → ℝ := fun c => -(α * β ^ 2 * (9 * α ^ 2 + β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 3))
        + 2 * (β ^ 3 * (11 * α ^ 2 + 4 * β ^ 2) / (6 * (α ^ 2 - β ^ 2) ^ 3)) * c
    apply int_inv_pow hab hS0 hS 4 _ Q
    intro y
    have hQd : HasDerivAt (fun y => Q (cos y)) (Q' (cos y) * -sin y) y := by
      have h1 := (hasDerivAt_cos y).const_mul
        (α * β ^ 2 * (9 * α ^ 2 + β ^ 2) / (2 * (α ^ 2 - β ^ 2) ^ 3))
      have h2 := ((hasDerivAt_cos y).pow 2).const_mul
        (β ^ 3 * (11 * α ^ 2 + 4 * β ^ 2) / (6 * (α ^ 2 - β ^ 2) ^ 3))
      have := (h1.const_sub (β * (18 * α ^ 4 - 5 * α ^ 2 * β ^ 2 + 2 * β ^ 4)
        / (6 * (α ^ 2 - β ^ 2) ^ 3))).add h2
      convert this using 1; simp only [Q']; push_cast; ring
    exact red_hasDerivAt hab 3 (by norm_num) (Mp 4 α β) Q Q' y hQd
      (by simp only [Mp, Q, Q']; field_simp; ring)

end Qgeo
