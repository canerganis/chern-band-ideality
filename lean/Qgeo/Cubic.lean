import Qgeo.SymAvg
import Qgeo.CubicAlg

/-!
# Lemma `appK:cubic`: a cubic term in the profile makes `J` infinite

If `(s₁, s₂) ≠ 0`, then `J(q̃, p) = ∞` for every `q̃ ∈ 𝒬`, where `p` is the normal form `pN A s₁ s₂`
(any real `A`).

Proof (not the paper's log asymptotics of Lemma `appK:L2`, a cruder lower bound that suffices):
`2p² ∂_z(q̃/p) = N₃(sin k_x, sin k_y) + Rem` (`CubicAlg.lean`), `|Rem| ≤ B |k|⁴` near `0`, and
`a₀ + i a₃ = (s₁ + i s₂)/2` for the coefficients of `u³` and `v³` in `N₃`. If `a₀ ≠ 0`, on a thin
sector `{0 < k_x ≤ δ, |k_y| ≤ m k_x}` one has `|N| ≥ c k_x³` and `0 < p ≤ C k_x²`, so
`|∂_z(q̃/p)|² ≥ c'/k_x²`, whose integral over the sector is `∫₀^δ 2mc'/k_x = ∞`. If `a₃ ≠ 0`, the same
on the sector around the `k_y` axis.
-/

noncomputable section

namespace Qgeo.Sym

open MeasureTheory Real
open scoped ENNReal

/-! ## Coefficients of `q̃ ∈ 𝒬` -/

theorem Q_coeffs {d : Fin 9 → ℂ} (h : T9 d ∈ Q) :
    d 0 = -(d 1 + d 2 + d 3) ∧ d 4 = 1 - d 6 ∧ d 5 = Complex.I - d 7 := by
  obtain ⟨-, h0, h1, h2⟩ := h
  rw [dz_T9, T9_dX_zero, T9_dY_zero] at h1
  rw [dzb_T9, T9_dX_zero, T9_dY_zero] at h2
  simp only [T9, Real.cos_zero, Real.sin_zero, Complex.ofReal_one, Complex.ofReal_zero, mul_one,
    mul_zero, add_zero] at h0
  refine ⟨by linear_combination h0, by linear_combination h1 + h2, ?_⟩
  linear_combination (-Complex.I) * h2 + Complex.I * h1 + (d 5 + d 7) * Complex.I_sq

/-! ## The numerator -/

theorem dzq_eq_NumV (d : Fin 9 → ℂ) (A s₁ s₂ x y : ℝ) :
    dzq d A s₁ s₂ x y
      = NumV d A s₁ s₂ (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y)
        / (2 * (pN A s₁ s₂ x y : ℂ) ^ 2) := by
  unfold dzq NumV
  congr 1
  simp only [T9, T9v, pNv, pNxv, pNyv, pN, pA, pNx, pNy]
  push_cast
  ring

theorem Num_split (d : Fin 9 → ℂ) (hq : T9 d ∈ Q) (A s₁ s₂ x y : ℝ) :
    NumV d A s₁ s₂ (Real.cos x) (Real.sin x) (Real.cos y) (Real.sin y)
      = N3V d s₁ s₂ (Real.sin x) (Real.sin y)
        + RemV d A s₁ s₂ (Real.sin x) (Real.sin y) (1 - Real.cos x) (1 - Real.cos y) := by
  obtain ⟨h0, h4, h5⟩ := Q_coeffs hq
  have hx : ((Real.sin x : ℂ)) ^ 2 + ((Real.cos x : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq x
  have hy : ((Real.sin y : ℂ)) ^ 2 + ((Real.cos y : ℂ)) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq y
  exact NumV_eq d A s₁ s₂ _ _ _ _ h0 h4 h5 hx hy

/-! ## Elementary bounds -/

theorem one_sub_cos_nonneg' (x : ℝ) : 0 ≤ 1 - Real.cos x := by linarith [Real.cos_le_one x]

theorem one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

theorem one_sub_cos_pos {x : ℝ} (h0 : x ≠ 0) (h1 : |x| ≤ 1) : 0 < 1 - Real.cos x := by
  have hb := Real.cos_bound h1
  have hx2 : 0 < x ^ 2 := by positivity
  have hx4 : |x| ^ 4 ≤ x ^ 2 := by
    rw [show |x| ^ 4 = x ^ 2 * |x| ^ 2 by rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq_abs]]
    have : |x| ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
    nlinarith
  have := (abs_le.mp hb).2
  nlinarith

theorem norm_one_sub_cos (x : ℝ) : ‖(1 : ℂ) - (Real.cos x : ℂ)‖ = 1 - Real.cos x := by
  rw [show (1 : ℂ) - (Real.cos x : ℂ) = ((1 - Real.cos x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_sub_cos_nonneg' x)]

/-! ## The remainder -/

theorem rem_bound (d : Fin 9 → ℂ) (A s₁ s₂ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
      ‖RemV d A s₁ s₂ (Real.sin x) (Real.sin y) (1 - Real.cos x) (1 - Real.cos y)‖
        ≤ B * max |x| |y| ^ 4 := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C1, h1⟩ := hK.exists_bound_of_continuousOn (f := fun k : ℝ × ℝ =>
    r1 d A s₁ s₂ (Real.sin k.1) (Real.sin k.2) (1 - Real.cos k.2)) (by unfold r1; fun_prop)
  obtain ⟨C2, h2⟩ := hK.exists_bound_of_continuousOn (f := fun k : ℝ × ℝ =>
    r2 d A s₁ s₂ (Real.sin k.1) (Real.sin k.2) (1 - Real.cos k.2)) (by unfold r2; fun_prop)
  obtain ⟨C3, h3⟩ := hK.exists_bound_of_continuousOn (f := fun k : ℝ × ℝ =>
    r3 d A s₁ s₂ (Real.sin k.1) (Real.sin k.2)) (by unfold r3; fun_prop)
  refine ⟨|C1| + |C2| + |C3| + ‖r4 d A s₁‖ + ‖r5 d A s₂‖ + 1, by positivity, ?_⟩
  intro x y hx hy
  have hk : (x, y) ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1 :=
    ⟨abs_le.mp hx, abs_le.mp hy⟩
  have b1 := (h1 _ hk).trans (le_abs_self C1)
  have b2 := (h2 _ hk).trans (le_abs_self C2)
  have b3 := (h3 _ hk).trans (le_abs_self C3)
  simp only at b1 b2 b3
  set ρ := max |x| |y|
  have hρ0 : 0 ≤ ρ := le_max_of_le_left (abs_nonneg x)
  have hxρ : |x| ≤ ρ := le_max_left _ _
  have hyρ : |y| ≤ ρ := le_max_right _ _
  set X : ℂ := 1 - (Real.cos x : ℂ)
  set Y : ℂ := 1 - (Real.cos y : ℂ)
  set u : ℂ := (Real.sin x : ℂ)
  set v : ℂ := (Real.sin y : ℂ)
  have hX : ‖X‖ ≤ ρ ^ 2 := by
    rw [norm_one_sub_cos]
    have := one_sub_cos_le x
    have : x ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hxρ 2
    linarith [sq_nonneg x]
  have hY : ‖Y‖ ≤ ρ ^ 2 := by
    rw [norm_one_sub_cos]
    have := one_sub_cos_le y
    have : y ^ 2 ≤ ρ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) hyρ 2
    linarith [sq_nonneg y]
  have hu : ‖u‖ ≤ ρ := by
    simp only [u, Complex.norm_real, Real.norm_eq_abs]; exact (Real.abs_sin_le_abs).trans hxρ
  have hv : ‖v‖ ≤ ρ := by
    simp only [v, Complex.norm_real, Real.norm_eq_abs]; exact (Real.abs_sin_le_abs).trans hyρ
  have t1 : ‖X ^ 2 * r1 d A s₁ s₂ u v Y‖ ≤ ρ ^ 4 * |C1| := by
    rw [norm_mul, norm_pow]
    calc ‖X‖ ^ 2 * ‖r1 d A s₁ s₂ u v Y‖ ≤ (ρ ^ 2) ^ 2 * |C1| := by gcongr
      _ = ρ ^ 4 * |C1| := by ring
  have t2 : ‖X * Y * r2 d A s₁ s₂ u v Y‖ ≤ ρ ^ 4 * |C2| := by
    rw [norm_mul, norm_mul]
    calc ‖X‖ * ‖Y‖ * ‖r2 d A s₁ s₂ u v Y‖ ≤ ρ ^ 2 * ρ ^ 2 * |C2| := by gcongr
      _ = ρ ^ 4 * |C2| := by ring
  have t3 : ‖Y ^ 2 * r3 d A s₁ s₂ u v‖ ≤ ρ ^ 4 * |C3| := by
    rw [norm_mul, norm_pow]
    calc ‖Y‖ ^ 2 * ‖r3 d A s₁ s₂ u v‖ ≤ (ρ ^ 2) ^ 2 * |C3| := by gcongr
      _ = ρ ^ 4 * |C3| := by ring
  have t4 : ‖X * u * v * r4 d A s₁‖ ≤ ρ ^ 4 * ‖r4 d A s₁‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖X‖ * ‖u‖ * ‖v‖ * ‖r4 d A s₁‖ ≤ ρ ^ 2 * ρ * ρ * ‖r4 d A s₁‖ := by gcongr
      _ = ρ ^ 4 * ‖r4 d A s₁‖ := by ring
  have t5 : ‖Y * u * v * r5 d A s₂‖ ≤ ρ ^ 4 * ‖r5 d A s₂‖ := by
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖Y‖ * ‖u‖ * ‖v‖ * ‖r5 d A s₂‖ ≤ ρ ^ 2 * ρ * ρ * ‖r5 d A s₂‖ := by gcongr
      _ = ρ ^ 4 * ‖r5 d A s₂‖ := by ring
  unfold RemV
  have n1 := norm_add_le (X ^ 2 * r1 d A s₁ s₂ u v Y + X * Y * r2 d A s₁ s₂ u v Y
    + Y ^ 2 * r3 d A s₁ s₂ u v + X * u * v * r4 d A s₁) (Y * u * v * r5 d A s₂)
  have n2 := norm_add_le (X ^ 2 * r1 d A s₁ s₂ u v Y + X * Y * r2 d A s₁ s₂ u v Y
    + Y ^ 2 * r3 d A s₁ s₂ u v) (X * u * v * r4 d A s₁)
  have n3 := norm_add_le (X ^ 2 * r1 d A s₁ s₂ u v Y + X * Y * r2 d A s₁ s₂ u v Y)
    (Y ^ 2 * r3 d A s₁ s₂ u v)
  have n4 := norm_add_le (X ^ 2 * r1 d A s₁ s₂ u v Y) (X * Y * r2 d A s₁ s₂ u v Y)
  have hρ4 : 0 ≤ ρ ^ 4 := by positivity
  nlinarith

/-! ## The cubic on a sector -/

theorem cubic_lb (a0 a1 a2 a3 : ℂ) {u v t : ℝ} (hu : 0 ≤ u) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hv : |v| ≤ t * u) (hM : (‖a1‖ + ‖a2‖ + ‖a3‖) * t ≤ ‖a0‖ / 2) :
    ‖a0‖ / 2 * u ^ 3
      ≤ ‖a0 * (u : ℂ) ^ 3 + a1 * (u : ℂ) ^ 2 * v + a2 * u * (v : ℂ) ^ 2 + a3 * (v : ℂ) ^ 3‖ := by
  set S := a0 * (u : ℂ) ^ 3 + a1 * (u : ℂ) ^ 2 * v + a2 * u * (v : ℂ) ^ 2 + a3 * (v : ℂ) ^ 3
  have e : a0 * (u : ℂ) ^ 3 = S - a1 * (u : ℂ) ^ 2 * v - a2 * u * (v : ℂ) ^ 2 - a3 * (v : ℂ) ^ 3 := by
    simp only [S]; ring
  have h := norm_sub_le (S - a1 * (u : ℂ) ^ 2 * v - a2 * u * (v : ℂ) ^ 2) (a3 * (v : ℂ) ^ 3)
  have h' := norm_sub_le (S - a1 * (u : ℂ) ^ 2 * v) (a2 * u * (v : ℂ) ^ 2)
  have h'' := norm_sub_le S (a1 * (u : ℂ) ^ 2 * v)
  rw [← e] at h
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at h h' h''
  have hv0 := abs_nonneg v
  have ht2 : t ^ 2 ≤ t := by nlinarith
  have ht3 : t ^ 3 ≤ t := by nlinarith
  have hv2 : |v| ^ 2 ≤ t * u ^ 2 := by
    have := pow_le_pow_left₀ hv0 hv 2
    have : t ^ 2 * u ^ 2 ≤ t * u ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg u)
    nlinarith
  have hv3 : |v| ^ 3 ≤ t * u ^ 3 := by
    have := pow_le_pow_left₀ hv0 hv 3
    have : t ^ 3 * u ^ 3 ≤ t * u ^ 3 := mul_le_mul_of_nonneg_right ht3 (by positivity)
    nlinarith
  have n1 := norm_nonneg a1
  have n2 := norm_nonneg a2
  have n3 := norm_nonneg a3
  have k1 : ‖a1‖ * (u ^ 2 * |v|) ≤ ‖a1‖ * t * u ^ 3 := by
    have : u ^ 2 * |v| ≤ u ^ 2 * (t * u) := mul_le_mul_of_nonneg_left hv (by positivity)
    nlinarith
  have k2 : ‖a2‖ * (u * |v| ^ 2) ≤ ‖a2‖ * t * u ^ 3 := by
    have : u * |v| ^ 2 ≤ u * (t * u ^ 2) := mul_le_mul_of_nonneg_left hv2 hu
    nlinarith
  have k3 : ‖a3‖ * |v| ^ 3 ≤ ‖a3‖ * t * u ^ 3 := by nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  nlinarith

/-! ## Bounds for `p` -/

theorem pN_eq (A s₁ s₂ x y : ℝ) :
    pN A s₁ s₂ x y = (1 - Real.cos x) + (1 - Real.cos y) - (1 - A) * (1 - Real.cos x) * (1 - Real.cos y)
      + s₁ * Real.sin x * (1 - Real.cos y) + s₂ * Real.sin y * (1 - Real.cos x) := by
  unfold pN pA; ring

theorem pN_swap (A s₁ s₂ x y : ℝ) : pN A s₁ s₂ x y = pN A s₂ s₁ y x := by
  unfold pN pA; ring

theorem p_bounds {A s₁ s₂ x y δ : ℝ} (hx0 : 0 < x) (hxδ : x ≤ δ) (hy : |y| ≤ x) (hδ1 : δ ≤ 1)
    (hδ : δ * (|1 - A| + |s₁| + |s₂|) ≤ 1 / 2) :
    0 < pN A s₁ s₂ x y ∧ pN A s₁ s₂ x y ≤ (2 + |1 - A| + |s₁| + |s₂|) * x ^ 2 := by
  rw [pN_eq]
  set X := 1 - Real.cos x
  set Y := 1 - Real.cos y
  have hX0 : 0 < X := one_sub_cos_pos hx0.ne' (by rw [abs_of_pos hx0]; linarith)
  have hXu : X ≤ x ^ 2 / 2 := one_sub_cos_le x
  have hY0 : 0 ≤ Y := one_sub_cos_nonneg' y
  have hy2 : y ^ 2 ≤ x ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have hYu : Y ≤ x ^ 2 / 2 := (one_sub_cos_le y).trans (by linarith)
  have hsx : |Real.sin x| ≤ x := (Real.abs_sin_le_abs).trans (le_of_eq (abs_of_pos hx0))
  have hsy : |Real.sin y| ≤ x := (Real.abs_sin_le_abs).trans hy
  have hx1 : x ≤ 1 := hxδ.trans hδ1
  have hx2 : x ^ 2 ≤ x := by nlinarith
  have hXx : X ≤ x := by linarith
  have hYx : Y ≤ x := by linarith
  have hA0 := abs_nonneg (1 - A)
  have hs1 := abs_nonneg s₁
  have hs2 := abs_nonneg s₂
  have a1 : |(1 - A) * X * Y| ≤ |1 - A| * x * Y := by
    rw [abs_mul, abs_mul, abs_of_pos hX0, abs_of_nonneg hY0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXx hA0) hY0
  have a2 : |s₁ * Real.sin x * Y| ≤ |s₁| * x * Y := by
    rw [abs_mul, abs_mul, abs_of_nonneg hY0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx hs1) hY0
  have a3 : |s₂ * Real.sin y * X| ≤ |s₂| * x * X := by
    rw [abs_mul, abs_mul, abs_of_pos hX0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsy hs2) hX0.le
  have hxs : x * (|1 - A| + |s₁| + |s₂|) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hxδ (by positivity : (0 : ℝ) ≤ |1 - A| + |s₁| + |s₂|)
    linarith
  have k1 : (|1 - A| + |s₁|) * x ≤ 1 / 2 := by
    have : 0 ≤ |s₂| * x := mul_nonneg hs2 hx0.le
    nlinarith
  have k2 : |s₂| * x ≤ 1 / 2 := by
    have : 0 ≤ (|1 - A| + |s₁|) * x := mul_nonneg (by positivity) hx0.le
    nlinarith
  have k1Y : (|1 - A| + |s₁|) * x * Y ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right k1 hY0
  have k2X : |s₂| * x * X ≤ 1 / 2 * X := mul_le_mul_of_nonneg_right k2 hX0.le
  have xY : x * Y ≤ x ^ 2 := by
    have h1 : x * Y ≤ x * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left hYu hx0.le
    have h2 : x * (x ^ 2 / 2) ≤ x ^ 2 := by nlinarith
    linarith
  have xX : x * X ≤ x ^ 2 := by
    have h1 : x * X ≤ x * (x ^ 2 / 2) := mul_le_mul_of_nonneg_left hXu hx0.le
    have h2 : x * (x ^ 2 / 2) ≤ x ^ 2 := by nlinarith
    linarith
  have e1 : |1 - A| * x * Y ≤ |1 - A| * x ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left xY hA0
  have e2 : |s₁| * x * Y ≤ |s₁| * x ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left xY hs1
  have e3 : |s₂| * x * X ≤ |s₂| * x ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left xX hs2
  have l1 := neg_abs_le ((1 - A) * X * Y)
  have l2 := neg_abs_le (s₁ * Real.sin x * Y)
  have l3 := neg_abs_le (s₂ * Real.sin y * X)
  have u1 := le_abs_self ((1 - A) * X * Y)
  have u2 := le_abs_self (s₁ * Real.sin x * Y)
  have u3 := le_abs_self (s₂ * Real.sin y * X)
  constructor
  · nlinarith
  · nlinarith

/-! ## `∫ dx/x` diverges, and the sector integrals -/

theorem lintegral_inv_top {δ : ℝ} (hδ : 0 < δ) :
    ∫⁻ x in Set.Ioc 0 δ, ENNReal.ofReal (1 / x) = ⊤ := by
  by_contra h
  have hint : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    refine ⟨measurable_inv.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioc
      fun x hx => (inv_pos.2 hx.1).le)]
    simpa [one_div] using lt_top_iff_ne_top.2 h
  rcases intervalIntegrable_inv_iff.1 hint with h | h
  · linarith
  · exact h Set.left_mem_uIcc

/-- The sector around the positive `k_x` axis. -/
def secX (δ m : ℝ) : Set (ℝ × ℝ) := {k | 0 < k.1 ∧ k.1 ≤ δ ∧ |k.2| ≤ m * k.1}

theorem measurableSet_secX (δ m : ℝ) : MeasurableSet (secX δ m) := by
  show MeasurableSet ({k : ℝ × ℝ | 0 < k.1} ∩ ({k | k.1 ≤ δ} ∩ {k | |k.2| ≤ m * k.1}))
  refine (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (show Measurable (fun k : ℝ × ℝ => |k.2|) by fun_prop)
        (show Measurable (fun k : ℝ × ℝ => m * k.1) by fun_prop)))

theorem secX_top {c m δ : ℝ} (hc : 0 < c) (hm : 0 < m) (hδ : 0 < δ) :
    ∫⁻ k in secX δ m, ENNReal.ofReal (c / k.1 ^ 2) = ⊤ := by
  have hf : Measurable fun k : ℝ × ℝ => ENNReal.ofReal (c / k.1 ^ 2) := by fun_prop
  rw [← lintegral_indicator (measurableSet_secX δ m), Measure.volume_eq_prod,
    lintegral_prod _ ((hf.indicator (measurableSet_secX δ m)).aemeasurable)]
  have inner : ∀ x : ℝ, ∫⁻ y, (secX δ m).indicator (fun k => ENNReal.ofReal (c / k.1 ^ 2)) (x, y)
      = (Set.Ioc 0 δ).indicator (fun x => ENNReal.ofReal (2 * m * c) * ENNReal.ofReal (1 / x)) x := by
    intro x
    by_cases hx : x ∈ Set.Ioc 0 δ
    · rw [Set.indicator_of_mem hx]
      have : (fun y => (secX δ m).indicator (fun k => ENNReal.ofReal (c / k.1 ^ 2)) (x, y))
          = (Set.Icc (-(m * x)) (m * x)).indicator (fun _ => ENNReal.ofReal (c / x ^ 2)) := by
        funext y
        by_cases hy : |y| ≤ m * x
        · rw [Set.indicator_of_mem (show (x, y) ∈ secX δ m from ⟨hx.1, hx.2, hy⟩),
            Set.indicator_of_mem (show y ∈ Set.Icc (-(m * x)) (m * x) from abs_le.mp hy)]
        · rw [Set.indicator_of_notMem (show (x, y) ∉ secX δ m from fun h => hy h.2.2),
            Set.indicator_of_notMem (show y ∉ Set.Icc (-(m * x)) (m * x) from
              fun h => hy (abs_le.mpr h))]
      rw [this, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by have := hx.1; positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := hx.1.ne'
      field_simp
      ring
    · rw [Set.indicator_of_notMem hx]
      have : (fun y => (secX δ m).indicator (fun k => ENNReal.ofReal (c / k.1 ^ 2)) (x, y))
          = fun _ => 0 := by
        funext y
        exact Set.indicator_of_notMem (show (x, y) ∉ secX δ m from fun h => hx ⟨h.1, h.2.1⟩) _
      rw [this, lintegral_zero]
  simp_rw [inner]
  rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_inv_top hδ]
  exact ENNReal.mul_top (by simp; positivity)

/-- The sector around the positive `k_y` axis. -/
def secY (δ m : ℝ) : Set (ℝ × ℝ) := {k | 0 < k.2 ∧ k.2 ≤ δ ∧ |k.1| ≤ m * k.2}

theorem secY_top {c m δ : ℝ} (hc : 0 < c) (hm : 0 < m) (hδ : 0 < δ) :
    ∫⁻ k in secY δ m, ENNReal.ofReal (c / k.2 ^ 2) = ⊤ := by
  have h := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).setLIntegral_comp_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun k => ENNReal.ofReal (c / k.1 ^ 2)) (secX δ m)
  rw [← Measure.volume_eq_prod] at h
  have hpre : Prod.swap ⁻¹' secX δ m = secY δ m := by
    ext k; simp [secX, secY]
  rw [hpre] at h
  rw [show (fun k : ℝ × ℝ => ENNReal.ofReal (c / k.2 ^ 2))
    = fun k => (fun k : ℝ × ℝ => ENNReal.ofReal (c / k.1 ^ 2)) (Prod.swap k) from rfl, h]
  exact secX_top hc hm hδ

/-! ## The pointwise lower bound on a sector -/

theorem pt_bound {a0 a1 a2 a3 R : ℂ} {x y p B C δ t : ℝ}
    (hx0 : 0 < x) (hxδ : x ≤ δ) (hδ1 : δ ≤ 1) (hy : |y| ≤ t / 2 * x) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hM : (‖a1‖ + ‖a2‖ + ‖a3‖) * t ≤ ‖a0‖ / 2)
    (hR : ‖R‖ ≤ B * x ^ 4) (hB : 0 < B) (hBδ : B * δ ≤ ‖a0‖ / 32)
    (hp0 : 0 < p) (hpC : p ≤ C * x ^ 2) (hC : 0 < C) :
    (‖a0‖ / 32) ^ 2 / (4 * C ^ 4) / x ^ 2
      ≤ ‖(a0 * (Real.sin x : ℂ) ^ 3 + a1 * (Real.sin x : ℂ) ^ 2 * (Real.sin y : ℂ)
          + a2 * (Real.sin x : ℂ) * (Real.sin y : ℂ) ^ 2 + a3 * (Real.sin y : ℂ) ^ 3 + R)
          / (2 * (p : ℂ) ^ 2)‖ ^ 2 := by
  set u := Real.sin x
  set v := Real.sin y
  have hx1 : x ≤ 1 := hxδ.trans hδ1
  have hxpi : x ≤ π / 2 := by linarith [Real.pi_gt_three]
  have hu1 : 2 / π * x ≤ u := Real.mul_le_sin hx0.le hxpi
  have hpi : 1 / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
  have hu2 : x / 2 ≤ u := by nlinarith
  have hu0 : 0 ≤ u := by linarith
  have hv : |v| ≤ t * u := by
    have h1 : |v| ≤ |y| := Real.abs_sin_le_abs
    have h2 : t / 2 * x ≤ t * u := by nlinarith
    linarith
  have hN := cubic_lb a0 a1 a2 a3 hu0 ht0 ht1 hv hM
  set N := a0 * (u : ℂ) ^ 3 + a1 * (u : ℂ) ^ 2 * (v : ℂ) + a2 * (u : ℂ) * (v : ℂ) ^ 2
    + a3 * (v : ℂ) ^ 3
  have hu3 : (x / 2) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by positivity) hu2 3
  have ha0 := norm_nonneg a0
  have hN' : ‖a0‖ / 16 * x ^ 3 ≤ ‖N‖ := by
    have : ‖a0‖ / 2 * (x / 2) ^ 3 ≤ ‖a0‖ / 2 * u ^ 3 :=
      mul_le_mul_of_nonneg_left hu3 (by positivity)
    nlinarith
  have hBx : B * x ^ 4 ≤ ‖a0‖ / 32 * x ^ 3 := by
    have h1 : B * x ≤ B * δ := mul_le_mul_of_nonneg_left hxδ hB.le
    have h2 : B * x * x ^ 3 ≤ ‖a0‖ / 32 * x ^ 3 :=
      mul_le_mul_of_nonneg_right (h1.trans hBδ) (by positivity)
    nlinarith
  have hL : ‖a0‖ / 32 * x ^ 3 ≤ ‖N + R‖ := by
    have := norm_sub_norm_le N (-R)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hp4 : p ^ 4 ≤ C ^ 4 * x ^ 8 := by
    have := pow_le_pow_left₀ hp0.le hpC 4
    calc p ^ 4 ≤ (C * x ^ 2) ^ 4 := this
      _ = C ^ 4 * x ^ 8 := by ring
  have hnorm : ‖(N + R) / (2 * (p : ℂ) ^ 2)‖ ^ 2 = ‖N + R‖ ^ 2 / (4 * p ^ 4) := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0,
      Complex.norm_two, div_pow]
    ring
  rw [hnorm]
  calc (‖a0‖ / 32) ^ 2 / (4 * C ^ 4) / x ^ 2
      = (‖a0‖ / 32 * x ^ 3) ^ 2 / (4 * (C ^ 4 * x ^ 8)) := by
        have := hx0.ne'; have := hC.ne'; field_simp
    _ ≤ ‖N + R‖ ^ 2 / (4 * p ^ 4) := by
        apply div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (by positivity) hL 2) (by positivity)
        linarith

/-! ## Lemma `appK:cubic` -/

theorem secX_sub {A s₁ s₂ δ m : ℝ} (hδ1 : δ ≤ 1) (hm1 : m ≤ 1)
    (hδ : δ * (|1 - A| + |s₁| + |s₂|) ≤ 1 / 2) : secX δ m ⊆ Spos A s₁ s₂ := by
  rintro ⟨x, y⟩ ⟨hx0, hxδ, hy⟩
  have hyx : |y| ≤ x := hy.trans (by nlinarith)
  have hp := (p_bounds hx0 hxδ hyx hδ1 hδ).1
  have hpi := Real.pi_gt_three
  refine ⟨⟨⟨by linarith, by linarith⟩, ?_, ?_⟩, hp⟩
  · linarith [neg_abs_le y]
  · linarith [le_abs_self y]

theorem secY_sub {A s₁ s₂ δ m : ℝ} (hδ1 : δ ≤ 1) (hm1 : m ≤ 1)
    (hδ : δ * (|1 - A| + |s₁| + |s₂|) ≤ 1 / 2) : secY δ m ⊆ Spos A s₁ s₂ := by
  rintro ⟨x, y⟩ ⟨hy0, hyδ, hx⟩
  have hxy : |x| ≤ y := hx.trans (by nlinarith)
  have hδ' : δ * (|1 - A| + |s₂| + |s₁|) ≤ 1 / 2 := by linarith
  have hp := (p_bounds hy0 hyδ hxy hδ1 hδ').1
  rw [← pN_swap] at hp
  have hpi := Real.pi_gt_three
  refine ⟨⟨⟨?_, ?_⟩, by linarith, by linarith⟩, hp⟩
  · linarith [neg_abs_le x]
  · linarith [le_abs_self x]

theorem measurable_dens (d : Fin 9 → ℂ) (A s₁ s₂ : ℝ) :
    Measurable fun k : ℝ × ℝ => ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
  ((measurable_dzq d A s₁ s₂).norm.pow_const 2).ennreal_ofReal

/-- The constants of the sector argument. -/
theorem sector_consts {a0 : ℂ} (ha : a0 ≠ 0) (M B S : ℝ) (hM0 : 0 ≤ M) (hB : 0 < B)
    (hS0 : 0 ≤ S) :
    ∃ t δ : ℝ, 0 < t ∧ t ≤ 1 ∧ M * t ≤ ‖a0‖ / 2 ∧ 0 < δ ∧ δ ≤ 1 ∧ B * δ ≤ ‖a0‖ / 32 ∧
      δ * S ≤ 1 / 2 := by
  have ha0 : 0 < ‖a0‖ := norm_pos_iff.2 ha
  refine ⟨min 1 (‖a0‖ / (2 * (M + 1))), min (min 1 (‖a0‖ / (32 * B))) (1 / (2 * (S + 1))),
    lt_min one_pos (by positivity), min_le_left _ _, ?_,
    lt_min (lt_min one_pos (by positivity)) (by positivity),
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have h1 : min 1 (‖a0‖ / (2 * (M + 1))) ≤ ‖a0‖ / (2 * (M + 1)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hM0
    have h3 : M * (‖a0‖ / (2 * (M + 1))) ≤ ‖a0‖ / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  · have h1 : min (min 1 (‖a0‖ / (32 * B))) (1 / (2 * (S + 1))) ≤ ‖a0‖ / (32 * B) :=
      (min_le_left _ _).trans (min_le_right _ _)
    calc B * min (min 1 (‖a0‖ / (32 * B))) (1 / (2 * (S + 1)))
        ≤ B * (‖a0‖ / (32 * B)) := mul_le_mul_of_nonneg_left h1 hB.le
      _ = ‖a0‖ / 32 := by field_simp
  · have h1 : min (min 1 (‖a0‖ / (32 * B))) (1 / (2 * (S + 1))) ≤ 1 / (2 * (S + 1)) :=
      min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hS0
    have h3 : 1 / (2 * (S + 1)) * S ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

theorem cubic_x {A s₁ s₂ : ℝ} {d : Fin 9 → ℂ} (hq : T9 d ∈ Q) (ha : ca0 d s₁ s₂ ≠ 0) :
    J (T9 d) (pN A s₁ s₂) = ⊤ := by
  obtain ⟨B, hB, hrem⟩ := rem_bound d A s₁ s₂
  obtain ⟨t, δ, ht0, ht1, hMt, hδ0, hδ1, hBδ, hδS⟩ := sector_consts ha
    (‖ca1 d s₁ s₂‖ + ‖ca2 d s₁ s₂‖ + ‖ca3 d s₁ s₂‖) B (|1 - A| + |s₁| + |s₂|) (by positivity) hB
    (by positivity)
  set C := 2 + |1 - A| + |s₁| + |s₂|
  have hC : 0 < C := by positivity
  set m := t / 2
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := by show t / 2 ≤ 1; linarith
  set c := (‖ca0 d s₁ s₂‖ / 32) ^ 2 / (4 * C ^ 4)
  have hc : 0 < c := by have := norm_pos_iff.2 ha; positivity
  have hsub := secX_sub (A := A) (s₁ := s₁) (s₂ := s₂) hδ1 hm1 hδS
  have hpt : ∀ k ∈ secX δ m, ENNReal.ofReal (c / k.1 ^ 2)
      ≤ ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) := by
    rintro ⟨x, y⟩ ⟨hx0, hxδ, hy⟩
    apply ENNReal.ofReal_le_ofReal
    have hyx : |y| ≤ x := hy.trans (by nlinarith)
    obtain ⟨hp0, hpC⟩ := p_bounds hx0 hxδ hyx hδ1 hδS
    have hx1 : |x| ≤ 1 := by rw [abs_of_pos hx0]; linarith
    have hy1 : |y| ≤ 1 := by linarith
    have hR := hrem x y hx1 hy1
    rw [max_eq_left (by rw [abs_of_pos hx0]; exact hyx), abs_of_pos hx0] at hR
    show c / x ^ 2 ≤ ‖dzq d A s₁ s₂ x y‖ ^ 2
    rw [dzq_eq_NumV, Num_split d hq]
    unfold N3V
    exact pt_bound hx0 hxδ hδ1 hy ht0.le ht1 hMt hR hB hBδ hp0 hpC hC
  apply top_unique
  calc ⊤ = ∫⁻ k in secX δ m, ENNReal.ofReal (c / k.1 ^ 2) := (secX_top hc hm0 hδ0).symm
    _ ≤ ∫⁻ k in secX δ m, ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
        setLIntegral_mono (measurable_dens d A s₁ s₂) hpt
    _ ≤ ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
        lintegral_mono_set hsub
    _ = J (T9 d) (pN A s₁ s₂) := (J_T9 d A s₁ s₂).symm

theorem cubic_y {A s₁ s₂ : ℝ} {d : Fin 9 → ℂ} (hq : T9 d ∈ Q) (ha : ca3 d s₁ s₂ ≠ 0) :
    J (T9 d) (pN A s₁ s₂) = ⊤ := by
  obtain ⟨B, hB, hrem⟩ := rem_bound d A s₁ s₂
  obtain ⟨t, δ, ht0, ht1, hMt, hδ0, hδ1, hBδ, hδS⟩ := sector_consts ha
    (‖ca2 d s₁ s₂‖ + ‖ca1 d s₁ s₂‖ + ‖ca0 d s₁ s₂‖) B (|1 - A| + |s₁| + |s₂|) (by positivity) hB
    (by positivity)
  have hδS' : δ * (|1 - A| + |s₂| + |s₁|) ≤ 1 / 2 := by linarith
  set C := 2 + |1 - A| + |s₂| + |s₁|
  have hC : 0 < C := by positivity
  set m := t / 2
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1 := by show t / 2 ≤ 1; linarith
  set c := (‖ca3 d s₁ s₂‖ / 32) ^ 2 / (4 * C ^ 4)
  have hc : 0 < c := by have := norm_pos_iff.2 ha; positivity
  have hsub := secY_sub (A := A) (s₁ := s₁) (s₂ := s₂) hδ1 hm1 hδS
  have hpt : ∀ k ∈ secY δ m, ENNReal.ofReal (c / k.2 ^ 2)
      ≤ ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) := by
    rintro ⟨x, y⟩ ⟨hy0, hyδ, hx⟩
    apply ENNReal.ofReal_le_ofReal
    have hxy : |x| ≤ y := hx.trans (by nlinarith)
    obtain ⟨hp0, hpC⟩ := p_bounds hy0 hyδ hxy hδ1 hδS'
    rw [← pN_swap] at hp0 hpC
    have hy1 : |y| ≤ 1 := by rw [abs_of_pos hy0]; linarith
    have hx1 : |x| ≤ 1 := by linarith
    have hR := hrem x y hx1 hy1
    rw [max_eq_right (by rw [abs_of_pos hy0]; exact hxy), abs_of_pos hy0] at hR
    show c / y ^ 2 ≤ ‖dzq d A s₁ s₂ x y‖ ^ 2
    rw [dzq_eq_NumV, Num_split d hq]
    have e : N3V d s₁ s₂ (Real.sin x) (Real.sin y)
        = ca3 d s₁ s₂ * (Real.sin y : ℂ) ^ 3 + ca2 d s₁ s₂ * (Real.sin y : ℂ) ^ 2 * (Real.sin x : ℂ)
          + ca1 d s₁ s₂ * (Real.sin y : ℂ) * (Real.sin x : ℂ) ^ 2
          + ca0 d s₁ s₂ * (Real.sin x : ℂ) ^ 3 := by
      unfold N3V; ring
    rw [e]
    exact pt_bound hy0 hyδ hδ1 hx ht0.le ht1 hMt hR hB hBδ hp0 hpC hC
  apply top_unique
  calc ⊤ = ∫⁻ k in secY δ m, ENNReal.ofReal (c / k.2 ^ 2) := (secY_top hc hm0 hδ0).symm
    _ ≤ ∫⁻ k in secY δ m, ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
        setLIntegral_mono (measurable_dens d A s₁ s₂) hpt
    _ ≤ ∫⁻ k in Spos A s₁ s₂, ENNReal.ofReal (‖dzq d A s₁ s₂ k.1 k.2‖ ^ 2) :=
        lintegral_mono_set hsub
    _ = J (T9 d) (pN A s₁ s₂) := (J_T9 d A s₁ s₂).symm

/-- **Lemma `appK:cubic`.** If `(s₁, s₂) ≠ 0`, then `J(q̃, p) = ∞` for every `q̃ ∈ 𝒬`. -/
theorem cubic {A s₁ s₂ : ℝ} (hs : (s₁, s₂) ≠ (0, 0)) {q : ℝ → ℝ → ℂ} (hq : q ∈ Q) :
    J q (pN A s₁ s₂) = ⊤ := by
  obtain ⟨d, rfl⟩ := (rangeOne_iff q).1 hq.1
  have hne : ((s₁ : ℂ) + Complex.I * s₂) / 2 ≠ 0 := by
    intro h
    have h' : (s₁ : ℂ) + Complex.I * s₂ = 0 := by
      have := congrArg (· * 2) h
      simpa using this
    have hre := congrArg Complex.re h'
    have him := congrArg Complex.im h'
    simp at hre him
    exact hs (by rw [hre, him])
  rw [← ca0_add] at hne
  by_cases h0 : ca0 d s₁ s₂ = 0
  · have h3 : ca3 d s₁ s₂ ≠ 0 := by
      intro h3; apply hne; rw [h0, h3]; ring
    exact cubic_y hq h3
  · exact cubic_x hq h0

end Qgeo.Sym
