import Mathlib

/-!
# The range one upper bound family: Step 1 (the gap), with explicit constants

Paper: `qgeo/paper/main.tex`, the definitions of `p` and `q_b` at lines 153 to 158, the remark at
line 160 (`p = 2(1 - cos²(k_x/2) cos²(k_y/2)) ≥ 0`, single zero at `k = 0`, `max p = 2`),
Theorem `thm:family` (lines 168 to 170: `min |h_ρ| = ρ²/2` exactly, attained at `k = 0`, and
`r_h(ρ) = (ρ²/4)(1 + O(ρ²))`), and its proof, opening paragraph and Step 1 (lines 613 to 616).

The paper says only "there is `K` with `|q|² - p ≥ -K p²`". Here `K = 1/2`, and it is sharp
(`K_sharp`): equality holds at `(π,0)`, `(0,π)`, `(π,π)`. Hence the threshold `ρ² ≤ 1/K` is
`ρ² ≤ 2`. Under it: `min |h_ρ| = ρ²/2` (an `IsLeast` over the whole torus),
`2 - ρ²/2 ≤ max |h_ρ| ≤ 2 + ρ⁴/16 ≤ 2 + ρ²/8` (the maximum exists, `IsGreatest`), and
`(ρ²/4)(1 - ρ⁴/32) ≤ r(ρ) ≤ (ρ²/4)(1 + ρ²/2)`.

What stays on paper: Steps 2 to 4 (the Chern number, the core and outer estimates, the limit
`T/r → 31/48`), the continuity of `r` in `ρ`, and Proposition `prop:J`.

The torus is modelled as `ℝ × ℝ` with all functions `2π`-periodic in each variable; the extrema
are taken over the range of `|h_ρ|` on all of `ℝ × ℝ`, which equals its range on the torus.
-/

namespace Qgeo.FamilyGap

open Real Set

/-- `b = 11/32` (main.tex line 168). -/
noncomputable def b : ℝ := 11 / 32

/-- `p = 3/2 - (cos x + cos y)/2 - (cos x cos y)/2` (main.tex line 154). -/
noncomputable def p (x y : ℝ) : ℝ := 3 / 2 - (cos x + cos y) / 2 - (cos x * cos y) / 2

/-- `q_b = (1-b)(sin x + i sin y) + b(sin x cos y + i sin y cos x)` with `b = 11/32`
(main.tex line 157). -/
noncomputable def q (x y : ℝ) : ℂ :=
  ((1 - b : ℝ) : ℂ) * ((↑(sin x) : ℂ) + Complex.I * (↑(sin y) : ℂ)) +
    (b : ℂ) * ((↑(sin x * cos y) : ℂ) + Complex.I * (↑(sin y * cos x) : ℂ))

/-- The shift `ν = ρ²/2`. -/
noncomputable def nu (ρ : ℝ) : ℝ := ρ ^ 2 / 2

/-- `h_ρ = (ρ Re q, ρ Im q, p - ν)` as a vector of Euclidean `ℝ³` (main.tex line 168). -/
noncomputable def h (ρ x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ * (q x y).re, ρ * (q x y).im, p x y - nu ρ]

/-- The constant of the gap inequality, `K = 1/2`. -/
noncomputable def K : ℝ := 1 / 2

/-! ## Basic algebra -/

theorem q_re (x y : ℝ) : (q x y).re = sin x * (1 - b + b * cos y) := by
  simp only [q, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem q_im (x y : ℝ) : (q x y).im = sin y * (1 - b + b * cos x) := by
  simp only [q, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

theorem normsq_q (x y : ℝ) :
    ‖q x y‖ ^ 2 = (sin x * (1 - b + b * cos y)) ^ 2 + (sin y * (1 - b + b * cos x)) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, q_re, q_im]
  ring

theorem norm_h_sq' (ρ x y : ℝ) :
    ‖h ρ x y‖ ^ 2 = (ρ * (q x y).re) ^ 2 + (ρ * (q x y).im) ^ 2 + (p x y - nu ρ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- `|h|² = ρ²|q|² + (p - ν)²`. -/
theorem norm_h_sq (ρ x y : ℝ) :
    ‖h ρ x y‖ ^ 2 = ρ ^ 2 * ‖q x y‖ ^ 2 + (p x y - nu ρ) ^ 2 := by
  rw [norm_h_sq', Complex.sq_norm, Complex.normSq_apply]
  ring

theorem p_eq' (x y : ℝ) : p x y = 2 - (1 + cos x) * (1 + cos y) / 2 := by
  unfold p; ring

theorem cos_half_sq (x : ℝ) : cos (x / 2) ^ 2 = (1 + cos x) / 2 := by
  rw [cos_sq, show 2 * (x / 2) = x by ring]; ring

/-! ## Item 1: the profile `p` (main.tex lines 160 and 613) -/

/-- `p = 2(1 - cos²(x/2) cos²(y/2))` (main.tex line 160). -/
theorem p_eq_half (x y : ℝ) : p x y = 2 * (1 - cos (x / 2) ^ 2 * cos (y / 2) ^ 2) := by
  rw [cos_half_sq, cos_half_sq]; unfold p; ring

theorem p_nonneg (x y : ℝ) : 0 ≤ p x y := by
  rw [p_eq']
  have hu : 0 ≤ 1 - cos x := by linarith [cos_le_one x]
  have hv : 0 ≤ 1 + cos y := by linarith [neg_one_le_cos y]
  nlinarith [mul_nonneg hu hv, cos_le_one y]

theorem p_le_two (x y : ℝ) : p x y ≤ 2 := by
  rw [p_eq']
  have hu : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have hv : 0 ≤ 1 + cos y := by linarith [neg_one_le_cos y]
  nlinarith [mul_nonneg hu hv]

/-- `p = 0` exactly when `cos²(x/2) cos²(y/2) = 1`. -/
theorem p_eq_zero_iff_half (x y : ℝ) : p x y = 0 ↔ cos (x / 2) ^ 2 * cos (y / 2) ^ 2 = 1 := by
  rw [p_eq_half]
  constructor <;> intro hh <;> linarith

theorem p_eq_zero_iff_cos (x y : ℝ) : p x y = 0 ↔ cos x = 1 ∧ cos y = 1 := by
  rw [p_eq']
  have hu1 := cos_le_one x
  have hv1 := cos_le_one y
  have hu0 : 0 ≤ 1 + cos x := by linarith [neg_one_le_cos x]
  have hv0 : 0 ≤ 1 + cos y := by linarith [neg_one_le_cos y]
  have hu1' : 0 ≤ 1 - cos x := by linarith
  have hv1' : 0 ≤ 1 - cos y := by linarith
  constructor
  · intro hh
    refine ⟨le_antisymm hu1 ?_, le_antisymm hv1 ?_⟩
    · nlinarith [mul_nonneg hu0 hv1']
    · nlinarith [mul_nonneg hu1' hv0]
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; norm_num

/-- `p = 0` exactly at the lattice points `x, y ∈ 2πℤ`: the single zero `k = 0` of the torus. -/
theorem p_eq_zero_iff_lattice (x y : ℝ) :
    p x y = 0 ↔ (∃ m : ℤ, x = m * (2 * π)) ∧ ∃ n : ℤ, y = n * (2 * π) := by
  rw [p_eq_zero_iff_cos, cos_eq_one_iff, cos_eq_one_iff]
  constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩; exact ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩; exact ⟨⟨m, hm.symm⟩, ⟨n, hn.symm⟩⟩

theorem p_zero_zero : p 0 0 = 0 := by norm_num [p]

theorem p_pi_pi : p π π = 2 := by norm_num [p]

theorem p_pi_zero : p π 0 = 2 := by norm_num [p]

theorem p_zero_pi : p 0 π = 2 := by norm_num [p]

/-- `min p = 0` and `max p = 2` over the torus (main.tex line 160). -/
theorem p_extrema :
    IsLeast (range fun z : ℝ × ℝ => p z.1 z.2) 0 ∧
      IsGreatest (range fun z : ℝ × ℝ => p z.1 z.2) 2 := by
  refine ⟨⟨⟨(0, 0), p_zero_zero⟩, ?_⟩, ⟨⟨(π, π), p_pi_pi⟩, ?_⟩⟩
  · rintro _ ⟨z, rfl⟩; exact p_nonneg z.1 z.2
  · rintro _ ⟨z, rfl⟩; exact p_le_two z.1 z.2

/-! ## Item 2: zeros of `q` (main.tex line 613) -/

theorem factor_pos (t : ℝ) : 0 < 1 - b + b * cos t := by
  have := neg_one_le_cos t
  unfold b; linarith

/-- `q = 0` exactly when `sin x = 0` and `sin y = 0`, because `1 - b + b cos ≥ 1 - 2b > 0`. -/
theorem q_eq_zero_iff (x y : ℝ) : q x y = 0 ↔ sin x = 0 ∧ sin y = 0 := by
  rw [Complex.ext_iff, q_re, q_im, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.mp h1).resolve_right (factor_pos y).ne',
      (mul_eq_zero.mp h2).resolve_right (factor_pos x).ne'⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

theorem q_zero_zero : q 0 0 = 0 := (q_eq_zero_iff 0 0).2 ⟨sin_zero, sin_zero⟩
theorem q_pi_pi : q π π = 0 := (q_eq_zero_iff π π).2 ⟨sin_pi, sin_pi⟩
theorem q_pi_zero : q π 0 = 0 := (q_eq_zero_iff π 0).2 ⟨sin_pi, sin_zero⟩
theorem q_zero_pi : q 0 π = 0 := (q_eq_zero_iff 0 π).2 ⟨sin_zero, sin_pi⟩

/-! ## Item 3: the gap identity (main.tex line 615) -/

/-- `|h|² - ν² = ρ²(|q|² - p) + p²` (main.tex line 615). -/
theorem gap_identity (ρ x y : ℝ) :
    ‖h ρ x y‖ ^ 2 - nu ρ ^ 2 = ρ ^ 2 * (‖q x y‖ ^ 2 - p x y) + p x y ^ 2 := by
  rw [norm_h_sq]; unfold nu; ring

/-! ## Item 4: `|q|² - p ≥ -K p²` with the sharp constant `K = 1/2` -/

/-- The certificate: with `a = cos²(x/2)`, `c = cos²(y/2)`,
`64(|q|² - p + p²/2) = a(1-a)(121c² - 18c + 25) + c(1-c)(25 + 110a - 7a²)`. -/
noncomputable def coreE (a c : ℝ) : ℝ :=
  a * (1 - a) * (121 * c ^ 2 - 18 * c + 25) + c * (1 - c) * (25 + 110 * a - 7 * a ^ 2)

theorem coreE_nonneg (a c : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ coreE a c := by
  have h1 : 0 ≤ 121 * c ^ 2 - 18 * c + 25 := by nlinarith [sq_nonneg (11 * c - 1)]
  have h3 : 0 ≤ a * (1 - a) := mul_nonneg ha0 (by linarith)
  have h4 : 0 ≤ c * (1 - c) := mul_nonneg hc0 (by linarith)
  have h2 : 0 ≤ 25 + 110 * a - 7 * a ^ 2 := by nlinarith
  unfold coreE
  exact add_nonneg (mul_nonneg h3 h1) (mul_nonneg h4 h2)

theorem gap_certificate (x y : ℝ) :
    ‖q x y‖ ^ 2 - p x y + p x y ^ 2 / 2 = coreE ((1 + cos x) / 2) ((1 + cos y) / 2) / 64 := by
  rw [normsq_q]
  simp only [coreE, p, b]
  linear_combination ((21 + 11 * cos y) / 32) ^ 2 * sin_sq_add_cos_sq x +
    ((21 + 11 * cos x) / 32) ^ 2 * sin_sq_add_cos_sq y

/-- Item 4: `|q|² - p ≥ -K p²` on the whole torus, with `K = 1/2` (main.tex line 615, where the
paper only asserts that some `K` exists). -/
theorem K_bound (x y : ℝ) : -K * p x y ^ 2 ≤ ‖q x y‖ ^ 2 - p x y := by
  have e := gap_certificate x y
  have hc := coreE_nonneg ((1 + cos x) / 2) ((1 + cos y) / 2)
    (by linarith [neg_one_le_cos x]) (by linarith [cos_le_one x])
    (by linarith [neg_one_le_cos y]) (by linarith [cos_le_one y])
  have h0 : 0 ≤ ‖q x y‖ ^ 2 - p x y + p x y ^ 2 / 2 := by
    rw [e]; exact div_nonneg hc (by norm_num)
  unfold K; linarith

/-- Equality in `K_bound` at `(π,0)`, `(0,π)`, `(π,π)`. -/
theorem K_equality :
    ‖q π 0‖ ^ 2 - p π 0 = -K * p π 0 ^ 2 ∧ ‖q 0 π‖ ^ 2 - p 0 π = -K * p 0 π ^ 2 ∧
      ‖q π π‖ ^ 2 - p π π = -K * p π π ^ 2 := by
  rw [q_pi_zero, q_zero_pi, q_pi_pi, p_pi_zero, p_zero_pi, p_pi_pi]
  unfold K; norm_num

/-- `K = 1/2` is the least constant: no smaller `K'` satisfies `|q|² - p ≥ -K' p²` everywhere. -/
theorem K_sharp : IsLeast {K' : ℝ | ∀ x y : ℝ, -K' * p x y ^ 2 ≤ ‖q x y‖ ^ 2 - p x y} K := by
  refine ⟨fun x y => K_bound x y, fun K' hK' => ?_⟩
  have hh := hK' π 0
  rw [q_pi_zero, p_pi_zero] at hh
  unfold K
  norm_num at hh
  linarith

/-! ## Item 5: consequences for `0 < ρ`, `ρ² ≤ 1/K` -/

theorem two_of_K {ρ : ℝ} (hρK : ρ ^ 2 ≤ 1 / K) : ρ ^ 2 ≤ 2 := by
  unfold K at hρK; norm_num at hρK; linarith

theorem nu_nonneg (ρ : ℝ) : 0 ≤ nu ρ := by unfold nu; positivity

/-- `|h_ρ| ≥ ρ²/2` everywhere when `ρ² ≤ 1/K` (main.tex line 615). -/
theorem norm_h_ge {ρ : ℝ} (hρK : ρ ^ 2 ≤ 1 / K) (x y : ℝ) : nu ρ ≤ ‖h ρ x y‖ := by
  have h2 := two_of_K hρK
  have hg := gap_identity ρ x y
  have hk := K_bound x y
  unfold K at hk
  have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hsq : nu ρ ^ 2 ≤ ‖h ρ x y‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hk hρ0,
      mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (p x y))]
  exact (sq_le_sq₀ (nu_nonneg ρ) (norm_nonneg _)).1 hsq

/-- Equality at the origin: `|h_ρ(0,0)| = ρ²/2` (any `ρ`). -/
theorem norm_h_origin (ρ : ℝ) : ‖h ρ 0 0‖ = nu ρ := by
  have hsq : ‖h ρ 0 0‖ ^ 2 = nu ρ ^ 2 := by
    rw [norm_h_sq, q_zero_zero, p_zero_zero]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (nu_nonneg ρ)).1 hsq

/-- `|h_ρ|` as a function on `ℝ × ℝ` (the torus, unrolled). -/
noncomputable def hnorm (ρ : ℝ) (z : ℝ × ℝ) : ℝ := ‖h ρ z.1 z.2‖

/-- Item 5, minimum: for `0 < ρ` and `ρ² ≤ 1/K`, the least value of `|h_ρ|` is exactly `ρ²/2`
(Theorem `thm:family`, main.tex line 169; proof line 615). -/
theorem min_norm_h {ρ : ℝ} (_hρ : 0 < ρ) (hρK : ρ ^ 2 ≤ 1 / K) :
    IsLeast (range (hnorm ρ)) (ρ ^ 2 / 2) := by
  refine ⟨⟨(0, 0), norm_h_origin ρ⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact norm_h_ge hρK z.1 z.2

theorem normsq_q_le_two (x y : ℝ) : ‖q x y‖ ^ 2 ≤ 2 := by
  rw [normsq_q]
  have hA0 := (factor_pos y).le
  have hB0 := (factor_pos x).le
  have hA1 : 1 - b + b * cos y ≤ 1 := by
    have := cos_le_one y; unfold b; linarith
  have hB1 : 1 - b + b * cos x ≤ 1 := by
    have := cos_le_one x; unfold b; linarith
  have e1 : (sin x * (1 - b + b * cos y)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul (sin_sq_le_one x) (pow_le_one₀ hA0 hA1) (sq_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul 1))
  have e2 : (sin y * (1 - b + b * cos x)) ^ 2 ≤ 1 := by
    rw [mul_pow]
    exact (mul_le_mul (sin_sq_le_one y) (pow_le_one₀ hB0 hB1) (sq_nonneg _) zero_le_one).trans
      (le_of_eq (one_mul 1))
  linarith

theorem norm_h_sq_le {ρ : ℝ} (hρ2 : ρ ^ 2 ≤ 2) (x y : ℝ) : ‖h ρ x y‖ ^ 2 ≤ 4 + ρ ^ 4 / 4 := by
  rw [norm_h_sq]
  have hq := normsq_q_le_two x y
  have hp0 := p_nonneg x y
  have hp2 := p_le_two x y
  unfold nu
  nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg ρ),
    mul_nonneg (sub_nonneg.2 hp2) (show 0 ≤ 2 + p x y - ρ ^ 2 by linarith)]

/-- `|h_ρ| ≤ 2 + ρ⁴/16` everywhere when `ρ² ≤ 2`. -/
theorem norm_h_le {ρ : ℝ} (hρ2 : ρ ^ 2 ≤ 2) (x y : ℝ) : ‖h ρ x y‖ ≤ 2 + ρ ^ 4 / 16 := by
  have hs := norm_h_sq_le hρ2 x y
  have hm : 0 ≤ 2 + ρ ^ 4 / 16 := by positivity
  refine (sq_le_sq₀ (norm_nonneg _) hm).1 ?_
  nlinarith [sq_nonneg (ρ ^ 4)]

theorem norm_h_pi_pi {ρ : ℝ} (hρ2 : ρ ^ 2 ≤ 2) : ‖h ρ π π‖ = 2 - ρ ^ 2 / 2 := by
  have hsq : ‖h ρ π π‖ ^ 2 = (2 - ρ ^ 2 / 2) ^ 2 := by
    rw [norm_h_sq, q_pi_pi, p_pi_pi]; unfold nu; simp
  exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).1 hsq

/-! ### The maximum exists: periodicity and compactness -/

theorem p_add_left (x y : ℝ) : p (x + 2 * π) y = p x y := by simp only [p, cos_add_two_pi]
theorem p_add_right (x y : ℝ) : p x (y + 2 * π) = p x y := by simp only [p, cos_add_two_pi]
theorem q_add_left (x y : ℝ) : q (x + 2 * π) y = q x y := by
  simp only [q, cos_add_two_pi, sin_add_two_pi]
theorem q_add_right (x y : ℝ) : q x (y + 2 * π) = q x y := by
  simp only [q, cos_add_two_pi, sin_add_two_pi]
theorem h_add_left (ρ x y : ℝ) : h ρ (x + 2 * π) y = h ρ x y := by
  unfold h; rw [p_add_left, q_add_left]
theorem h_add_right (ρ x y : ℝ) : h ρ x (y + 2 * π) = h ρ x y := by
  unfold h; rw [p_add_right, q_add_right]

theorem hnorm_eq (ρ : ℝ) (z : ℝ × ℝ) :
    hnorm ρ z = √((ρ * (sin z.1 * (1 - b + b * cos z.2))) ^ 2 +
      (ρ * (sin z.2 * (1 - b + b * cos z.1))) ^ 2 +
      (3 / 2 - (cos z.1 + cos z.2) / 2 - (cos z.1 * cos z.2) / 2 - ρ ^ 2 / 2) ^ 2) := by
  unfold hnorm
  rw [← Real.sqrt_sq (norm_nonneg (h ρ z.1 z.2)), norm_h_sq', q_re, q_im]
  rfl

theorem continuous_hnorm (ρ : ℝ) : Continuous (hnorm ρ) := by
  have e : hnorm ρ = fun z : ℝ × ℝ => √((ρ * (sin z.1 * (1 - b + b * cos z.2))) ^ 2 +
      (ρ * (sin z.2 * (1 - b + b * cos z.1))) ^ 2 +
      (3 / 2 - (cos z.1 + cos z.2) / 2 - (cos z.1 * cos z.2) / 2 - ρ ^ 2 / 2) ^ 2) :=
    funext (hnorm_eq ρ)
  rw [e]
  fun_prop

/-- The maximum of `|h_ρ|` over the torus is attained. -/
theorem exists_max (ρ : ℝ) : ∃ z : ℝ × ℝ, IsGreatest (range (hnorm ρ)) (hnorm ρ z) := by
  have hK : IsCompact (Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z0, -, hmax⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨le_rfl, two_pi_pos.le⟩, ⟨le_rfl, two_pi_pos.le⟩⟩ (continuous_hnorm ρ).continuousOn
  refine ⟨z0, ⟨z0, rfl⟩, ?_⟩
  rintro _ ⟨⟨x, y⟩, rfl⟩
  have hpx : Function.Periodic (fun t => hnorm ρ (t, y)) (2 * π) := fun t => by
    show ‖h ρ (t + 2 * π) y‖ = ‖h ρ t y‖
    rw [h_add_left]
  obtain ⟨x', hx', hxe⟩ := hpx.exists_mem_Ico₀ two_pi_pos x
  have hpy : Function.Periodic (fun t => hnorm ρ (x', t)) (2 * π) := fun t => by
    show ‖h ρ x' (t + 2 * π)‖ = ‖h ρ x' t‖
    rw [h_add_right]
  obtain ⟨y', hy', hye⟩ := hpy.exists_mem_Ico₀ two_pi_pos y
  have hmem : (x', y') ∈ Icc 0 (2 * π) ×ˢ Icc 0 (2 * π) :=
    ⟨Ico_subset_Icc_self hx', Ico_subset_Icc_self hy'⟩
  calc hnorm ρ (x, y) = hnorm ρ (x', y) := hxe
    _ = hnorm ρ (x', y') := hye
    _ ≤ hnorm ρ z0 := isMaxOn_iff.mp hmax _ hmem

/-- `min |h_ρ|`, `max |h_ρ|` over the torus and their ratio `r(ρ)`. -/
noncomputable def hmin (ρ : ℝ) : ℝ := sInf (range (hnorm ρ))
noncomputable def hmax (ρ : ℝ) : ℝ := sSup (range (hnorm ρ))
noncomputable def r (ρ : ℝ) : ℝ := hmin ρ / hmax ρ

theorem hmin_eq {ρ : ℝ} (hρ : 0 < ρ) (hρK : ρ ^ 2 ≤ 1 / K) : hmin ρ = ρ ^ 2 / 2 :=
  (min_norm_h hρ hρK).csInf_eq

theorem hmax_isGreatest (ρ : ℝ) : IsGreatest (range (hnorm ρ)) (hmax ρ) := by
  obtain ⟨z, hz⟩ := exists_max ρ
  unfold hmax; rw [hz.csSup_eq]; exact hz

/-- Item 5, maximum: `max |h_ρ|` is attained, and `2 - ρ²/2 ≤ max |h_ρ| ≤ 2 + ρ⁴/16 ≤ 2 + ρ²/8`
(the paper's `max |h| = 2 + O(ρ²)`, main.tex line 615, with `M = 1/8`). -/
theorem max_norm_h {ρ : ℝ} (_hρ : 0 < ρ) (hρK : ρ ^ 2 ≤ 1 / K) :
    IsGreatest (range (hnorm ρ)) (hmax ρ) ∧ 2 - ρ ^ 2 / 2 ≤ hmax ρ ∧
      hmax ρ ≤ 2 + ρ ^ 4 / 16 ∧ hmax ρ ≤ 2 + ρ ^ 2 / 8 := by
  have h2 := two_of_K hρK
  have hG := hmax_isGreatest ρ
  have hlo : 2 - ρ ^ 2 / 2 ≤ hmax ρ := by
    rw [← norm_h_pi_pi h2]; exact hG.2 ⟨(π, π), rfl⟩
  have hhi : hmax ρ ≤ 2 + ρ ^ 4 / 16 := by
    obtain ⟨z, hz⟩ := hG.1
    rw [← hz]; exact norm_h_le h2 z.1 z.2
  refine ⟨hG, hlo, hhi, ?_⟩
  have : ρ ^ 4 / 16 ≤ ρ ^ 2 / 8 := by nlinarith [sq_nonneg ρ]
  linarith

/-- Item 5, the ratio: for `0 < ρ`, `ρ² ≤ 1/K`,
`(ρ²/4)(1 - ρ⁴/32) ≤ r(ρ) ≤ (ρ²/4)(1 + ρ²/2)`, hence `|r(ρ) - ρ²/4| ≤ (ρ²/4)(ρ²/2)`, i.e.
`r(ρ) = (ρ²/4)(1 + O(ρ²))` (Theorem `thm:family`, main.tex line 169; proof line 615). -/
theorem r_bounds {ρ : ℝ} (hρ : 0 < ρ) (hρK : ρ ^ 2 ≤ 1 / K) :
    r ρ = (ρ ^ 2 / 2) / hmax ρ ∧
      ρ ^ 2 / 4 * (1 - ρ ^ 4 / 32) ≤ r ρ ∧ r ρ ≤ ρ ^ 2 / 4 * (1 + ρ ^ 2 / 2) ∧
        |r ρ - ρ ^ 2 / 4| ≤ ρ ^ 2 / 4 * (ρ ^ 2 / 2) := by
  have h2 := two_of_K hρK
  obtain ⟨-, hlo, hhi, -⟩ := max_norm_h hρ hρK
  have hr : r ρ = (ρ ^ 2 / 2) / hmax ρ := by unfold r; rw [hmin_eq hρ hρK]
  have hM : 0 < hmax ρ := by linarith
  have hρ0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have L : ρ ^ 2 / 4 * (1 - ρ ^ 4 / 32) ≤ r ρ := by
    rw [hr, le_div_iff₀ hM]
    have hc : 0 ≤ ρ ^ 2 / 4 * (1 - ρ ^ 4 / 32) := by
      apply mul_nonneg (by positivity)
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hhi hc, pow_nonneg hρ0 5]
  have U : r ρ ≤ ρ ^ 2 / 4 * (1 + ρ ^ 2 / 2) := by
    rw [hr, div_le_iff₀ hM]
    have hc : 0 ≤ ρ ^ 2 / 4 * (1 + ρ ^ 2 / 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hlo hc,
      mul_nonneg (mul_nonneg hρ0 hρ0) (sub_nonneg.2 h2)]
  refine ⟨hr, L, U, abs_le.2 ⟨?_, by nlinarith⟩⟩
  nlinarith [mul_nonneg (mul_nonneg hρ0 hρ0) (sub_nonneg.2 h2)]

/-! ## Non-vacuity: `ρ = 1` satisfies all hypotheses -/

theorem rho_one_ok : (0 : ℝ) < 1 ∧ (1 : ℝ) ^ 2 ≤ 1 / K := by
  unfold K; norm_num

example : IsLeast (range (hnorm 1)) (1 ^ 2 / 2) := min_norm_h rho_one_ok.1 rho_one_ok.2

example : (1 : ℝ) ^ 2 / 4 * (1 - 1 ^ 4 / 32) ≤ r 1 ∧ r 1 ≤ 1 ^ 2 / 4 * (1 + 1 ^ 2 / 2) :=
  ⟨(r_bounds rho_one_ok.1 rho_one_ok.2).2.1, (r_bounds rho_one_ok.1 rho_one_ok.2).2.2.1⟩

end Qgeo.FamilyGap

#print axioms Qgeo.FamilyGap.p_eq_half
#print axioms Qgeo.FamilyGap.p_extrema
#print axioms Qgeo.FamilyGap.p_eq_zero_iff_half
#print axioms Qgeo.FamilyGap.p_eq_zero_iff_lattice
#print axioms Qgeo.FamilyGap.q_eq_zero_iff
#print axioms Qgeo.FamilyGap.gap_identity
#print axioms Qgeo.FamilyGap.K_bound
#print axioms Qgeo.FamilyGap.K_equality
#print axioms Qgeo.FamilyGap.K_sharp
#print axioms Qgeo.FamilyGap.norm_h_ge
#print axioms Qgeo.FamilyGap.norm_h_origin
#print axioms Qgeo.FamilyGap.min_norm_h
#print axioms Qgeo.FamilyGap.max_norm_h
#print axioms Qgeo.FamilyGap.r_bounds
