import Mathlib

/-!
# The circle term of Step 2 (AU lines 219 to 226)

Paper: `qgeo/paper/app_unconditional.tex`, paragraph "The circle term". In
`Qgeo.RangeFreeSplit.HypSplit` the line AU 226 is the assumed field

  `circle : ∀ᶠ j in atTop, (π * lam j / mu) * P * (1 + δ j) ≤ B j / 2`.

This file proves that line from one analytic input, uniform convergence on the circle.

## The integral

`cbarIntegral f c R` is the paper's `∮_{∂O} f dκ̄` along the counterclockwise circle
`∂O = {|κ - c| = R}`: with `κ(θ) = c + R e^{iθ}`, `θ ∈ [0, 2π]`, we have `dκ̄ = conj (κ'(θ)) dθ`, so

  `cbarIntegral f c R = ∫_0^{2π} conj (κ'(θ)) * f (κ(θ)) dθ`.

Relation to Mathlib's circle integral `∮ z in C(c, R), g z = ∫_0^{2π} κ'(θ) • g (κ(θ)) dθ`
(the `dz` integral): `cbarIntegral f c R = conj (∮ z in C(c, R), conj (f z))`
(`cbarIntegral_eq_conj_circleIntegral`, no integrability needed).

## What is proved

1. `cbarIntegral_wN`: for `α ≠ 0`, `μ ≠ 0`, `κp ∈ ball c R`, the `dκ̄` integral of
   `w'_N(κ) = β/ᾱ + 1/(ᾱ² μ̄ (κ̄ - κ̄p))` equals `-2πi/(ᾱ² μ̄)`.
2. `half_norm_cbarIntegral_wN`: `(1/2) ‖…‖ = π / (‖α‖² ‖μ‖)`, and `inv_normSq_eq` :
   `1/‖α‖² = 1 + ‖β/ᾱ‖²` under `‖α‖² + ‖β‖² = 1`.
3. `tendsto_half_norm_cbarIntegral`: if `w j` is continuous on the circle and `w j → w'_N`
   uniformly on it, then `(1/2)‖∮ w j dκ̄‖ → π/(‖α‖²‖μ‖)`. `circle_term_eq` gives an explicit
   `δ j → 0` with `(π λ_j/‖μ‖) P (1 + δ_j) = B_j / 2` for every `j`, `B_j = λ_j ‖∮_{∂O} w_j dκ̄‖`,
   `P = 1/‖α‖²`; `circle_term` is the `∀ᶠ … ≤` form of the field `circle`.
4. `cbarIntegral_affine`: the change of variables
   `∮_{c_j + λ ∂O} f dz̄ = λ ∮_{∂O} f (c_j + λ κ) dκ̄` (for every real `λ`; the circle
   `c_j + λ ∂O` is `C(c_j + λ c, λ R)`). `circle_term_scaled` states the circle term with
   `B_j = ‖∮_{c_j + λ_j ∂O} W_j dz̄‖`, the quantity named in `RangeFreeSplit`.
5. `wN_eq_mobius`: the algebra of AU 221 to 223: with `w = 1/(μ̄ κ̄)` and `α ᾱ + β β̄ = 1`,
   `(α w + β)/(-β̄ w + ᾱ) = w'_N(κ)` for `κ_p = β/(α μ)`.

## What stays on paper

* The uniform convergence `w'_j(c_j + λ_j ·) → w'_N` on `∂O` (it comes from the bubble,
  `n̂_j → N_μ` in `C^1` on `Ō`). Here it is the hypothesis `TendstoUniformlyOn`.
* That `w'_N` is the coordinate of `R_1 N_μ`: that `R_1` acts on the stereographic coordinate as
  the Möbius map `w ↦ (α w + β)/(-β̄ w + ᾱ)` with `|α|²+|β|²=1`, that `N_μ` has coordinate
  `1/(μ̄ κ̄)`, and that `κ_p ∈ O`, `α ≠ 0` (from `p ≠ ẑ`). Only the algebra (item 5) is checked.
* The identification `P = 1/|α|² = 2/(1 - p·ẑ)` (geometry of `R_1 ẑ`). Here `P := 1/‖α‖²`.
* In `HypSplit`, `mu` is a real number; here it is `‖μ‖` for complex `μ`.
-/

namespace Qgeo.CircleTerm

open Complex ComplexConjugate Metric Filter Topology Real MeasureTheory

/-- The paper's `∮_{|κ-c|=R} f dκ̄`, counterclockwise: `∫_0^{2π} conj (κ'(θ)) f (κ(θ)) dθ` with
`κ(θ) = circleMap c R θ = c + R e^{iθ}`. -/
noncomputable def cbarIntegral (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..2 * π, conj (deriv (circleMap c R) θ) * f (circleMap c R θ)

/-- The limit coordinate `w'_N(κ) = β/ᾱ + 1/(ᾱ² μ̄ (κ̄ - κ̄_p))` of AU 221. -/
noncomputable def wN (α β μ κp : ℂ) (κ : ℂ) : ℂ :=
  β / conj α + 1 / (conj α ^ 2 * conj μ * (conj κ - conj κp))

lemma intervalIntegral_conj (f : ℝ → ℂ) :
    ∫ θ in (0 : ℝ)..2 * π, conj (f θ) = conj (∫ θ in (0 : ℝ)..2 * π, f θ) := by
  have h : (0 : ℝ) ≤ 2 * π := by positivity
  rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h]
  exact integral_conj

/-- Bridge to Mathlib: `∮ f dκ̄ = conj (∮ conj f dκ)`. -/
theorem cbarIntegral_eq_conj_circleIntegral (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    cbarIntegral f c R = conj (∮ z in C(c, R), conj (f z)) := by
  unfold cbarIntegral circleIntegral
  rw [← intervalIntegral_conj]
  congr 1
  funext θ
  simp only [smul_eq_mul, map_mul, Complex.conj_conj]

lemma circleIntegral_const (B c : ℂ) (R : ℝ) : (∮ _ in C(c, R), B) = 0 := by
  have h1 := circleIntegral.integral_sub_zpow_of_ne (n := 0) (by norm_num) c c R
  simp only [zpow_zero] at h1
  calc (∮ _ in C(c, R), B) = ∮ _ in C(c, R), B * 1 := by simp only [mul_one]
    _ = B * ∮ _ in C(c, R), (1 : ℂ) := circleIntegral.integral_const_mul _ _ _ _
    _ = 0 := by rw [h1, mul_zero]

lemma ne_of_mem_sphere_of_mem_ball {c κp z : ℂ} {R : ℝ} (hp : κp ∈ ball c R)
    (hz : z ∈ sphere c R) : z ≠ κp := by
  rintro rfl
  rw [mem_sphere] at hz
  rw [mem_ball] at hp
  linarith

/-- Item 1: the exact value of the limit integral. -/
theorem cbarIntegral_wN {α β μ κp c : ℂ} {R : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hp : κp ∈ ball c R) :
    cbarIntegral (wN α β μ κp) c R = -2 * π * I / (conj α ^ 2 * conj μ) := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg (mem_ball.mp hp)
  rw [cbarIntegral_eq_conj_circleIntegral]
  have hfun : (fun z => conj (wN α β μ κp z)) =
      fun z => conj β / α + (α ^ 2 * μ)⁻¹ * (z - κp)⁻¹ := by
    funext z
    simp only [wN, map_add, map_div₀, map_one, map_mul, map_pow, map_sub, map_inv₀, Complex.conj_conj,
      one_div, mul_inv]
  have hint : CircleIntegrable (fun z => (α ^ 2 * μ)⁻¹ * (z - κp)⁻¹) c R := by
    apply ContinuousOn.circleIntegrable hR.le
    refine continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀ ?_)
    intro z hz
    exact sub_ne_zero.mpr (ne_of_mem_sphere_of_mem_ball hp hz)
  rw [hfun, circleIntegral.integral_add (circleIntegrable_const _ _ _) hint,
    circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hp,
    circleIntegral_const, zero_add]
  have ha : conj α ≠ 0 := (map_ne_zero _).mpr hα
  have hm : conj μ ≠ 0 := (map_ne_zero _).mpr hμ
  simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  field_simp

/-- Item 2: the modulus. -/
theorem half_norm_cbarIntegral_wN {α β μ κp c : ℂ} {R : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hp : κp ∈ ball c R) :
    (1 / 2) * ‖cbarIntegral (wN α β μ κp) c R‖ = π / (‖α‖ ^ 2 * ‖μ‖) := by
  rw [cbarIntegral_wN hα hμ hp]
  have h2 : ‖(-2 * (π : ℂ) * I)‖ = 2 * π := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_one, Complex.norm_two]
  rw [norm_div, h2, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj]
  have ha : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hm : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  field_simp

/-- Item 2: `1/|α|² = 1 + |β/ᾱ|²` when `|α|² + |β|² = 1`. -/
theorem inv_normSq_eq {α β : ℂ} (hα : α ≠ 0) (h : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    1 / ‖α‖ ^ 2 = 1 + ‖β / conj α‖ ^ 2 := by
  have hne : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  rw [norm_div, Complex.norm_conj, div_pow, one_add_div hne, h]

lemma continuous_integrand {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (sphere c R)) :
    Continuous (fun θ => conj (deriv (circleMap c R) θ) * f (circleMap c R θ)) := by
  have e : (fun θ => conj (deriv (circleMap c R) θ)) = fun θ => conj (circleMap 0 R θ * I) := by
    funext θ
    rw [deriv_circleMap]
  have h1 : Continuous fun θ => conj (deriv (circleMap c R) θ) := by
    rw [e]
    exact Complex.continuous_conj.comp ((continuous_circleMap 0 R).mul continuous_const)
  exact h1.mul (hf.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR))

lemma cbarIntegral_sub {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (sphere c R)) (hg : ContinuousOn g (sphere c R)) :
    cbarIntegral f c R - cbarIntegral g c R = cbarIntegral (fun z => f z - g z) c R := by
  unfold cbarIntegral
  rw [← intervalIntegral.integral_sub ((continuous_integrand hR hf).intervalIntegrable _ _)
    ((continuous_integrand hR hg).intervalIntegrable _ _)]
  congr 1
  funext θ
  ring

lemma norm_cbarIntegral_le {f : ℂ → ℂ} {c : ℂ} {R ε : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ ε) :
    ‖cbarIntegral f c R‖ ≤ R * ε * |2 * π - 0| := by
  unfold cbarIntegral
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  rw [norm_mul, Complex.norm_conj, deriv_circleMap, norm_mul, norm_circleMap_zero,
    Complex.norm_I, mul_one, abs_of_nonneg hR]
  exact mul_le_mul_of_nonneg_left (hf _ (circleMap_mem_sphere c hR θ)) hR

lemma continuousOn_wN {α β μ κp c : ℂ} {R : ℝ} (hα : α ≠ 0) (hμ : μ ≠ 0)
    (hp : κp ∈ ball c R) : ContinuousOn (wN α β μ κp) (sphere c R) := by
  have hA : conj α ^ 2 * conj μ ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ((map_ne_zero _).mpr hα)) ((map_ne_zero _).mpr hμ)
  have h1 : Continuous (fun κ : ℂ => conj α ^ 2 * conj μ * (conj κ - conj κp)) :=
    continuous_const.mul (Complex.continuous_conj.sub continuous_const)
  have h2 : ContinuousOn (fun κ : ℂ => (conj α ^ 2 * conj μ * (conj κ - conj κp))⁻¹)
      (sphere c R) := by
    refine h1.continuousOn.inv₀ ?_
    intro z hz
    refine mul_ne_zero hA (sub_ne_zero.mpr ?_)
    intro h
    apply ne_of_mem_sphere_of_mem_ball hp hz
    have h' := congrArg conj h
    rw [Complex.conj_conj, Complex.conj_conj] at h'
    exact h'
  have e : wN α β μ κp = fun κ => β / conj α + (conj α ^ 2 * conj μ * (conj κ - conj κp))⁻¹ := by
    funext κ
    simp only [wN, one_div]
  rw [e]
  exact continuousOn_const.add h2

/-- Item 3: uniform convergence on the circle gives convergence of `(1/2)|∮ w_j dκ̄|`. -/
theorem tendsto_half_norm_cbarIntegral {w : ℕ → ℂ → ℂ} {α β μ κp c : ℂ} {R : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hp : κp ∈ ball c R)
    (hcont : ∀ j, ContinuousOn (w j) (sphere c R))
    (hunif : TendstoUniformlyOn w (wN α β μ κp) atTop (sphere c R)) :
    Tendsto (fun j => (1 / 2) * ‖cbarIntegral (w j) c R‖) atTop
      (𝓝 (π / (‖α‖ ^ 2 * ‖μ‖))) := by
  have hR : 0 < R := lt_of_le_of_lt dist_nonneg (mem_ball.mp hp)
  have hI : Tendsto (fun j => cbarIntegral (w j) c R) atTop
      (𝓝 (cbarIntegral (wN α β μ κp) c R)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hK : 0 < 2 * π * R + 1 := by positivity
    have hη : 0 < ε / (2 * π * R + 1) := div_pos hε hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ hη] with j hj
    rw [dist_eq_norm, cbarIntegral_sub hR.le (hcont j) (continuousOn_wN hα hμ hp)]
    have hb : ∀ z ∈ sphere c R, ‖w j z - wN α β μ κp z‖ ≤ ε / (2 * π * R + 1) := by
      intro z hz
      have := hj z hz
      rw [dist_comm, dist_eq_norm] at this
      exact this.le
    refine lt_of_le_of_lt (norm_cbarIntegral_le hR.le hb) ?_
    rw [sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have e : R * (ε / (2 * π * R + 1)) * (2 * π) = ε * ((2 * π * R) / (2 * π * R + 1)) := by
      field_simp
    rw [e]
    have hlt : (2 * π * R) / (2 * π * R + 1) < 1 := (div_lt_one hK).mpr (by linarith)
    exact mul_lt_of_lt_one_right hε hlt
  have h := (hI.norm).const_mul (1 / 2 : ℝ)
  rwa [half_norm_cbarIntegral_wN hα hμ hp] at h

/-- Item 3 in the shape of the field `circle`, with equality for every `j`:
`B_j = λ_j |∮_{∂O} w_j dκ̄|`, `P = 1/|α|²`, and an explicit `δ_j → 0`. -/
theorem circle_term_eq {w : ℕ → ℂ → ℂ} {lam : ℕ → ℝ} {α β μ κp c : ℂ} {R : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hp : κp ∈ ball c R)
    (hcont : ∀ j, ContinuousOn (w j) (sphere c R))
    (hunif : TendstoUniformlyOn w (wN α β μ κp) atTop (sphere c R)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ j, (π * lam j / ‖μ‖) * (1 / ‖α‖ ^ 2) * (1 + δ j) =
        (lam j * ‖cbarIntegral (w j) c R‖) / 2 := by
  have ha : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hm : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
  have hL : π / (‖α‖ ^ 2 * ‖μ‖) ≠ 0 := by positivity
  refine ⟨fun j => (1 / 2) * ‖cbarIntegral (w j) c R‖ / (π / (‖α‖ ^ 2 * ‖μ‖)) - 1, ?_, ?_⟩
  · have h := ((tendsto_half_norm_cbarIntegral hα hμ hp hcont hunif).div_const
      (π / (‖α‖ ^ 2 * ‖μ‖))).sub_const 1
    rwa [div_self hL, sub_self] at h
  · intro j
    rw [add_sub_cancel]
    field_simp

/-- Item 3, the literal shape of `HypSplit.circle`. -/
theorem circle_term {w : ℕ → ℂ → ℂ} {lam : ℕ → ℝ} {α β μ κp c : ℂ} {R : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hp : κp ∈ ball c R)
    (hcont : ∀ j, ContinuousOn (w j) (sphere c R))
    (hunif : TendstoUniformlyOn w (wN α β μ κp) atTop (sphere c R)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, (π * lam j / ‖μ‖) * (1 / ‖α‖ ^ 2) * (1 + δ j) ≤
        (lam j * ‖cbarIntegral (w j) c R‖) / 2 := by
  obtain ⟨δ, hδ, h⟩ := circle_term_eq (lam := lam) hα hμ hp hcont hunif
  exact ⟨δ, hδ, Eventually.of_forall fun j => (h j).le⟩

/-- Item 4, change of variables: `∮_{c_j + λ ∂O} f dz̄ = λ ∮_{∂O} f (c_j + λ κ) dκ̄`, where
`∂O = C(c, R)` and `c_j + λ ∂O = C(c_j + λ c, λ R)`. -/
theorem cbarIntegral_affine (f : ℂ → ℂ) (cj c : ℂ) (l R : ℝ) :
    cbarIntegral f (cj + l * c) (l * R) = l * cbarIntegral (fun κ => f (cj + l * κ)) c R := by
  unfold cbarIntegral
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext θ
  have h1 : circleMap (cj + l * c) (l * R) θ = cj + l * circleMap c R θ := by
    simp only [circleMap]
    push_cast
    ring
  have h0 : circleMap 0 (l * R) θ = l * circleMap 0 R θ := by
    simp only [circleMap]
    push_cast
    ring
  rw [deriv_circleMap, deriv_circleMap, h1, h0]
  simp only [map_mul, Complex.conj_ofReal]
  ring

/-- Item 3 with item 4: the circle term for `B_j = |∮_{c_j + λ_j ∂O} W_j dz̄|`, assuming that the
rescaled maps `κ ↦ W_j (c_j + λ_j κ)` are continuous on `∂O` and converge uniformly there to
`w'_N`. -/
theorem circle_term_scaled {W : ℕ → ℂ → ℂ} {lam : ℕ → ℝ} {cj : ℕ → ℂ} {α β μ κp c : ℂ} {R : ℝ}
    (hα : α ≠ 0) (hμ : μ ≠ 0) (hp : κp ∈ ball c R) (hlam : ∀ j, 0 < lam j)
    (hcont : ∀ j, ContinuousOn (fun κ => W j (cj j + lam j * κ)) (sphere c R))
    (hunif : TendstoUniformlyOn (fun j κ => W j (cj j + lam j * κ)) (wN α β μ κp) atTop
      (sphere c R)) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ j, (π * lam j / ‖μ‖) * (1 / ‖α‖ ^ 2) * (1 + δ j) =
        ‖cbarIntegral (W j) (cj j + lam j * c) (lam j * R)‖ / 2 := by
  obtain ⟨δ, hδ, h⟩ := circle_term_eq (lam := lam) hα hμ hp hcont hunif
  refine ⟨δ, hδ, fun j => ?_⟩
  rw [h j, cbarIntegral_affine, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hlam j)]

/-- Item 5, the algebra of AU 221 to 223: with `w = 1/(μ̄ κ̄)`, the Möbius map
`w ↦ (α w + β)/(-β̄ w + ᾱ)` with `α ᾱ + β β̄ = 1` gives `w'_N(κ)` for `κ_p = β/(α μ)`. -/
theorem wN_eq_mobius {α β μ κ : ℂ} (hα : α ≠ 0) (hμ : μ ≠ 0) (hκ : κ ≠ 0)
    (hab : α * conj α + β * conj β = 1) (hκp : κ ≠ β / (α * μ)) :
    (α * (1 / (conj μ * conj κ)) + β) / (-conj β * (1 / (conj μ * conj κ)) + conj α) =
      wN α β μ (β / (α * μ)) κ := by
  have ha : conj α ≠ 0 := (map_ne_zero _).mpr hα
  have hm : conj μ ≠ 0 := (map_ne_zero _).mpr hμ
  have hk : conj κ ≠ 0 := (map_ne_zero _).mpr hκ
  have hD : conj α * conj μ * conj κ - conj β ≠ 0 := by
    intro h
    apply hκp
    have hc : conj κ = conj β / (conj α * conj μ) := by
      rw [eq_div_iff (mul_ne_zero ha hm)]
      linear_combination h
    have := congrArg conj hc
    simpa [map_div₀, map_mul, Complex.conj_conj] using this
  simp only [wN, map_div₀, map_mul]
  generalize conj α = a at *
  generalize conj β = b' at *
  generalize conj μ = m at *
  generalize conj κ = k at *
  have hmk : m * k ≠ 0 := mul_ne_zero hm hk
  have ham : a * m ≠ 0 := mul_ne_zero ha hm
  have e1 : (α * (1 / (m * k)) + β) * (m * k) = α + β * (m * k) := by
    rw [add_mul, mul_assoc, one_div_mul_cancel hmk, mul_one]
  have e2 : (-b' * (1 / (m * k)) + a) * (m * k) = a * m * k - b' := by
    rw [add_mul, mul_assoc, one_div_mul_cancel hmk]
    ring
  have e3 : a ^ 2 * m * (k - b' / (a * m)) = a * (a * m * k - b') := by
    have : a ^ 2 * m * (b' / (a * m)) = a * b' := by
      rw [mul_div_assoc', div_eq_iff ham]
      ring
    rw [mul_sub, this]
    ring
  rw [← mul_div_mul_right _ _ hmk, e1, e2, e3,
    div_add_div _ _ ha (mul_ne_zero ha hD),
    div_eq_div_iff hD (mul_ne_zero ha (mul_ne_zero ha hD))]
  linear_combination (a * (a * m * k - b')) * hab

end Qgeo.CircleTerm

#print axioms Qgeo.CircleTerm.cbarIntegral_eq_conj_circleIntegral
#print axioms Qgeo.CircleTerm.cbarIntegral_wN
#print axioms Qgeo.CircleTerm.half_norm_cbarIntegral_wN
#print axioms Qgeo.CircleTerm.inv_normSq_eq
#print axioms Qgeo.CircleTerm.tendsto_half_norm_cbarIntegral
#print axioms Qgeo.CircleTerm.circle_term_eq
#print axioms Qgeo.CircleTerm.circle_term
#print axioms Qgeo.CircleTerm.cbarIntegral_affine
#print axioms Qgeo.CircleTerm.circle_term_scaled
#print axioms Qgeo.CircleTerm.wN_eq_mobius
