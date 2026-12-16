import Mathlib

/-!
# The degree one bubble density

Explicit integrals used in the proof of Theorem V (paper appendix `app:V`):
the curvature density of the unit bubble is `2 (1 + |κ|²)⁻²`, its mass is `2π`,
the integral of its square is `4π/3`, and `(1/(2π)) · (4π/3) = 2/3`.

Method: polar coordinates (`integral_comp_polarCoord_symm`) reduce each integral to
`2π · ∫₀^∞ r g(r²) dr`, and the radial integrals are evaluated with an explicit
antiderivative (`integral_Ioi_of_hasDerivAt_of_nonneg'`). Integrability follows since the
Bochner integral is nonzero.
-/

open MeasureTheory Set Filter Real

open scoped Topology

namespace Qgeo.FreeBubble

/-- Radial reduction on `ℝ × ℝ`: `∫ g(x² + y²) = 2π ∫₀^∞ r g(r²) dr`. -/
theorem integral_radial (g : ℝ → ℝ) :
    ∫ p : ℝ × ℝ, g (p.1 ^ 2 + p.2 ^ 2) = 2 * π * ∫ r in Ioi (0 : ℝ), r * g (r ^ 2) := by
  have h : ∀ p : ℝ × ℝ,
      p.1 • g ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2) = p.1 * g (p.1 ^ 2) := by
    intro p
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have hc := cos_sq_add_sin_sq p.2
    have : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
      linear_combination p.1 ^ 2 * hc
    rw [this]
  rw [← integral_comp_polarCoord_symm]
  simp_rw [h]
  have hprod := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => r * g (r ^ 2)) (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-π) π)
  simp only [mul_one] at hprod
  rw [polarCoord_target, Measure.volume_eq_prod, hprod, setIntegral_const, smul_eq_mul, mul_one,
    Real.volume_real_Ioo]
  rw [max_eq_left (by linarith [pi_pos])]
  ring

/-- `∫₀^∞ r · 2(1+r²)⁻² dr = 1`. -/
theorem radial_density : ∫ r in Ioi (0 : ℝ), r * (2 / (1 + r ^ 2) ^ 2) = 1 := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -(1 + r ^ 2)⁻¹) (x * (2 / (1 + x ^ 2) ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_id x).pow 2).const_add 1
    have h2 := (h1.inv (hpos x).ne').neg
    convert h2 using 1
    field_simp
  have hlim : Tendsto (fun r : ℝ => -(1 + r ^ 2)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    simpa using h3.inv_tendsto_atTop.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x hx => by
    have := hpos x; have : (0 : ℝ) < x := hx; positivity) hlim]
  norm_num

/-- `∫₀^∞ r · (2(1+r²)⁻²)² dr = 2/3`. -/
theorem radial_density_sq :
    ∫ r in Ioi (0 : ℝ), r * (2 / (1 + r ^ 2) ^ 2) ^ 2 = 2 / 3 := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun r : ℝ => -(2 / 3) * ((1 + r ^ 2) ^ 3)⁻¹)
        (x * (2 / (1 + x ^ 2) ^ 2) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun r : ℝ => (1 + r ^ 2) ^ 3) (3 * (1 + x ^ 2) ^ 2 * (2 * x)) x := by
      have h0 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * x) x := by
        simpa using ((hasDerivAt_id x).pow 2).const_add 1
      simpa using h0.fun_pow 3
    have h2 := (h1.inv (pow_ne_zero 3 (hpos x).ne')).const_mul (-(2 / 3) : ℝ)
    convert h2 using 1
    field_simp
  have hlim : Tendsto (fun r : ℝ => -(2 / 3) * ((1 + r ^ 2) ^ 3)⁻¹) atTop (𝓝 0) := by
    have h3 : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
    have h4 : Tendsto (fun r : ℝ => (1 + r ^ 2) ^ 3) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).comp h3
    simpa using h4.inv_tendsto_atTop.const_mul (-(2 / 3) : ℝ)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun x hx => by
    have := hpos x; have : (0 : ℝ) < x := hx; positivity) hlim]
  norm_num

theorem integral_bubble_density :
    ∫ p : ℝ × ℝ, 2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 = 2 * π := by
  have h := integral_radial (fun s => 2 / (1 + s) ^ 2)
  simp only [← add_assoc] at h
  rw [h, radial_density, mul_one]

theorem integral_bubble_density_sq :
    ∫ p : ℝ × ℝ, (2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) ^ 2 = 4 * π / 3 := by
  have h := integral_radial (fun s => (2 / (1 + s) ^ 2) ^ 2)
  simp only [← add_assoc] at h
  rw [h, radial_density_sq]
  ring

theorem integrable_bubble_density :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => 2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_bubble_density]
  positivity

theorem integrable_bubble_density_sq :
    MeasureTheory.Integrable (fun p : ℝ × ℝ => (2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) ^ 2) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_bubble_density_sq]
  positivity

/-- The constant of Theorem V: (1/(2π)) · ∫ F² for the unit bubble. -/
theorem two_thirds :
    (1 / (2 * π)) * ∫ p : ℝ × ℝ, (2 / (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2) ^ 2 = 2 / 3 := by
  rw [integral_bubble_density_sq]
  field_simp
  ring

/-- The polar form written in appendix `app:V`:
`8π ∫₀^∞ ϱ (1+ϱ²)⁻⁴ dϱ = 4π/3`. -/
theorem polar_form_app_V :
    8 * π * ∫ ϱ in Ioi (0 : ℝ), ϱ * ((1 + ϱ ^ 2) ^ 4)⁻¹ = 4 * π / 3 := by
  have h : ∀ ϱ : ℝ, ϱ * ((1 + ϱ ^ 2) ^ 4)⁻¹ = (1 / 4) * (ϱ * (2 / (1 + ϱ ^ 2) ^ 2) ^ 2) := by
    intro ϱ
    have : (1 + ϱ ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [h]
  rw [integral_const_mul, radial_density_sq]
  ring

end Qgeo.FreeBubble

#print axioms Qgeo.FreeBubble.integrable_bubble_density
#print axioms Qgeo.FreeBubble.integral_bubble_density
#print axioms Qgeo.FreeBubble.integrable_bubble_density_sq
#print axioms Qgeo.FreeBubble.integral_bubble_density_sq
#print axioms Qgeo.FreeBubble.two_thirds
#print axioms Qgeo.FreeBubble.polar_form_app_V
