import Mathlib

/-!
# Minimum principle under touching from above

Paper: `qgeo/paper/main.tex`, proof of Lemma `lem:G` (gap from one circle).
* line 817: paragraph "Minimum principle under touching from above";
* line 815: its use in Step 1, with `u = φ - (d²W/2)|k - c₀|²`.

## Model
* The plane `ℝ²` is `ℂ` with its Euclidean norm, so `Metric.ball c₀ ρ`, `Metric.closedBall c₀ ρ`
  and `Metric.sphere c₀ ρ` are the open disc, the closed disc and the circle.
* `C²` at a point is `ContDiffAt ℝ 2`, on a set `ContDiffOn ℝ 2`.
* The Laplacian is Mathlib's `InnerProductSpace` Laplacian `Δ` (trace of the second Fréchet
  derivative in an orthonormal basis). `laplacian_eq_sum_second_partials` shows that on `ℂ` it is
  `∂²/∂x² + ∂²/∂y²`, written as second derivatives of the two coordinate sections, and
  `laplacian_norm_sq_sub` (`Δ|k - c₀|² = 4`) and `laplacian_re_sq_im_sq` (`Δ(a x² + b y²) = 2a + 2b`)
  pin down the normalisation.

## Key analytic fact
`laplacian_nonneg_of_isLocalMin`: at an interior local minimum of a function that is `C²` at the
point, `Δ ≥ 0`. Mathlib (this version) has the second derivative *test* (sufficient conditions,
`isLocalMax_of_deriv_deriv_neg`) but no second order *necessary* condition; it is proved here
(`deriv_deriv_nonneg_of_isLocalMin`, then the bridge `iteratedFDeriv_two_eq_deriv_deriv`).

## Reading of the paper's argument
The argument at line 817 is correct. It uses `Δ v_x ≤ 0` and the `C²` regularity of `v_x` only at
the touching point `x` itself, and `v_x ≥ u` only on a neighbourhood of `x` (inside the disc). The
theorem `min_principle` records this stronger form; the briefed form is `min_principle_paper`.

What stays on paper: the construction of `v_x` in Step 1 (Ky Fan, Bernstein bound on `ΔH`).
-/

namespace Qgeo.MinPrinciple

open Complex Metric Set Filter Topology InnerProductSpace Laplacian

/-! ## One variable: second order necessary condition -/

/-- At a local minimum of a function `g : ℝ → ℝ` continuous at the point, the second derivative
(Mathlib's `deriv (deriv g)`) is nonnegative. No differentiability is assumed: if `deriv g` is not
differentiable at `t₀` the value is `0`. -/
theorem deriv_deriv_nonneg_of_isLocalMin {g : ℝ → ℝ} {t₀ : ℝ} (hmin : IsLocalMin g t₀)
    (hc : ContinuousAt g t₀) : 0 ≤ deriv (deriv g) t₀ := by
  by_contra h
  rw [not_le] at h
  have hmax : IsLocalMax g t₀ := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 t₀] fun _ => g t₀ := by
    filter_upwards [hmin, hmax] with y h1 h2
    exact le_antisymm h2 h1
  have hd : deriv g =ᶠ[𝓝 t₀] fun _ => (0 : ℝ) := by
    filter_upwards [hconst.eventuallyEq_nhds] with y hy
    rw [hy.deriv_eq]
    simp
  rw [hd.deriv_eq] at h
  simp at h

/-! ## Bridge: second Fréchet derivative along a direction = second derivative of the section -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tendsto_line (x e : E) : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun t : ℝ => x + t • e := by fun_prop
  simpa using h.tendsto 0

theorem iteratedFDeriv_two_eq_deriv_deriv {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e : E) :
    iteratedFDeriv ℝ 2 f x ![e, e] = deriv (deriv fun t : ℝ => f (x + t • e)) 0 := by
  have h2 : iteratedFDeriv ℝ 2 f x ![e, e] = fderiv ℝ (fderiv ℝ f) x e e := by
    simp [iteratedFDeriv_two_apply]
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add x
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  have hd1 : deriv (fun t : ℝ => f (x + t • e)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • e) e := by
    filter_upwards [(tendsto_line x e).eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt_of_eq t (hline t) rfl).deriv
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • e)) (fderiv ℝ (fderiv ℝ f) x e) 0 :=
    hD.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • e) e)
      (fderiv ℝ (fderiv ℝ f) x e e) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [h2, hd1.deriv_eq, h4.deriv]

end Bridge

/-! ## Key analytic fact -/

/-- **Second order necessary condition.** If `f` is `C²` at `x` and has a local minimum at `x`,
then `Δ f x ≥ 0`. Valid in every finite dimensional real inner product space. -/
theorem laplacian_nonneg_of_isLocalMin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hmin : IsLocalMin f x) : 0 ≤ Δ f x := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [iteratedFDeriv_two_eq_deriv_deriv hf]
  apply deriv_deriv_nonneg_of_isLocalMin
  · show ∀ᶠ t in 𝓝 (0 : ℝ), f (x + (0 : ℝ) • (stdOrthonormalBasis ℝ E) i) ≤
      f (x + t • (stdOrthonormalBasis ℝ E) i)
    simpa using (tendsto_line x ((stdOrthonormalBasis ℝ E) i)).eventually hmin
  · exact hf.continuousAt.comp_of_eq (f := fun t : ℝ => x + t • (stdOrthonormalBasis ℝ E) i)
      (by fun_prop) (by simp)

/-! ## The Laplacian on `ℂ`: meaning and normalisation -/

/-- On `ℂ ≅ ℝ²`, Mathlib's Laplacian is `∂²/∂x² + ∂²/∂y²`: the sum of the second derivatives of
the two coordinate sections through `x`. -/
theorem laplacian_eq_sum_second_partials {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = deriv (deriv fun t : ℝ => f (x + t)) 0 + deriv (deriv fun t : ℝ => f (x + t * I)) 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_eq_deriv_deriv hf, Complex.real_smul, mul_one]

/-- The quadratic `a (x - p₁)² + b (y - p₂)²` on `ℂ`, `x = re`, `y = im`. -/
def quad (a b : ℝ) (p : ℂ) (k : ℂ) : ℝ := a * (k.re - p.re) ^ 2 + b * (k.im - p.im) ^ 2

theorem contDiff_quad (a b : ℝ) (p : ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (quad a b p) := by
  have hre : ContDiff ℝ n (fun k : ℂ => k.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ n (fun k : ℂ => k.im) := Complex.imCLM.contDiff
  show ContDiff ℝ n (fun k : ℂ => a * (k.re - p.re) ^ 2 + b * (k.im - p.im) ^ 2)
  exact (contDiff_const.mul ((hre.sub contDiff_const).pow 2)).add
    (contDiff_const.mul ((him.sub contDiff_const).pow 2))

theorem quad_one_one (p k : ℂ) : quad 1 1 p k = ‖k - p‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [quad, Complex.sub_re, Complex.sub_im, one_mul]
  ring

theorem deriv_deriv_quadratic (α β γ : ℝ) :
    deriv (deriv fun t : ℝ => α * (t * t) + β * t + γ) 0 = 2 * α := by
  have h : deriv (fun t : ℝ => α * (t * t) + β * t + γ) = fun t => 2 * α * t + β := by
    funext t
    exact ((((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul α).add
      ((hasDerivAt_id' t).const_mul β) |>.add_const γ).deriv.trans (by ring)
  rw [h]
  exact (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * α)).add_const β).deriv.trans (by ring)

theorem laplacian_quad (a b : ℝ) (p x : ℂ) : Δ (quad a b p) x = 2 * a + 2 * b := by
  rw [laplacian_eq_sum_second_partials (contDiff_quad a b p).contDiffAt]
  have h1 : (fun t : ℝ => quad a b p (x + t)) = fun t : ℝ =>
      a * (t * t) + 2 * a * (x.re - p.re) * t + (a * (x.re - p.re) ^ 2 + b * (x.im - p.im) ^ 2) := by
    funext t
    simp only [quad, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have h2 : (fun t : ℝ => quad a b p (x + t * I)) = fun t : ℝ =>
      b * (t * t) + 2 * b * (x.im - p.im) * t + (a * (x.re - p.re) ^ 2 + b * (x.im - p.im) ^ 2) := by
    funext t
    simp only [quad, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [h1, h2, deriv_deriv_quadratic, deriv_deriv_quadratic]

/-- Normalisation check: `Δ (a x² + b y²) = 2a + 2b`. -/
theorem laplacian_re_sq_im_sq (a b : ℝ) (x : ℂ) :
    Δ (fun k : ℂ => a * k.re ^ 2 + b * k.im ^ 2) x = 2 * a + 2 * b := by
  have h : (fun k : ℂ => a * k.re ^ 2 + b * k.im ^ 2) = quad a b 0 := by
    funext k
    simp [quad]
  rw [h, laplacian_quad]

/-- Normalisation check: `Δ |k - c₀|² = 4`. -/
theorem laplacian_norm_sq_sub (c₀ x : ℂ) : Δ (fun k : ℂ => ‖k - c₀‖ ^ 2) x = 4 := by
  have h : (fun k : ℂ => ‖k - c₀‖ ^ 2) = quad 1 1 c₀ := funext fun k => (quad_one_one c₀ k).symm
  rw [h, laplacian_quad]
  norm_num

/-! ## The minimum principle -/

/-- The paper's hypothesis (main.tex line 817): for every `x` in the open disc there is a function
`v_x`, `C²` on a neighbourhood `U` of `x`, with `v_x ≥ u` on `U`, `v_x(x) = u(x)` and
`Δ v_x ≤ 0` on `U`. -/
def TouchedFromAbove (u : ℂ → ℝ) (c₀ : ℂ) (ρ : ℝ) : Prop :=
  ∀ x ∈ ball c₀ ρ, ∃ U ∈ 𝓝 x, ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v U ∧ (∀ k ∈ U, u k ≤ v k) ∧
    v x = u x ∧ ∀ k ∈ U, Δ v k ≤ 0

/-- The weaker, pointwise form that the argument actually uses: `C²` at `x`, `v_x ≥ u` near `x`,
`v_x(x) = u(x)` and `Δ v_x(x) ≤ 0` at `x` only. -/
def TouchedFromAboveAt (u : ℂ → ℝ) (c₀ : ℂ) (ρ : ℝ) : Prop :=
  ∀ x ∈ ball c₀ ρ, ∃ v : ℂ → ℝ, ContDiffAt ℝ 2 v x ∧ (∀ᶠ k in 𝓝 x, u k ≤ v k) ∧
    v x = u x ∧ Δ v x ≤ 0

theorem TouchedFromAbove.toAt {u : ℂ → ℝ} {c₀ : ℂ} {ρ : ℝ} (h : TouchedFromAbove u c₀ ρ) :
    TouchedFromAboveAt u c₀ ρ := by
  intro x hx
  obtain ⟨U, hU, v, hv, hle, heq, hΔ⟩ := h x hx
  exact ⟨v, hv.contDiffAt hU, Filter.mem_of_superset hU hle, heq, hΔ x (mem_of_mem_nhds hU)⟩

/-- **Minimum principle under touching from above, strengthened form** (main.tex line 817).
`u` continuous on the closed disc, touched from above at every interior point by a function that is
`C²` at that point with nonpositive Laplacian there. Then the minimum of `u` over the closed disc
is attained on the circle. Proof: the paper's perturbation `u - ε|k - c₀|²`, with `ε ρ² < `
the assumed defect, and `laplacian_nonneg_of_isLocalMin`. -/
theorem min_principle {u : ℂ → ℝ} {c₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ContinuousOn u (closedBall c₀ ρ)) (htouch : TouchedFromAboveAt u c₀ ρ) :
    ∃ y ∈ sphere c₀ ρ, IsMinOn u (closedBall c₀ ρ) y := by
  have hSne : (sphere c₀ ρ).Nonempty := NormedSpace.sphere_nonempty.mpr hρ.le
  obtain ⟨y, hyS, hymin⟩ :=
    (isCompact_sphere c₀ ρ).exists_isMinOn hSne (hu.mono sphere_subset_closedBall)
  refine ⟨y, hyS, ?_⟩
  rw [isMinOn_iff]
  intro k₀ hk₀
  by_contra hlt
  rw [not_le] at hlt
  have hρ2 : 0 < ρ ^ 2 := by positivity
  obtain ⟨ε, hεpos, hερ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ρ ^ 2 < u y - u k₀ := by
    refine ⟨(u y - u k₀) / (2 * ρ ^ 2), div_pos (by linarith) (by positivity), ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hw : ContinuousOn (fun k => u k - ε * ‖k - c₀‖ ^ 2) (closedBall c₀ ρ) :=
    hu.sub (Continuous.continuousOn (by fun_prop))
  obtain ⟨x, hxK, hxmin⟩ :=
    (isCompact_closedBall c₀ ρ).exists_isMinOn ⟨c₀, mem_closedBall_self hρ.le⟩ hw
  rw [isMinOn_iff] at hxmin
  have hxB : x ∈ ball c₀ ρ := by
    rw [mem_ball]
    refine lt_of_le_of_ne (mem_closedBall.mp hxK) fun hxρ => ?_
    have h1 : u y ≤ u x := (isMinOn_iff.mp hymin) x (mem_sphere.mpr hxρ)
    have h2 : u x - ε * ‖x - c₀‖ ^ 2 ≤ u k₀ - ε * ‖k₀ - c₀‖ ^ 2 := hxmin k₀ hk₀
    have hnx : ‖x - c₀‖ = ρ := by rw [← dist_eq_norm]; exact hxρ
    have h3 : 0 ≤ ε * ‖k₀ - c₀‖ ^ 2 := by positivity
    rw [hnx] at h2
    linarith
  obtain ⟨v, hv2, hvle, hvx, hΔv⟩ := htouch x hxB
  have hq : ContDiffAt ℝ 2 (quad 1 1 c₀) x := (contDiff_quad 1 1 c₀).contDiffAt
  have hc : ContDiffAt ℝ 2 (ε • quad 1 1 c₀) x := hq.const_smul ε
  have hV2 : ContDiffAt ℝ 2 (v - ε • quad 1 1 c₀) x := hv2.sub hc
  have hΔV : Δ (v - ε • quad 1 1 c₀) x = Δ v x - ε * 4 := by
    rw [hv2.laplacian_sub hc, laplacian_smul ε hq, laplacian_quad, smul_eq_mul]
    ring
  have hmin : IsLocalMin (v - ε • quad 1 1 c₀) x := by
    show ∀ᶠ k in 𝓝 x, (v - ε • quad 1 1 c₀) x ≤ (v - ε • quad 1 1 c₀) k
    filter_upwards [hvle, isOpen_ball.mem_nhds hxB] with k hk hkB
    have h2 : u x - ε * ‖x - c₀‖ ^ 2 ≤ u k - ε * ‖k - c₀‖ ^ 2 :=
      hxmin k (ball_subset_closedBall hkB)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, quad_one_one]
    linarith
  have h0 := laplacian_nonneg_of_isLocalMin hV2 hmin
  rw [hΔV] at h0
  linarith

/-- **Minimum principle under touching from above, as briefed** (main.tex line 817):
`min_{closed disc} u = min_{circle} u`, both as attainment on the circle and as equality of the
infima. -/
theorem min_principle_paper {u : ℂ → ℝ} {c₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hu : ContinuousOn u (closedBall c₀ ρ)) (htouch : TouchedFromAbove u c₀ ρ) :
    (∃ y ∈ sphere c₀ ρ, IsMinOn u (closedBall c₀ ρ) y) ∧
      sInf (u '' closedBall c₀ ρ) = sInf (u '' sphere c₀ ρ) := by
  obtain ⟨y, hyS, hymin⟩ := min_principle hρ hu htouch.toAt
  refine ⟨⟨y, hyS, hymin⟩, ?_⟩
  have hL1 : IsLeast (u '' closedBall c₀ ρ) (u y) :=
    ⟨mem_image_of_mem u (sphere_subset_closedBall hyS), mem_lowerBounds.mpr fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      exact (isMinOn_iff.mp hymin) k hk⟩
  have hL2 : IsLeast (u '' sphere c₀ ρ) (u y) :=
    ⟨mem_image_of_mem u hyS, mem_lowerBounds.mpr fun z hz => by
      obtain ⟨k, hk, rfl⟩ := hz
      exact (isMinOn_iff.mp hymin) k (sphere_subset_closedBall hk)⟩
  rw [hL1.csInf_eq, hL2.csInf_eq]

/-- **The consequence used in Step 1 of Lemma `lem:G`** (main.tex line 815), with `K = d²W`:
if `φ - (K/2)|k - c₀|²` is touched from above as in line 817 and `φ` is continuous on the closed
disc, then for every `c` in the open disc
`φ(c) - (K/2)|c - c₀|² ≥ min_∂ φ - (K/2)ρ²`. -/
theorem step1_bound {φ : ℂ → ℝ} {c₀ : ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hφ : ContinuousOn φ (closedBall c₀ ρ))
    (htouch : TouchedFromAbove (fun k => φ k - K / 2 * ‖k - c₀‖ ^ 2) c₀ ρ) :
    ∀ c ∈ ball c₀ ρ, sInf (φ '' sphere c₀ ρ) - K / 2 * ρ ^ 2 ≤ φ c - K / 2 * ‖c - c₀‖ ^ 2 := by
  intro c hc
  have hu : ContinuousOn (fun k => φ k - K / 2 * ‖k - c₀‖ ^ 2) (closedBall c₀ ρ) :=
    hφ.sub (Continuous.continuousOn (by fun_prop))
  obtain ⟨y, hyS, hymin⟩ := min_principle hρ hu htouch.toAt
  have h1 : φ y - K / 2 * ‖y - c₀‖ ^ 2 ≤ φ c - K / 2 * ‖c - c₀‖ ^ 2 :=
    (isMinOn_iff.mp hymin) c (ball_subset_closedBall hc)
  have hny : ‖y - c₀‖ = ρ := mem_sphere_iff_norm.mp hyS
  have hbdd : BddBelow (φ '' sphere c₀ ρ) :=
    ((isCompact_sphere c₀ ρ).image_of_continuousOn (hφ.mono sphere_subset_closedBall)).bddBelow
  have h2 : sInf (φ '' sphere c₀ ρ) ≤ φ y := csInf_le hbdd (mem_image_of_mem φ hyS)
  rw [hny] at h1
  linarith

/-! ## Examples -/

/-- A non-smooth, non-constant `u`, a minimum of two harmonic quadratics:
`u = min(x² - y², y² - x²) = -|x² - y²|`. Like `φ` in the paper (a combination of Ky Fan minima),
it is touched from above at each point by whichever smooth branch is active there. -/
def exampleU (k : ℂ) : ℝ := min (quad 1 (-1) 0 k) (quad (-1) 1 0 k)

theorem continuous_exampleU : Continuous exampleU :=
  (contDiff_quad (n := 0) 1 (-1) 0).continuous.min (contDiff_quad (n := 0) (-1) 1 0).continuous

theorem exampleU_touched : TouchedFromAbove exampleU 0 1 := by
  intro x _
  by_cases h : quad 1 (-1) 0 x ≤ quad (-1) 1 0 x
  · refine ⟨univ, univ_mem, quad 1 (-1) 0, (contDiff_quad 1 (-1) 0).contDiffOn,
      fun k _ => min_le_left _ _, (min_eq_left h).symm, fun k _ => ?_⟩
    rw [laplacian_quad]
    norm_num
  · refine ⟨univ, univ_mem, quad (-1) 1 0, (contDiff_quad (-1) 1 0).contDiffOn,
      fun k _ => min_le_right _ _, (min_eq_right (not_le.mp h).le).symm, fun k _ => ?_⟩
    rw [laplacian_quad]
    norm_num

theorem exampleU_nonconstant : exampleU 0 = 0 ∧ exampleU 1 = -1 := by
  constructor <;> norm_num [exampleU, quad]

/-- Non-vacuity of `min_principle_paper` (hence of `min_principle`): all hypotheses hold together
for the non-constant `exampleU` on the unit disc. -/
theorem min_principle_paper_nonvacuous :
    (0 : ℝ) < 1 ∧ ContinuousOn exampleU (closedBall 0 1) ∧ TouchedFromAbove exampleU 0 1 ∧
      exampleU 0 ≠ exampleU 1 :=
  ⟨one_pos, continuous_exampleU.continuousOn, exampleU_touched, by
    rw [exampleU_nonconstant.1, exampleU_nonconstant.2]; norm_num⟩

/-- Non-vacuity of `step1_bound`: `φ = exampleU + |k|²`, `K = 2`, `c₀ = 0`, `ρ = 1`. -/
theorem step1_bound_nonvacuous :
    (0 : ℝ) < 1 ∧ ContinuousOn (fun k : ℂ => exampleU k + ‖k‖ ^ 2) (closedBall 0 1) ∧
      TouchedFromAbove (fun k => (fun k : ℂ => exampleU k + ‖k‖ ^ 2) k - 2 / 2 * ‖k - 0‖ ^ 2) 0 1 := by
  refine ⟨one_pos, (continuous_exampleU.add (by fun_prop)).continuousOn, ?_⟩
  have h : (fun k => (fun k : ℂ => exampleU k + ‖k‖ ^ 2) k - 2 / 2 * ‖k - 0‖ ^ 2) = exampleU := by
    funext k
    simp only [sub_zero]
    ring
  rw [h]
  exact exampleU_touched

/-- The hypothesis `Δ v_x ≤ 0` cannot be dropped: `u = |k|²` on the unit disc is touched from
above (by itself, `C²` everywhere) at every point, but `Δ u = 4 > 0`, and the minimum over the
closed disc (`0`, at the centre) is not attained on the circle (where `u = 1`). -/
theorem counterexample_without_superharmonic :
    ContinuousOn (quad 1 1 0) (closedBall 0 1) ∧
    (∀ x ∈ ball (0 : ℂ) 1, ∃ U ∈ 𝓝 x, ∃ v : ℂ → ℝ, ContDiffOn ℝ 2 v U ∧
      (∀ k ∈ U, quad 1 1 0 k ≤ v k) ∧ v x = quad 1 1 0 x) ∧
    (∀ x, Δ (quad 1 1 0) x = 4) ∧
    ¬ ∃ y ∈ sphere (0 : ℂ) 1, IsMinOn (quad 1 1 0) (closedBall 0 1) y := by
  refine ⟨(contDiff_quad (n := 0) 1 1 0).continuous.continuousOn,
    fun x _ => ⟨univ, univ_mem, quad 1 1 0, (contDiff_quad 1 1 0).contDiffOn,
      fun k _ => le_rfl, rfl⟩, fun x => by rw [laplacian_quad]; norm_num, ?_⟩
  rintro ⟨y, hy, hmin⟩
  have h1 := (isMinOn_iff.mp hmin) 0 (mem_closedBall_self zero_le_one)
  rw [quad_one_one, quad_one_one, sub_zero, sub_zero, mem_sphere_zero_iff_norm.mp hy,
    norm_zero] at h1
  norm_num at h1

end Qgeo.MinPrinciple

#print axioms Qgeo.MinPrinciple.deriv_deriv_nonneg_of_isLocalMin
#print axioms Qgeo.MinPrinciple.laplacian_nonneg_of_isLocalMin
#print axioms Qgeo.MinPrinciple.laplacian_norm_sq_sub
#print axioms Qgeo.MinPrinciple.laplacian_re_sq_im_sq
#print axioms Qgeo.MinPrinciple.min_principle
#print axioms Qgeo.MinPrinciple.min_principle_paper
#print axioms Qgeo.MinPrinciple.step1_bound
#print axioms Qgeo.MinPrinciple.min_principle_paper_nonvacuous
#print axioms Qgeo.MinPrinciple.step1_bound_nonvacuous
#print axioms Qgeo.MinPrinciple.counterexample_without_superharmonic
