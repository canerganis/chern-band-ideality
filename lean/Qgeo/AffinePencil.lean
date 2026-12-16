import Mathlib

/-!
# Extremal eigenlines of affine pencils

Machine check of Proposition `appR:D1` of `qgeo/paper/app_rigidity.tex` (lines 511 to 528) and of
the two remarks after it (line 530).

`L(x,y) = A + x B₁ + y B₂` with `A, B₁, B₂` self adjoint operators on a finite dimensional complex
inner product space `V`. Conventions as in `lean/wip/Densities.lean` (restated here, not imported):

* `⟪u, v⟫_ℂ` is conjugate linear in `u` (bra-ket), `Q v = v - ⟪ψ, v⟫ ψ`;
* `∂ₓ f = fderiv ℝ f p (1,0)`, `∂ᵧ f = fderiv ℝ f p (0,1)`,
  `∂_z = (∂ₓ - i ∂ᵧ)/2`, `∂_z̄ = (∂ₓ + i ∂ᵧ)/2`;
* `e_z = ‖Q ∂_z ψ‖²`, `e_z̄ = ‖Q ∂_z̄ ψ‖²` for a unit section `ψ` of the line.

Main results.

* `steps12_ez`, `steps12_ezb` (Steps 1 and 2 of the proof): on a connected open set, a unit
  eigenvector field with `e_z ≡ 0` satisfies `B† ψ = (∂_z E) ψ`, `∂_z E` is constant and `E` is
  affine.
* `psd_pencil_const` (Step 4): a pencil `M₀ + x M₁ + y M₂` that is positive semidefinite on all
  of `ℝ²` has `M₁ = M₂ = 0`.
* `extremal_lowest_ez`, `extremal_lowest_ezb`, `extremal_highest_ez`, `extremal_highest_ezb`
  (the proposition): `B₁, B₂` are real multiples of the identity, the eigenline is constant.
  Step 3 of the paper cites analytic perturbation theory (C5, Kato) for analyticity of `E`. Here
  Step 3 is proved without it: the affine function is a root of `det(L - ·)` on an open set, hence
  everywhere (one variable polynomial along lines), and the set where `L - (affine)` is positive
  semidefinite is open (spectral gap at a simple eigenvalue) and closed. The only regularity
  assumed is that the eigenline has a `C¹` unit section on `U`, which is what `e_z` needs to be
  defined (the paper takes it from C5).
* `middle_counterexample`, `zero_pencil_counterexample`: the two examples of line 530.
-/

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace Qgeo.AffinePencil

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

/-! ## Definitions -/

/-- The affine pencil `L(x,y) = A + x B₁ + y B₂`. -/
noncomputable def pencil (A B₁ B₂ : V →L[ℂ] V) (p : ℝ × ℝ) : V →L[ℂ] V :=
  A + (p.1 : ℂ) • B₁ + (p.2 : ℂ) • B₂

/-- `Q = 1 - |ψ⟩⟨ψ|`. -/
noncomputable def Q (ψ v : V) : V := v - ⟪ψ, v⟫_ℂ • ψ

/-- `∂ₓ f` at `p`. -/
noncomputable def px (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ f p (1, 0)
/-- `∂ᵧ f` at `p`. -/
noncomputable def py (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ f p (0, 1)
/-- `∂_z f = (∂ₓ f - i ∂ᵧ f)/2`. -/
noncomputable def dz (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := (1 / 2 : ℂ) • (px f p - I • py f p)
/-- `∂_z̄ f = (∂ₓ f + i ∂ᵧ f)/2`. -/
noncomputable def dzb (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V := (1 / 2 : ℂ) • (px f p + I • py f p)
/-- `e_z = ‖Q ∂_z ψ‖²`. -/
noncomputable def ez (ψ : ℝ × ℝ → V) (p : ℝ × ℝ) : ℝ := ‖Q (ψ p) (dz ψ p)‖ ^ 2
/-- `e_z̄ = ‖Q ∂_z̄ ψ‖²`. -/
noncomputable def ezb (ψ : ℝ × ℝ → V) (p : ℝ × ℝ) : ℝ := ‖Q (ψ p) (dzb ψ p)‖ ^ 2

/-- `∂ₓ E`. -/
noncomputable def Ex (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ E p (1, 0)
/-- `∂ᵧ E`. -/
noncomputable def Ey (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ E p (0, 1)
/-- `∂_z E`. -/
noncomputable def dzE (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ((Ex E p : ℂ) - I * (Ey E p : ℂ)) / 2
/-- `∂_z̄ E`. -/
noncomputable def dzbE (E : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ((Ex E p : ℂ) + I * (Ey E p : ℂ)) / 2

/-- `B = (B₁ + i B₂)/2 = ∂_z̄ L`. -/
noncomputable def Bop (B₁ B₂ : V →L[ℂ] V) : V →L[ℂ] V := (1 / 2 : ℂ) • (B₁ + I • B₂)
/-- `B† = (B₁ - i B₂)/2 = ∂_z L`. -/
noncomputable def Bdag (B₁ B₂ : V →L[ℂ] V) : V →L[ℂ] V := (1 / 2 : ℂ) • (B₁ - I • B₂)

/-- Positive semidefinite. -/
def PSD (T : V →L[ℂ] V) : Prop := ∀ v : V, 0 ≤ (⟪v, T v⟫_ℂ).re

/-- Symmetric (`⟪T x, y⟫ = ⟪x, T y⟫`); for continuous operators this is `IsSelfAdjoint`. -/
def Symm (T : V →L[ℂ] V) : Prop := ∀ x y : V, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ

/-- `e` is the lowest eigenvalue of `T`: an eigenvalue, and `e ‖v‖² ≤ ⟪v, T v⟫` for all `v`. -/
def IsLowestEig (T : V →L[ℂ] V) (e : ℝ) : Prop :=
  (∃ v : V, v ≠ 0 ∧ T v = (e : ℂ) • v) ∧ ∀ v : V, e * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re

/-- `e` is the highest eigenvalue of `T`. -/
def IsHighestEig (T : V →L[ℂ] V) (e : ℝ) : Prop :=
  (∃ v : V, v ≠ 0 ∧ T v = (e : ℂ) • v) ∧ ∀ v : V, (⟪v, T v⟫_ℂ).re ≤ e * ‖v‖ ^ 2

/-- The eigenspace of `e` is (at most) one dimensional. -/
def IsSimpleEig (T : V →L[ℂ] V) (e : ℝ) : Prop :=
  ∀ v w : V, T v = (e : ℂ) • v → T w = (e : ℂ) • w → v ≠ 0 → ∃ c : ℂ, w = c • v

/-! ## Elementary lemmas -/

lemma pencil_apply (A B₁ B₂ : V →L[ℂ] V) (p : ℝ × ℝ) (v : V) :
    pencil A B₁ B₂ p v = A v + (p.1 : ℂ) • B₁ v + (p.2 : ℂ) • B₂ v := by
  simp [pencil]

lemma Q_smul (ψ a : V) (c : ℂ) : Q ψ (c • a) = c • Q ψ a := by
  simp only [Q, inner_smul_right, smul_sub, mul_smul]

lemma inner_self_of_unit {ψ : V} (hψ : ‖ψ‖ = 1) : ⟪ψ, ψ⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ]; simp

lemma Q_smul_self {ψ : V} (hψ : ‖ψ‖ = 1) (c : ℂ) : Q ψ (c • ψ) = 0 := by
  rw [Q_smul, Q, inner_self_of_unit hψ, one_smul, sub_self, smul_zero]

lemma re_inner_self (v : V) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  have := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rwa [RCLike.re_to_complex] at this

lemma re_inner_smul_self (e : ℝ) (v : V) : (⟪v, (e : ℂ) • v⟫_ℂ).re = e * ‖v‖ ^ 2 := by
  rw [inner_smul_right, Complex.re_ofReal_mul, re_inner_self]

lemma re_inner_smul_real (N : V →L[ℂ] V) (r : ℝ) (v : V) :
    (⟪(r : ℂ) • v, N ((r : ℂ) • v)⟫_ℂ).re = r ^ 2 * (⟪v, N v⟫_ℂ).re := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma re_inner_pencil (C₀ C₁ C₂ : V →L[ℂ] V) (κ : ℝ × ℝ) (v : V) :
    (⟪v, pencil C₀ C₁ C₂ κ v⟫_ℂ).re
      = (⟪v, C₀ v⟫_ℂ).re + κ.1 * (⟪v, C₁ v⟫_ℂ).re + κ.2 * (⟪v, C₂ v⟫_ℂ).re := by
  simp only [pencil_apply, inner_add_right, inner_smul_right, Complex.add_re,
    Complex.re_ofReal_mul]

lemma abs_re_inner_le (C : V →L[ℂ] V) (v : V) : |(⟪v, C v⟫_ℂ).re| ≤ ‖C‖ * ‖v‖ ^ 2 :=
  calc |(⟪v, C v⟫_ℂ).re| ≤ ‖⟪v, C v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖C v‖ := norm_inner_le_norm v (C v)
    _ ≤ ‖v‖ * (‖C‖ * ‖v‖) := mul_le_mul_of_nonneg_left (C.le_opNorm v) (norm_nonneg _)
    _ = ‖C‖ * ‖v‖ ^ 2 := by ring

lemma sa_symm {T : V →L[ℂ] V} (hT : IsSelfAdjoint T) : Symm T := fun x y => hT.isSymmetric x y

lemma symm_pencil {C₀ C₁ C₂ : V →L[ℂ] V} (h₀ : Symm C₀) (h₁ : Symm C₁) (h₂ : Symm C₂)
    (κ : ℝ × ℝ) : Symm (pencil C₀ C₁ C₂ κ) := by
  intro x y
  simp only [pencil_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, h₀ x y, h₁ x y, h₂ x y]

lemma symm_sub_scalar {B : V →L[ℂ] V} (hB : Symm B) (b : ℝ) :
    Symm (B - (b : ℂ) • (1 : V →L[ℂ] V)) := by
  intro x y
  simp only [sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, hB x y]

lemma normalize_norm {φ : V} (hφ : φ ≠ 0) : ‖((‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ = 1 := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hφ)]

lemma lowest_unique {T : V →L[ℂ] V} {e e' : ℝ} (h : IsLowestEig T e) (h' : IsLowestEig T e') :
    e = e' := by
  obtain ⟨v, hv, hTv⟩ := h.1
  obtain ⟨v', hv', hTv'⟩ := h'.1
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  have hn' : 0 < ‖v'‖ ^ 2 := by have := norm_pos_iff.mpr hv'; positivity
  have a1 := h'.2 v
  have a2 := h.2 v'
  rw [hTv, re_inner_smul_self] at a1
  rw [hTv', re_inner_smul_self] at a2
  have b1 : e' ≤ e := le_of_mul_le_mul_right a1 hn
  have b2 : e ≤ e' := le_of_mul_le_mul_right a2 hn'
  linarith

/-! ## Steps 1 and 2 -/

lemma hasFDerivAt_ofReal_comp {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    HasFDerivAt (fun q => (f q : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ f p)) p :=
  (Complex.ofRealCLM.hasFDerivAt.comp p hf.hasFDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun q => by simp)

/-- Step 1, one direction `d`: differentiate `(L - E) ψ = 0` along `d`. -/
lemma step1_dir {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → V}
    {E : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ U) (hψ : DifferentiableAt ℝ ψ p)
    (hE : DifferentiableAt ℝ E p)
    (heig : ∀ q ∈ U, pencil A B₁ B₂ q (ψ q) = (E q : ℂ) • ψ q) (d : ℝ × ℝ) :
    pencil A B₁ B₂ p (fderiv ℝ ψ p d) + (d.1 : ℂ) • B₁ (ψ p) + (d.2 : ℂ) • B₂ (ψ p)
      = (fderiv ℝ E p d : ℂ) • ψ p + (E p : ℂ) • fderiv ℝ ψ p d := by
  have h1 := hψ.hasFDerivAt
  have hA := (A.restrictScalars ℝ).hasFDerivAt.comp p h1
  have hB1 := (hasFDerivAt_ofReal_comp (f := Prod.fst) differentiableAt_fst).fun_smul
    ((B₁.restrictScalars ℝ).hasFDerivAt.comp p h1)
  have hB2 := (hasFDerivAt_ofReal_comp (f := Prod.snd) differentiableAt_snd).fun_smul
    ((B₂.restrictScalars ℝ).hasFDerivAt.comp p h1)
  have hEψ := (hasFDerivAt_ofReal_comp hE).fun_smul h1
  have hg := ((hA.fun_add hB1).fun_add hB2).fun_sub hEψ
  have hev : ∀ᶠ q in nhds p,
      A (ψ q) + (q.1 : ℂ) • B₁ (ψ q) + (q.2 : ℂ) • B₂ (ψ q) - (E q : ℂ) • ψ q = 0 := by
    filter_upwards [hU.mem_nhds hp] with q hq
    rw [sub_eq_zero, ← pencil_apply]
    exact heig q hq
  have h0 := hg.unique ((hasFDerivAt_const (0 : V) p).congr_of_eventuallyEq
    (hev.mono fun q hq => by simpa using hq))
  have := congrArg (fun T => T d) h0
  simp only [add_apply, sub_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
    zero_apply, Complex.ofRealCLM_apply, fderiv_fst, fderiv_snd,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply] at this
  rw [pencil_apply]
  linear_combination (norm := module) this

/-- Step 1: if `Q (∂ₓψ + c ∂ᵧψ) = 0` then `(B₁ + c B₂) ψ = (∂ₓE + c ∂ᵧE) ψ`. -/
lemma step1_comb {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {ψ : ℝ × ℝ → V}
    {E : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ U) (hψ : DifferentiableAt ℝ ψ p)
    (hE : DifferentiableAt ℝ E p)
    (heig : ∀ q ∈ U, pencil A B₁ B₂ q (ψ q) = (E q : ℂ) • ψ q) (c : ℂ)
    (hQ : Q (ψ p) (px ψ p + c • py ψ p) = 0) :
    (B₁ + c • B₂) (ψ p) = ((Ex E p : ℂ) + c * (Ey E p : ℂ)) • ψ p := by
  have hx := step1_dir hU hp hψ hE heig (1, 0)
  have hy := step1_dir hU hp hψ hE heig (0, 1)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero] at hx hy
  have hw : px ψ p + c • py ψ p = ⟪ψ p, px ψ p + c • py ψ p⟫_ℂ • ψ p := sub_eq_zero.mp hQ
  have hLw : pencil A B₁ B₂ p (px ψ p + c • py ψ p) = (E p : ℂ) • (px ψ p + c • py ψ p) := by
    conv_lhs => rw [hw]
    rw [map_smul, heig p hp, smul_comm (⟪ψ p, px ψ p + c • py ψ p⟫_ℂ) (E p : ℂ) (ψ p), ← hw]
  rw [map_add, map_smul] at hLw
  simp only [px, py] at hLw
  simp only [Ex, Ey, add_apply, smul_apply]
  linear_combination (norm := module) hx + c • hy - hLw

/-- Step 2: a continuous function with values in the (finite) spectrum of a fixed operator is
constant on a preconnected set. -/
lemma step2_const {U : Set (ℝ × ℝ)} (hUc : IsPreconnected U) (T : V →L[ℂ] V) {ψ : ℝ × ℝ → V}
    {k : ℝ × ℝ → ℂ} (hk : ContinuousOn k U) (hψ0 : ∀ p ∈ U, ψ p ≠ 0)
    (hT : ∀ p ∈ U, T (ψ p) = k p • ψ p) {p q : ℝ × ℝ} (hp : p ∈ U) (hq : q ∈ U) :
    k p = k q := by
  refine hUc.constant_of_mapsTo
    (Module.End.finite_hasEigenvalue (T : V →ₗ[ℂ] V)).isDiscrete hk ?_ hp hq
  intro r hr
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hT r hr), hψ0 r hr⟩)

lemma clm_prod_ext {f g : ℝ × ℝ →L[ℝ] ℝ} (h1 : f (1, 0) = g (1, 0)) (h2 : f (0, 1) = g (0, 1)) :
    f = g := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

/-- Steps 1 and 2 with a general direction `c` (`c = -i` is `e_z`, `c = i` is `e_z̄`). -/
theorem core {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsPreconnected U)
    {ψ : ℝ × ℝ → V} {E : ℝ × ℝ → ℝ} (hψ : DifferentiableOn ℝ ψ U) (hE : ContDiffOn ℝ 1 E U)
    (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (c : ℂ) (hc : c.im ≠ 0) (hQ : ∀ p ∈ U, Q (ψ p) (px ψ p + c • py ψ p) = 0) :
    ∃ k : ℂ, (∀ p ∈ U, (Ex E p : ℂ) + c * (Ey E p : ℂ) = k) ∧
      (∀ p ∈ U, (B₁ + c • B₂) (ψ p) = k • ψ p) ∧
      ∃ E₀ : ℝ, ∀ p ∈ U,
        E p = E₀ + (k.re - c.re * (k.im / c.im)) * p.1 + (k.im / c.im) * p.2 := by
  have hdψ : ∀ p ∈ U, DifferentiableAt ℝ ψ p := fun p hp =>
    (hψ p hp).differentiableAt (hU.mem_nhds hp)
  have hdE : ∀ p ∈ U, DifferentiableAt ℝ E p := fun p hp =>
    (hE.differentiableOn one_ne_zero p hp).differentiableAt (hU.mem_nhds hp)
  have hstep : ∀ p ∈ U, (B₁ + c • B₂) (ψ p) = ((Ex E p : ℂ) + c * (Ey E p : ℂ)) • ψ p :=
    fun p hp => step1_comb hU hp (hdψ p hp) (hdE p hp) heig c (hQ p hp)
  rcases U.eq_empty_or_nonempty with hUe | ⟨p₀, hp₀⟩
  · subst hUe
    exact ⟨0, fun p hp => hp.elim, fun p hp => hp.elim, 0, fun p hp => hp.elim⟩
  have hd : ContinuousOn (fun p => fderiv ℝ E p) U := hE.continuousOn_fderiv_of_isOpen hU le_rfl
  have hx : ContinuousOn (fun p => fderiv ℝ E p (1, 0)) U := hd.clm_apply continuousOn_const
  have hy : ContinuousOn (fun p => fderiv ℝ E p (0, 1)) U := hd.clm_apply continuousOn_const
  have hcont : ContinuousOn (fun p => (Ex E p : ℂ) + c * (Ey E p : ℂ)) U :=
    (Complex.continuous_ofReal.comp_continuousOn hx).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hy))
  have hne : ∀ p ∈ U, ψ p ≠ 0 := fun p hp h => by
    have := hunit p hp; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨k, hk⟩ : ∃ k, k = (Ex E p₀ : ℂ) + c * (Ey E p₀ : ℂ) := ⟨_, rfl⟩
  have hconst : ∀ p ∈ U, (Ex E p : ℂ) + c * (Ey E p : ℂ) = k := fun p hp => by
    rw [hk]; exact step2_const hUc (B₁ + c • B₂) hcont hne hstep hp hp₀
  refine ⟨k, hconst, fun p hp => by rw [hstep p hp, hconst p hp], ?_⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = k.im / c.im := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = k.re - c.re * b₂ := ⟨_, rfl⟩
  have hpart : ∀ p ∈ U, Ex E p = b₁ ∧ Ey E p = b₂ := by
    intro p hp
    have h := hconst p hp
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, add_zero] at hre him
    have hy' : Ey E p = b₂ := by rw [hb₂, eq_div_iff hc]; linarith
    refine ⟨?_, hy'⟩
    rw [hb₁, ← hy']; linarith
  obtain ⟨a, ha⟩ : ∃ a, a = E p₀ - (b₁ * p₀.1 + b₂ * p₀.2) := ⟨_, rfl⟩
  have hg : ∀ q, HasFDerivAt (fun q : ℝ × ℝ => a + (b₁ * q.1 + b₂ * q.2))
      (b₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + b₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) q := fun q =>
    ((hasFDerivAt_fst.const_mul b₁).add (hasFDerivAt_snd.const_mul b₂)).const_add a
  have heq := hU.eqOn_of_fderiv_eq hUc (hE.differentiableOn one_ne_zero)
    (fun q _ => (hg q).differentiableAt.differentiableWithinAt)
    (fun q hq => by
      rw [(hg q).fderiv]
      apply clm_prod_ext
      · simpa [Ex] using (hpart q hq).1
      · simpa [Ey] using (hpart q hq).2)
    hp₀ (by rw [ha]; ring)
  refine ⟨a, fun p hp => ?_⟩
  rw [heq hp, ← hb₂, ← hb₁]
  ring

lemma Q_of_ez {ψ : ℝ × ℝ → V} {p : ℝ × ℝ} (h : ez ψ p = 0) :
    Q (ψ p) (px ψ p + (-I) • py ψ p) = 0 := by
  have h1 : Q (ψ p) (dz ψ p) = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  rw [dz, Q_smul] at h1
  rw [neg_smul, ← sub_eq_add_neg]
  exact (smul_eq_zero.mp h1).resolve_left (by norm_num)

lemma Q_of_ezb {ψ : ℝ × ℝ → V} {p : ℝ × ℝ} (h : ezb ψ p = 0) :
    Q (ψ p) (px ψ p + I • py ψ p) = 0 := by
  have h1 : Q (ψ p) (dzb ψ p) = 0 := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h)
  rw [dzb, Q_smul] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by norm_num)

/-- `B† = (B₁ - iB₂)/2` is the adjoint of `B = (B₁ + iB₂)/2`. -/
lemma inner_Bop {B₁ B₂ : V →L[ℂ] V} (h₁ : Symm B₁) (h₂ : Symm B₂) (u w : V) :
    ⟪Bop B₁ B₂ u, w⟫_ℂ = ⟪u, Bdag B₁ B₂ w⟫_ℂ := by
  simp only [Bop, Bdag, smul_apply, add_apply,
    sub_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_right, h₁ u w, h₂ u w, Complex.conj_I, map_div₀, map_one, map_ofNat]
  ring

/-- **Steps 1 and 2 of Proposition appR:D1** (app_rigidity.tex 517 to 523), `e_z` case. On a
preconnected open set, a `C¹` field of unit eigenvectors `ψ` of `L` with `C¹` eigenvalue `E` and
`e_z ≡ 0` satisfies `B† ψ = (∂_z E) ψ`, `∂_z E` is a constant `β̄`, and
`E = E₀ + 2 Re β x + 2 Im β y`. Nothing stays on paper. -/
theorem steps12_ez {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected U) {ψ : ℝ × ℝ → V} {E : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hE : ContDiffOn ℝ 1 E U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hez : ∀ p ∈ U, ez ψ p = 0) :
    ∃ β : ℂ, (∀ p ∈ U, dzE E p = conj β) ∧
      (∀ p ∈ U, Bdag B₁ B₂ (ψ p) = dzE E p • ψ p) ∧
      ∃ E₀ : ℝ, ∀ p ∈ U, E p = E₀ + 2 * β.re * p.1 + 2 * β.im * p.2 := by
  obtain ⟨k, hk1, hk2, E₀, hE₀⟩ := core hU hUc (hψ.differentiableOn one_ne_zero) hE hunit heig
    (-I) (by simp) (fun p hp => Q_of_ez (hez p hp))
  have hdz : ∀ p ∈ U, dzE E p = k / 2 := fun p hp => by
    rw [dzE, ← hk1 p hp]; ring
  refine ⟨⟨k.re / 2, -k.im / 2⟩, fun p hp => ?_, fun p hp => ?_, E₀, fun p hp => ?_⟩
  · rw [hdz p hp]; apply Complex.ext <;> simp <;> ring
  · have hB : Bdag B₁ B₂ = (1 / 2 : ℂ) • (B₁ + (-I) • B₂) := by
      simp [Bdag, sub_eq_add_neg, neg_smul]
    rw [hB, smul_apply, hk2 p hp, smul_smul, hdz p hp]
    congr 1; ring
  · rw [hE₀ p hp]; norm_num; try ring

/-- **Steps 1 and 2 of Proposition appR:D1**, `e_z̄` case (app_rigidity.tex 515 to 523; line 515
exchanges `z` and `z̄`): `B ψ = (∂_z̄ E) ψ`, `∂_z̄ E = β` constant, `E = E₀ + 2 Re β x + 2 Im β y`.
Nothing stays on paper. -/
theorem steps12_ezb {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected U) {ψ : ℝ × ℝ → V} {E : ℝ × ℝ → ℝ} (hψ : ContDiffOn ℝ 1 ψ U)
    (hE : ContDiffOn ℝ 1 E U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hezb : ∀ p ∈ U, ezb ψ p = 0) :
    ∃ β : ℂ, (∀ p ∈ U, dzbE E p = β) ∧
      (∀ p ∈ U, Bop B₁ B₂ (ψ p) = dzbE E p • ψ p) ∧
      ∃ E₀ : ℝ, ∀ p ∈ U, E p = E₀ + 2 * β.re * p.1 + 2 * β.im * p.2 := by
  obtain ⟨k, hk1, hk2, E₀, hE₀⟩ := core hU hUc (hψ.differentiableOn one_ne_zero) hE hunit heig
    I (by simp) (fun p hp => Q_of_ezb (hezb p hp))
  have hdz : ∀ p ∈ U, dzbE E p = k / 2 := fun p hp => by
    rw [dzbE, ← hk1 p hp]
  refine ⟨k / 2, hdz, fun p hp => ?_, E₀, fun p hp => ?_⟩
  · rw [Bop, smul_apply, hk2 p hp, smul_smul, hdz p hp]
    congr 1; ring
  · rw [hE₀ p hp]; norm_num; try ring

/-! ## Step 4 -/

lemma affine_nonneg {a b : ℝ} (h : ∀ x : ℝ, 0 ≤ a + x * b) : b = 0 := by
  by_contra hb
  have := h (-(a + 1) / b)
  rw [div_mul_cancel₀ _ hb] at this
  linarith

lemma eq_zero_of_re_inner {T : V →L[ℂ] V} (hT : Symm T) (h : ∀ v, (⟪v, T v⟫_ℂ).re = 0) :
    T = 0 := by
  have h' : ∀ v, ⟪(T : V →ₗ[ℂ] V) v, v⟫_ℂ = 0 := by
    intro v
    have e1 : ⟪T v, v⟫_ℂ = ⟪v, T v⟫_ℂ := hT v v
    have e2 : conj ⟪v, T v⟫_ℂ = ⟪T v, v⟫_ℂ := inner_conj_symm (T v) v
    have him : (⟪v, T v⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp (e2.trans e1)
    show ⟪T v, v⟫_ℂ = 0
    rw [e1]
    exact Complex.ext (h v) him
  have := (inner_map_self_eq_zero (T : V →ₗ[ℂ] V)).mp h'
  ext v
  simpa using congrArg (fun S : V →ₗ[ℂ] V => S v) this

lemma psd_pencil_const_symm {M₀ M₁ M₂ : V →L[ℂ] V} (h₁ : Symm M₁) (h₂ : Symm M₂)
    (hpsd : ∀ p : ℝ × ℝ, PSD (pencil M₀ M₁ M₂ p)) : M₁ = 0 ∧ M₂ = 0 := by
  constructor
  · refine eq_zero_of_re_inner h₁ fun v => affine_nonneg (a := (⟪v, M₀ v⟫_ℂ).re) fun x => ?_
    have := hpsd (x, 0) v
    rw [re_inner_pencil] at this
    simpa using this
  · refine eq_zero_of_re_inner h₂ fun v => affine_nonneg (a := (⟪v, M₀ v⟫_ℂ).re) fun x => ?_
    have := hpsd (0, x) v
    rw [re_inner_pencil] at this
    simpa using this

/-- **Step 4 of Proposition appR:D1** (app_rigidity.tex 527): if `M₀ + x M₁ + y M₂` is positive
semidefinite for every `(x, y) ∈ ℝ²`, with `M₁`, `M₂` Hermitian, then `M₁ = M₂ = 0`. (`M₀` need
not be Hermitian.) Nothing stays on paper. -/
theorem psd_pencil_const {M₀ M₁ M₂ : V →L[ℂ] V} (h₁ : IsSelfAdjoint M₁) (h₂ : IsSelfAdjoint M₂)
    (hpsd : ∀ p : ℝ × ℝ, PSD (pencil M₀ M₁ M₂ p)) : M₁ = 0 ∧ M₂ = 0 :=
  psd_pencil_const_symm (sa_symm h₁) (sa_symm h₂) hpsd

/-! ## Step 3 without analyticity -/

/-- If `⟪v, N v⟫ = 0` for a positive semidefinite symmetric `N`, then `N v = 0`. -/
lemma psd_zero {N : V →L[ℂ] V} (hsym : Symm N) (hpsd : PSD N) {v : V}
    (hv : (⟪v, N v⟫_ℂ).re = 0) : N v = 0 := by
  have hq : ∀ t : ℝ, 0 ≤ -2 * t * ‖N v‖ ^ 2 + t ^ 2 * (⟪N v, N (N v)⟫_ℂ).re := by
    intro t
    have h := hpsd (v - (t : ℂ) • N v)
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal] at h
    rw [← hsym v (N v)] at h
    simp only [Complex.sub_re, Complex.re_ofReal_mul, re_inner_self, hv] at h
    nlinarith [h]
  have hc : 0 ≤ (⟪N v, N (N v)⟫_ℂ).re := hpsd (N v)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ‖N v‖ ^ 2 / ((⟪N v, N (N v)⟫_ℂ).re + 1) := ⟨_, rfl⟩
  have hc1 : 0 < (⟪N v, N (N v)⟫_ℂ).re + 1 := by linarith
  have hta : ‖N v‖ ^ 2 = t * ((⟪N v, N (N v)⟫_ℂ).re + 1) := by
    rw [ht]; field_simp
  have h := hq t
  rw [hta] at h
  have ht2 : t ^ 2 = 0 := le_antisymm (by nlinarith [mul_nonneg (sq_nonneg t) hc]) (sq_nonneg t)
  have ht0 : t = 0 := pow_eq_zero_iff two_ne_zero |>.mp ht2
  rw [ht0, zero_mul] at hta
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hta)

/-- Spectral gap above a simple eigenvalue `0` of a positive semidefinite operator. -/
lemma gap {N : V →L[ℂ] V} (hsym : Symm N) (hpsd : PSD N) {u : V} (hu : ‖u‖ = 1)
    (hker : ∀ w, N w = 0 → ∃ c : ℂ, w = c • u) :
    ∃ δ > 0, ∀ v, ⟪u, v⟫_ℂ = 0 → δ * ‖v‖ ^ 2 ≤ (⟪v, N v⟫_ℂ).re := by
  let K : Set V := Metric.sphere (0 : V) 1 ∩ {v | ⟪u, v⟫_ℂ = 0}
  have hKc : IsCompact K := (isCompact_sphere (0 : V) 1).inter_right
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hf : Continuous fun v : V => (⟪v, N v⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_id.inner N.continuous)
  have hmem : ∀ v : V, v ≠ 0 → ⟪u, v⟫_ℂ = 0 → ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ K := fun v hv hvu =>
    ⟨by rw [mem_sphere_zero_iff_norm]; exact normalize_norm hv,
      by simp only [Set.mem_ofPred_eq, inner_smul_right, hvu, mul_zero]⟩
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, one_pos, fun v hv => ?_⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · exfalso
      have := hmem v hv0 hv
      rw [hKe] at this
      exact this
  · obtain ⟨v₀, hv₀K, hmin⟩ := hKc.exists_isMinOn hKne hf.continuousOn
    have hv₀n : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀K.1
    refine ⟨(⟪v₀, N v₀⟫_ℂ).re, ?_, ?_⟩
    · rcases (hpsd v₀).lt_or_eq with h | h
      · exact h
      · exfalso
        obtain ⟨c, hc⟩ := hker v₀ (psd_zero hsym hpsd h.symm)
        have h1 : ⟪u, v₀⟫_ℂ = c := by
          rw [hc, inner_smul_right, inner_self_of_unit hu, mul_one]
        have h2 : ⟪u, v₀⟫_ℂ = 0 := hv₀K.2
        have : v₀ = 0 := by rw [hc, ← h1, h2, zero_smul]
        rw [this, norm_zero] at hv₀n
        exact zero_ne_one hv₀n
    · intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        have key := isMinOn_iff.mp hmin _ (hmem v hv0 hv)
        rw [re_inner_smul_real] at key
        calc (⟪v₀, N v₀⟫_ℂ).re * ‖v‖ ^ 2
            ≤ ((‖v‖⁻¹) ^ 2 * (⟪v, N v⟫_ℂ).re) * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right key (by positivity)
          _ = (⟪v, N v⟫_ℂ).re := by field_simp

/-- On `span(w, φ)` with `N φ = 0` and `⟪w, N w⟫ < 0` there is a nonzero `v ⊥ u` with
`⟪v, N v⟫ ≤ 0`. -/
lemma exists_perp_nonpos {N : V →L[ℂ] V} (hsym : Symm N) {φ w : V} (hφ : N φ = 0)
    (hφ0 : φ ≠ 0) (hw : (⟪w, N w⟫_ℂ).re < 0) (u : V) :
    ∃ v, v ≠ 0 ∧ ⟪u, v⟫_ℂ = 0 ∧ (⟪v, N v⟫_ℂ).re ≤ 0 := by
  by_cases h : ⟪u, φ⟫_ℂ = 0
  · exact ⟨φ, hφ0, h, by simp [hφ]⟩
  · have hφw : ⟪φ, N w⟫_ℂ = 0 := by rw [← hsym, hφ, inner_zero_left]
    have key : (⟪⟪u, φ⟫_ℂ • w - ⟪u, w⟫_ℂ • φ, N (⟪u, φ⟫_ℂ • w - ⟪u, w⟫_ℂ • φ)⟫_ℂ).re
        = ‖⟪u, φ⟫_ℂ‖ ^ 2 * (⟪w, N w⟫_ℂ).re := by
      simp only [map_sub, map_smul, hφ, smul_zero, sub_zero, inner_sub_left, inner_smul_left,
        inner_smul_right, hφw, mul_zero]
      rw [← mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    have hneg : (⟪⟪u, φ⟫_ℂ • w - ⟪u, w⟫_ℂ • φ,
        N (⟪u, φ⟫_ℂ • w - ⟪u, w⟫_ℂ • φ)⟫_ℂ).re < 0 := by
      rw [key]; exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr h) 2) hw
    refine ⟨⟪u, φ⟫_ℂ • w - ⟪u, w⟫_ℂ • φ, ?_, ?_, hneg.le⟩
    · intro h0; rw [h0] at hneg; simp at hneg
    · simp only [inner_sub_right, inner_smul_right]; ring

/-- The set where an affine pencil of symmetric operators is positive semidefinite is open and
closed, provided the pencil has a kernel everywhere and the kernel is a line wherever the pencil
is positive semidefinite. -/
lemma propagate {C₀ C₁ C₂ : V →L[ℂ] V} (h₀ : Symm C₀) (h₁ : Symm C₁) (h₂ : Symm C₂)
    (hker : ∀ κ, ∃ v, v ≠ 0 ∧ pencil C₀ C₁ C₂ κ v = 0)
    (hsimp : ∀ κ, PSD (pencil C₀ C₁ C₂ κ) → ∀ v w, pencil C₀ C₁ C₂ κ v = 0 →
      pencil C₀ C₁ C₂ κ w = 0 → v ≠ 0 → ∃ z : ℂ, w = z • v)
    {κ₀ : ℝ × ℝ} (hκ₀ : PSD (pencil C₀ C₁ C₂ κ₀)) : ∀ κ, PSD (pencil C₀ C₁ C₂ κ) := by
  let S : Set (ℝ × ℝ) := {κ | PSD (pencil C₀ C₁ C₂ κ)}
  have hclosed : IsClosed S := by
    have : S = ⋂ v : V, {κ | 0 ≤ (⟪v, pencil C₀ C₁ C₂ κ v⟫_ℂ).re} := by
      ext κ; simp [S, PSD]
    rw [this]
    refine isClosed_iInter fun v => isClosed_le continuous_const ?_
    simp only [re_inner_pencil]
    fun_prop
  have hopen : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro κ₁ hκ₁
    obtain ⟨φ, hφ0, hφ⟩ := hker κ₁
    have hu : ‖((‖φ‖⁻¹ : ℝ) : ℂ) • φ‖ = 1 := normalize_norm hφ0
    have hMu : pencil C₀ C₁ C₂ κ₁ (((‖φ‖⁻¹ : ℝ) : ℂ) • φ) = 0 := by rw [map_smul, hφ, smul_zero]
    have hu0 : ((‖φ‖⁻¹ : ℝ) : ℂ) • φ ≠ 0 := by
      intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
    obtain ⟨δ, hδ, hgap⟩ := gap (symm_pencil h₀ h₁ h₂ κ₁) hκ₁ hu
      (fun w hw => hsimp κ₁ hκ₁ _ w hMu hw hu0)
    refine ⟨{κ | |κ.1 - κ₁.1| * ‖C₁‖ + |κ.2 - κ₁.2| * ‖C₂‖ < δ}, ?_, ?_, ?_⟩
    · intro κ hκ
      have hκ' : |κ.1 - κ₁.1| * ‖C₁‖ + |κ.2 - κ₁.2| * ‖C₂‖ < δ := hκ
      by_contra hneg
      have hneg' : ¬ PSD (pencil C₀ C₁ C₂ κ) := hneg
      simp only [PSD, not_forall, not_le] at hneg'
      obtain ⟨w, hw⟩ := hneg'
      obtain ⟨φ', hφ'0, hφ'⟩ := hker κ
      obtain ⟨v, hv0, hvu, hvneg⟩ := exists_perp_nonpos (symm_pencil h₀ h₁ h₂ κ) hφ' hφ'0 hw
        (((‖φ‖⁻¹ : ℝ) : ℂ) • φ)
      have hg := hgap v hvu
      rw [re_inner_pencil] at hg hvneg
      have hb1 := abs_re_inner_le C₁ v
      have hb2 := abs_re_inner_le C₂ v
      have hv2 : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv0; positivity
      have e1 : (κ₁.1 - κ.1) * (⟪v, C₁ v⟫_ℂ).re ≤ |κ.1 - κ₁.1| * (‖C₁‖ * ‖v‖ ^ 2) :=
        calc (κ₁.1 - κ.1) * (⟪v, C₁ v⟫_ℂ).re ≤ |(κ₁.1 - κ.1) * (⟪v, C₁ v⟫_ℂ).re| := le_abs_self _
          _ = |κ.1 - κ₁.1| * |(⟪v, C₁ v⟫_ℂ).re| := by rw [abs_mul, abs_sub_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
      have e2 : (κ₁.2 - κ.2) * (⟪v, C₂ v⟫_ℂ).re ≤ |κ.2 - κ₁.2| * (‖C₂‖ * ‖v‖ ^ 2) :=
        calc (κ₁.2 - κ.2) * (⟪v, C₂ v⟫_ℂ).re ≤ |(κ₁.2 - κ.2) * (⟪v, C₂ v⟫_ℂ).re| := le_abs_self _
          _ = |κ.2 - κ₁.2| * |(⟪v, C₂ v⟫_ℂ).re| := by rw [abs_mul, abs_sub_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left hb2 (abs_nonneg _)
      have hlt := mul_lt_mul_of_pos_right hκ' hv2
      nlinarith
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp [hδ]
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨κ₀, hκ₀⟩
  intro κ
  have : κ ∈ S := by rw [huniv]; exact Set.mem_univ κ
  exact this

lemma exists_ker_iff_det (T : V →L[ℂ] V) :
    (∃ v, v ≠ 0 ∧ T v = 0) ↔ LinearMap.det (T : V →ₗ[ℂ] V) = 0 := by
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hTv⟩
    exact ⟨v, LinearMap.mem_ker.mpr (by simpa using hTv), hv⟩
  · rintro ⟨v, hv, hv0⟩
    exact ⟨v, hv0, by simpa using LinearMap.mem_ker.mp hv⟩

/-- A determinant that vanishes for all small real `t` along `P + t R` vanishes at `t = 1`. -/
lemma det_line_zero {P R : V →ₗ[ℂ] V} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t : ℝ, |t| < ε → LinearMap.det (P + (t : ℂ) • R) = 0) :
    LinearMap.det (P + R) = 0 := by
  classical
  have heval : ∀ z : ℂ, Polynomial.eval z ((LinearMap.toMatrix (Module.finBasis ℂ V)
      (Module.finBasis ℂ V) P).map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) R).map Polynomial.C).det
      = LinearMap.det (P + z • R) := by
    intro z
    rw [← LinearMap.det_toMatrix (Module.finBasis ℂ V), map_add, map_smul,
      ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp <;> ring
  have hpol : ((LinearMap.toMatrix (Module.finBasis ℂ V)
      (Module.finBasis ℂ V) P).map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
      (LinearMap.toMatrix (Module.finBasis ℂ V) (Module.finBasis ℂ V) R).map
        Polynomial.C).det = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono ?_
      ((Set.Ioo_infinite (neg_lt_self hε)).image Complex.ofReal_injective.injOn)
    rintro _ ⟨t, ht, rfl⟩
    change Polynomial.eval (t : ℂ) _ = 0
    rw [heval]
    exact h t (abs_lt.mpr ⟨ht.1, ht.2⟩)
  have := heval 1
  rw [hpol, Polynomial.eval_zero, one_smul] at this
  exact this.symm

/-- If the pencil has a kernel on a ball, it has a kernel everywhere. -/
lemma ker_everywhere {C₀ C₁ C₂ : V →L[ℂ] V} {κ₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hball : ∀ κ ∈ Metric.ball κ₀ r, ∃ v, v ≠ 0 ∧ pencil C₀ C₁ C₂ κ v = 0) (κ : ℝ × ℝ) :
    ∃ v, v ≠ 0 ∧ pencil C₀ C₁ C₂ κ v = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, d = κ - κ₀ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : V →L[ℂ] V, R = (d.1 : ℂ) • C₁ + (d.2 : ℂ) • C₂ := ⟨_, rfl⟩
  have hline : ∀ t : ℝ, pencil C₀ C₁ C₂ (κ₀ + t • d) = pencil C₀ C₁ C₂ κ₀ + (t : ℂ) • R := by
    intro t
    ext v
    simp only [hR, pencil_apply, add_apply, smul_apply,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul]
    module
  have hε : 0 < r / (‖d‖ + 1) := by positivity
  have hdet : ∀ t : ℝ, |t| < r / (‖d‖ + 1) →
      LinearMap.det ((pencil C₀ C₁ C₂ κ₀ : V →ₗ[ℂ] V) + (t : ℂ) • (R : V →ₗ[ℂ] V)) = 0 := by
    intro t ht
    have hmem : κ₀ + t • d ∈ Metric.ball κ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hd1 : 0 < ‖d‖ + 1 := by positivity
      calc |t| * ‖d‖ ≤ |t| * (‖d‖ + 1) := by nlinarith [abs_nonneg t]
        _ < r / (‖d‖ + 1) * (‖d‖ + 1) := mul_lt_mul_of_pos_right ht hd1
        _ = r := by field_simp
    have := (exists_ker_iff_det _).mp (hball _ hmem)
    rw [hline] at this
    simpa using this
  have h1 := det_line_zero hε hdet
  have hκ : κ = κ₀ + (1 : ℝ) • d := by rw [hd]; simp
  rw [exists_ker_iff_det, hκ, hline]
  simpa using h1

/-! ## The proposition -/

lemma pencil_sub_scalar (A B₁ B₂ : V →L[ℂ] V) (E₀ b₁ b₂ : ℝ) (p : ℝ × ℝ) (v : V) :
    pencil (A - (E₀ : ℂ) • (1 : V →L[ℂ] V)) (B₁ - (b₁ : ℂ) • (1 : V →L[ℂ] V))
        (B₂ - (b₂ : ℂ) • (1 : V →L[ℂ] V)) p v
      = pencil A B₁ B₂ p v - ((E₀ + b₁ * p.1 + b₂ * p.2 : ℝ) : ℂ) • v := by
  simp only [pencil_apply, sub_apply, smul_apply,
    one_apply_eq_self]
  push_cast
  module

lemma re_inner_sub_scalar (T : V →L[ℂ] V) (a : ℝ) (v : V) :
    (⟪v, T v - (a : ℂ) • v⟫_ℂ).re = (⟪v, T v⟫_ℂ).re - a * ‖v‖ ^ 2 := by
  rw [inner_sub_right, Complex.sub_re, re_inner_smul_self]

lemma pencil_scalar (A : V →L[ℂ] V) (b₁ b₂ : ℝ) (p : ℝ × ℝ) :
    pencil A ((b₁ : ℂ) • (1 : V →L[ℂ] V)) ((b₂ : ℂ) • (1 : V →L[ℂ] V)) p
      = A + ((b₁ * p.1 + b₂ * p.2 : ℝ) : ℂ) • (1 : V →L[ℂ] V) := by
  ext v
  simp only [pencil_apply, add_apply, smul_apply,
    one_apply_eq_self]
  push_cast
  module

lemma lowest_shift {T : V →L[ℂ] V} {e s : ℝ}
    (h : IsLowestEig (T + (s : ℂ) • (1 : V →L[ℂ] V)) e) : IsLowestEig T (e - s) := by
  obtain ⟨⟨v, hv, hTv⟩, hb⟩ := h
  refine ⟨⟨v, hv, ?_⟩, fun x => ?_⟩
  · simp only [add_apply, smul_apply,
      one_apply_eq_self] at hTv
    push_cast
    linear_combination (norm := module) hTv
  · have := hb x
    simp only [add_apply, smul_apply,
      one_apply_eq_self, inner_add_right, Complex.add_re, re_inner_smul_self] at this
    nlinarith

lemma contDiffOn_eig {A B₁ B₂ : V →L[ℂ] V} {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → V} {E : ℝ × ℝ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p) : ContDiffOn ℝ 1 E U := by
  have hof : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun q => (f q : ℂ)) := by
    intro f hf
    have : (fun q => (f q : ℂ)) = Complex.ofRealCLM ∘ f := by funext q; simp
    rw [this]; exact Complex.ofRealCLM.contDiff.comp hf
  have hg : ContDiffOn ℝ 1 (fun q => A (ψ q) + (q.1 : ℂ) • B₁ (ψ q) + (q.2 : ℂ) • B₂ (ψ q)) U :=
    (((A.restrictScalars ℝ).contDiff.comp_contDiffOn hψ).add
      (((hof _ contDiff_fst).contDiffOn).smul
        ((B₁.restrictScalars ℝ).contDiff.comp_contDiffOn hψ))).add
      (((hof _ contDiff_snd).contDiffOn).smul
        ((B₂.restrictScalars ℝ).contDiff.comp_contDiffOn hψ))
  have hre : ContDiffOn ℝ 1
      (fun q => (⟪ψ q, A (ψ q) + (q.1 : ℂ) • B₁ (ψ q) + (q.2 : ℂ) • B₂ (ψ q)⟫_ℂ).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn (hψ.inner ℂ hg)
  refine hre.congr fun q hq => ?_
  rw [← pencil_apply, heig q hq, re_inner_smul_self, hunit q hq]
  ring

/-- The proposition with a general direction `c` (`c = -i` gives `e_z`, `c = i` gives `e_z̄`). -/
theorem extremal_core {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A) (hB₁ : IsSelfAdjoint B₁)
    (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hlow : ∀ p, IsLowestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (c : ℂ) (hc : c.im ≠ 0) (hQ : ∀ p ∈ U, Q (ψ p) (px ψ p + c • py ψ p) = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) := by
  obtain ⟨p₀, hp₀⟩ := hUne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hEU : ContDiffOn ℝ 1 E U := contDiffOn_eig hψ hunit heig
  obtain ⟨k, -, -, E₀, hE₀⟩ := core (U := Metric.ball p₀ r) Metric.isOpen_ball
    (convex_ball p₀ r).isPreconnected ((hψ.differentiableOn one_ne_zero).mono hball)
    (hEU.mono hball) (fun p hp => hunit p (hball hp)) (fun p hp => heig p (hball hp)) c hc
    (fun p hp => hQ p (hball hp))
  obtain ⟨b₁, hb₁⟩ : ∃ b : ℝ, b = k.re - c.re * (k.im / c.im) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b : ℝ, b = k.im / c.im := ⟨_, rfl⟩
  rw [← hb₁, ← hb₂] at hE₀
  -- the shifted pencil `M(κ) = L(κ) - (E₀ + b₁ x + b₂ y)`
  have sA := sa_symm hA
  have s1 := symm_sub_scalar (sa_symm hB₁) b₁
  have s2 := symm_sub_scalar (sa_symm hB₂) b₂
  have s0 := symm_sub_scalar sA E₀
  set C₀ := A - (E₀ : ℂ) • (1 : V →L[ℂ] V) with hC₀
  set C₁ := B₁ - (b₁ : ℂ) • (1 : V →L[ℂ] V) with hC₁
  set C₂ := B₂ - (b₂ : ℂ) • (1 : V →L[ℂ] V) with hC₂
  have hM : ∀ κ v, pencil C₀ C₁ C₂ κ v
      = pencil A B₁ B₂ κ v - ((E₀ + b₁ * κ.1 + b₂ * κ.2 : ℝ) : ℂ) • v :=
    pencil_sub_scalar A B₁ B₂ E₀ b₁ b₂
  -- kernel on the ball, hence everywhere
  have hkerball : ∀ κ ∈ Metric.ball p₀ r, ∃ v, v ≠ 0 ∧ pencil C₀ C₁ C₂ κ v = 0 := by
    intro κ hκ
    refine ⟨ψ κ, fun h => ?_, ?_⟩
    · have := hunit κ (hball hκ); rw [h, norm_zero] at this; exact zero_ne_one this
    · rw [hM, heig κ (hball hκ), ← hE₀ κ hκ, sub_self]
  have hker := ker_everywhere hr hkerball
  -- where `M` is positive semidefinite, its kernel is the simple lowest eigenline
  have hsimp : ∀ κ, PSD (pencil C₀ C₁ C₂ κ) → ∀ v w, pencil C₀ C₁ C₂ κ v = 0 →
      pencil C₀ C₁ C₂ κ w = 0 → v ≠ 0 → ∃ z : ℂ, w = z • v := by
    intro κ hpsd v w hv hw hv0
    rw [hM, sub_eq_zero] at hv hw
    have hlowa : IsLowestEig (pencil A B₁ B₂ κ) (E₀ + b₁ * κ.1 + b₂ * κ.2) := by
      refine ⟨⟨v, hv0, hv⟩, fun x => ?_⟩
      have := hpsd x
      rw [hM, re_inner_sub_scalar] at this
      linarith
    have hae := lowest_unique hlowa (hlow κ)
    rw [hae] at hv hw
    exact hsimple κ v w hv hw hv0
  have hpsd₀ : PSD (pencil C₀ C₁ C₂ p₀) := by
    intro x
    rw [hM, re_inner_sub_scalar, ← hE₀ p₀ (Metric.mem_ball_self hr)]
    linarith [(hlow p₀).2 x]
  have hpsd := propagate s0 s1 s2 hker hsimp hpsd₀
  obtain ⟨hz1, hz2⟩ := psd_pencil_const_symm s1 s2 hpsd
  have hB1 : B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) := sub_eq_zero.mp hz1
  have hB2 : B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V) := sub_eq_zero.mp hz2
  -- the eigenline is constant
  have hEp : ∀ p, E p = E 0 + (b₁ * p.1 + b₂ * p.2) := by
    intro p
    have h1 : IsLowestEig (A + ((b₁ * p.1 + b₂ * p.2 : ℝ) : ℂ) • (1 : V →L[ℂ] V)) (E p) := by
      rw [← pencil_scalar, ← hB1, ← hB2]; exact hlow p
    have h0 : IsLowestEig (A + ((b₁ * (0 : ℝ × ℝ).1 + b₂ * (0 : ℝ × ℝ).2 : ℝ) : ℂ) •
        (1 : V →L[ℂ] V)) (E 0) := by
      rw [← pencil_scalar, ← hB1, ← hB2]; exact hlow 0
    have := lowest_unique (lowest_shift h1) (lowest_shift h0)
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at this
    linarith
  have hiff : ∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔
      pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w := by
    intro p w
    rw [hB1, hB2, pencil_scalar, pencil_scalar, hEp p]
    simp only [add_apply, smul_apply,
      one_apply_eq_self, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
    push_cast
    constructor <;> intro h <;> linear_combination (norm := module) h
  refine ⟨⟨b₁, b₂, hB1, hB2⟩, hiff, fun p hp q hq => ?_⟩
  have hp' := (hiff p (ψ p)).mp (heig p hp)
  have hq' := (hiff q (ψ q)).mp (heig q hq)
  refine hsimple 0 (ψ p) (ψ q) hp' hq' fun h => ?_
  have := hunit p hp; rw [h, norm_zero] at this; exact zero_ne_one this

lemma pencil_neg (A B₁ B₂ : V →L[ℂ] V) (p : ℝ × ℝ) :
    pencil (-A) (-B₁) (-B₂) p = -pencil A B₁ B₂ p := by
  simp only [pencil, smul_neg]; abel

lemma neg_eig_iff (T : V →L[ℂ] V) (e : ℝ) (w : V) :
    (-T) w = ((-e : ℝ) : ℂ) • w ↔ T w = (e : ℂ) • w := by
  simp [neg_smul, neg_inj]

lemma lowest_neg {T : V →L[ℂ] V} {e : ℝ} (h : IsHighestEig T e) : IsLowestEig (-T) (-e) := by
  obtain ⟨⟨v, hv, hTv⟩, hb⟩ := h
  refine ⟨⟨v, hv, (neg_eig_iff T e v).mpr hTv⟩, fun x => ?_⟩
  have := hb x
  simp only [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re]
  linarith

lemma simple_neg {T : V →L[ℂ] V} {e : ℝ} (h : IsSimpleEig T e) : IsSimpleEig (-T) (-e) :=
  fun v w hv hw hv0 => h v w ((neg_eig_iff T e v).mp hv) ((neg_eig_iff T e w).mp hw) hv0


/-- The converse direction: an `IsLowestEig` value lies below every real eigenvalue. -/
lemma IsLowestEig.le_eig {T : V →L[ℂ] V} {e : ℝ} (h : IsLowestEig T e) {μ : ℝ} {v : V}
    (hv : v ≠ 0) (hTv : T v = (μ : ℂ) • v) : e ≤ μ := by
  have a := h.2 v
  rw [hTv, re_inner_smul_self] at a
  have hn : 0 < ‖v‖ ^ 2 := by have := norm_pos_iff.mpr hv; positivity
  exact le_of_mul_le_mul_right a hn

/-- Min-max for the lowest eigenvalue (the part of C5 used in Step 4), proved: for a symmetric
operator, an eigenvalue that lies below every real eigenvalue satisfies the Rayleigh bound
`e ‖v‖² ≤ ⟪v, T v⟫`. So `IsLowestEig` is exactly "least eigenvalue". -/
lemma rayleigh_min {T : V →L[ℂ] V} (hT : Symm T) {e : ℝ}
    (he : ∃ v : V, v ≠ 0 ∧ T v = (e : ℂ) • v)
    (hmin : ∀ (μ : ℝ) (v : V), v ≠ 0 → T v = (μ : ℂ) • v → e ≤ μ) : IsLowestEig T e := by
  obtain ⟨v₁, hv₁, hTv₁⟩ := he
  have hne : (Metric.sphere (0 : V) 1).Nonempty :=
    ⟨_, mem_sphere_zero_iff_norm.mpr (normalize_norm hv₁)⟩
  have hf : Continuous fun v : V => (⟪v, T v⟫_ℂ).re :=
    Complex.continuous_re.comp (continuous_id.inner T.continuous)
  obtain ⟨v₀, hv₀, hmin₀⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hf.continuousOn
  have hv₀n : ‖v₀‖ = 1 := mem_sphere_zero_iff_norm.mp hv₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (⟪v₀, T v₀⟫_ℂ).re := ⟨_, rfl⟩
  have hbound : ∀ v : V, m * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re := by
    intro v
    by_cases hv0 : v = 0
    · simp [hv0]
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have key := isMinOn_iff.mp hmin₀ _ (mem_sphere_zero_iff_norm.mpr (normalize_norm hv0))
      rw [re_inner_smul_real, ← hm] at key
      calc m * ‖v‖ ^ 2 ≤ ((‖v‖⁻¹) ^ 2 * (⟪v, T v⟫_ℂ).re) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right key (by positivity)
        _ = (⟪v, T v⟫_ℂ).re := by field_simp
  have hsub : ∀ v, (T - (m : ℂ) • (1 : V →L[ℂ] V)) v = T v - (m : ℂ) • v := fun v => by simp
  have hpsd : PSD (T - (m : ℂ) • (1 : V →L[ℂ] V)) := fun v => by
    rw [hsub, re_inner_sub_scalar]; linarith [hbound v]
  have hz : (⟪v₀, (T - (m : ℂ) • (1 : V →L[ℂ] V)) v₀⟫_ℂ).re = 0 := by
    rw [hsub, re_inner_sub_scalar, hv₀n, ← hm]; ring
  have hTv₀ : T v₀ = (m : ℂ) • v₀ := by
    have := psd_zero (symm_sub_scalar hT m) hpsd hz
    rw [hsub, sub_eq_zero] at this
    exact this
  have hv₀0 : v₀ ≠ 0 := by intro h; rw [h, norm_zero] at hv₀n; exact zero_ne_one hv₀n
  have hem : e ≤ m := hmin m v₀ hv₀0 hTv₀
  refine ⟨⟨v₁, hv₁, hTv₁⟩, fun v => ?_⟩
  have h1 := hbound v
  have h2 := mul_le_mul_of_nonneg_right hem (sq_nonneg ‖v‖)
  linarith

/-- Min-max for the highest eigenvalue: an eigenvalue above every real eigenvalue of a symmetric
operator satisfies `⟪v, T v⟫ ≤ e ‖v‖²`. -/
lemma rayleigh_max {T : V →L[ℂ] V} (hT : Symm T) {e : ℝ}
    (he : ∃ v : V, v ≠ 0 ∧ T v = (e : ℂ) • v)
    (hmax : ∀ (μ : ℝ) (v : V), v ≠ 0 → T v = (μ : ℂ) • v → μ ≤ e) : IsHighestEig T e := by
  have hT' : Symm (-T) := fun x y => by simp [hT x y]
  have h := rayleigh_min hT' (e := -e)
    (by obtain ⟨v, hv, h⟩ := he; exact ⟨v, hv, (neg_eig_iff T e v).mpr h⟩)
    (fun μ v hv h => by
      have := hmax (-μ) v hv ((neg_eig_iff T (-μ) v).mp (by simpa using h))
      linarith)
  refine ⟨he, fun v => ?_⟩
  have := h.2 v
  simp only [ContinuousLinearMap.neg_apply, inner_neg_right, Complex.neg_re] at this
  linarith

/-- The highest eigenvalue version of `extremal_core`, via `-L`. -/
theorem extremal_core_high {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hhigh : ∀ p, IsHighestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (c : ℂ) (hc : c.im ≠ 0) (hQ : ∀ p ∈ U, Q (ψ p) (px ψ p + c • py ψ p) = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) := by
  obtain ⟨⟨b₁, b₂, h1, h2⟩, hiff, hline⟩ := extremal_core (E := fun p => -E p) hA.neg hB₁.neg
    hB₂.neg (fun p => by rw [pencil_neg]; exact lowest_neg (hhigh p))
    (fun p => by rw [pencil_neg]; exact simple_neg (hsimple p)) hU hUne hψ hunit
    (fun p hp => by rw [pencil_neg]; exact (neg_eig_iff _ _ _).mpr (heig p hp)) c hc hQ
  refine ⟨⟨-b₁, -b₂, ?_, ?_⟩, fun p w => ?_, hline⟩
  · rw [← neg_neg B₁, h1]; push_cast; rw [neg_smul]
  · rw [← neg_neg B₂, h2]; push_cast; rw [neg_smul]
  · have := hiff p w
    rw [pencil_neg, pencil_neg, neg_eig_iff, neg_eig_iff] at this
    exact this

/-- **Proposition appR:D1** (app_rigidity.tex 511 to 528), lowest eigenvalue, `e_z` case.
`L = A + x B₁ + y B₂` with `A, B₁, B₂` Hermitian on a finite dimensional `V`; the lowest eigenvalue
`E` of `L` is simple on `ℝ²`; on a nonempty open `U` its eigenline has a `C¹` unit section `ψ`
with `e_z ≡ 0`. Then `B₁, B₂` are real multiples of the identity, the eigenspace of `E(κ)` does
not depend on `κ`, and the line of `ψ` is constant on `U`.
`IsLowestEig` is the Rayleigh form of "lowest eigenvalue"; `rayleigh_min` and `IsLowestEig.le_eig`
prove it equivalent to "eigenvalue below every eigenvalue". Step 3 is proved without the
analyticity of `E` (C5): see `ker_everywhere` and `propagate`.
On paper: the existence of a `C¹` section is taken as part of the hypothesis "`e_z ≡ 0` on `U`"
(the paper gets it from C5, eigenprojector part). -/
theorem extremal_lowest_ez {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hlow : ∀ p, IsLowestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hez : ∀ p ∈ U, ez ψ p = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) :=
  extremal_core hA hB₁ hB₂ hlow hsimple hU hUne hψ hunit heig (-I) (by simp)
    (fun p hp => Q_of_ez (hez p hp))

/-- **Proposition appR:D1**, lowest eigenvalue, `e_z̄` case (app_rigidity.tex 512, 515). Same
hypotheses and what stays on paper as `extremal_lowest_ez`. -/
theorem extremal_lowest_ezb {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hlow : ∀ p, IsLowestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hezb : ∀ p ∈ U, ezb ψ p = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) :=
  extremal_core hA hB₁ hB₂ hlow hsimple hU hUne hψ hunit heig I (by simp)
    (fun p hp => Q_of_ezb (hezb p hp))

/-- **Proposition appR:D1**, highest eigenvalue, `e_z` case (app_rigidity.tex 512, 515: the
highest eigenvalue is the lowest of `-L`). `IsHighestEig` is equivalent to "eigenvalue above every
eigenvalue" by `rayleigh_max`. On paper: the `C¹` section, as in `extremal_lowest_ez`. -/
theorem extremal_highest_ez {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hhigh : ∀ p, IsHighestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hez : ∀ p ∈ U, ez ψ p = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) :=
  extremal_core_high hA hB₁ hB₂ hhigh hsimple hU hUne hψ hunit heig (-I) (by simp)
    (fun p hp => Q_of_ez (hez p hp))

/-- **Proposition appR:D1**, highest eigenvalue, `e_z̄` case (app_rigidity.tex 512, 515). Same
as `extremal_highest_ez`. -/
theorem extremal_highest_ezb {A B₁ B₂ : V →L[ℂ] V} (hA : IsSelfAdjoint A)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂) {E : ℝ × ℝ → ℝ}
    (hhigh : ∀ p, IsHighestEig (pencil A B₁ B₂ p) (E p))
    (hsimple : ∀ p, IsSimpleEig (pencil A B₁ B₂ p) (E p))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) {ψ : ℝ × ℝ → V}
    (hψ : ContDiffOn ℝ 1 ψ U) (hunit : ∀ p ∈ U, ‖ψ p‖ = 1)
    (heig : ∀ p ∈ U, pencil A B₁ B₂ p (ψ p) = (E p : ℂ) • ψ p)
    (hezb : ∀ p ∈ U, ezb ψ p = 0) :
    (∃ b₁ b₂ : ℝ, B₁ = (b₁ : ℂ) • (1 : V →L[ℂ] V) ∧ B₂ = (b₂ : ℂ) • (1 : V →L[ℂ] V)) ∧
    (∀ p w, pencil A B₁ B₂ p w = (E p : ℂ) • w ↔ pencil A B₁ B₂ 0 w = (E 0 : ℂ) • w) ∧
    (∀ p ∈ U, ∀ q ∈ U, ∃ z : ℂ, ψ q = z • ψ p) :=
  extremal_core_high hA hB₁ hB₂ hhigh hsimple hU hUne hψ hunit heig I (by simp)
    (fun p hp => Q_of_ezb (hezb p hp))

/-- `∂_z̄ (c ψ) = (∂_z̄ c) ψ` when `ψ` is holomorphic (`∂ₓψ + i ∂ᵧψ = 0`) and `c` is real. -/
lemma dzb_smul_hol {c : ℝ × ℝ → ℝ} {v : ℝ × ℝ → V} {p : ℝ × ℝ} (hc : DifferentiableAt ℝ c p)
    (hv : DifferentiableAt ℝ v p) (hhol : px v p + I • py v p = 0) :
    dzb (fun q => (c q : ℂ) • v q) p
      = ((1 / 2 : ℂ) * ((fderiv ℝ c p (1, 0) : ℂ) + I * (fderiv ℝ c p (0, 1) : ℂ))) • v p := by
  have h := (hasFDerivAt_ofReal_comp hc).fun_smul hv.hasFDerivAt
  simp only [dzb, px, py, h.fderiv, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  simp only [px, py] at hhol
  linear_combination (norm := module) ((1 / 2 : ℂ) * (c p : ℂ)) • hhol

end General

/-! ## Examples -/

section Examples

/-- Trivial instance on `V = ℂ`: everything zero, `ψ ≡ 1`. It satisfies all hypotheses of the
theorems above at once (non-vacuity). -/
lemma trivial_instance :
    IsSelfAdjoint (0 : ℂ →L[ℂ] ℂ) ∧
    (∀ p, IsLowestEig (pencil (0 : ℂ →L[ℂ] ℂ) 0 0 p) ((fun _ => (0 : ℝ)) p)) ∧
    (∀ p, IsHighestEig (pencil (0 : ℂ →L[ℂ] ℂ) 0 0 p) ((fun _ => (0 : ℝ)) p)) ∧
    (∀ p, IsSimpleEig (pencil (0 : ℂ →L[ℂ] ℂ) 0 0 p) ((fun _ => (0 : ℝ)) p)) ∧
    ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (1 : ℂ)) Set.univ ∧
    ContDiffOn ℝ 1 (fun _ : ℝ × ℝ => (0 : ℝ)) Set.univ ∧
    (∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ‖(fun _ : ℝ × ℝ => (1 : ℂ)) p‖ = 1) ∧
    (∀ p ∈ (Set.univ : Set (ℝ × ℝ)), pencil (0 : ℂ →L[ℂ] ℂ) 0 0 p ((fun _ => (1 : ℂ)) p)
      = (((fun _ => (0 : ℝ)) p : ℝ) : ℂ) • (fun _ => (1 : ℂ)) p) ∧
    (∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ez (fun _ : ℝ × ℝ => (1 : ℂ)) p = 0) ∧
    (∀ p ∈ (Set.univ : Set (ℝ × ℝ)), ezb (fun _ : ℝ × ℝ => (1 : ℂ)) p = 0) ∧
    (∀ p : ℝ × ℝ, PSD (pencil (1 : ℂ →L[ℂ] ℂ) 0 0 p)) := by
  have hpen : ∀ p, pencil (0 : ℂ →L[ℂ] ℂ) 0 0 p = 0 := fun p => by simp [pencil]
  refine ⟨IsSelfAdjoint.zero (ℂ →L[ℂ] ℂ), fun p => ?_, fun p => ?_, fun p => ?_, contDiffOn_const,
    contDiffOn_const, fun p _ => by simp, fun p _ => by simp [hpen], fun p _ => ?_,
    fun p _ => ?_, fun p v => ?_⟩
  · rw [hpen]; exact ⟨⟨1, one_ne_zero, by simp⟩, fun v => by simp⟩
  · rw [hpen]; exact ⟨⟨1, one_ne_zero, by simp⟩, fun v => by simp⟩
  · rw [hpen]
    intro v w _ _ hv
    exact ⟨w / v, by rw [smul_eq_mul, div_mul_cancel₀ w hv]⟩
  · simp [ez, dz, px, py, Q]
  · simp [ezb, dzb, px, py, Q]
  · simp only [pencil_apply, one_apply_eq_self, zero_apply,
      smul_zero, add_zero]
    rw [re_inner_self]; positivity


/-- The trivial instance satisfies every hypothesis of the main theorems (Lean checks each
application below). -/
theorem trivial_instance_applies : True := by
  obtain ⟨hsa, hlow, hhigh, hsim, hψ, hE, hun, heig, hez, hezb, hpsd⟩ := trivial_instance
  have := extremal_lowest_ez (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) hsa hsa hsa hlow
    hsim isOpen_univ Set.univ_nonempty hψ hun heig hez
  have := extremal_lowest_ezb (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) hsa hsa hsa hlow
    hsim isOpen_univ Set.univ_nonempty hψ hun heig hezb
  have := extremal_highest_ez (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) hsa hsa hsa hhigh
    hsim isOpen_univ Set.univ_nonempty hψ hun heig hez
  have := extremal_highest_ezb (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) hsa hsa hsa hhigh
    hsim isOpen_univ Set.univ_nonempty hψ hun heig hezb
  have := steps12_ez (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) isOpen_univ
    isPreconnected_univ hψ hE hun heig hez
  have := steps12_ezb (E := fun _ => (0 : ℝ)) (ψ := fun _ => (1 : ℂ)) isOpen_univ
    isPreconnected_univ hψ hE hun heig hezb
  have := psd_pencil_const (M₀ := (1 : ℂ →L[ℂ] ℂ)) hsa hsa hpsd
  trivial

/-! ### The 3×3 pencil of line 530 -/

/-- `ℂ³`. -/
abbrev V3 : Type := EuclideanSpace ℂ (Fin 3)

/-- The vector `(a, b, c)`. -/
noncomputable def vec3 (a b c : ℂ) : V3 := WithLp.toLp 2 ![a, b, c]

lemma vec3_inj {a b c a' b' c' : ℂ} : vec3 a b c = vec3 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrArg (fun x : V3 => x 0) h, congrArg (fun x : V3 => x 1) h,
      congrArg (fun x : V3 => x 2) h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma eq_vec3 (x : V3) : x = vec3 (x 0) (x 1) (x 2) := by
  ext i; fin_cases i <;> rfl

lemma vec3_add (a b c a' b' c' : ℂ) :
    vec3 a b c + vec3 a' b' c' = vec3 (a + a') (b + b') (c + c') := by
  ext i; fin_cases i <;> simp [vec3]

lemma vec3_smul (z a b c : ℂ) : z • vec3 a b c = vec3 (z * a) (z * b) (z * c) := by
  ext i; fin_cases i <;> simp [vec3]

lemma vec3_zero : vec3 0 0 0 = 0 := by
  ext i; fin_cases i <;> simp [vec3]

lemma vec3_ne_zero_of_snd {a b c : ℂ} (hb : b ≠ 0) : vec3 a b c ≠ 0 := by
  intro h
  rw [← vec3_zero, vec3_inj] at h
  exact hb h.2.1

lemma norm_vec3 (a b c : ℂ) : ‖vec3 a b c‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rfl

/-- `A = [[0,0,0],[0,0,ρ],[0,ρ,0]]`. -/
noncomputable def MA (ρ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, (ρ : ℂ); 0, (ρ : ℂ), 0]
/-- `B₁ = [[0,0,-1],[0,0,0],[-1,0,0]]`. -/
noncomputable def MB1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, -1; 0, 0, 0; -1, 0, 0]
/-- `B₂ = [[0,0,i],[0,0,0],[-i,0,0]]`. -/
noncomputable def MB2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, I; 0, 0, 0; -I, 0, 0]

noncomputable def A3 (ρ : ℝ) : V3 →L[ℂ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (MA ρ)
noncomputable def B13 : V3 →L[ℂ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) MB1
noncomputable def B23 : V3 →L[ℂ] V3 := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) MB2

lemma A3_apply (ρ : ℝ) (a b c : ℂ) : A3 ρ (vec3 a b c) = vec3 0 (ρ * c) (ρ * b) := by
  simp only [A3, vec3, Matrix.toEuclideanCLM_toLp]
  congr 1
  ext i; fin_cases i <;> simp [MA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma B13_apply (a b c : ℂ) : B13 (vec3 a b c) = vec3 (-c) 0 (-a) := by
  simp only [B13, vec3, Matrix.toEuclideanCLM_toLp]
  congr 1
  ext i; fin_cases i <;> simp [MB1, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma B23_apply (a b c : ℂ) : B23 (vec3 a b c) = vec3 (I * c) 0 (-I * a) := by
  simp only [B23, vec3, Matrix.toEuclideanCLM_toLp]
  congr 1
  ext i; fin_cases i <;> simp [MB2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma sa_toEuclideanCLM {M : Matrix (Fin 3) (Fin 3) ℂ} (hM : star M = M) :
    IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M) := by
  show star (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) M) = _
  rw [← map_star, hM]

lemma sa_A3 (ρ : ℝ) : IsSelfAdjoint (A3 ρ) := by
  unfold A3; apply sa_toEuclideanCLM
  ext i j; fin_cases i <;> fin_cases j <;> simp [MA, Matrix.star_apply]
lemma sa_B13 : IsSelfAdjoint B13 := by
  unfold B13; apply sa_toEuclideanCLM
  ext i j; fin_cases i <;> fin_cases j <;> simp [MB1, Matrix.star_apply]
lemma sa_B23 : IsSelfAdjoint B23 := by
  unfold B23; apply sa_toEuclideanCLM
  ext i j; fin_cases i <;> fin_cases j <;> simp [MB2, Matrix.star_apply]

/-- `q = x + i y`. -/
noncomputable def qz (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + (p.2 : ℂ) * I

/-- The pencil `L(x,y) = [[0,0,-q̄],[0,0,ρ],[-q,ρ,0]]`. -/
noncomputable def L3 (ρ : ℝ) (p : ℝ × ℝ) : V3 →L[ℂ] V3 := pencil (A3 ρ) B13 B23 p

lemma L3_apply (ρ : ℝ) (p : ℝ × ℝ) (a b c : ℂ) :
    L3 ρ p (vec3 a b c) = vec3 (-(conj (qz p)) * c) (ρ * c) (-(qz p) * a + ρ * b) := by
  rw [L3, pencil_apply, A3_apply, B13_apply, B23_apply, vec3_smul, vec3_smul, vec3_add,
    vec3_add, vec3_inj]
  simp only [qz, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  refine ⟨by ring, by ring, by ring⟩

/-- `s = √(ρ² + |q|²)`. -/
noncomputable def s3 (ρ : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (ρ ^ 2 + Complex.normSq (qz p))

lemma s3_sq (ρ : ℝ) (p : ℝ × ℝ) :
    (s3 ρ p : ℂ) * (s3 ρ p : ℂ) = (ρ : ℂ) ^ 2 + qz p * conj (qz p) := by
  rw [Complex.mul_conj, ← Complex.ofReal_mul, s3,
    Real.mul_self_sqrt (add_nonneg (sq_nonneg ρ) (Complex.normSq_nonneg _))]
  push_cast; ring

lemma s3_pos {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : 0 < s3 ρ p :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos hρ 2) (Complex.normSq_nonneg _))

lemma L3_zero_vec (ρ : ℝ) (p : ℝ × ℝ) : L3 ρ p (vec3 ρ (qz p) 0) = 0 := by
  rw [L3_apply, ← vec3_zero, vec3_inj]
  refine ⟨by ring, by ring, by ring⟩

lemma L3_plus_vec (ρ : ℝ) (p : ℝ × ℝ) :
    L3 ρ p (vec3 (-(conj (qz p))) ρ (s3 ρ p))
      = (s3 ρ p : ℂ) • vec3 (-(conj (qz p))) ρ (s3 ρ p) := by
  rw [L3_apply, vec3_smul, vec3_inj]
  refine ⟨by ring, by ring, by linear_combination (-1 : ℂ) * s3_sq ρ p⟩

lemma L3_minus_vec (ρ : ℝ) (p : ℝ × ℝ) :
    L3 ρ p (vec3 (-(conj (qz p))) ρ (-(s3 ρ p)))
      = ((-(s3 ρ p) : ℝ) : ℂ) • vec3 (-(conj (qz p))) ρ (-(s3 ρ p)) := by
  rw [L3_apply, vec3_smul, vec3_inj]
  push_cast
  refine ⟨by ring, by ring, by linear_combination (-1 : ℂ) * s3_sq ρ p⟩

/-- The eigenvalues of `L(x,y)` are exactly `0, ±√(ρ² + |q|²)`. -/
lemma L3_spectrum {ρ : ℝ} (p : ℝ × ℝ) (μ : ℂ) (v : V3) (hv : v ≠ 0)
    (h : L3 ρ p v = μ • v) : μ = 0 ∨ μ = s3 ρ p ∨ μ = -(s3 ρ p : ℂ) := by
  rw [eq_vec3 v, L3_apply, vec3_smul, vec3_inj] at h
  obtain ⟨h0, h1, h2⟩ := h
  by_cases hc : v 2 = 0
  · left
    by_contra hμ
    rw [hc, mul_zero] at h0 h1
    have ha : v 0 = 0 := by
      rcases mul_eq_zero.mp h0.symm with h | h
      · exact absurd h hμ
      · exact h
    have hb : v 1 = 0 := by
      rcases mul_eq_zero.mp h1.symm with h | h
      · exact absurd h hμ
      · exact h
    apply hv
    rw [eq_vec3 v, ha, hb, hc, vec3_zero]
  · right
    have key : (μ * μ - (s3 ρ p : ℂ) * (s3 ρ p : ℂ)) * v 2 = 0 := by
      rw [s3_sq]
      linear_combination (-μ) * h2 + (qz p) * h0 - (ρ : ℂ) * h1
    have hμ := (mul_eq_zero.mp key).resolve_right hc
    exact mul_self_eq_mul_self_iff.mp (sub_eq_zero.mp hμ)

/-- The eigenvalue `0` is simple for every `(x,y)`. -/
lemma L3_simple {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : IsSimpleEig (L3 ρ p) 0 := by
  intro v w hv hw hv0
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, v = vec3 a b c := ⟨_, _, _, eq_vec3 v⟩
  obtain ⟨a', b', c', rfl⟩ : ∃ a b c, w = vec3 a b c := ⟨_, _, _, eq_vec3 w⟩
  simp only [Complex.ofReal_zero, zero_smul] at hv hw
  rw [L3_apply, ← vec3_zero, vec3_inj] at hv hw
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hc : c = 0 := (mul_eq_zero.mp hv.2.1).resolve_left hρ'
  have hc' : c' = 0 := (mul_eq_zero.mp hw.2.1).resolve_left hρ'
  have ha : a ≠ 0 := by
    intro ha
    apply hv0
    have hb : b = 0 := by
      have := hv.2.2
      rw [ha, mul_zero, zero_add] at this
      exact (mul_eq_zero.mp this).resolve_left hρ'
    rw [ha, hb, hc, vec3_zero]
  refine ⟨a' / a, ?_⟩
  rw [vec3_smul, vec3_inj, hc, hc', mul_zero]
  refine ⟨(div_mul_cancel₀ a' ha).symm, ?_, rfl⟩
  rw [div_mul_eq_mul_div, eq_div_iff ha]
  apply mul_left_cancel₀ hρ'
  linear_combination a * hw.2.2 - a' * hv.2.2

/-- `0` is not the lowest eigenvalue (there is `-√(ρ² + |q|²) < 0`). -/
lemma L3_not_lowest {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : ¬ IsLowestEig (L3 ρ p) 0 := by
  intro h
  have hv0 := vec3_ne_zero_of_snd (a := -(conj (qz p))) (c := -(s3 ρ p : ℂ))
    (b := (ρ : ℂ)) (by exact_mod_cast hρ.ne')
  have := h.2 (vec3 (-(conj (qz p))) ρ (-(s3 ρ p)))
  rw [L3_minus_vec, re_inner_smul_self] at this
  have hn := norm_pos_iff.mpr hv0
  have hs := s3_pos hρ p
  nlinarith [mul_pos hs (pow_pos hn 2)]

/-- `0` is not the highest eigenvalue either. -/
lemma L3_not_highest {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : ¬ IsHighestEig (L3 ρ p) 0 := by
  intro h
  have hv0 := vec3_ne_zero_of_snd (a := -(conj (qz p))) (c := (s3 ρ p : ℂ))
    (b := (ρ : ℂ)) (by exact_mod_cast hρ.ne')
  have := h.2 (vec3 (-(conj (qz p))) ρ (s3 ρ p))
  rw [L3_plus_vec, re_inner_smul_self] at this
  have hn := norm_pos_iff.mpr hv0
  have hs := s3_pos hρ p
  nlinarith [mul_pos hs (pow_pos hn 2)]

/-- `B₁` is not a multiple of the identity. -/
lemma B13_not_scalar : ¬ ∃ b : ℂ, B13 = b • (1 : V3 →L[ℂ] V3) := by
  rintro ⟨b, hb⟩
  have := congrArg (fun T : V3 →L[ℂ] V3 => T (vec3 1 0 0)) hb
  simp only [B13_apply, smul_apply, one_apply_eq_self,
    vec3_smul, vec3_inj] at this
  norm_num at this

/-- `B₂` is not a multiple of the identity. -/
lemma B23_not_scalar : ¬ ∃ b : ℂ, B23 = b • (1 : V3 →L[ℂ] V3) := by
  rintro ⟨b, hb⟩
  have := congrArg (fun T : V3 →L[ℂ] V3 => T (vec3 1 0 0)) hb
  simp only [B23_apply, smul_apply, one_apply_eq_self,
    vec3_smul, vec3_inj] at this
  norm_num at this

/-- `B = (B₁ + iB₂)/2` kills `(ρ, q, 0)`. -/
lemma Bop3_kills (ρ : ℝ) (p : ℝ × ℝ) : Bop B13 B23 (vec3 ρ (qz p) 0) = 0 := by
  rw [Bop, smul_apply, add_apply,
    smul_apply, B13_apply, B23_apply, vec3_smul, vec3_add, vec3_smul,
    ← vec3_zero, vec3_inj]
  refine ⟨by ring, by ring, by linear_combination (-(ρ : ℂ) / 2) * Complex.I_sq⟩

/-- The eigenspace of `0` is not constant in `(x,y)`. -/
lemma L3_line_not_const (ρ : ℝ) :
    ¬ ∀ p w, L3 ρ p w = ((0 : ℝ) : ℂ) • w ↔ L3 ρ 0 w = ((0 : ℝ) : ℂ) • w := by
  intro h
  have := (h (1, 0) (vec3 1 0 0)).mpr (by
    rw [L3_apply, Complex.ofReal_zero, zero_smul, ← vec3_zero, vec3_inj]
    simp [qz])
  rw [L3_apply, Complex.ofReal_zero, zero_smul, ← vec3_zero, vec3_inj] at this
  simp [qz] at this

/-! The unit section `ψ = (ρ, q, 0)/√(ρ² + |q|²)`. -/

/-- `√(ρ² + x² + y²)`. -/
noncomputable def nrm (ρ : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (ρ ^ 2 + p.1 ^ 2 + p.2 ^ 2)

/-- `(ρ, q, 0)` written affinely in `(x, y)`. -/
noncomputable def v3 (ρ : ℝ) (p : ℝ × ℝ) : V3 :=
  vec3 ρ 0 0 + ((p.1 : ℂ) • vec3 0 1 0 + (p.2 : ℂ) • vec3 0 I 0)

/-- `ψ = (ρ, q, 0)/√(ρ² + |q|²)`. -/
noncomputable def psi3 (ρ : ℝ) (p : ℝ × ℝ) : V3 := (((nrm ρ p)⁻¹ : ℝ) : ℂ) • v3 ρ p

lemma v3_eq (ρ : ℝ) (p : ℝ × ℝ) : v3 ρ p = vec3 ρ (qz p) 0 := by
  rw [v3, vec3_smul, vec3_smul, vec3_add, vec3_add, vec3_inj, qz]
  refine ⟨by ring, by ring, by ring⟩

lemma nrm_pos {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : 0 < nrm ρ p :=
  Real.sqrt_pos.2 (by positivity)

lemma norm_v3 (ρ : ℝ) (p : ℝ × ℝ) : ‖v3 ρ p‖ = nrm ρ p := by
  rw [v3_eq, norm_vec3, nrm]
  congr 1
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_ofReal, qz, Complex.normSq_add_mul_I,
    norm_zero]
  ring

lemma norm_psi3 {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : ‖psi3 ρ p‖ = 1 := by
  rw [psi3, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos (nrm_pos hρ p), norm_v3, inv_mul_cancel₀ (nrm_pos hρ p).ne']

lemma v3_eq_smul_psi3 {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) :
    v3 ρ p = ((nrm ρ p : ℝ) : ℂ) • psi3 ρ p := by
  rw [psi3, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (nrm_pos hρ p).ne',
    Complex.ofReal_one, one_smul]

lemma hasFDerivAt_v3 (ρ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (v3 ρ) ((Complex.ofRealCLM.comp (fderiv ℝ Prod.fst p)).smulRight (vec3 0 1 0)
      + (Complex.ofRealCLM.comp (fderiv ℝ Prod.snd p)).smulRight (vec3 0 I 0)) p :=
  (((hasFDerivAt_ofReal_comp (f := Prod.fst) differentiableAt_fst).smul_const _).fun_add
    ((hasFDerivAt_ofReal_comp (f := Prod.snd) differentiableAt_snd).smul_const _)).const_add _

lemma px_v3 (ρ : ℝ) (p : ℝ × ℝ) : px (v3 ρ) p = vec3 0 1 0 := by
  rw [px, (hasFDerivAt_v3 ρ p).fderiv]; simp [fderiv_fst, fderiv_snd]

lemma py_v3 (ρ : ℝ) (p : ℝ × ℝ) : py (v3 ρ) p = vec3 0 I 0 := by
  rw [py, (hasFDerivAt_v3 ρ p).fderiv]; simp [fderiv_fst, fderiv_snd]

lemma contDiff_v3 (ρ : ℝ) : ContDiff ℝ 1 (v3 ρ) := by
  have hof : ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f → ContDiff ℝ 1 (fun q => (f q : ℂ)) := by
    intro f hf
    have : (fun q => (f q : ℂ)) = Complex.ofRealCLM ∘ f := by funext q; simp
    rw [this]; exact Complex.ofRealCLM.contDiff.comp hf
  exact contDiff_const.add (((hof _ contDiff_fst).smul contDiff_const).add
    ((hof _ contDiff_snd).smul contDiff_const))

lemma contDiff_psi3 {ρ : ℝ} (hρ : 0 < ρ) : ContDiff ℝ 1 (psi3 ρ) := by
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => ρ ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have h2 := h1.sqrt (fun p => (by positivity : (0 : ℝ) < ρ ^ 2 + p.1 ^ 2 + p.2 ^ 2).ne')
  have h3 : ContDiff ℝ 1 (fun p => (nrm ρ p)⁻¹) := h2.inv (fun p => (nrm_pos hρ p).ne')
  have h4 : ContDiff ℝ 1 (fun p => (((nrm ρ p)⁻¹ : ℝ) : ℂ)) := by
    have : (fun p => (((nrm ρ p)⁻¹ : ℝ) : ℂ)) = Complex.ofRealCLM ∘ (fun p => (nrm ρ p)⁻¹) := by
      funext q; simp
    rw [this]; exact Complex.ofRealCLM.contDiff.comp h3
  exact h4.smul (contDiff_v3 ρ)

/-- `e_z̄ ≡ 0` for `ψ = (ρ, q, 0)/√(ρ² + |q|²)` (the line is holomorphic in `z`). -/
lemma ezb_psi3 {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ × ℝ) : ezb (psi3 ρ) p = 0 := by
  have hhol : px (v3 ρ) p + I • py (v3 ρ) p = 0 := by
    rw [px_v3, py_v3, vec3_smul, vec3_add, ← vec3_zero, vec3_inj]
    refine ⟨by ring, by rw [I_mul_I]; ring, by ring⟩
  have hc : DifferentiableAt ℝ (fun p => (nrm ρ p)⁻¹) p := by
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => ρ ^ 2 + p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have h2 := h1.sqrt (fun p => (by positivity : (0 : ℝ) < ρ ^ 2 + p.1 ^ 2 + p.2 ^ 2).ne')
    exact (h2.inv (fun p => (nrm_pos hρ p).ne')).differentiable one_ne_zero p
  have h := dzb_smul_hol hc ((contDiff_v3 ρ).differentiable one_ne_zero p) hhol
  have h' : dzb (psi3 ρ) p = (_ : ℂ) • v3 ρ p := h
  rw [ezb, h', v3_eq_smul_psi3 hρ, smul_smul, Q_smul_self (norm_psi3 hρ p), norm_zero]
  norm_num

lemma psi3_eq (ρ : ℝ) (p : ℝ × ℝ) :
    psi3 ρ p = vec3 ((((nrm ρ p)⁻¹ : ℝ) : ℂ) * ρ) ((((nrm ρ p)⁻¹ : ℝ) : ℂ) * qz p) 0 := by
  rw [psi3, v3_eq, vec3_smul, mul_zero]

lemma L3_psi3 (ρ : ℝ) (p : ℝ × ℝ) : L3 ρ p (psi3 ρ p) = ((0 : ℝ) : ℂ) • psi3 ρ p := by
  rw [psi3, map_smul, v3_eq, L3_zero_vec, smul_zero, Complex.ofReal_zero, zero_smul]

/-- The line of `ψ` is not constant. -/
lemma psi3_not_const {ρ : ℝ} (hρ : 0 < ρ) : ¬ ∃ z : ℂ, psi3 ρ (1, 0) = z • psi3 ρ 0 := by
  rintro ⟨z, hz⟩
  rw [psi3_eq, psi3_eq, vec3_smul, vec3_inj] at hz
  have h := hz.2.1
  simp only [qz, Prod.fst_zero, Prod.snd_zero, Complex.ofReal_zero, zero_mul, add_zero,
    mul_zero, Complex.ofReal_one, mul_one] at h
  have : ((nrm ρ (1, 0))⁻¹ : ℝ) ≠ 0 := (inv_pos.2 (nrm_pos hρ _)).ne'
  exact this (by exact_mod_cast h)

/-- **Remark after Proposition appR:D1** (app_rigidity.tex 530), middle eigenvalue. For `ρ > 0`
the pencil `L = [[0,0,-q̄],[0,0,ρ],[-q,ρ,0]]`, `q = x + iy`, `= A + x B₁ + y B₂` with Hermitian
`A, B₁, B₂`: its eigenvalues are exactly `0, ±√(ρ² + |q|²)`; `0` is simple at every point, with
eigenvector `(ρ, q, 0)`, and is neither the lowest nor the highest eigenvalue; the unit section
`ψ = (ρ,q,0)/√(ρ²+|q|²)` is `C¹` on `ℝ²` with `e_z̄ ≡ 0`; `B (ρ,q,0) = 0`; but `B₁, B₂` are not
scalar, the eigenspace of `0` moves, and the line of `ψ` is not constant. So the proposition fails
for a middle eigenvalue: only extremality is missing from its hypotheses. -/
theorem middle_counterexample {ρ : ℝ} (hρ : 0 < ρ) :
    IsSelfAdjoint (A3 ρ) ∧ IsSelfAdjoint B13 ∧ IsSelfAdjoint B23 ∧
    (∀ p, L3 ρ p = pencil (A3 ρ) B13 B23 p) ∧
    (∀ p, vec3 ρ (qz p) 0 ≠ 0 ∧ vec3 (-(conj (qz p))) ρ (s3 ρ p) ≠ 0 ∧
      vec3 (-(conj (qz p))) ρ (-(s3 ρ p)) ≠ 0) ∧
    (∀ p, L3 ρ p (vec3 ρ (qz p) 0) = 0 ∧
      L3 ρ p (vec3 (-(conj (qz p))) ρ (s3 ρ p))
        = (s3 ρ p : ℂ) • vec3 (-(conj (qz p))) ρ (s3 ρ p) ∧
      L3 ρ p (vec3 (-(conj (qz p))) ρ (-(s3 ρ p)))
        = ((-(s3 ρ p) : ℝ) : ℂ) • vec3 (-(conj (qz p))) ρ (-(s3 ρ p))) ∧
    (∀ p (μ : ℂ) v, v ≠ 0 → L3 ρ p v = μ • v → μ = 0 ∨ μ = (s3 ρ p : ℂ) ∨ μ = -(s3 ρ p : ℂ)) ∧
    (∀ p, IsSimpleEig (L3 ρ p) 0) ∧
    (∀ p, ¬ IsLowestEig (L3 ρ p) 0) ∧ (∀ p, ¬ IsHighestEig (L3 ρ p) 0) ∧
    ContDiffOn ℝ 1 (psi3 ρ) Set.univ ∧ (∀ p, ‖psi3 ρ p‖ = 1) ∧
    (∀ p, L3 ρ p (psi3 ρ p) = ((0 : ℝ) : ℂ) • psi3 ρ p) ∧
    (∀ p, ezb (psi3 ρ) p = 0) ∧
    (∀ p, Bop B13 B23 (vec3 ρ (qz p) 0) = 0) ∧
    (¬ ∃ b : ℂ, B13 = b • (1 : V3 →L[ℂ] V3)) ∧ (¬ ∃ b : ℂ, B23 = b • (1 : V3 →L[ℂ] V3)) ∧
    (¬ ∀ p w, L3 ρ p w = ((0 : ℝ) : ℂ) • w ↔ L3 ρ 0 w = ((0 : ℝ) : ℂ) • w) ∧
    (¬ ∃ z : ℂ, psi3 ρ (1, 0) = z • psi3 ρ 0) :=
  ⟨sa_A3 ρ, sa_B13, sa_B23, fun _ => rfl,
    fun p => ⟨fun h => by
      rw [← vec3_zero, vec3_inj] at h; exact (by exact_mod_cast hρ.ne' : (ρ : ℂ) ≠ 0) h.1,
      vec3_ne_zero_of_snd
      (by exact_mod_cast hρ.ne'), vec3_ne_zero_of_snd (by exact_mod_cast hρ.ne')⟩,
    fun p => ⟨L3_zero_vec ρ p, L3_plus_vec ρ p, L3_minus_vec ρ p⟩,
    fun p μ v hv h => L3_spectrum p μ v hv h, L3_simple hρ, L3_not_lowest hρ,
    L3_not_highest hρ, (contDiff_psi3 hρ).contDiffOn, norm_psi3 hρ, L3_psi3 ρ, ezb_psi3 hρ,
    Bop3_kills ρ, B13_not_scalar, B23_not_scalar, L3_line_not_const ρ, psi3_not_const hρ⟩

/-- Steps 1 to 3 do hold for the middle eigenline (non-vacuity of `steps12_ezb`): `β = 0`. -/
theorem middle_steps12 {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ β : ℂ, (∀ p ∈ (Set.univ : Set (ℝ × ℝ)), dzbE (fun _ => (0 : ℝ)) p = β) ∧
      (∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        Bop B13 B23 (psi3 ρ p) = dzbE (fun _ => (0 : ℝ)) p • psi3 ρ p) ∧
      ∃ E₀ : ℝ, ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
        (fun _ => (0 : ℝ)) p = E₀ + 2 * β.re * p.1 + 2 * β.im * p.2 :=
  steps12_ezb isOpen_univ isPreconnected_univ (contDiff_psi3 hρ).contDiffOn contDiffOn_const
    (fun p _ => norm_psi3 hρ p) (fun p _ => L3_psi3 ρ p) (fun p _ => ezb_psi3 hρ p)

/-- **Remark after Proposition appR:D1** (app_rigidity.tex 530), simplicity is needed: for
`L ≡ 0` on `ℂ³` the eigenvalue `0` is lowest and highest but not simple, `[(1, z, 0)]` is a `C¹`
unit eigenline with `e_z̄ ≡ 0`, and it is not constant. (`B₁ = B₂ = 0` are scalar, so the failing
conclusion is the constancy of the line.) -/
theorem zero_pencil_counterexample :
    (∀ p, IsLowestEig (pencil (0 : V3 →L[ℂ] V3) 0 0 p) 0) ∧
    (∀ p, IsHighestEig (pencil (0 : V3 →L[ℂ] V3) 0 0 p) 0) ∧
    (∀ p, ¬ IsSimpleEig (pencil (0 : V3 →L[ℂ] V3) 0 0 p) 0) ∧
    ContDiffOn ℝ 1 (psi3 1) Set.univ ∧ (∀ p, ‖psi3 1 p‖ = 1) ∧
    (∀ p, pencil (0 : V3 →L[ℂ] V3) 0 0 p (psi3 1 p) = ((0 : ℝ) : ℂ) • psi3 1 p) ∧
    (∀ p, ezb (psi3 1) p = 0) ∧
    (¬ ∃ z : ℂ, psi3 1 (1, 0) = z • psi3 1 0) := by
  have hpen : ∀ p, pencil (0 : V3 →L[ℂ] V3) 0 0 p = 0 := fun p => by simp [pencil]
  have hv : vec3 1 0 0 ≠ 0 := by
    intro h; rw [← vec3_zero, vec3_inj] at h; exact one_ne_zero h.1
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_, (contDiff_psi3 one_pos).contDiffOn,
    norm_psi3 one_pos, fun p => by simp [hpen], ezb_psi3 one_pos, psi3_not_const one_pos⟩
  · rw [hpen]; exact ⟨⟨vec3 1 0 0, hv, by simp⟩, fun v => by simp⟩
  · rw [hpen]; exact ⟨⟨vec3 1 0 0, hv, by simp⟩, fun v => by simp⟩
  · rw [hpen]
    intro h
    obtain ⟨z, hz⟩ := h (vec3 1 0 0) (vec3 0 1 0) (by simp) (by simp) hv
    rw [vec3_smul, vec3_inj] at hz
    simp at hz

end Examples

end Qgeo.AffinePencil

#print axioms Qgeo.AffinePencil.steps12_ez
#print axioms Qgeo.AffinePencil.steps12_ezb
#print axioms Qgeo.AffinePencil.psd_pencil_const
#print axioms Qgeo.AffinePencil.extremal_lowest_ez
#print axioms Qgeo.AffinePencil.extremal_lowest_ezb
#print axioms Qgeo.AffinePencil.extremal_highest_ez
#print axioms Qgeo.AffinePencil.extremal_highest_ezb
#print axioms Qgeo.AffinePencil.trivial_instance
#print axioms Qgeo.AffinePencil.middle_counterexample
#print axioms Qgeo.AffinePencil.middle_steps12
#print axioms Qgeo.AffinePencil.zero_pencil_counterexample
#print axioms Qgeo.AffinePencil.rayleigh_min
#print axioms Qgeo.AffinePencil.rayleigh_max
#print axioms Qgeo.AffinePencil.trivial_instance_applies
