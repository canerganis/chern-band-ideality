import Qgeo.GradientTrig

/-!
# A differentiable eigenvalue and unit eigenvector field near a simple eigenvalue

Paper: `qgeo/paper/main.tex`, Lemma `lem:gradient` (lines 692 to 697). The proof there begins with
"Differentiate `(H − E_n)ψ = 0`", which needs an eigenvalue function `E_n` and an eigenvector field
`ψ`, differentiable at `k`, with `H ψ = E_n ψ` near `k`; the paper takes these from "the band is
isolated". In `GradientFull.lem_gradient_family` and `GradientTrig.lem_gradient_trig` they are
hypotheses. This file proves their existence and removes them.

## Results

* `kernel_trivial`: the linearised eigen problem at a simple eigenvalue is injective:
  `(A − E₀)φ = zψ₀` and `⟪ψ₀, φ⟫ = 0` force `φ = 0`, `z = 0` (`A` Hermitian, eigenspace `= ℂψ₀`).
* `eigMap_strict`: the map `F(k, φ, z) = (H(k)φ − zφ, ⟪ψ₀, φ⟫)` is strictly differentiable when `H`
  is, with the partial derivative in `(φ, z)` computed.
* `exists_eigen_field_gauge` (implicit function theorem): `H` of class `C¹` at `k₀`, Hermitian near
  `k₀`, eigenspace of `H(k₀)` at `E₀` equal to `ℂψ₀`, `‖ψ₀‖ = 1`. Then there are a real `E` and a
  field `ψ`, both differentiable at `k₀`, `E(k₀) = E₀`, `ψ(k₀) = ψ₀`, `H(k)ψ(k) = E(k)ψ(k)` and
  `⟪ψ₀, ψ(k)⟫ = 1` near `k₀`.
* `exists_eigen_field` (the briefed form): same with `IsolatedSimple (H k₀) E₀ ψ₀ D` (any `D`) as
  the spectral hypothesis, and `‖ψ(k)‖ = 1` near `k₀` (normalised field).
* `lem_gradient_trig_closed` (Lemma `lem:gradient`, main.tex line 693): for the trigonometric `H`
  the eigen field is now in the conclusion; the hypotheses are only Hermiticity, the width
  condition, a unit `ψ₀` and `IsolatedSimple` at the point.
* `eigen_field_nonvacuous`, `trig_closed_nonvacuous`: all hypotheses hold together for the rotating
  family `H(k) = cos kₓ σ_z + sin kₓ σ_x` of `GradientFull` at `k = 0`; `eigen_field_rot`,
  `eigen_field_gauge_rot`, `trig_closed_rot` apply the three main theorems to it.

## What the paper's sentence glosses over (found here)
* The gap `D` plays no role in existence: only simplicity at `k₀` and Hermiticity at `k₀` enter the
  invertibility of the linearisation. (In finite dimension simple already implies isolated.)
* Real valuedness of `E` needs Hermiticity of `H(k)` at every `k` near `k₀`, not only at `k₀`.
* Phase: the field is fixed by the gauge `⟪ψ₀, ψ(k)⟫ = 1` (before normalisation), so after
  normalisation `⟪ψ₀, ψ(k)⟫ = 1/‖φ(k)‖` is real and positive (by construction, not stated as a
  theorem). Gauge independence of `tr g` is not proved here.
* Neighbourhood: the implicit function theorem gives a neighbourhood of unspecified size; nothing
  quantitative (no radius in terms of `D` and `‖∂H‖`) is proved.
* Not proved: that `E(k)` stays simple for `k ≠ k₀`, and differentiability away from `k₀` (only at
  `k₀`, which is all `lem:gradient` uses).
-/

namespace Qgeo.EigenField

open Qgeo.BernsteinMatrix Qgeo.BernsteinFirst Qgeo.GradientFull Qgeo.GradientTrig
open Module.End Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## 1. Linear algebra at the point -/

/-- The eigenvector spans the eigenspace, so it is an eigenvector. -/
theorem eig_of_span (A : V →L[ℂ] V) (E₀ : ℝ) (ψ₀ : V)
    (hsimple : eigenspace (A : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀}) :
    A ψ₀ = (E₀ : ℂ) • ψ₀ := by
  have h : ψ₀ ∈ eigenspace (A : V →ₗ[ℂ] V) (E₀ : ℂ) := by
    rw [hsimple]; exact Submodule.mem_span_singleton_self ψ₀
  exact mem_eigenspace_iff.1 h

theorem inner_self_one (ψ₀ : V) (hψ₀ : ‖ψ₀‖ = 1) : ⟪ψ₀, ψ₀⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hψ₀]; simp

/-- **The linearised eigen problem is injective at a simple eigenvalue.** If `A` is Hermitian,
the eigenspace of `A` at `E₀` is `ℂψ₀` and `‖ψ₀‖ = 1`, then `(A − E₀)φ − zψ₀ = 0` and
`⟪ψ₀, φ⟫ = 0` imply `φ = 0` and `z = 0`. No gap is used. -/
theorem kernel_trivial (A : V →L[ℂ] V) (hA : (A : V →ₗ[ℂ] V).IsSymmetric) (E₀ : ℝ) (ψ₀ : V)
    (hψ₀ : ‖ψ₀‖ = 1)
    (hsimple : eigenspace (A : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀})
    (φ : V) (z : ℂ) (h1 : A φ - (E₀ : ℂ) • φ - z • ψ₀ = 0) (h2 : ⟪ψ₀, φ⟫_ℂ = 0) :
    φ = 0 ∧ z = 0 := by
  have hψe := eig_of_span A E₀ ψ₀ hsimple
  have hself := inner_self_one ψ₀ hψ₀
  have hz : z = 0 := by
    have h3 := congrArg (fun x => ⟪ψ₀, x⟫_ℂ) h1
    simp only [inner_sub_right, inner_smul_right, inner_zero_right] at h3
    have h4 : ⟪ψ₀, A φ⟫_ℂ = 0 := by
      have hs : ⟪A ψ₀, φ⟫_ℂ = ⟪ψ₀, A φ⟫_ℂ := hA ψ₀ φ
      rw [← hs, hψe, inner_smul_left, h2, mul_zero]
    rw [h4, h2, hself] at h3
    linear_combination -h3
  refine ⟨?_, hz⟩
  have hφe : φ ∈ eigenspace (A : V →ₗ[ℂ] V) (E₀ : ℂ) := by
    rw [mem_eigenspace_iff]
    change A φ = (E₀ : ℂ) • φ
    rw [hz, zero_smul, sub_zero] at h1
    exact sub_eq_zero.1 h1
  rw [hsimple, Submodule.mem_span_singleton] at hφe
  obtain ⟨c, rfl⟩ := hφe
  rw [inner_smul_right, hself, mul_one] at h2
  rw [h2, zero_smul]

/-- An injective continuous real linear endomorphism of a finite dimensional space is invertible. -/
theorem isInvertible_of_injective {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (T : W →L[ℝ] W) (h : Function.Injective T) : T.IsInvertible := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective (f := (T : W →ₗ[ℝ] W))).1 h
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.2 h)
    (LinearMap.range_eq_top.2 hs), by ext x; rfl⟩

/-- An eigenvalue of a Hermitian operator is real. -/
theorem eig_real (A : V →L[ℂ] V) (hA : (A : V →ₗ[ℂ] V).IsSymmetric) (φ : V) (z : ℂ)
    (hφ : φ ≠ 0) (h : A φ = z • φ) : ((z.re : ℝ) : ℂ) = z := by
  have h1 : ⟪A φ, φ⟫_ℂ = ⟪φ, A φ⟫_ℂ := hA φ φ
  rw [h, inner_smul_left, inner_smul_right] at h1
  have hn : ⟪φ, φ⟫_ℂ ≠ 0 := inner_self_ne_zero.2 hφ
  exact Complex.conj_eq_iff_re.1 (mul_right_cancel₀ hn h1)

/-! ## 2. The eigen map and its derivative -/

/-- `F(k, φ, z) = (H(k)φ − zφ, ⟪ψ₀, φ⟫)`. Its zero set `{F = (0, 1)}` is the set of eigenpairs
in the gauge `⟪ψ₀, φ⟫ = 1`. -/
def eigMap (H : ℝ × ℝ → V →L[ℂ] V) (ψ₀ : V) (p : (ℝ × ℝ) × (V × ℂ)) : V × ℂ :=
  (H p.1 p.2.1 - p.2.2 • p.2.1, ⟪ψ₀, p.2.1⟫_ℂ)

/-- `F` is strictly differentiable where `H` is; its partial derivative in `(φ, z)` at
`(k₀, (φ₀, z₀))` is `(δφ, δz) ↦ (H(k₀)δφ − z₀δφ − δz φ₀, ⟪ψ₀, δφ⟫)`. -/
theorem eigMap_strict (H : ℝ × ℝ → V →L[ℂ] V) (H' : ℝ × ℝ →L[ℝ] V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hH : HasStrictFDerivAt H H' k₀) (ψ₀ : V) (y : V × ℂ) :
    ∃ f' : (ℝ × ℝ) × (V × ℂ) →L[ℝ] V × ℂ, HasStrictFDerivAt (eigMap H ψ₀) f' (k₀, y) ∧
      ∀ w : V × ℂ, f' (0, w) = (H k₀ w.1 - y.2 • w.1 - w.2 • y.1, ⟪ψ₀, w.1⟫_ℂ) := by
  set R := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ with hR
  have hA : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (V × ℂ) => R (H p.1))
      (R.comp (H'.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (V × ℂ)))) (k₀, y) :=
    R.hasStrictFDerivAt.comp (k₀, y) (hH.comp (k₀, y) hasStrictFDerivAt_fst)
  have hB : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (V × ℂ) => p.2.1)
      ((ContinuousLinearMap.fst ℝ V ℂ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (V × ℂ)))
      (k₀, y) :=
    hasStrictFDerivAt_snd.fst
  have hc : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (V × ℂ) => p.2.2)
      ((ContinuousLinearMap.snd ℝ V ℂ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (V × ℂ)))
      (k₀, y) :=
    hasStrictFDerivAt_snd.snd
  set I : V →L[ℝ] ℂ := (innerSL ℂ ψ₀).restrictScalars ℝ with hI'
  have hI : HasStrictFDerivAt (fun p : (ℝ × ℝ) × (V × ℂ) => I p.2.1)
      (I.comp ((ContinuousLinearMap.fst ℝ V ℂ).comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (V × ℂ)))) (k₀, y) :=
    I.hasStrictFDerivAt.comp (k₀, y) hB
  have h1 := hA.clm_apply hB
  have h2 := hc.smul hB
  have h := (h1.sub h2).prodMk hI
  refine ⟨_, h.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_), fun w => ?_⟩
  · simp [eigMap, hR, hI']
  · refine Prod.ext ?_ ?_
    · simp [hR, sub_sub]
    · simp [hI']

/-! ## 3. Existence of the eigen field (implicit function theorem) -/

/-- **Differentiable eigenpair near a simple eigenvalue, gauge `⟪ψ₀, ψ⟫ = 1`.** `H` of class `C¹`
at `k₀`, Hermitian near `k₀`; the eigenspace of `H(k₀)` at `E₀` is `ℂψ₀` with `‖ψ₀‖ = 1`. Then
there are `E : ℝ × ℝ → ℝ` and `ψ`, differentiable at `k₀`, with `E(k₀) = E₀`, `ψ(k₀) = ψ₀`, and
for `k` near `k₀`: `H(k)ψ(k) = E(k)ψ(k)` and `⟪ψ₀, ψ(k)⟫ = 1`. No gap hypothesis. Matches the step taken on faith in the proof of
Lemma `lem:gradient`, `qgeo/paper/main.tex` lines 692 to 697 ("Differentiate `(H − E_n)ψ = 0`").
Stays on paper: nothing for existence; the neighbourhood has no quantified size. -/
theorem exists_eigen_field_gauge [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hC1 : ContDiffAt ℝ 1 H k₀)
    (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (hψ₀ : ‖ψ₀‖ = 1)
    (hsimple : eigenspace (H k₀ : V →ₗ[ℂ] V) (E₀ : ℂ) = Submodule.span ℂ {ψ₀}) :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V), E k₀ = E₀ ∧ ψ k₀ = ψ₀ ∧
      DifferentiableAt ℝ E k₀ ∧ DifferentiableAt ℝ ψ k₀ ∧
      (∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) ∧ (∀ᶠ k in 𝓝 k₀, ⟪ψ₀, ψ k⟫_ℂ = 1) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  have hHs : HasStrictFDerivAt H (fderiv ℝ H k₀) k₀ :=
    hC1.hasStrictFDerivAt (hC1.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  obtain ⟨f', hf', hform⟩ := eigMap_strict H _ k₀ hHs ψ₀ (ψ₀, (E₀ : ℂ))
  have hherm0 : (H k₀ : V →ₗ[ℂ] V).IsSymmetric := hherm.self_of_nhds
  have hinv : (f' ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) (V × ℂ)).IsInvertible := by
    refine isInvertible_of_injective _ ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hform] at hw
    obtain ⟨hw1, hw2⟩ := Prod.mk_eq_zero.1 hw
    obtain ⟨h1, h2⟩ := kernel_trivial (H k₀) hherm0 E₀ ψ₀ hψ₀ hsimple w.1 w.2 hw1 hw2
    exact Prod.ext h1 h2
  set g := hf'.implicitFunctionOfProdDomain hinv with hg
  have hg0 : g k₀ = (ψ₀, (E₀ : ℂ)) :=
    (hf'.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.mp rfl
  have hgd : DifferentiableAt ℝ g k₀ :=
    (hf'.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).differentiableAt
  have hgev : ∀ᶠ k in 𝓝 k₀, eigMap H ψ₀ (k, g k) = eigMap H ψ₀ (k₀, (ψ₀, (E₀ : ℂ))) :=
    hf'.eventually_apply_implicitFunctionOfProdDomain hinv
  have hu : eigMap H ψ₀ (k₀, (ψ₀, (E₀ : ℂ))) = (0, 1) := by
    simp only [eigMap]
    rw [eig_of_span (H k₀) E₀ ψ₀ hsimple, sub_self, inner_self_one ψ₀ hψ₀]
  have hpair : ∀ᶠ k in 𝓝 k₀, H k (g k).1 = (g k).2 • (g k).1 ∧ ⟪ψ₀, (g k).1⟫_ℂ = 1 := by
    filter_upwards [hgev] with k hk
    rw [hu] at hk
    simp only [eigMap, Prod.mk.injEq] at hk
    exact ⟨sub_eq_zero.1 hk.1, hk.2⟩
  refine ⟨fun k => (g k).2.re, fun k => (g k).1, ?_, ?_, ?_, hgd.fst, ?_, ?_⟩
  · simp [hg0]
  · simp [hg0]
  · have h := Complex.reCLM.differentiableAt.comp k₀ hgd.snd
    simpa [Function.comp_def] using h
  · filter_upwards [hpair, hherm] with k hk hk'
    have hφ0 : (g k).1 ≠ 0 := by
      intro h0
      have h2 := hk.2
      rw [h0, inner_zero_right] at h2
      exact zero_ne_one h2
    show H k (g k).1 = (((g k).2.re : ℝ) : ℂ) • (g k).1
    rw [eig_real (H k) hk' _ _ hφ0 hk.1]
    exact hk.1
  · filter_upwards [hpair] with k hk
    exact hk.2

/-- **Lemma `lem:gradient`'s missing hypothesis, briefed form** (main.tex lines 692 to 697, "for
an isolated band" read as: `E₀` is a simple eigenvalue of `H(k₀)`). `H` of class `C¹` at `k₀` and
Hermitian near `k₀`, `IsolatedSimple (H k₀) E₀ ψ₀ D` (any `D`, unused) with `‖ψ₀‖ = 1`. Then there
are a real `E` and a vector field `ψ`, differentiable at `k₀`, with `E(k₀) = E₀`, `ψ(k₀) = ψ₀`,
`‖ψ(k₀)‖ = 1`, `H(k)ψ(k) = E(k)ψ(k)` near `k₀` and `‖ψ(k)‖ = 1` near `k₀`. The field is
`ψ = φ/‖φ‖` with `φ` the gauge field of `exists_eigen_field_gauge`. Stays on paper: nothing for
existence; the size of the neighbourhood is not quantified. -/
theorem exists_eigen_field [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (k₀ : ℝ × ℝ)
    (hC1 : ContDiffAt ℝ 1 H k₀)
    (hherm : ∀ᶠ k in 𝓝 k₀, (H k : V →ₗ[ℂ] V).IsSymmetric)
    (E₀ : ℝ) (ψ₀ : V) (D : ℝ) (hψ₀ : ‖ψ₀‖ = 1) (hiso : IsolatedSimple (H k₀) E₀ ψ₀ D) :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V), E k₀ = E₀ ∧ ψ k₀ = ψ₀ ∧ ‖ψ k₀‖ = 1 ∧
      DifferentiableAt ℝ E k₀ ∧ DifferentiableAt ℝ ψ k₀ ∧
      (∀ᶠ k in 𝓝 k₀, H k (ψ k) = (E k : ℂ) • ψ k) ∧ (∀ᶠ k in 𝓝 k₀, ‖ψ k‖ = 1) := by
  obtain ⟨E, φ, hE0, hφ0, hEd, hφd, heig, hgauge⟩ :=
    exists_eigen_field_gauge H k₀ hC1 hherm E₀ ψ₀ hψ₀ hiso.1
  have hne : ∀ᶠ k in 𝓝 k₀, φ k ≠ 0 := by
    filter_upwards [hgauge] with k hk h0
    rw [h0, inner_zero_right] at hk
    exact zero_ne_one hk
  have hn0 : φ k₀ ≠ 0 := hne.self_of_nhds
  refine ⟨E, fun k => ((‖φ k‖⁻¹ : ℝ) : ℂ) • φ k, hE0, ?_, ?_, hEd, ?_, ?_, ?_⟩
  · simp [hφ0, hψ₀]
  · simp [hφ0, hψ₀]
  · have h1 : DifferentiableAt ℝ (fun k => ‖φ k‖⁻¹) k₀ :=
      (hφd.norm ℂ hn0).inv (norm_ne_zero_iff.2 hn0)
    have hc : DifferentiableAt ℝ (fun k => ((‖φ k‖⁻¹ : ℝ) : ℂ)) k₀ := by
      have h2 := Complex.ofRealCLM.differentiableAt.comp k₀ h1
      simpa [Function.comp_def] using h2
    exact hc.smul hφd
  · filter_upwards [heig] with k hk
    rw [map_smul, hk, smul_comm]
  · filter_upwards [hne] with k hk
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hk)]

/-! ## 4. Lemma `lem:gradient` for the trigonometric Hamiltonian, eigen field in the conclusion -/

variable {N : ℕ}

/-- The trigonometric family is `C¹` (indeed every `boxE` is smooth). -/
theorem Hop_contDiff (d : ℕ) (C : ℤ → ℤ → Ent N) : ContDiff ℝ 1 (Hop d C) :=
  (opL N).contDiff.comp (contDiff_box2 d C)

/-- **Lemma `lem:gradient`** (main.tex line 693) for `H(k) = boxE d C k` with no analytic
hypothesis on the band: if every `H(k)` is Hermitian with spectrum in `[a, a + W]`, and at `k` the
number `E₀` is a simple eigenvalue of `H(k)` with unit eigenvector `ψ₀` and gap `D > 0`
(`IsolatedSimple`), then there are a real `E` and a unit eigenvector field `ψ`, differentiable at
`k`, with `E(k) = E₀`, `ψ(k) = ψ₀`, `Hψ = Eψ` and `‖ψ‖ = 1` near `k`, and for this field
`tr g(k) ≤ d²W²/(2D²)`. Stays on paper: nothing for the eigen field (it is constructed);
Hermiticity and the width condition are still required at every `k`, as in `GradientTrig`; the
"Hence `Λ² ≤ d²/(2r²)`" clause of the lemma is not in this file; the neighbourhood on which the
field is defined is not quantified. -/
theorem lem_gradient_trig_closed (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (k : ℝ × ℝ) (E₀ : ℝ) (ψ₀ : EuclideanSpace ℂ (Fin N)) (D : ℝ) (hD : 0 < D)
    (hψ₀ : ‖ψ₀‖ = 1) (hiso : IsolatedSimple (Hop d C k) E₀ ψ₀ D) :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)), E k = E₀ ∧ ψ k = ψ₀ ∧
      DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧
      (∀ᶠ k' in 𝓝 k, Hop d C k' (ψ k') = (E k' : ℂ) • ψ k') ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) ∧
      trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
        ≤ (d : ℝ) ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  have hherm : ∀ k' : ℝ × ℝ,
      (Hop d C k' : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)).IsSymmetric :=
    fun k' => (Matrix.isSymmetric_toEuclideanLin_iff
      (A := Matrix.of (boxE d C k'.1 k'.2))).2 (hH k'.1 k'.2)
  obtain ⟨E, ψ, hE0, hψk, hψ1, hEd, hψd, heig, hunit⟩ :=
    exists_eigen_field (Hop d C) k (Hop_contDiff d C).contDiffAt (Eventually.of_forall hherm)
      E₀ ψ₀ D hψ₀ hiso
  refine ⟨E, ψ, hE0, hψk, hEd, hψd, heig, hunit, ?_⟩
  have hiso' : IsolatedSimple (Hop d C k) (E k) (ψ k) D := by rw [hE0, hψk]; exact hiso
  exact lem_gradient_trig d C a W hW hH ψ E k D hD hψ1 hiso' hψd hEd heig

/-! ## 5. Non-vacuity: the rotating family -/

theorem Hrot_contDiff : ContDiff ℝ 1 Hrot := by
  have h : Hop 1 Crot = Hrot := funext Hop_rot
  rw [← h]
  exact Hop_contDiff 1 Crot

/-- **Non-vacuity of `exists_eigen_field` and `exists_eigen_field_gauge`**: for the non constant
family `H(k) = cos kₓ σ_z + sin kₓ σ_x` at `k₀ = 0`, `E₀ = 1`, `ψ₀ = e₀`, `D = 2`, all hypotheses
hold together. -/
theorem eigen_field_nonvacuous :
    Hrot 0 ≠ Hrot (Real.pi, 0) ∧ ContDiffAt ℝ 1 Hrot 0 ∧
    (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), (Hrot k : V2 →ₗ[ℂ] V2).IsSymmetric) ∧ ‖e 0‖ = 1 ∧
    IsolatedSimple (Hrot 0) 1 (e 0) 2 := by
  refine ⟨rot_nonvacuous.1, Hrot_contDiff.contDiffAt, Eventually.of_forall Hrot_symm, norm_e 0, ?_⟩
  rw [Hrot_zero]
  exact Z_isolated

/-- The conclusion of `exists_eigen_field` for the rotating family. -/
theorem eigen_field_rot :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧ ‖ψ 0‖ = 1 ∧
      DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψ k) = (E k : ℂ) • ψ k) ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ‖ψ k‖ = 1) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := eigen_field_nonvacuous
  exact exists_eigen_field Hrot 0 h1 h2 1 (e 0) 2 h3 h4

/-- The conclusion of `exists_eigen_field_gauge` for the rotating family. -/
theorem eigen_field_gauge_rot :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧
      DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), Hrot k (ψ k) = (E k : ℂ) • ψ k) ∧
      (∀ᶠ k in 𝓝 (0 : ℝ × ℝ), ⟪e 0, ψ k⟫_ℂ = 1) := by
  obtain ⟨-, h1, h2, h3, h4⟩ := eigen_field_nonvacuous
  exact exists_eigen_field_gauge Hrot 0 h1 h2 1 (e 0) h3 h4.1

/-- **Non-vacuity of `lem_gradient_trig_closed`**: the rotating family as the box polynomial
`Crot` (`d = 1`), `a = −1`, `W = 2`, `k = 0`, `E₀ = 1`, `ψ₀ = e₀`, `D = 2`. -/
theorem trig_closed_nonvacuous :
    Hop 1 Crot 0 ≠ Hop 1 Crot (Real.pi, 0) ∧
    (∀ x y : ℝ, ∀ u : Fin 2 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Crot x y)) u ∧
      gform (Matrix.of (boxE 1 Crot x y)) u ≤ (-1 + 2) * nsq u) ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 Crot x y)).IsHermitian) ∧
    ‖e 0‖ = 1 ∧ IsolatedSimple (Hop 1 Crot 0) 1 (e 0) 2 := by
  obtain ⟨hne, hW, hH, -, -, -, -, -⟩ := trig_nonvacuous
  refine ⟨hne, hW, hH, norm_e 0, ?_⟩
  rw [Hop_rot, Hrot_zero]
  exact Z_isolated

/-- The conclusion of `lem_gradient_trig_closed` for the rotating family: an eigen field exists
and `tr g(0) ≤ 1/2`. -/
theorem trig_closed_rot :
    ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → V2), E 0 = 1 ∧ ψ 0 = e 0 ∧
      DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Crot k' (ψ k') = (E k' : ℂ) • ψ k') ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψ k'‖ = 1) ∧
      trg (ψ 0) (fderiv ℝ ψ 0 (1, 0)) (fderiv ℝ ψ 0 (0, 1))
        ≤ ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hW, hH, h1, hiso⟩ := trig_closed_nonvacuous
  exact lem_gradient_trig_closed 1 Crot (-1) 2 hW hH 0 1 (e 0) 2 two_pos h1 hiso

end

end Qgeo.EigenField

#print axioms Qgeo.EigenField.kernel_trivial
#print axioms Qgeo.EigenField.eigMap_strict
#print axioms Qgeo.EigenField.exists_eigen_field_gauge
#print axioms Qgeo.EigenField.exists_eigen_field
#print axioms Qgeo.EigenField.Hop_contDiff
#print axioms Qgeo.EigenField.lem_gradient_trig_closed
#print axioms Qgeo.EigenField.eigen_field_nonvacuous
#print axioms Qgeo.EigenField.eigen_field_rot
#print axioms Qgeo.EigenField.eigen_field_gauge_rot
#print axioms Qgeo.EigenField.trig_closed_nonvacuous
#print axioms Qgeo.EigenField.trig_closed_rot
