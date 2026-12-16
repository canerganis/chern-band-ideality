import Qgeo.BernsteinMatrix
import Qgeo.GradientFull
import Qgeo.GradientTrig

/-!
# `tr g` does not depend on the eigenvector field: gauge invariance and the projector form

Paper: `qgeo/paper/main.tex`, Section `Quantum geometry` (lines 112 to 121): "`P(k)` is the
eigenprojector of the band, `ψ` a local unit eigenvector, `Q = 1 − P`. Then
`tr g = |Q∂ₓψ|² + |Q∂ᵧψ|²`" (line 115), and Lemma `lem:gradient` (lines 692 to 697).

The Lean statements of the gradient lemma use `BernsteinMatrix.trg ψ ∂ₓψ ∂ᵧψ = ‖Q∂ₓψ‖² + ‖Q∂ᵧψ‖²`,
written with a chosen eigenvector field. A band with `C ≠ 0` has no global smooth eigenvector field,
so this file shows that the value is a property of the projector `P = |ψ⟩⟨ψ|` alone.

## Normalisation

The paper prints the projector form twice, both with the factor `1/2`:
* `qgeo/paper/app_three_band.tex` line 22: `tr g = ½ Σᵢ tr((∂ᵢP)²)`;
* `qgeo/paper/app_rigidity.tex` line 29: `tr g = ½(‖∂ₓP‖² + ‖∂ᵧP‖²)`, Hilbert Schmidt norm.
`trg_eq_trgP` proves `trg = ½ (tr((∂ₓP)²) + tr((∂ᵧP)²))` with factor exactly `1`, as an identity of
complex numbers (so the trace is also shown to be real). No discrepancy with the paper.
(The Hilbert Schmidt form equals the trace form because `∂ᵢP` is Hermitian; that step stays on
paper, the Lean statement is the trace form of `app_three_band.tex` line 22.)

## Results

* `trg_smul_field` (gauge invariance, general phase): if `ψ`, `c` are differentiable at `k`,
  `‖ψ k‖ = 1` and `‖c k‖ = 1` (only at the point `k`), then `c • ψ` has the same `trg` at `k`.
* `trg_phase`: the case `c = exp(iφ)` with a real `φ` differentiable at `k`.
* `trg_same_line`: two unit fields (unit near `k`), differentiable at `k`, spanning the same line
  near `k`, have the same `trg` at `k`.
* `fderiv_proj_apply_self`: `(∂ᵥP)ψ = Q∂ᵥψ` for a unit field (paper `app_rigidity.tex` line 87).
* `trg_eq_trgP` (projector form): `trg = ½ Σᵢ tr((∂ᵢP)²)` with `∂ᵢP = fderiv ℝ P k eᵢ`, for any
  operator field `P` that agrees near `k` with `|ψ⟩⟨ψ|` for a unit field `ψ`.
* `lem_gradient_proj`, `lem_gradient_trig_proj`: Lemma `lem:gradient` (main.tex line 693) with the
  conclusion in terms of `P` only: `½ Σᵢ tr((∂ᵢP)²)` is real and `≤ d²W²/(2D²)`.
* Non-vacuity: `rot_proj_hyps` (all hypotheses of `lem_gradient_proj` together, for the rotating
  family of `GradientFull`), `trig_proj_hyps` (same for `lem_gradient_trig_proj`), `rot_trgP`
  (there `½ Σ tr((∂ᵢP)²) = 1/4 = trg`, not `0 = 0`; it instantiates `trg_eq_trgP`, and
  `fderiv_proj_apply_self` has the same hypotheses),
  `rot_phase_hyps` (covers `trg_phase`, and `trg_smul_field` with `c = exp(i kₓ)`) and
  `rot_line_hyps` (covers `trg_same_line`). Cross-check with main.tex line 124, `tr g = |∇n|²/4`:
  for the rotating family `|∇n|² = 1`, so `1/4`, the value in `rot_trgP`.

## What is needed of `‖ψ‖`
* Gauge invariance under a phase (`trg_smul_field`): `‖ψ k‖ = 1` at the single point `k`.
* Projector form and the same-line statement: `‖ψ k'‖ = 1` for `k'` near `k` (this gives
  `Re⟨ψ, ∂ψ⟩ = 0` at `k`). It is needed (remark, not formalised): `ψ(k) = (1 + kₓ) e₀` is unit at
  `k = 0` only, has `Q∂ψ = 0` there, but `∂ₓ|ψ⟩⟨ψ| = 2|e₀⟩⟨e₀| ≠ 0`.

## Stays on paper
* That an isolated band has a differentiable local unit eigenvector field near each `k` (with
  `P = |ψ⟩⟨ψ|` there). It is a hypothesis of `lem_gradient_proj`, as in the paper's proof.
* The Hilbert Schmidt form of `app_rigidity.tex` line 29 (equal to the trace form since `∂ᵢP` is
  Hermitian).
-/

namespace Qgeo.GaugeFree

open Qgeo.BernsteinMatrix Qgeo.GradientFull Filter Topology InnerProductSpace
open scoped InnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-! ## 1. Pointwise algebra -/

theorem inner_self_one {a : V} (ha : ‖a‖ = 1) : ⟪a, a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, ha]; simp

theorem conj_mul_self_one {c : ℂ} (hc : ‖c‖ = 1) : (starRingEnd ℂ) c * c = 1 := by
  rw [mul_comm, RCLike.mul_conj, hc]; simp

/-- `Q_{cψ}(c w + d ψ) = c Q_ψ w` for `‖ψ‖ = 1`, `|c| = 1`. -/
theorem Qp_phase (a w : V) (c d : ℂ) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) :
    Qp (c • a) (c • w + d • a) = c • Qp a w := by
  have h := conj_mul_self_one hc
  have h1 := inner_self_one ha
  unfold Qp
  rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, h1,
    smul_smul]
  have hcoef : ((starRingEnd ℂ) c * (c * ⟪a, w⟫_ℂ) + (starRingEnd ℂ) c * (d * 1)) * c
      = c * ⟪a, w⟫_ℂ + d := by
    linear_combination (c * ⟪a, w⟫_ℂ + d) * h
  rw [hcoef, add_smul, smul_sub, smul_smul]
  abel

/-- A unimodular factor does not change the rank one projector. -/
theorem rankOne_phase (u : ℂ) (hu : ‖u‖ = 1) (x : V) :
    rankOne ℂ (u • x) (u • x) = rankOne ℂ x x := by
  have h := conj_mul_self_one hu
  ext z
  simp only [rankOne_apply, inner_smul_left, smul_smul]
  congr 1
  linear_combination ⟪x, z⟫_ℂ * h

/-- `tr((|a⟩⟨b| + |b⟩⟨a|)²) = 2‖Q_a b‖²` when `‖a‖ = 1` and `Re⟨a,b⟩ = 0`. -/
theorem trace_sq_rankOne [FiniteDimensional ℂ V] (a b : V) (ha : ‖a‖ = 1)
    (hab : ⟪a, b⟫_ℂ + ⟪b, a⟫_ℂ = 0) :
    LinearMap.trace ℂ V
        ((rankOne ℂ a b + rankOne ℂ b a).comp (rankOne ℂ a b + rankOne ℂ b a) : V →L[ℂ] V)
      = 2 * ((‖Qp a b‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := inner_self_one ha
  have e : ⟪Qp a b, Qp a b⟫_ℂ = ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
    unfold Qp
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h1,
      inner_conj_symm]
    ring
  have hQ : ((‖Qp a b‖ ^ 2 : ℝ) : ℂ) = ⟪b, b⟫_ℂ - ⟪a, b⟫_ℂ * ⟪b, a⟫_ℂ := by
    rw [← e, inner_self_eq_norm_sq_to_K]
    simp
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_add,
    rankOne_comp_rankOne, rankOne_comp_rankOne, rankOne_comp_rankOne, rankOne_comp_rankOne]
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul, map_add, map_smul,
    InnerProductSpace.trace_rankOne, smul_eq_mul]
  rw [hQ]
  linear_combination (⟪a, b⟫_ℂ + ⟪b, a⟫_ℂ) * hab + 2 * ⟪b, b⟫_ℂ * h1

/-! ## 2. The derivative of `P = |ψ⟩⟨ψ|` -/

/-- `(x, y) ↦ |x⟩⟨y|` as a continuous real bilinear map. -/
def rB : V →L[ℝ] V →L[ℝ] (V →L[ℂ] V) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : V => rankOne ℂ x y)
      (fun x x' y => by rw [map_add, ContinuousLinearMap.add_apply])
      (fun c x y => by
        ext z
        simp only [rankOne_apply, ContinuousLinearMap.smul_apply]
        exact smul_comm _ _ _)
      (fun x y y' => map_add _ _ _)
      (fun c x y => by
        ext z
        simp only [rankOne_apply, ContinuousLinearMap.smul_apply]
        rw [RCLike.real_smul_eq_coe_smul (K := ℂ) c y, inner_smul_real_left, smul_assoc]))
    1 (fun x y => by simp)

theorem rB_apply (x y : V) : rB x y = rankOne ℂ x y := rfl

theorem hasFDerivAt_proj {ψ : ℝ × ℝ → V} {ψ' : ℝ × ℝ →L[ℝ] V} {k : ℝ × ℝ}
    (h : HasFDerivAt ψ ψ' k) :
    HasFDerivAt (fun k' => rankOne ℂ (ψ k') (ψ k'))
      ((rB (V := V)).precompR (ℝ × ℝ) (ψ k) ψ' + (rB (V := V)).precompL (ℝ × ℝ) ψ' (ψ k)) k :=
  (rB (V := V)).hasFDerivAt_of_bilinear h h

/-- `∂ᵥ|ψ⟩⟨ψ| = |ψ⟩⟨∂ᵥψ| + |∂ᵥψ⟩⟨ψ|`. -/
theorem fderiv_proj_apply {ψ : ℝ × ℝ → V} {k : ℝ × ℝ} (hψd : DifferentiableAt ℝ ψ k)
    (v : ℝ × ℝ) :
    fderiv ℝ (fun k' => rankOne ℂ (ψ k') (ψ k')) k v
      = rankOne ℂ (ψ k) (fderiv ℝ ψ k v) + rankOne ℂ (fderiv ℝ ψ k v) (ψ k) := by
  rw [(hasFDerivAt_proj hψd.hasFDerivAt).fderiv]
  first
  | rfl
  | simp [rB_apply]

/-- A field of unit vectors near `k`: `⟨ψ, ∂ᵥψ⟩ + ⟨∂ᵥψ, ψ⟩ = 0` at `k`. -/
theorem inner_deriv_add {ψ : ℝ × ℝ → V} {k : ℝ × ℝ} (hψd : DifferentiableAt ℝ ψ k)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) (v : ℝ × ℝ) :
    ⟪ψ k, fderiv ℝ ψ k v⟫_ℂ + ⟪fderiv ℝ ψ k v, ψ k⟫_ℂ = 0 := by
  have h1 := HasFDerivAt.inner ℂ hψd.hasFDerivAt hψd.hasFDerivAt
  have h2 : (fun t => ⟪ψ t, ψ t⟫_ℂ) =ᶠ[𝓝 k] fun _ => (1 : ℂ) :=
    hunit.mono fun k' hk' => by
      show ⟪ψ k', ψ k'⟫_ℂ = 1
      exact inner_self_one hk'
  have h3 : HasFDerivAt (fun t => ⟪ψ t, ψ t⟫_ℂ) (0 : ℝ × ℝ →L[ℝ] ℂ) k :=
    (hasFDerivAt_const (1 : ℂ) k).congr_of_eventuallyEq h2
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℂ => L v) (h1.unique h3)
  simpa using h4

/-- **`(∂ᵥP)ψ = Q∂ᵥψ`** (paper `app_rigidity.tex` line 87, `(∂ᵧP)ψ = Q∂ᵧψ`), for a field of unit
vectors near `k`. -/
theorem fderiv_proj_apply_self {ψ : ℝ × ℝ → V} {k : ℝ × ℝ} (hψd : DifferentiableAt ℝ ψ k)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) (v : ℝ × ℝ) :
    fderiv ℝ (fun k' => rankOne ℂ (ψ k') (ψ k')) k v (ψ k) = Qp (ψ k) (fderiv ℝ ψ k v) := by
  have h1 := inner_self_one hunit.self_of_nhds
  have h2 := inner_deriv_add hψd hunit v
  rw [fderiv_proj_apply hψd v, ContinuousLinearMap.add_apply, rankOne_apply, rankOne_apply, h1,
    one_smul]
  have h3 : ⟪fderiv ℝ ψ k v, ψ k⟫_ℂ = -⟪ψ k, fderiv ℝ ψ k v⟫_ℂ := by linear_combination h2
  unfold Qp
  rw [h3, neg_smul]
  abel

/-! ## 3. Gauge invariance -/

/-- **Gauge invariance of `trg`, general unimodular factor.** If `ψ : ℝ² → V` and `c : ℝ² → ℂ` are
differentiable at `k`, `‖ψ k‖ = 1` and `|c k| = 1`, then `χ = c ψ` has the same `trg` at `k`.
Only the values at the point `k` are constrained. Paper: main.tex line 115 ("`ψ` a local unit
eigenvector"); the paper does not state this, it is what makes line 115 well defined. -/
theorem trg_smul_field (ψ : ℝ × ℝ → V) (c : ℝ × ℝ → ℂ) (k : ℝ × ℝ)
    (hψd : DifferentiableAt ℝ ψ k) (hcd : DifferentiableAt ℝ c k) (hψ1 : ‖ψ k‖ = 1)
    (hc1 : ‖c k‖ = 1) :
    trg (c k • ψ k) (fderiv ℝ (fun k' => c k' • ψ k') k (1, 0))
        (fderiv ℝ (fun k' => c k' • ψ k') k (0, 1))
      = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) := by
  have hD : ∀ v : ℝ × ℝ, fderiv ℝ (fun k' => c k' • ψ k') k v
      = c k • fderiv ℝ ψ k v + fderiv ℝ c k v • ψ k := by
    intro v
    have h := hcd.hasFDerivAt.smul hψd.hasFDerivAt
    rw [show (fun k' => c k' • ψ k') = c • ψ from rfl, h.fderiv]
    first
    | rfl
    | simp
  unfold trg
  rw [hD, hD, Qp_phase _ _ _ _ hψ1 hc1, Qp_phase _ _ _ _ hψ1 hc1, norm_smul, norm_smul, hc1,
    one_mul, one_mul]

/-- **Gauge invariance under a real phase** `ψ ↦ e^{iφ}ψ`, `φ` differentiable at `k`,
`‖ψ k‖ = 1`. -/
theorem trg_phase (ψ : ℝ × ℝ → V) (φ : ℝ × ℝ → ℝ) (k : ℝ × ℝ)
    (hψd : DifferentiableAt ℝ ψ k) (hφd : DifferentiableAt ℝ φ k) (hψ1 : ‖ψ k‖ = 1) :
    trg (Complex.exp ((φ k : ℂ) * Complex.I) • ψ k)
        (fderiv ℝ (fun k' => Complex.exp ((φ k' : ℂ) * Complex.I) • ψ k') k (1, 0))
        (fderiv ℝ (fun k' => Complex.exp ((φ k' : ℂ) * Complex.I) • ψ k') k (0, 1))
      = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) := by
  have hc : DifferentiableAt ℝ (fun k' => Complex.exp ((φ k' : ℂ) * Complex.I)) k := by
    have := ((Complex.ofRealCLM.differentiableAt.comp k hφd).mul_const Complex.I).cexp
    exact this
  exact trg_smul_field ψ (fun k' => Complex.exp ((φ k' : ℂ) * Complex.I)) k hψd hc hψ1
    (Complex.norm_exp_ofReal_mul_I _)

/-- **Two unit fields spanning the same line near `k` give the same `trg` at `k`.** Both fields are
unit near `k` and differentiable at `k`; near `k`, `χ k' = u ψ k'` for some `u ∈ ℂ` (no regularity
of `u` is assumed). -/
theorem trg_same_line (ψ χ : ℝ × ℝ → V) (k : ℝ × ℝ)
    (hψd : DifferentiableAt ℝ ψ k) (hχd : DifferentiableAt ℝ χ k)
    (hψu : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) (hχu : ∀ᶠ k' in 𝓝 k, ‖χ k'‖ = 1)
    (hline : ∀ᶠ k' in 𝓝 k, ∃ u : ℂ, χ k' = u • ψ k') :
    trg (χ k) (fderiv ℝ χ k (1, 0)) (fderiv ℝ χ k (0, 1))
      = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) := by
  have unorm : ∀ (u : ℂ) (x y : V), ‖x‖ = 1 → ‖y‖ = 1 → y = u • x → ‖u‖ = 1 := by
    intro u x y hx hy hyx
    rw [hyx, norm_smul, hx, mul_one] at hy
    exact hy
  have hP : (fun k' => rankOne ℂ (χ k') (χ k')) =ᶠ[𝓝 k] fun k' => rankOne ℂ (ψ k') (ψ k') :=
    (hline.and (hψu.and hχu)).mono fun k' ⟨⟨u, hu⟩, h1, h2⟩ => by
      show rankOne ℂ (χ k') (χ k') = rankOne ℂ (ψ k') (ψ k')
      rw [hu]
      exact rankOne_phase u (unorm u _ _ h1 h2 hu) (ψ k')
  have hd := hP.fderiv_eq (𝕜 := ℝ)
  obtain ⟨u0, hu0⟩ := hline.self_of_nhds
  have hu0n : ‖u0‖ = 1 := unorm u0 _ _ hψu.self_of_nhds hχu.self_of_nhds hu0
  have key : ∀ v : ℝ × ℝ, ‖Qp (χ k) (fderiv ℝ χ k v)‖ = ‖Qp (ψ k) (fderiv ℝ ψ k v)‖ := by
    intro v
    rw [← fderiv_proj_apply_self hχd hχu v, ← fderiv_proj_apply_self hψd hψu v, hd, hu0,
      ContinuousLinearMap.map_smul, norm_smul, hu0n, one_mul]
  unfold trg
  rw [key, key]

/-! ## 4. The projector form -/

/-- `½ (tr((∂ₓP)²) + tr((∂ᵧP)²))` for an operator field `P`, derivative `fderiv`. This is the
paper's `tr g` written with `P` (`app_three_band.tex` line 22). -/
def trgP (P : ℝ × ℝ → V →L[ℂ] V) (k : ℝ × ℝ) : ℂ :=
  (LinearMap.trace ℂ V ((fderiv ℝ P k (1, 0)).comp (fderiv ℝ P k (1, 0)) : V →L[ℂ] V)
    + LinearMap.trace ℂ V ((fderiv ℝ P k (0, 1)).comp (fderiv ℝ P k (0, 1)) : V →L[ℂ] V)) / 2

/-- **Projector form, factor 1.** If `P` agrees near `k` with `|ψ⟩⟨ψ|` for a field `ψ` of unit
vectors near `k`, differentiable at `k`, then
`trg ψ ∂ₓψ ∂ᵧψ = ½ (tr((∂ₓP)²) + tr((∂ᵧP)²))` (an identity in `ℂ`). Paper: main.tex line 115 equals
`app_three_band.tex` line 22, with the same normalisation. -/
theorem trg_eq_trgP [FiniteDimensional ℂ V] (ψ : ℝ × ℝ → V) (P : ℝ × ℝ → V →L[ℂ] V)
    (k : ℝ × ℝ) (hψd : DifferentiableAt ℝ ψ k) (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hP : ∀ᶠ k' in 𝓝 k, P k' = rankOne ℂ (ψ k') (ψ k')) :
    ((trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) : ℝ) : ℂ) = trgP P k := by
  have hPd : fderiv ℝ P k = fderiv ℝ (fun k' => rankOne ℂ (ψ k') (ψ k')) k :=
    Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hP
  have ha := hunit.self_of_nhds
  unfold trgP
  rw [hPd, fderiv_proj_apply hψd, fderiv_proj_apply hψd,
    trace_sq_rankOne _ _ ha (inner_deriv_add hψd hunit _),
    trace_sq_rankOne _ _ ha (inner_deriv_add hψd hunit _)]
  unfold trg
  push_cast
  ring

/-- The briefed form of (2): with `P k' = |ψ k'⟩⟨ψ k'|` exactly. -/
theorem trg_eq_trgP_rankOne [FiniteDimensional ℂ V] (ψ : ℝ × ℝ → V) (k : ℝ × ℝ)
    (hψd : DifferentiableAt ℝ ψ k) (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) :
    ((trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) : ℝ) : ℂ)
      = trgP (fun k' => rankOne ℂ (ψ k') (ψ k')) k :=
  trg_eq_trgP ψ _ k hψd hunit (Eventually.of_forall fun _ => rfl)

/-! ## 5. Lemma `lem:gradient` for the projector -/

/-- **Lemma `lem:gradient` (main.tex line 693) in terms of the projector.** Hypotheses as in
`GradientFull.lem_gradient_family`, except that `ψ` is a unit vector near `k` (not only at `k`), and
`P` is any operator field equal to `|ψ⟩⟨ψ|` near `k`. Conclusion in terms of `P` only:
`½ Σᵢ tr((∂ᵢP)²)` is real and at most `d²W²/(2D²)`. -/
theorem lem_gradient_proj [FiniteDimensional ℂ V] (H : ℝ × ℝ → V →L[ℂ] V) (ψ : ℝ × ℝ → V)
    (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hherm : (H k : V →ₗ[ℂ] V).IsSymmetric) (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hiso : IsolatedSimple (H k) (E k) (ψ k) D)
    (hHd : DifferentiableAt ℝ H k) (hψd : DifferentiableAt ℝ ψ k)
    (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, H k' (ψ k') = (E k' : ℂ) • ψ k')
    (d W : ℝ) (hBx : ‖fderiv ℝ H k (1, 0)‖ ≤ d * W / 2)
    (hBy : ‖fderiv ℝ H k (0, 1)‖ ≤ d * W / 2)
    (P : ℝ × ℝ → V →L[ℂ] V) (hP : ∀ᶠ k' in 𝓝 k, P k' = rankOne ℂ (ψ k') (ψ k')) :
    (trgP P k).im = 0 ∧ (trgP P k).re ≤ d ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  rw [← trg_eq_trgP ψ P k hψd hunit hP, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, lem_gradient_family H ψ E k D hD hherm hunit.self_of_nhds hiso hHd hψd hEd heig d W
    hBx hBy⟩

/-- **Lemma `lem:gradient` for a trigonometric Hamiltonian, projector form**: the conclusion of
`GradientTrig.lem_gradient_trig` (no analytic hypothesis on `H`) for `½ Σᵢ tr((∂ᵢP)²)`. -/
theorem lem_gradient_trig_proj {N : ℕ} (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hiso : IsolatedSimple (GradientTrig.Hop d C k) (E k) (ψ k) D)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, GradientTrig.Hop d C k' (ψ k') = (E k' : ℂ) • ψ k')
    (P : ℝ × ℝ → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N))
    (hP : ∀ᶠ k' in 𝓝 k, P k' = rankOne ℂ (ψ k') (ψ k')) :
    (trgP P k).im = 0 ∧ (trgP P k).re ≤ (d : ℝ) ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  rw [← trg_eq_trgP ψ P k hψd hunit hP, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, GradientTrig.lem_gradient_trig d C a W hW hH ψ E k D hD hunit.self_of_nhds hiso hψd
    hEd heig⟩

/-! ## 6. Non-vacuity: the rotating family of `GradientFull` -/

theorem ψrot_norm (k : ℝ × ℝ) : ‖ψrot k‖ = 1 := by
  have h := parseval (ψrot k)
  have h0 : ⟪e 0, ψrot k⟫_ℂ = ((Real.cos (k.1 / 2) : ℝ) : ℂ) := by
    simp [ψrot, inner_add_right]
  have h1 : ⟪e 1, ψrot k⟫_ℂ = ((Real.sin (k.1 / 2) : ℝ) : ℂ) := by
    simp [ψrot, inner_add_right]
  have h2 : ‖ψrot k‖ ^ 2 = 1 := by
    rw [h, h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq _
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h2, one_pow])

/-- The projector field of the rotating family. -/
def Prot (k : ℝ × ℝ) : V2 →L[ℂ] V2 := rankOne ℂ (ψrot k) (ψrot k)

/-- **All hypotheses of `lem_gradient_proj` hold together** for `H = Hrot`, `ψ = ψrot`,
`E = 1`, `P = Prot`, `k = 0`, `D = 2`, `d = 1`, `W = 2`. -/
theorem rot_proj_hyps :
    (Hrot 0 : V2 →ₗ[ℂ] V2).IsSymmetric ∧ (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψrot k'‖ = 1) ∧
    IsolatedSimple (Hrot 0) (Erot 0) (ψrot 0) 2 ∧
    DifferentiableAt ℝ Hrot 0 ∧ DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hrot k' (ψrot k') = (Erot k' : ℂ) • ψrot k') ∧
    ‖fderiv ℝ Hrot 0 (1, 0)‖ ≤ 1 * 2 / 2 ∧ ‖fderiv ℝ Hrot 0 (0, 1)‖ ≤ 1 * 2 / 2 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Prot k' = rankOne ℂ (ψrot k') (ψrot k')) := by
  obtain ⟨-, h1, -, h3, h4, h5, h6, h7, h8, h9⟩ := rot_nonvacuous
  exact ⟨h1, Eventually.of_forall ψrot_norm, h3, h4, h5, h6, h7, h8, h9,
    Eventually.of_forall fun _ => rfl⟩

/-- The conclusion of `lem_gradient_proj` for the rotating family. -/
theorem rot_proj_bound :
    (trgP Prot 0).im = 0 ∧ (trgP Prot 0).re ≤ (1 : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := rot_proj_hyps
  exact lem_gradient_proj Hrot ψrot Erot 0 2 two_pos h1 h2 h3 h4 h5 h6 h7 1 2 h8 h9 Prot h10

/-- **All hypotheses of `lem_gradient_trig_proj` hold together** for the trigonometric rotating
model of `GradientTrig` (`d = 1`, `C = Crot`, `a = -1`, `W = 2`, `ψ = ψrot`, `E = 1`, `k = 0`,
`D = 2`, `P = Prot`). -/
theorem trig_proj_hyps :
    (∀ x y : ℝ, ∀ u : Fin 2 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 GradientTrig.Crot x y)) u ∧
      gform (Matrix.of (boxE 1 GradientTrig.Crot x y)) u ≤ (-1 + 2) * nsq u) ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 GradientTrig.Crot x y)).IsHermitian) ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψrot k'‖ = 1) ∧
    IsolatedSimple (GradientTrig.Hop 1 GradientTrig.Crot 0) (Erot 0) (ψrot 0) 2 ∧
    DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ),
      GradientTrig.Hop 1 GradientTrig.Crot k' (ψrot k') = (Erot k' : ℂ) • ψrot k') ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Prot k' = rankOne ℂ (ψrot k') (ψrot k')) := by
  obtain ⟨-, h1, h2, -, h4, h5, h6, h7⟩ := GradientTrig.trig_nonvacuous
  exact ⟨h1, h2, Eventually.of_forall ψrot_norm, h4, h5, h6, h7,
    Eventually.of_forall fun _ => rfl⟩

/-- The conclusion of `lem_gradient_trig_proj` for that model. -/
theorem trig_proj_bound :
    (trgP Prot 0).im = 0 ∧ (trgP Prot 0).re ≤ ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := trig_proj_hyps
  exact lem_gradient_trig_proj 1 GradientTrig.Crot (-1) 2 h1 h2 ψrot Erot 0 2 two_pos h3 h4 h5 h6
    h7 Prot h8

theorem fderiv_ψrot_y : fderiv ℝ ψrot 0 (0, 1) = 0 := by
  rw [(ψrot_hasFDerivAt 0).fderiv]
  simp

/-- **The value is not trivial**: for the rotating family at `k = 0`,
`trg = ½ Σᵢ tr((∂ᵢP)²) = 1/4` (`∂ₓψ = e₁/2`, `∂ᵧψ = 0`). -/
theorem rot_trgP : trgP Prot 0 = 1 / 4 ∧
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) = 1 / 4 := by
  have ht : trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) = 1 / 4 := by
    unfold trg
    rw [fderiv_ψrot_x, fderiv_ψrot_y, ψrot_zero]
    have hq : Qp (e 0) (((1 / 2 : ℝ) : ℂ) • e 1) = ((1 / 2 : ℝ) : ℂ) • e 1 := by
      unfold Qp
      simp
    have hz : Qp (e 0) (0 : V2) = 0 := by
      unfold Qp
      simp
    rw [hq, hz, norm_smul, norm_e, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  refine ⟨?_, ht⟩
  have h := trg_eq_trgP ψrot Prot 0 (ψrot_hasFDerivAt 0).differentiableAt
    (Eventually.of_forall ψrot_norm) (Eventually.of_forall fun _ => rfl)
  rw [← h, ht]
  push_cast
  ring

/-- **Hypotheses of `trg_phase` hold together** for `ψ = ψrot`, `φ(k) = kₓ`, `k = 0`. -/
theorem rot_phase_hyps :
    DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ (fun k : ℝ × ℝ => k.1) 0 ∧ ‖ψrot 0‖ = 1 :=
  ⟨(ψrot_hasFDerivAt 0).differentiableAt, differentiableAt_fst, ψrot_norm 0⟩

/-- **Hypotheses of `trg_same_line` hold together** for `ψ = ψrot` and `χ = e^{ikₓ}ψrot`, `k = 0`. -/
theorem rot_line_hyps :
    let χ : ℝ × ℝ → V2 := fun k => Complex.exp ((k.1 : ℂ) * Complex.I) • ψrot k
    DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ χ 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψrot k'‖ = 1) ∧ (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖χ k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ∃ u : ℂ, χ k' = u • ψrot k') := by
  intro χ
  have hc : DifferentiableAt ℝ (fun k : ℝ × ℝ => Complex.exp ((k.1 : ℂ) * Complex.I)) 0 := by
    have := ((Complex.ofRealCLM.differentiableAt.comp (0 : ℝ × ℝ)
      differentiableAt_fst).mul_const Complex.I).cexp
    exact this
  refine ⟨(ψrot_hasFDerivAt 0).differentiableAt, hc.smul (ψrot_hasFDerivAt 0).differentiableAt,
    Eventually.of_forall ψrot_norm, Eventually.of_forall fun k => ?_,
    Eventually.of_forall fun k => ⟨_, rfl⟩⟩
  show ‖Complex.exp ((k.1 : ℂ) * Complex.I) • ψrot k‖ = 1
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, ψrot_norm, one_mul]

end

end Qgeo.GaugeFree

#print axioms Qgeo.GaugeFree.trg_smul_field
#print axioms Qgeo.GaugeFree.trg_phase
#print axioms Qgeo.GaugeFree.trg_same_line
#print axioms Qgeo.GaugeFree.fderiv_proj_apply_self
#print axioms Qgeo.GaugeFree.trg_eq_trgP
#print axioms Qgeo.GaugeFree.trg_eq_trgP_rankOne
#print axioms Qgeo.GaugeFree.lem_gradient_proj
#print axioms Qgeo.GaugeFree.lem_gradient_trig_proj
#print axioms Qgeo.GaugeFree.rot_proj_hyps
#print axioms Qgeo.GaugeFree.rot_proj_bound
#print axioms Qgeo.GaugeFree.trig_proj_hyps
#print axioms Qgeo.GaugeFree.trig_proj_bound
#print axioms Qgeo.GaugeFree.rot_trgP
#print axioms Qgeo.GaugeFree.rot_phase_hyps
#print axioms Qgeo.GaugeFree.rot_line_hyps
