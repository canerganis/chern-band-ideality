import Qgeo.TwoBand
import Qgeo.GaugeFree
import Qgeo.Densities

/-!
# Two bands: `tr g = |∇n|²/4` for the projector `P = (1 + n·σ)/2`

Paper: `qgeo/paper/main.tex`, Section "Two bands" (lines 123 to 125): "For `N = 2` write
`H = h₀ 1 + h·σ` ... and `n = h/|h|`. Then `tr g = |∇n|²/4`, so `T = (1/8π)∫|∇n|² − 1`".
The gradient lemma is stated for `BernsteinMatrix.trg` (eigenvector form, main.tex line 115) and,
in `GaugeFree`, for `trgP P = ½ Σᵢ tr((∂ᵢP)²)` (projector form, `app_three_band.tex` line 22).
This file connects those to the `|∇n|²/4` of the two band theorems.

## Conventions
* `n : ℝ × ℝ → Fin 3 → ℝ` (indices `0, 1, 2` = `x, y, z`, as in `Qgeo.TwoBand`).
* `dn n k v i = fderiv ℝ (fun k' => n k' i) k v` (Mathlib `fderiv`; equals `fderiv ℝ n k v i`
  when `n` is differentiable, `dn_eq`), `gradSq n k = |∂ₓn|² + |∂ᵧn|²` (Euclidean in `ℝ³`).
* `Pn n k` is the operator on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`) of the matrix `(1 + n(k)·σ)/2`,
  via Mathlib's `Matrix.toEuclideanCLM`.

## Results
1. `trgP_Pn`: for `n` differentiable at `k`, `trgP (Pn n) k = |∇n|²/4`. No unit length is needed
   for this identity (the briefed form with `|n| = 1` is `trgP_Pn_sphere`); lower band
   (`−n`): `trgP_Pn_neg`.
2. `trg_eq_gradSq`: for any unit eigenvector field `ψ` (unit near `k`, differentiable at `k`)
   with `|ψ⟩⟨ψ| = (1 + n·σ)/2` near `k`, `trg ψ ∂ₓψ ∂ᵧψ = |∇n|²/4` (through
   `GaugeFree.trg_eq_trgP`).
3. `Pn_nOf`, `Pn_nOf_spec`, `trg_upper`, `trg_lower`: for `h` differentiable with `h k ≠ 0`,
   `n = h/|h|` is differentiable at `k`, `Pn n = TwoBand.Pplus h` (the eigenprojector of
   `h₀ + h·σ` for `h₀ + |h|`, `TwoBand.Pplus_spec`), `Pn (−n) = TwoBand.Pminus h`, and any unit
   eigenvector field of either band has `tr g = |∇n|²/4`.
4. `gradSq_eq_densities`: when `n` is the inverse stereographic image of `w` (as in
   `Qgeo.Densities`), `gradSq n = Densities.gradSq w`, so the value plugs into
   `Densities.trg_psi2` (`tr g = gradSq/4` there as well).

## Non-vacuity and the factor `1/4`
`nrot k = (sin kₓ, 0, cos kₓ)`: `gradSq nrot 0 = 1`, `trgP (Pn nrot) 0 = 1/4`, and
`Pn nrot = GaugeFree.Prot = |ψrot⟩⟨ψrot|` (the rotating family of `GradientFull`), so
`trg_eq_gradSq` gives `tr g = 1/4`, which agrees with the value `1/4` computed directly from the
eigenvector in `GaugeFree.rot_trgP`. No discrepancy with main.tex line 124.

## Stays on paper
* That the eigenvector fields of a band span the range of `(1 ± n·σ)/2` (the hypothesis
  `|ψ⟩⟨ψ| = P` is the paper's definition of `P` at line 113; `TwoBand.Pplus_spec` shows that `P`
  is the eigenprojector, but the rank one statement for an arbitrary eigenvector is not
  formalised here).
* Integration: `T = (1/8π)∫|∇n|² − 1` is the integral of the pointwise identity.
-/

namespace Qgeo.TwoBandMetric

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GaugeFree Filter Topology InnerProductSpace
open scoped InnerProductSpace

noncomputable section

/-- The operator on `ℂ²` of a `2 × 2` complex matrix. -/
local notation "𝒪" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-! ## 0. Matrices as operators -/

theorem op_rsmul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) : 𝒪 (r • M) = r • 𝒪 M := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r M]
  first
  | rw [map_smul]
  | rw [StarAlgEquiv.map_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := V2 →L[ℂ] V2) r (𝒪 M)).symm

theorem trace_op (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ V2 (𝒪 M : V2 →ₗ[ℂ] V2) = M.trace := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis,
    LinearMap.toMatrix_toLin]

theorem op_e (M : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    𝒪 M (e i) = M 0 i • e 0 + M 1 i • e 1 := by
  have h := Matrix.toLin_self (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis M i
  rw [Fin.sum_univ_two] at h
  simp only [OrthonormalBasis.coe_toBasis] at h
  calc 𝒪 M (e i) = (𝒪 M : V2 →ₗ[ℂ] V2) (e i) := rfl
    _ = Matrix.toEuclideanLin M (e i) := by rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    _ = Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis M (EuclideanSpace.basisFun (Fin 2) ℂ i) := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl
    _ = M 0 i • e 0 + M 1 i • e 1 := h

theorem V2_ext {u v : V2} (h0 : ⟪e 0, u⟫_ℂ = ⟪e 0, v⟫_ℂ) (h1 : ⟪e 1, u⟫_ℂ = ⟪e 1, v⟫_ℂ) :
    u = v := by
  calc u = ⟪e 0, u⟫_ℂ • e 0 + ⟪e 1, u⟫_ℂ • e 1 := decomp u
    _ = ⟪e 0, v⟫_ℂ • e 0 + ⟪e 1, v⟫_ℂ • e 1 := by rw [h0, h1]
    _ = v := (decomp v).symm

/-! ## 1. Definitions -/

/-- `|a|² = a₀² + a₁² + a₂²` for `a ∈ ℝ³`. -/
def nsq3 (a : Fin 3 → ℝ) : ℝ := a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2

/-- `∂ᵥ n` at `k`, componentwise Mathlib `fderiv`. -/
def dn (n : ℝ × ℝ → Fin 3 → ℝ) (k v : ℝ × ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ (fun k' => n k' i) k v

/-- `|∇n|² = |∂ₓn|² + |∂ᵧn|²` (main.tex line 124). -/
def gradSq (n : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : ℝ :=
  nsq3 (dn n k (1, 0)) + nsq3 (dn n k (0, 1))

/-- `P = (1 + n·σ)/2` as an operator on `ℂ²` (main.tex lines 113 and 124). -/
def Pn (n : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : V2 →L[ℂ] V2 :=
  𝒪 ((1 / 2 : ℝ) • (1 + TwoBand.hdot (n k)))

theorem dn_eq {n : ℝ × ℝ → Fin 3 → ℝ} {k : ℝ × ℝ} (hn : DifferentiableAt ℝ n k) (v : ℝ × ℝ) :
    dn n k v = fderiv ℝ n k v := by
  funext i
  have h2 : HasFDerivAt (fun k' => n k' i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ n k)) k := by
    first
    | exact hasFDerivAt_pi.1 hn.hasFDerivAt i
    | exact (hasFDerivAt_apply i (n k)).comp k hn.hasFDerivAt
  simp only [dn]
  rw [h2.fderiv]
  rfl

/-! ## 2. The derivative of `P` and the trace -/

theorem fderiv_Pn {n : ℝ × ℝ → Fin 3 → ℝ} {k : ℝ × ℝ} (hn : DifferentiableAt ℝ n k)
    (v : ℝ × ℝ) :
    fderiv ℝ (Pn n) k v = 𝒪 ((1 / 2 : ℝ) • TwoBand.hdot (dn n k v)) := by
  have hc : ∀ i, HasFDerivAt (fun k' => n k' i) (fderiv ℝ (fun k' => n k' i) k) k :=
    fun i => (differentiableAt_pi.1 hn i).hasFDerivAt
  have hD := ((hasFDerivAt_const (1 : V2 →L[ℂ] V2) k).add
    ((((hc 0).smul_const (𝒪 TwoBand.pauliX)).add ((hc 1).smul_const (𝒪 TwoBand.pauliY))).add
      ((hc 2).smul_const (𝒪 TwoBand.pauliZ)))).const_smul (1 / 2 : ℝ)
  have hP : Pn n = fun k' => (1 / 2 : ℝ) • ((1 : V2 →L[ℂ] V2) +
      ((n k' 0 • 𝒪 TwoBand.pauliX + n k' 1 • 𝒪 TwoBand.pauliY) + n k' 2 • 𝒪 TwoBand.pauliZ)) := by
    funext k'
    simp only [Pn, TwoBand.hdot, map_add, map_one, op_rsmul]
  have hD2 := hD.congr_of_eventuallyEq (f₁ := Pn n) (Eventually.of_forall fun k' => by rw [hP]; rfl)
  rw [hD2.fderiv]
  simp only [dn, TwoBand.hdot, map_add, op_rsmul, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, zero_add]

/-- `tr(((a·σ)/2)²) = |a|²/2`. -/
theorem trace_sq (a : Fin 3 → ℝ) :
    LinearMap.trace ℂ V2 (((𝒪 ((1 / 2 : ℝ) • TwoBand.hdot a)).comp
      (𝒪 ((1 / 2 : ℝ) • TwoBand.hdot a)) : V2 →L[ℂ] V2) : V2 →ₗ[ℂ] V2)
      = ((nsq3 a / 2 : ℝ) : ℂ) := by
  rw [← ContinuousLinearMap.mul_def, ← map_mul, trace_op, Matrix.smul_mul, Matrix.mul_smul,
    TwoBand.hdot_mul_self, TwoBand.hnorm_sq]
  simp [Matrix.trace_smul, Matrix.trace_one, nsq3]
  push_cast
  ring

/-- **(1) Projector form for two bands.** For `n : ℝ² → ℝ³` differentiable at `k` and
`P = (1 + n·σ)/2`: `½ Σᵢ tr((∂ᵢP)²) = (|∂ₓn|² + |∂ᵧn|²)/4`. Paper: main.tex line 124
(`tr g = |∇n|²/4`), with `tr g` in the projector form of `app_three_band.tex` line 22. The
identity is algebraic in `∂n` and needs no `|n| = 1`. -/
theorem trgP_Pn {n : ℝ × ℝ → Fin 3 → ℝ} {k : ℝ × ℝ} (hn : DifferentiableAt ℝ n k) :
    trgP (Pn n) k = ((gradSq n k / 4 : ℝ) : ℂ) := by
  unfold trgP
  rw [fderiv_Pn hn, fderiv_Pn hn, trace_sq, trace_sq]
  unfold gradSq
  push_cast
  ring

/-- The briefed form of (1): `n` with values on the unit sphere. -/
theorem trgP_Pn_sphere (n : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (hn : DifferentiableAt ℝ n k)
    (_hsph : ∀ k', nsq3 (n k') = 1) :
    trgP (Pn n) k = ((gradSq n k / 4 : ℝ) : ℂ) :=
  trgP_Pn hn

theorem gradSq_neg (n : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) :
    gradSq (fun k' => -(n k')) k = gradSq n k := by
  simp only [gradSq, nsq3, dn, Pi.neg_apply, fderiv_fun_neg, neg_apply,
    neg_sq]

/-- (1) for the lower band, `P = (1 − n·σ)/2`. -/
theorem trgP_Pn_neg {n : ℝ × ℝ → Fin 3 → ℝ} {k : ℝ × ℝ} (hn : DifferentiableAt ℝ n k) :
    trgP (Pn fun k' => -(n k')) k = ((gradSq n k / 4 : ℝ) : ℂ) := by
  rw [trgP_Pn (n := fun k' => -(n k')) hn.neg, gradSq_neg]

/-- For `|n(k)| = 1`, `Pn n k` is `TwoBand.Pplus (n k)`, an orthogonal projector
(`TwoBand.Pplus_spec`). -/
theorem Pn_eq_Pplus (n : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (h1 : nsq3 (n k) = 1) :
    Pn n k = 𝒪 (TwoBand.Pplus (n k)) := by
  have hn : TwoBand.hnorm (n k) = 1 := by
    unfold TwoBand.hnorm
    rw [show n k 0 ^ 2 + n k 1 ^ 2 + n k 2 ^ 2 = 1 from h1, Real.sqrt_one]
  unfold Pn TwoBand.Pplus
  rw [hn, inv_one, one_smul]

/-! ## 3. Eigenvector form -/

/-- **(2) `tr g = |∇n|²/4` for any local unit eigenvector field.** If `ψ` is a field of unit
vectors near `k`, differentiable at `k`, with `|ψ⟩⟨ψ| = (1 + n·σ)/2` near `k` (main.tex line 113:
`P` the eigenprojector, `ψ` a local unit eigenvector), and `n` is differentiable at `k`, then
`trg ψ ∂ₓψ ∂ᵧψ = |∇n|²/4` (main.tex line 124; `trg` is `‖Q∂ₓψ‖² + ‖Q∂ᵧψ‖²`, line 115). -/
theorem trg_eq_gradSq (n : ℝ × ℝ → Fin 3 → ℝ) (ψ : ℝ × ℝ → V2) (k : ℝ × ℝ)
    (hn : DifferentiableAt ℝ n k) (hψd : DifferentiableAt ℝ ψ k)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hP : ∀ᶠ k' in 𝓝 k, Pn n k' = rankOne ℂ (ψ k') (ψ k')) :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) = gradSq n k / 4 := by
  have h := trg_eq_trgP ψ (Pn n) k hψd hunit hP
  rw [trgP_Pn hn] at h
  exact_mod_cast h

/-! ## 4. The link to `H = h₀ + h·σ` -/

/-- `n = h/|h|`. -/
def nOf (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Fin 3 → ℝ := fun i => h k i / TwoBand.hnorm (h k)

/-- `−n = −h/|h|`. -/
def nOfm (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Fin 3 → ℝ := -(nOf h k)

theorem nOf_diff (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (hd : DifferentiableAt ℝ h k)
    (hk : h k ≠ 0) : DifferentiableAt ℝ (nOf h) k := by
  have hc : ∀ i, DifferentiableAt ℝ (fun k' => h k' i) k := fun i => differentiableAt_pi.1 hd i
  have hpos := TwoBand.hnorm_pos hk
  have hx : 0 < h k 0 ^ 2 + h k 1 ^ 2 + h k 2 ^ 2 := by
    have h' := hpos
    unfold TwoBand.hnorm at h'
    exact Real.sqrt_pos.1 h'
  have hs : DifferentiableAt ℝ (fun k' => TwoBand.hnorm (h k')) k := by
    unfold TwoBand.hnorm
    exact (((hc 0).pow 2).add ((hc 1).pow 2) |>.add ((hc 2).pow 2)).sqrt hx.ne'
  refine differentiableAt_pi.2 fun i => ?_
  have hq : DifferentiableAt ℝ (fun k' => h k' i * (TwoBand.hnorm (h k'))⁻¹) k :=
    (hc i).mul (hs.inv hpos.ne')
  simpa only [nOf, div_eq_mul_inv] using hq

theorem nOfm_diff (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (hd : DifferentiableAt ℝ h k)
    (hk : h k ≠ 0) : DifferentiableAt ℝ (nOfm h) k :=
  (nOf_diff h k hd hk).neg

theorem hdot_neg (v : Fin 3 → ℝ) : TwoBand.hdot (-v) = -TwoBand.hdot v := by
  simp only [TwoBand.hdot, Pi.neg_apply, neg_smul]
  abel

/-- `(1 + n·σ)/2` with `n = h/|h|` is `TwoBand.Pplus h` (main.tex lines 113, 124). -/
theorem Pn_nOf (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) : Pn (nOf h) k = 𝒪 (TwoBand.Pplus (h k)) := by
  unfold Pn nOf TwoBand.Pplus
  rw [TwoBand.hdot_n]

/-- `(1 − n·σ)/2` with `n = h/|h|` is `TwoBand.Pminus h`. -/
theorem Pn_nOfm (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) :
    Pn (nOfm h) k = 𝒪 (TwoBand.Pminus (h k)) := by
  unfold Pn nOfm nOf TwoBand.Pminus
  rw [hdot_neg, TwoBand.hdot_n, sub_eq_add_neg]

/-- **(3) `P` is the upper eigenprojector of `H = h₀ + h·σ`.** For `h(k) ≠ 0` and `n = h/|h|`:
`(1 + n·σ)/2` is `TwoBand.Pplus (h k)`, an idempotent, and `H P = (h₀ + |h|) P` with
`h₀ + |h|` in the spectrum of `H` (main.tex lines 113, 124, 256; `TwoBand.Pplus_spec`). -/
theorem Pn_nOf_spec (h₀ : ℝ) (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (hk : h k ≠ 0) :
    Pn (nOf h) k = 𝒪 (TwoBand.Pplus (h k)) ∧
    (Pn (nOf h) k).comp (Pn (nOf h) k) = Pn (nOf h) k ∧
    (𝒪 (TwoBand.H h₀ (h k))).comp (Pn (nOf h) k)
      = 𝒪 ((h₀ + TwoBand.hnorm (h k)) • TwoBand.Pplus (h k)) ∧
    ((h₀ + TwoBand.hnorm (h k) : ℝ) : ℂ) ∈ spectrum ℂ (TwoBand.H h₀ (h k)) := by
  refine ⟨Pn_nOf h k, ?_, ?_, ?_⟩
  · rw [Pn_nOf, ← ContinuousLinearMap.mul_def, ← map_mul, (TwoBand.Pplus_spec 0 hk).1]
  · rw [Pn_nOf, ← ContinuousLinearMap.mul_def, ← map_mul, (TwoBand.Pplus_spec h₀ hk).2.2.2]
  · exact (TwoBand.mem_spectrum_H_iff h₀ (h k) _).2 (Or.inl rfl)

/-- The same for the lower band: `(1 − n·σ)/2 = TwoBand.Pminus (h k)`, idempotent,
`H P = (h₀ − |h|) P`. -/
theorem Pn_nOfm_spec (h₀ : ℝ) (h : ℝ × ℝ → Fin 3 → ℝ) (k : ℝ × ℝ) (hk : h k ≠ 0) :
    Pn (nOfm h) k = 𝒪 (TwoBand.Pminus (h k)) ∧
    (Pn (nOfm h) k).comp (Pn (nOfm h) k) = Pn (nOfm h) k ∧
    (𝒪 (TwoBand.H h₀ (h k))).comp (Pn (nOfm h) k)
      = 𝒪 ((h₀ - TwoBand.hnorm (h k)) • TwoBand.Pminus (h k)) ∧
    ((h₀ - TwoBand.hnorm (h k) : ℝ) : ℂ) ∈ spectrum ℂ (TwoBand.H h₀ (h k)) := by
  refine ⟨Pn_nOfm h k, ?_, ?_, ?_⟩
  · rw [Pn_nOfm, ← ContinuousLinearMap.mul_def, ← map_mul, (TwoBand.Pminus_spec 0 hk).1]
  · rw [Pn_nOfm, ← ContinuousLinearMap.mul_def, ← map_mul, (TwoBand.Pminus_spec h₀ hk).2.2.2]
  · exact (TwoBand.mem_spectrum_H_iff h₀ (h k) _).2 (Or.inr rfl)

/-- **(2)+(3), upper band.** `h` differentiable at `k`, `h(k) ≠ 0`, `n = h/|h|`; `ψ` a unit field
near `k`, differentiable at `k`, with `|ψ⟩⟨ψ| = TwoBand.Pplus h` (the eigenprojector of
`h₀ + h·σ` for `h₀ + |h|`) near `k`. Then `tr g = |∇n|²/4` (main.tex line 124). -/
theorem trg_upper (h : ℝ × ℝ → Fin 3 → ℝ) (ψ : ℝ × ℝ → V2) (k : ℝ × ℝ)
    (hd : DifferentiableAt ℝ h k) (hk : h k ≠ 0) (hψd : DifferentiableAt ℝ ψ k)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hP : ∀ᶠ k' in 𝓝 k, rankOne ℂ (ψ k') (ψ k') = 𝒪 (TwoBand.Pplus (h k'))) :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) = gradSq (nOf h) k / 4 :=
  trg_eq_gradSq (nOf h) ψ k (nOf_diff h k hd hk) hψd hunit
    (hP.mono fun k' hk' => by rw [Pn_nOf, hk'])

/-- **(2)+(3), lower band**, same value `|∇n|²/4`. -/
theorem trg_lower (h : ℝ × ℝ → Fin 3 → ℝ) (ψ : ℝ × ℝ → V2) (k : ℝ × ℝ)
    (hd : DifferentiableAt ℝ h k) (hk : h k ≠ 0) (hψd : DifferentiableAt ℝ ψ k)
    (hunit : ∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)
    (hP : ∀ᶠ k' in 𝓝 k, rankOne ℂ (ψ k') (ψ k') = 𝒪 (TwoBand.Pminus (h k'))) :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) = gradSq (nOf h) k / 4 := by
  rw [trg_eq_gradSq (nOfm h) ψ k (nOfm_diff h k hd hk) hψd hunit
    (hP.mono fun k' hk' => by rw [Pn_nOfm, hk'])]
  unfold nOfm
  rw [gradSq_neg]

/-! ## 5. The link to `Qgeo.Densities` -/

theorem fderiv_dir_x {g : ℝ × ℝ → ℝ} {x y : ℝ} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ g (x, y) (1, 0) = deriv (fun t => g (t, y)) x := by
  have hl : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  exact ((hg.hasFDerivAt.comp_hasDerivAt x hl).deriv).symm

theorem fderiv_dir_y {g : ℝ × ℝ → ℝ} {x y : ℝ} (hg : DifferentiableAt ℝ g (x, y)) :
    fderiv ℝ g (x, y) (0, 1) = deriv (fun s => g (x, s)) y := by
  have hl : HasDerivAt (fun s : ℝ => (x, s)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  exact ((hg.hasFDerivAt.comp_hasDerivAt y hl).deriv).symm

/-- **`gradSq` is the `|∇n|²` of `Qgeo.Densities`.** If `n` is the inverse stereographic image
of `w` (`n = (n1, n2, n3) ∘ w`, `Densities` Part 2) and `n` is differentiable at `(x, y)`, then
`gradSq n (x, y) = Densities.gradSq w x y`. -/
theorem gradSq_eq_densities (w : ℝ → ℝ → ℂ) (n : ℝ × ℝ → Fin 3 → ℝ) (x y : ℝ)
    (hnw : ∀ k, n k = ![Densities.n1 (w k.1 k.2), Densities.n2 (w k.1 k.2),
      Densities.n3 (w k.1 k.2)])
    (hn : DifferentiableAt ℝ n (x, y)) :
    gradSq n (x, y) = Densities.gradSq w x y := by
  have hc : ∀ i, DifferentiableAt ℝ (fun k => n k i) (x, y) := fun i => differentiableAt_pi.1 hn i
  have ex : ∀ (i : Fin 3) (f : ℂ → ℝ), (∀ k, n k i = f (w k.1 k.2)) →
      dn n (x, y) (1, 0) i = Densities.nx w x y f := by
    intro i f hf
    simp only [dn]
    rw [fderiv_dir_x (hc i)]
    unfold Densities.nx
    simp only [hf]
  have ey : ∀ (i : Fin 3) (f : ℂ → ℝ), (∀ k, n k i = f (w k.1 k.2)) →
      dn n (x, y) (0, 1) i = Densities.ny w x y f := by
    intro i f hf
    simp only [dn]
    rw [fderiv_dir_y (hc i)]
    unfold Densities.ny
    simp only [hf]
  have h0 : ∀ k, n k 0 = Densities.n1 (w k.1 k.2) := fun k => by rw [hnw]; simp
  have h1 : ∀ k, n k 1 = Densities.n2 (w k.1 k.2) := fun k => by rw [hnw]; simp
  have h2 : ∀ k, n k 2 = Densities.n3 (w k.1 k.2) := fun k => by rw [hnw]; simp
  unfold gradSq nsq3 Densities.gradSq
  rw [ex 0 _ h0, ex 1 _ h1, ex 2 _ h2, ey 0 _ h0, ey 1 _ h1, ey 2 _ h2]

/-! ## 6. Non-vacuity: the rotating family -/

/-- `n(k) = (sin kₓ, 0, cos kₓ)`. -/
def nrot (k : ℝ × ℝ) : Fin 3 → ℝ := ![Real.sin k.1, 0, Real.cos k.1]

theorem nrot_diff (k : ℝ × ℝ) : DifferentiableAt ℝ nrot k :=
  differentiableAt_pi.2 fun i => by
    fin_cases i <;> simp [nrot]

theorem hnorm_nrot (k : ℝ × ℝ) : TwoBand.hnorm (nrot k) = 1 := by
  simp [TwoBand.hnorm, nrot]

theorem nsq3_nrot (k : ℝ × ℝ) : nsq3 (nrot k) = 1 := by
  simp [nsq3, nrot]

theorem gradSq_nrot : gradSq nrot 0 = 1 := by
  have d0 : (fun k : ℝ × ℝ => nrot k 0) = fun k => Real.sin k.1 := by funext k; simp [nrot]
  have d1 : (fun k : ℝ × ℝ => nrot k 1) = fun _ => 0 := by funext k; simp [nrot]
  have d2 : (fun k : ℝ × ℝ => nrot k 2) = fun k => Real.cos k.1 := by funext k; simp [nrot]
  have f0 := (hasFDerivAt_of_fst (0 : ℝ × ℝ) (Real.hasDerivAt_sin (0 : ℝ × ℝ).1)).fderiv
  have f2 := (hasFDerivAt_of_fst (0 : ℝ × ℝ) (Real.hasDerivAt_cos (0 : ℝ × ℝ).1)).fderiv
  simp only [gradSq, nsq3, dn]
  rw [d0, d1, d2, f0, f2]
  simp

/-- `|ψrot⟩⟨ψrot| = (1 + nrot·σ)/2` everywhere. -/
theorem rankOne_ψrot (k : ℝ × ℝ) : rankOne ℂ (ψrot k) (ψrot k) = Pn nrot k := by
  have hk : 2 * (k.1 / 2) = k.1 := by ring
  have hsin : Real.sin k.1 = 2 * Real.sin (k.1 / 2) * Real.cos (k.1 / 2) := by
    have := Real.sin_two_mul (k.1 / 2); rw [hk] at this; exact this
  have hcos : Real.cos k.1 = 2 * Real.cos (k.1 / 2) ^ 2 - 1 := by
    have := Real.cos_two_mul (k.1 / 2); rw [hk] at this; exact this
  obtain ⟨c, s, hcs, hψ, hn⟩ : ∃ c s : ℝ, s ^ 2 + c ^ 2 = 1 ∧
      ψrot k = (c : ℂ) • e 0 + (s : ℂ) • e 1 ∧ nrot k = ![2 * s * c, 0, 2 * c ^ 2 - 1] :=
    ⟨Real.cos (k.1 / 2), Real.sin (k.1 / 2), Real.sin_sq_add_cos_sq _, rfl,
      by rw [nrot, hsin, hcos]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (c : ℂ) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℂ, (s : ℂ) = b := ⟨_, rfl⟩
  rw [ha, hb] at hψ
  have hC : b ^ 2 + a ^ 2 = 1 := by rw [← ha, ← hb]; exact_mod_cast hcs
  have hca : (starRingEnd ℂ) a = a := by rw [← ha]; exact Complex.conj_ofReal c
  have hcb : (starRingEnd ℂ) b = b := by rw [← hb]; exact Complex.conj_ofReal s
  have key : ∀ i : Fin 2, rankOne ℂ (ψrot k) (ψrot k) (e i) = Pn nrot k (e i) := by
    intro i
    rw [Pn, op_e, rankOne_apply, hψ, hn]
    apply V2_ext <;> fin_cases i <;>
      simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, e_inner,
        TwoBand.hdot, TwoBand.pauliX, TwoBand.pauliY, TwoBand.pauliZ, ha, hb, hca, hcb] <;>
      first
      | ring1
      | linear_combination hC
      | linear_combination -hC
  refine ContinuousLinearMap.ext fun v => ?_
  rw [decomp v, map_add, map_add, map_smul, map_smul, map_smul, map_smul, key 0, key 1]

theorem Prot_eq_Pn : Prot = Pn nrot := funext rankOne_ψrot

/-- **Non-vacuity of (1), the factor `1/4`:** `|∇nrot|² = 1` at `0` and
`trgP (Pn nrot) 0 = 1/4 ≠ 0`. With `Prot_eq_Pn` this is `GaugeFree.rot_trgP`'s `1/4`. -/
theorem rot_values : gradSq nrot 0 = 1 ∧ trgP (Pn nrot) 0 = 1 / 4 ∧
    trgP Prot 0 = trgP (Pn nrot) 0 ∧ (∀ k, nsq3 (nrot k) = 1) := by
  refine ⟨gradSq_nrot, ?_, by rw [Prot_eq_Pn], nsq3_nrot⟩
  rw [trgP_Pn (nrot_diff 0), gradSq_nrot]
  push_cast
  ring

/-- **All hypotheses of `trg_eq_gradSq` hold together** for `n = nrot`, `ψ = ψrot`, `k = 0`. -/
theorem rot_hyps :
    DifferentiableAt ℝ nrot 0 ∧ DifferentiableAt ℝ ψrot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψrot k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Pn nrot k' = rankOne ℂ (ψrot k') (ψrot k')) :=
  ⟨nrot_diff 0, (ψrot_hasFDerivAt 0).differentiableAt, Eventually.of_forall ψrot_norm,
    Eventually.of_forall fun k => (rankOne_ψrot k).symm⟩

/-- The conclusion of `trg_eq_gradSq` there: `tr g = |∇n|²/4 = 1/4`, the same `1/4` as the direct
eigenvector computation `GaugeFree.rot_trgP`. -/
theorem rot_trg :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) = gradSq nrot 0 / 4 ∧
    gradSq nrot 0 / 4 = 1 / 4 ∧
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) = 1 / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := rot_hyps
  refine ⟨trg_eq_gradSq nrot ψrot 0 h1 h2 h3 h4, by rw [gradSq_nrot], rot_trgP.2⟩

theorem nOf_nrot : nOf nrot = nrot := by
  funext k i
  simp [nOf, hnorm_nrot]

theorem nrot_ne (k : ℝ × ℝ) : nrot k ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [nrot] at h0 h2
  have h3 := Real.sin_sq_add_cos_sq k.1
  rw [h0, h2] at h3
  norm_num at h3

/-- **All hypotheses of `trg_upper` and `Pn_nOf_spec` hold together** for `h = nrot`
(`h₀` arbitrary), `ψ = ψrot`, `k = 0`; the conclusion is `1/4`. -/
theorem rot_upper :
    DifferentiableAt ℝ nrot 0 ∧ nrot 0 ≠ 0 ∧ DifferentiableAt ℝ ψrot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), ‖ψrot k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), rankOne ℂ (ψrot k') (ψrot k') = 𝒪 (TwoBand.Pplus (nrot k'))) ∧
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1)) = gradSq (nOf nrot) 0 / 4 ∧
    gradSq (nOf nrot) 0 / 4 = 1 / 4 := by
  have hP : ∀ᶠ k' in 𝓝 (0 : ℝ × ℝ),
      rankOne ℂ (ψrot k') (ψrot k') = 𝒪 (TwoBand.Pplus (nrot k')) :=
    Eventually.of_forall fun k' => by rw [← Pn_nOf nrot k', nOf_nrot, rankOne_ψrot]
  refine ⟨nrot_diff 0, nrot_ne 0, (ψrot_hasFDerivAt 0).differentiableAt,
    Eventually.of_forall ψrot_norm, hP, ?_, ?_⟩
  · exact trg_upper nrot ψrot 0 (nrot_diff 0) (nrot_ne 0) (ψrot_hasFDerivAt 0).differentiableAt
      (Eventually.of_forall ψrot_norm) hP
  · rw [nOf_nrot, gradSq_nrot]

/-- **All hypotheses of `trg_lower` and `Pn_nOfm_spec` hold together** for `h = −nrot`,
`ψ = ψrot` (the lower band of `−nrot·σ`), `k = 0`; again `1/4`. -/
theorem rot_lower :
    DifferentiableAt ℝ (fun k => -(nrot k)) 0 ∧ (fun k => -(nrot k)) 0 ≠ 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ),
      rankOne ℂ (ψrot k') (ψrot k') = 𝒪 (TwoBand.Pminus (-(nrot k')))) ∧
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      = gradSq (nOf fun k => -(nrot k)) 0 / 4 ∧
    gradSq (nOf fun k => -(nrot k)) 0 / 4 = 1 / 4 := by
  have hm : nOfm (fun k => -(nrot k)) = nrot := by
    funext k i
    have : TwoBand.hnorm (-(nrot k)) = 1 := by simp [TwoBand.hnorm, nrot]
    simp [nOfm, nOf, this]
  have hm' : nOf (fun k => -(nrot k)) = fun k => -(nrot k) := by
    funext k i
    have : TwoBand.hnorm (-(nrot k)) = 1 := by simp [TwoBand.hnorm, nrot]
    simp [nOf, this]
  have hd : DifferentiableAt ℝ (fun k => -(nrot k)) 0 := (nrot_diff 0).neg
  have hne : (fun k => -(nrot k)) 0 ≠ 0 := by
    simpa using nrot_ne 0
  have hP : ∀ᶠ k' in 𝓝 (0 : ℝ × ℝ),
      rankOne ℂ (ψrot k') (ψrot k') = 𝒪 (TwoBand.Pminus (-(nrot k'))) :=
    Eventually.of_forall fun k' => by
      rw [← Pn_nOfm (fun k => -(nrot k)) k', hm, rankOne_ψrot]
  refine ⟨hd, hne, hP, ?_, ?_⟩
  · exact trg_lower (fun k => -(nrot k)) ψrot 0 hd hne (ψrot_hasFDerivAt 0).differentiableAt
      (Eventually.of_forall ψrot_norm) hP
  · rw [hm', gradSq_neg, gradSq_nrot]

/-- **All hypotheses of `gradSq_eq_densities` hold together** for `w = 0`. -/
theorem densities_hyps :
    let n : ℝ × ℝ → Fin 3 → ℝ := fun _ => ![Densities.n1 0, Densities.n2 0, Densities.n3 0]
    (∀ k, n k = ![Densities.n1 ((fun _ _ => (0 : ℂ)) k.1 k.2),
      Densities.n2 ((fun _ _ => (0 : ℂ)) k.1 k.2), Densities.n3 ((fun _ _ => (0 : ℂ)) k.1 k.2)]) ∧
    DifferentiableAt ℝ n ((0 : ℝ), (0 : ℝ)) :=
  ⟨fun _ => rfl, differentiableAt_const _⟩

end

end Qgeo.TwoBandMetric

#print axioms Qgeo.TwoBandMetric.trgP_Pn
#print axioms Qgeo.TwoBandMetric.trgP_Pn_sphere
#print axioms Qgeo.TwoBandMetric.trgP_Pn_neg
#print axioms Qgeo.TwoBandMetric.Pn_eq_Pplus
#print axioms Qgeo.TwoBandMetric.trg_eq_gradSq
#print axioms Qgeo.TwoBandMetric.dn_eq
#print axioms Qgeo.TwoBandMetric.nOf_diff
#print axioms Qgeo.TwoBandMetric.Pn_nOf_spec
#print axioms Qgeo.TwoBandMetric.Pn_nOfm_spec
#print axioms Qgeo.TwoBandMetric.trg_upper
#print axioms Qgeo.TwoBandMetric.trg_lower
#print axioms Qgeo.TwoBandMetric.gradSq_eq_densities
#print axioms Qgeo.TwoBandMetric.rankOne_ψrot
#print axioms Qgeo.TwoBandMetric.rot_values
#print axioms Qgeo.TwoBandMetric.rot_hyps
#print axioms Qgeo.TwoBandMetric.rot_trg
#print axioms Qgeo.TwoBandMetric.rot_upper
#print axioms Qgeo.TwoBandMetric.rot_lower
#print axioms Qgeo.TwoBandMetric.densities_hyps
