import Qgeo.BernsteinFirst
import Qgeo.GradientFull

/-!
# Lemma `lem:gradient` for a trigonometric Hamiltonian, no analytic hypothesis left

Paper: `qgeo/paper/main.tex`, Lemma `lem:gradient` (lines 692 to 697), with the first order case of
Lemma `lem:bernsteinmatrix` (lines 685 to 690) supplying `‖∂ᵢH‖ ≤ dW/2`.

`GradientFull.lem_gradient_family` proves `tr g ≤ d²W²/(2D²)` for a family
`H : ℝ × ℝ → V →L[ℂ] V`, differentiable at `k` (Fréchet, `fderiv`), with `‖∂ᵢH(k)‖ ≤ dW/2` as
hypotheses. `BernsteinFirst.opNorm_dx_le`, `opNorm_dy_le` prove `‖∂ᵢH(k)‖ ≤ dW/2` for the box
polynomial `boxE d C`, partials taken entrywise with the one variable `deriv`. This file joins them.

## Results

* `Hop d C k`: the operator `toEuclideanCLM (boxE d C kₓ k_y)` on `EuclideanSpace ℂ (Fin N)`.
* `Hop_hasFDerivAt`, `Hop_differentiable`: `Hop d C` is Fréchet differentiable everywhere
  (proved, not assumed).
* `fderiv_Hop_x`, `fderiv_Hop_y`: the adapter. `fderiv ℝ (Hop d C) k (1,0)` is the operator of the
  entrywise `deriv` partial `dx (boxE d C)` used by `BernsteinFirst` (same for `y`).
* `lem_gradient_trig` (Lemma `lem:gradient`, main.tex line 693): for Hermitian `boxE d C` with
  numerical range in one interval `[a, a + W]`, a unit eigenvector field `ψ` and eigenvalue `E`
  differentiable at `k`, `Hψ = Eψ` near `k`, and `IsolatedSimple` at `k` with gap `D > 0`:
  `tr g ≤ d²W²/(2D²)`. `0 ≤ W` is derived (from `‖ψ k‖ = 1`), not assumed.
* `lem_gradient_trig_ratio`: the form `d²/(2r²)`, `r = D/W`, for `W > 0`.
* `trig_nonvacuous`, `trig_trace_g`: all hypotheses hold together for the rotating family
  `H(k) = cos kₓ σ_z + sin kₓ σ_x`, written as a box polynomial of range `d = 1` (`Crot`), with
  `a = −1`, `W = 2`, `ψ = (cos(kₓ/2), sin(kₓ/2))`, `E = 1`, `k = 0`, `D = 2`.

## Stays on paper
* That the eigenvector field of an isolated band can be chosen differentiable near `k` (up to a
  phase), differentiability of `E` at `k`, and the eigen equation near `k`: hypotheses, as in
  `GradientFull` and the paper's proof.
* Hermiticity and the width hypothesis are required at every `k` (the Bernstein side uses the
  whole torus), not only at the point.
* The instance gives `tr g(0) = 1/4` against the bound `1/2`; no sharpness is claimed here.
-/

namespace Qgeo.GradientTrig

open Qgeo.BernsteinMatrix Qgeo.BernsteinFirst Qgeo.GradientFull Filter Topology
open scoped InnerProductSpace

noncomputable section

variable {N : ℕ}

/-! ## 1. The operator family and its derivative -/

/-- Entries to operators on `EuclideanSpace ℂ (Fin N)`, complex linear. -/
def opLin (N : ℕ) : Ent N →ₗ[ℂ] (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) where
  toFun A := Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of A)
  map_add' A B := map_add (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) (Matrix.of A) (Matrix.of B)
  map_smul' c A := map_smul (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)) c (Matrix.of A)

/-- The same map as a continuous real linear map (finite dimension). -/
def opL (N : ℕ) : Ent N →L[ℝ] (EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) :=
  LinearMap.toContinuousLinearMap ((opLin N).restrictScalars ℝ)

theorem opL_apply (A : Ent N) :
    opL N A = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of A) := rfl

/-- The trigonometric Hamiltonian `H(k) = ∑ exp(i(m kₓ + n k_y)) C m n` as an operator. -/
def Hop (d : ℕ) (C : ℤ → ℤ → Ent N) (k : ℝ × ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (boxE d C k.1 k.2))

theorem contDiff_box2 (d : ℕ) (C : ℤ → ℤ → Ent N) :
    ContDiff ℝ 1 (fun k : ℝ × ℝ => boxE d C k.1 k.2) := by
  unfold boxE
  refine ContDiff.sum fun m _ => ContDiff.sum fun n _ => ?_
  have hre : ContDiff ℝ 1 (fun k : ℝ × ℝ => ((k.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ 1 (fun k : ℝ × ℝ => ((k.2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  exact ((contDiff_const.mul ((contDiff_const.mul hre).add (contDiff_const.mul him))).cexp).smul
    contDiff_const

theorem box2_hasFDerivAt (d : ℕ) (C : ℤ → ℤ → Ent N) (k : ℝ × ℝ) :
    HasFDerivAt (fun k : ℝ × ℝ => boxE d C k.1 k.2)
      (fderiv ℝ (fun k : ℝ × ℝ => boxE d C k.1 k.2) k) k :=
  ((contDiff_box2 d C).differentiable one_ne_zero k).hasFDerivAt

/-- `Hop d C` is Fréchet differentiable, with derivative `opL ∘ D(boxE)`. -/
theorem Hop_hasFDerivAt (d : ℕ) (C : ℤ → ℤ → Ent N) (k : ℝ × ℝ) :
    HasFDerivAt (Hop d C) ((opL N).comp (fderiv ℝ (fun k : ℝ × ℝ => boxE d C k.1 k.2) k)) k :=
  (opL N).hasFDerivAt.comp k (box2_hasFDerivAt d C k)

theorem Hop_differentiable (d : ℕ) (C : ℤ → ℤ → Ent N) : Differentiable ℝ (Hop d C) :=
  fun k => (Hop_hasFDerivAt d C k).differentiableAt

theorem fderiv_box2_x (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    fderiv ℝ (fun k : ℝ × ℝ => boxE d C k.1 k.2) (x, y) (1, 0) = boxE d (cx C) x y := by
  have hl : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, y)) x
    (box2_hasFDerivAt d C (x, y)) hl
  exact h.unique (hasDerivAt_boxE_fst d C x y)

theorem fderiv_box2_y (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    fderiv ℝ (fun k : ℝ × ℝ => boxE d C k.1 k.2) (x, y) (0, 1) = boxE d (cy C) x y := by
  have hl : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (x, t)) y
    (box2_hasFDerivAt d C (x, y)) hl
  exact h.unique (hasDerivAt_boxE_snd d C x y)

/-- **Adapter, `x`**: the Fréchet partial of the operator family is the operator of the entrywise
`deriv` partial of `BernsteinFirst`. -/
theorem fderiv_Hop_x (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    fderiv ℝ (Hop d C) (x, y) (1, 0)
      = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dx (boxE d C) x y)) := by
  rw [(Hop_hasFDerivAt d C (x, y)).fderiv, ContinuousLinearMap.comp_apply, fderiv_box2_x,
    opL_apply]
  unfold dx
  rw [(hasDerivAt_boxE_fst d C x y).deriv]

/-- **Adapter, `y`**. -/
theorem fderiv_Hop_y (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    fderiv ℝ (Hop d C) (x, y) (0, 1)
      = Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) (Matrix.of (dy (boxE d C) x y)) := by
  rw [(Hop_hasFDerivAt d C (x, y)).fderiv, ContinuousLinearMap.comp_apply, fderiv_box2_y,
    opL_apply]
  unfold dy
  rw [(hasDerivAt_boxE_snd d C x y).deriv]

/-! ## 2. Lemma `lem:gradient` for the trigonometric Hamiltonian -/

/-- **Lemma `lem:gradient`** (main.tex line 693) for `H(k) = boxE d C k`, a range `d` Bloch
Hamiltonian on `ℂᴺ`: if every `H(k)` is Hermitian with spectrum in one interval `[a, a + W]`, and
at `k` the eigenvalue `E(k)` is simple and isolated with gap `D > 0`, with unit eigenvector `ψ(k)`,
`E` and `ψ` differentiable at `k` and `Hψ = Eψ` near `k`, then `tr g(k) ≤ d²W²/(2D²)`.
The first order Bernstein bound and the differentiability of `H` are proved, not assumed;
`0 ≤ W` follows from the width hypothesis and `‖ψ k‖ = 1`. -/
theorem lem_gradient_trig (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hψ1 : ‖ψ k‖ = 1) (hiso : IsolatedSimple (Hop d C k) (E k) (ψ k) D)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
      ≤ (d : ℝ) ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  obtain ⟨x, y⟩ := k
  have hW0 : 0 ≤ W := by
    have h := hW x y (WithLp.ofLp (ψ (x, y)))
    rw [nsq_ofLp, hψ1, one_pow, mul_one, mul_one] at h
    linarith [h.1, h.2]
  have hherm : (Hop d C (x, y) : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)).IsSymmetric :=
    (Matrix.isSymmetric_toEuclideanLin_iff (A := Matrix.of (boxE d C x y))).2 (hH x y)
  have hBx : ‖fderiv ℝ (Hop d C) (x, y) (1, 0)‖ ≤ (d : ℝ) * W / 2 := by
    rw [fderiv_Hop_x]
    exact opNorm_dx_le d C a W hW0 hW hH x y
  have hBy : ‖fderiv ℝ (Hop d C) (x, y) (0, 1)‖ ≤ (d : ℝ) * W / 2 := by
    rw [fderiv_Hop_y]
    exact opNorm_dy_le d C a W hW0 hW hH x y
  exact lem_gradient_family (Hop d C) ψ E (x, y) D hD hherm hψ1 hiso
    ((Hop_differentiable d C) (x, y)) hψd hEd heig (d : ℝ) W hBx hBy

/-- **Lemma `lem:gradient`, ratio form** (main.tex line 693, `tr g ≤ d²/(2r²)` with `r = D/W`). -/
theorem lem_gradient_trig_ratio (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hWpos : 0 < W)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hψ1 : ‖ψ k‖ = 1) (hiso : IsolatedSimple (Hop d C k) (E k) (ψ k) D)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤ (d : ℝ) ^ 2 / (2 * (D / W) ^ 2) := by
  have h := lem_gradient_trig d C a W hW hH ψ E k D hD hψ1 hiso hψd hEd heig
  have hW' : W ≠ 0 := hWpos.ne'
  have hD' : D ≠ 0 := hD.ne'
  have e : (d : ℝ) ^ 2 * W ^ 2 / (2 * D ^ 2) = (d : ℝ) ^ 2 / (2 * (D / W) ^ 2) := by
    rw [div_pow]
    field_simp
  rw [← e]
  exact h

/-! ## 3. The rotating family as a box polynomial: non-vacuity -/

/-- `σ_z` entries. -/
def Zm : Ent 2 := fun i j => if i = j then (if i = 0 then 1 else -1) else 0

/-- `σ_x` entries. -/
def Xm : Ent 2 := fun i j => if i = j then 0 else 1

/-- Fourier coefficients of `cos x`. -/
def cC (m n : ℤ) : ℂ := if n = 0 ∧ (m = 1 ∨ m = -1) then 1 / 2 else 0

/-- Fourier coefficients of `sin x`. -/
def sC (m n : ℤ) : ℂ :=
  if n = 0 ∧ m = 1 then -Complex.I / 2 else if n = 0 ∧ m = -1 then Complex.I / 2 else 0

/-- Coefficients of `cos x σ_z + sin x σ_x`, range `d = 1`. -/
def Crot (m n : ℤ) : Ent 2 := cC m n • Zm + sC m n • Xm

theorem boxE_lin (d : ℕ) (f g : ℤ → ℤ → ℂ) (A B : Ent N) (x y : ℝ) :
    boxE d (fun m n => f m n • A + g m n • B) x y
      = (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * f m n) • A
        + (∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * g m n) • B := by
  unfold boxE
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]

theorem Icc_one : Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide

theorem sum_cC (x y : ℝ) :
    ∑ m ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * cC m n
      = ((Real.cos x : ℝ) : ℂ) := by
  rw [Icc_one]
  simp [cC, Finset.sum_insert]
  rw [Complex.cos]
  ring_nf

theorem sum_sC (x y : ℝ) :
    ∑ m ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
      Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * sC m n
      = ((Real.sin x : ℝ) : ℂ) := by
  rw [Icc_one]
  simp [sC, Finset.sum_insert]
  rw [Complex.sin]
  ring_nf

theorem boxE_rot (x y : ℝ) :
    boxE 1 Crot x y = ((Real.cos x : ℝ) : ℂ) • Zm + ((Real.sin x : ℝ) : ℂ) • Xm := by
  show boxE 1 (fun m n => cC m n • Zm + sC m n • Xm) x y = _
  rw [boxE_lin, sum_cC, sum_sC]

theorem inner_e_toE (M : Ent 2) (v : V2) (i : Fin 2) :
    ⟪e i, Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.of M) v⟫_ℂ
      = M i 0 * v 0 + M i 1 * v 1 := by
  rw [e, EuclideanSpace.basisFun_inner]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem inner_e_v (v : V2) (i : Fin 2) : ⟪e i, v⟫_ℂ = v i := by
  rw [e, EuclideanSpace.basisFun_inner]

theorem ext2 {u w : V2} (h0 : ⟪e 0, u⟫_ℂ = ⟪e 0, w⟫_ℂ) (h1 : ⟪e 1, u⟫_ℂ = ⟪e 1, w⟫_ℂ) :
    u = w :=
  calc u = ⟪e 0, u⟫_ℂ • e 0 + ⟪e 1, u⟫_ℂ • e 1 := decomp u
    _ = ⟪e 0, w⟫_ℂ • e 0 + ⟪e 1, w⟫_ℂ • e 1 := by rw [h0, h1]
    _ = w := (decomp w).symm

theorem toE_Zm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.of Zm) = Z := by
  ext1 v
  refine ext2 ?_ ?_
  · rw [inner_e_toE, inner_e0_Z, inner_e_v]
    simp [Zm]
  · rw [inner_e_toE, inner_e1_Z, inner_e_v]
    simp [Zm]

theorem toE_Xm : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (Matrix.of Xm) = X := by
  ext1 v
  refine ext2 ?_ ?_
  · rw [inner_e_toE, inner_e0_X, inner_e_v]
    simp [Xm]
  · rw [inner_e_toE, inner_e1_X, inner_e_v]
    simp [Xm]

/-- The box polynomial `Crot` is the rotating family `Hrot` of `GradientFull`. -/
theorem Hop_rot (k : ℝ × ℝ) : Hop 1 Crot k = Hrot k := by
  unfold Hop
  rw [boxE_rot]
  have h : Matrix.of (((Real.cos k.1 : ℝ) : ℂ) • Zm + ((Real.sin k.1 : ℝ) : ℂ) • Xm)
      = ((Real.cos k.1 : ℝ) : ℂ) • Matrix.of Zm + ((Real.sin k.1 : ℝ) : ℂ) • Matrix.of Xm := rfl
  rw [h, map_add, map_smul, map_smul, toE_Zm, toE_Xm]
  rfl

theorem X_symm : (X : V2 →ₗ[ℂ] V2).IsSymmetric := by
  intro v w
  change ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ
  rw [X_apply, X_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_conj_symm]
  ring

theorem Hrot_symm (k : ℝ × ℝ) : (Hrot k : V2 →ₗ[ℂ] V2).IsSymmetric := by
  intro v w
  change ⟪Hrot k v, w⟫_ℂ = ⟪v, Hrot k w⟫_ℂ
  have hz : ⟪Z v, w⟫_ℂ = ⟪v, Z w⟫_ℂ := Z_symm v w
  have hx : ⟪X v, w⟫_ℂ = ⟪v, X w⟫_ℂ := X_symm v w
  rw [Hrot_apply, Hrot_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [hz, hx]

theorem norm_rot_sq (c s : ℝ) (a b : ℂ) (h : c ^ 2 + s ^ 2 = 1) :
    ‖(c : ℂ) * a + (s : ℂ) * b‖ ^ 2 + ‖(s : ℂ) * a - (c : ℂ) * b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (a.re * a.re + a.im * a.im + b.re * b.re + b.im * b.im) * h

/-- Each `H(k)` of the rotating family is an isometry (a reflection). -/
theorem Hrot_norm (k : ℝ × ℝ) (v : V2) : ‖Hrot k v‖ = ‖v‖ := by
  have h0 : ⟪e 0, Hrot k v⟫_ℂ
      = ((Real.cos k.1 : ℝ) : ℂ) * ⟪e 0, v⟫_ℂ + ((Real.sin k.1 : ℝ) : ℂ) * ⟪e 1, v⟫_ℂ := by
    rw [Hrot_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_e0_Z, inner_e0_X]
  have h1 : ⟪e 1, Hrot k v⟫_ℂ
      = ((Real.sin k.1 : ℝ) : ℂ) * ⟪e 0, v⟫_ℂ - ((Real.cos k.1 : ℝ) : ℂ) * ⟪e 1, v⟫_ℂ := by
    rw [Hrot_apply, inner_add_right, inner_smul_right, inner_smul_right, inner_e1_Z, inner_e1_X]
    ring
  have hsq : ‖Hrot k v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [parseval (Hrot k v), parseval v, h0, h1]
    exact norm_rot_sq _ _ _ _ (Real.cos_sq_add_sin_sq k.1)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Width hypothesis for `Crot`: spectrum in `[−1, 1]`, i.e. `a = −1`, `W = 2`. -/
theorem rot_width (x y : ℝ) (u : Fin 2 → ℂ) :
    -1 * nsq u ≤ gform (Matrix.of (boxE 1 Crot x y)) u ∧
      gform (Matrix.of (boxE 1 Crot x y)) u ≤ (-1 + 2) * nsq u := by
  obtain ⟨v, rfl⟩ : ∃ v : V2, WithLp.ofLp v = u := ⟨WithLp.toLp 2 u, rfl⟩
  have hg : gform (Matrix.of (boxE 1 Crot x y)) (WithLp.ofLp v)
      = RCLike.re ⟪Hrot (x, y) v, v⟫_ℂ := by
    rw [← Hop_rot]
    exact (re_inner_toEuclideanCLM (Matrix.of (boxE 1 Crot x y)) v).symm
  have hb : |RCLike.re ⟪Hrot (x, y) v, v⟫_ℂ| ≤ ‖v‖ ^ 2 :=
    calc |RCLike.re ⟪Hrot (x, y) v, v⟫_ℂ| ≤ ‖⟪Hrot (x, y) v, v⟫_ℂ‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖Hrot (x, y) v‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ ^ 2 := by rw [Hrot_norm]; ring
  rw [hg, nsq_ofLp]
  rw [abs_le] at hb
  constructor <;> linarith [hb.1, hb.2]

/-- Hermiticity for `Crot`. -/
theorem rot_herm (x y : ℝ) : (Matrix.of (boxE 1 Crot x y)).IsHermitian := by
  have h := Hrot_symm (x, y)
  rw [← Hop_rot] at h
  exact (Matrix.isSymmetric_toEuclideanLin_iff (A := Matrix.of (boxE 1 Crot x y))).1 h

/-- **Non-vacuity of `lem_gradient_trig`**: the non constant trigonometric family
`H(k) = cos kₓ σ_z + sin kₓ σ_x` (`boxE 1 Crot`, range `d = 1`), with `a = −1`, `W = 2`,
`ψ(k) = (cos(kₓ/2), sin(kₓ/2))`, `E = 1`, at `k = 0` with `D = 2`, satisfies every hypothesis. -/
theorem trig_nonvacuous :
    Hop 1 Crot 0 ≠ Hop 1 Crot (Real.pi, 0) ∧
    (∀ x y : ℝ, ∀ u : Fin 2 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Crot x y)) u ∧
      gform (Matrix.of (boxE 1 Crot x y)) u ≤ (-1 + 2) * nsq u) ∧
    (∀ x y : ℝ, (Matrix.of (boxE 1 Crot x y)).IsHermitian) ∧
    ‖ψrot 0‖ = 1 ∧ IsolatedSimple (Hop 1 Crot 0) (Erot 0) (ψrot 0) 2 ∧
    DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
    (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Crot k' (ψrot k') = (Erot k' : ℂ) • ψrot k') := by
  have hHop : Hop 1 Crot = Hrot := funext Hop_rot
  obtain ⟨hne, -, h2, h3, -, h5, h6, h7, -, -⟩ := rot_nonvacuous
  rw [hHop]
  exact ⟨hne, rot_width, rot_herm, h2, h3, h5, h6, h7⟩

/-- The conclusion of `lem_gradient_trig` for the rotating family: `tr g(0) ≤ 1/2`. -/
theorem trig_trace_g :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨-, hW, hH, h1, h2, h3, h4, h5⟩ := trig_nonvacuous
  exact lem_gradient_trig 1 Crot (-1) 2 hW hH ψrot Erot 0 2 two_pos h1 h2 h3 h4 h5

/-- Non-vacuity of `lem_gradient_trig_ratio` (`W = 2 > 0`, `r = D/W = 1`): `tr g(0) ≤ 1/2`. -/
theorem trig_trace_g_ratio :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 / (2 * (2 / 2) ^ 2) := by
  obtain ⟨-, hW, hH, h1, h2, h3, h4, h5⟩ := trig_nonvacuous
  exact lem_gradient_trig_ratio 1 Crot (-1) 2 two_pos hW hH ψrot Erot 0 2 two_pos h1 h2 h3 h4 h5

end

end Qgeo.GradientTrig

#print axioms Qgeo.GradientTrig.Hop_differentiable
#print axioms Qgeo.GradientTrig.fderiv_Hop_x
#print axioms Qgeo.GradientTrig.fderiv_Hop_y
#print axioms Qgeo.GradientTrig.lem_gradient_trig
#print axioms Qgeo.GradientTrig.lem_gradient_trig_ratio
#print axioms Qgeo.GradientTrig.trig_nonvacuous
#print axioms Qgeo.GradientTrig.trig_trace_g
#print axioms Qgeo.GradientTrig.trig_trace_g_ratio
