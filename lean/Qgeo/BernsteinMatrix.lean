import Qgeo.Bernstein

/-!
# Bernstein for a matrix valued trigonometric polynomial, and the gradient bound

Paper: `qgeo/paper/main.tex`, Lemma `lem:bernsteinmatrix` (lines 685 to 690), its use
`‖ΔH‖ ≤ d²W` in the proof of Lemma `lem:G` (line 815), and Lemma `lem:gradient` (lines 692 to 698).

## Model

* `H(x, y) = ∑_{|m|, |n| ≤ d} exp(i(mx + ny)) • C m n` with arbitrary complex `N × N` coefficient
  matrices `C m n` (`boxE`). This is a range `d` (box) Bloch Hamiltonian; Hermiticity of `H(k)` is
  not needed for the quadratic form statements.
* Width: one interval `[a, a + W]`, the same for every `k`, contains the numerical range of every
  `H(k)`: `a‖u‖² ≤ Re⟨u, H(k)u⟩ ≤ (a + W)‖u‖²` for all `k` and `u` (`hW`). For Hermitian `H(k)` this
  says exactly that the spectrum of `H(k)` lies in `[a, a + W]` for all `k`, i.e. `W` is the width
  of the total spectrum over the whole torus (the paper's `‖H(k) − E_c‖ ≤ W/2`).
* Second partials are Mathlib's `deriv` applied twice to `t ↦ H(t, y)` (resp. `t ↦ H(x, t)`) in the
  normed space `Fin N → Fin N → ℂ` of entries.

## Results

* `gform_d2x_abs_le`, `gform_d2y_abs_le`: `|⟨u, ∂ᵢ²H(k) u⟩| ≤ (d²/2) W ‖u‖²` (line 687, `|α| = 2`,
  pure partials, quadratic form version).
* `gform_lap_abs_le`: `|⟨u, (∂ₓ² + ∂ᵧ²)H(k) u⟩| ≤ d² W ‖u‖²`.
* `gform_laplacian_abs_le`: the same with Mathlib's Laplacian `Δ` on `ℂ ≅ ℝ²`, in exactly the shape
  of the hypothesis `hΔ` of `LemmaGFull.lemG_full`: `|gform (Matrix.of (Δ (fun k i j => H k i j) k)) u|
  ≤ d ^ 2 * W * (star u ⬝ᵥ u).re` (`gform` defined here with the same text as in `LemmaGAlgebra`).
* `sharp_second_partial`: `H = cos x` (`N = 1`, `d = 1`, `W = 2`) attains `(d²/2) W ‖u‖²`.
* `moving_interval_counterexample`: if the interval may depend on `k`, the statement is false
  (same `H`: at every `k` the spectrum is one point, but `∂ₓ²H(0) ≠ 0`).
* `gradient_core`, `trace_g_le`, `trace_g_le_bernstein` (Lemma `lem:gradient`, pointwise, abstract
  complex inner product space): hypotheses are `Hψ = Eψ` (`E` real, `‖ψ‖ = 1`), `H` symmetric,
  the gap `D‖w‖ ≤ ‖(H − E)w‖` for `w ⟂ ψ` (the paper's "inverse of norm at most `1/D` on the range
  of `Q`"), and the differentiated eigen equation `(∂ᵢH)ψ + H∂ᵢψ = (∂ᵢE)ψ + E∂ᵢψ`. Proved: the
  Hellmann–Feynman value of `∂ᵢE`, `D‖Q∂ᵢψ‖ ≤ ‖(∂ᵢH)ψ‖`, and `tr g = ∑ᵢ ‖Q∂ᵢψ‖² ≤ d²W²/(2D²)`
  from `‖∂ᵢH‖ ≤ dW/2`.

## Stays on paper
* The first order bound `‖∂ᵢH‖ ≤ dW/2` (first derivative Bernstein inequality): not proved here;
  `trace_g_le_bernstein` takes it as hypothesis.
* Operator norm form `‖∂ᵢ²H‖ ≤ d²W/2`: the quadratic form version is proved; for Hermitian
  `∂ᵢ²H` the two are equivalent (not formalised here).
* That the gap hypothesis follows from the eigenvalue gap of an isolated band (spectral theorem).
-/

namespace Qgeo.BernsteinMatrix

open Finset Matrix
open scoped InnerProductSpace Laplacian

noncomputable section

/-! ## 1. Quadratic forms -/

/-- Complex `N × N` matrices (same as `LemmaGAlgebra.Mat`). -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-- `⟨e, H e⟩`, real part (same text as `LemmaGAlgebra.gform`). -/
def gform {N : ℕ} (H : Mat N) (e : Fin N → ℂ) : ℝ := (star e ⬝ᵥ (H *ᵥ e)).re

/-- `‖u‖²`. -/
def nsq {N : ℕ} (u : Fin N → ℂ) : ℝ := (star u ⬝ᵥ u).re

/-- The space of entries, a normed space over `ℝ` and `ℂ`. -/
abbrev Ent (N : ℕ) := Fin N → Fin N → ℂ

variable {N : ℕ}

/-- `A ↦ ⟨u, A u⟩` as a complex linear functional on the entries. -/
def qc (u : Fin N → ℂ) : Ent N →ₗ[ℂ] ℂ where
  toFun A := ∑ i, ∑ j, star (u i) * A i j * u j
  map_add' A B := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' z A := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

/-- The real part of `qc u`, as a continuous real linear functional. -/
def qL (u : Fin N → ℂ) : Ent N →L[ℝ] ℝ :=
  Complex.reCLM.comp (LinearMap.toContinuousLinearMap ((qc u).restrictScalars ℝ))

theorem qL_apply (u : Fin N → ℂ) (A : Ent N) : qL u A = (qc u A).re := rfl

theorem gform_of (u : Fin N → ℂ) (A : Ent N) : gform (Matrix.of A) u = qL u A := by
  rw [qL_apply]
  unfold gform qc
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-! ## 2. The box polynomial and its derivatives -/

/-- `H(x, y) = ∑_{|m|,|n| ≤ d} exp(i(mx + ny)) • C m n`, as a point of `Ent N`. -/
def boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) : Ent N :=
  ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
    Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) • C m n

/-- Pure second partial in the first variable: `deriv` applied twice. -/
def d2x (H : ℝ → ℝ → Ent N) (x y : ℝ) : Ent N := deriv (deriv fun t => H t y) x

/-- Pure second partial in the second variable: `deriv` applied twice. -/
def d2y (H : ℝ → ℝ → Ent N) (x y : ℝ) : Ent N := deriv (deriv fun t => H x t) y

theorem hasDerivAt_mode_fst (m n : ℤ) (y t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((m : ℂ) * (s : ℂ) + (n : ℂ) * (y : ℂ))))
      (Complex.I * (m : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * (t : ℂ) + (n : ℂ) * (y : ℂ))))
      t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp
  have h2 := ((h1.const_mul (m : ℂ)).add_const ((n : ℂ) * (y : ℂ))).const_mul Complex.I
  have h3 := h2.cexp
  convert h3 using 1
  push_cast
  ring

theorem hasDerivAt_mode_snd (m n : ℤ) (x t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (s : ℂ))))
      (Complex.I * (n : ℂ) * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (t : ℂ))))
      t := by
  have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
    (hasDerivAt_id t).ofReal_comp
  have h2 := ((h1.const_mul (n : ℂ)).const_add ((m : ℂ) * (x : ℂ))).const_mul Complex.I
  have h3 := h2.cexp
  convert h3 using 1
  push_cast
  ring

/-- Coefficients of `∂ₓH`. -/
def cx (C : ℤ → ℤ → Ent N) : ℤ → ℤ → Ent N := fun m n => (Complex.I * (m : ℂ)) • C m n

/-- Coefficients of `∂ᵧH`. -/
def cy (C : ℤ → ℤ → Ent N) : ℤ → ℤ → Ent N := fun m n => (Complex.I * (n : ℂ)) • C m n

theorem hasDerivAt_boxE_fst (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    HasDerivAt (fun t => boxE d C t y) (boxE d (cx C) x y) x := by
  unfold boxE
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  have h := (hasDerivAt_mode_fst m n y x).smul_const (C m n)
  convert h using 1
  simp only [cx, smul_smul]
  congr 1
  ring

theorem hasDerivAt_boxE_snd (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    HasDerivAt (fun t => boxE d C x t) (boxE d (cy C) x y) y := by
  unfold boxE
  refine HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  have h := (hasDerivAt_mode_snd m n x y).smul_const (C m n)
  convert h using 1
  simp only [cy, smul_smul]
  congr 1
  ring

theorem deriv_boxE_fst (d : ℕ) (C : ℤ → ℤ → Ent N) (y : ℝ) :
    deriv (fun t => boxE d C t y) = fun x => boxE d (cx C) x y :=
  funext fun x => (hasDerivAt_boxE_fst d C x y).deriv

theorem deriv_boxE_snd (d : ℕ) (C : ℤ → ℤ → Ent N) (x : ℝ) :
    deriv (fun t => boxE d C x t) = fun y => boxE d (cy C) x y :=
  funext fun y => (hasDerivAt_boxE_snd d C x y).deriv

theorem d2x_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    d2x (boxE d C) x y = boxE d (cx (cx C)) x y := by
  unfold d2x
  rw [deriv_boxE_fst, deriv_boxE_fst]

theorem d2y_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (x y : ℝ) :
    d2y (boxE d C) x y = boxE d (cy (cy C)) x y := by
  unfold d2y
  rw [deriv_boxE_snd, deriv_boxE_snd]

/-- The quadratic form commutes with the second partial: `⟨u, ∂ₓ²H u⟩ = ∂ₓ²⟨u, H u⟩`. -/
theorem qL_d2x (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    qL u (d2x (boxE d C) x y) = deriv (deriv fun t => qL u (boxE d C t y)) x := by
  have e1 : deriv (fun t => qL u (boxE d C t y)) = fun t => qL u (boxE d (cx C) t y) :=
    funext fun t => ((qL u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxE_fst d C t y)).deriv
  have e2 : deriv (fun t => qL u (boxE d (cx C) t y)) = fun t => qL u (boxE d (cx (cx C)) t y) :=
    funext fun t =>
      ((qL u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxE_fst d (cx C) t y)).deriv
  rw [e1, e2, d2x_boxE]

theorem qL_d2y (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    qL u (d2y (boxE d C) x y) = deriv (deriv fun t => qL u (boxE d C x t)) y := by
  have e1 : deriv (fun t => qL u (boxE d C x t)) = fun t => qL u (boxE d (cy C) x t) :=
    funext fun t => ((qL u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxE_snd d C x t)).deriv
  have e2 : deriv (fun t => qL u (boxE d (cy C) x t)) = fun t => qL u (boxE d (cy (cy C)) x t) :=
    funext fun t =>
      ((qL u).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_boxE_snd d (cy C) x t)).deriv
  rw [e1, e2, d2y_boxE]

/-- `⟨u, H(x,y) u⟩` is a real box polynomial with coefficients `⟨u, C m n u⟩`. -/
theorem qL_boxE (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    qL u (boxE d C x y)
      = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
        (qc u (C m n) * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  rw [qL_apply]
  unfold boxE
  simp only [map_sum, map_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm]

theorem qL_boxE_neg (d : ℕ) (C : ℤ → ℤ → Ent N) (u : Fin N → ℂ) (x y : ℝ) :
    -qL u (boxE d C x y)
      = ∑ m ∈ Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Icc (-(d : ℤ)) (d : ℤ),
        (-qc u (C m n) * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  rw [qL_boxE]
  simp only [neg_mul, Complex.neg_re, Finset.sum_neg_distrib]

theorem deriv2_neg (φ : ℝ → ℝ) (x : ℝ) :
    deriv (deriv fun t => -φ t) x = -deriv (deriv φ) x := by
  simp

/-! ## 3. Lemma `lem:bernsteinmatrix`, second order, quadratic form version -/

/-- **Lemma `lem:bernsteinmatrix`, `α = (2,0)`** (main.tex line 687), quadratic form version:
if the numerical range of every `H(k)` lies in one fixed interval `[a, a + W]`, then
`|⟨u, ∂ₓ²H(k) u⟩| ≤ (d²/2) W ‖u‖²` at every `k`. Only the bounds along the line through `k`
in the `x` direction are used. -/
theorem gform_d2x_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (d2x (boxE d C) x y)) u| ≤ (d : ℝ) ^ 2 / 2 * W * nsq u := by
  rw [gform_of, qL_d2x]
  have hup := Qgeo.Bernstein.box_second_partial_fst_le_range d (fun m n => qc u (C m n))
    (fun x y => qL u (boxE d C x y)) (qL_boxE d C u) x y (a * nsq u) ((a + W) * nsq u)
    (fun t => by rw [← gform_of]; exact (hW t y u).1)
    (fun t => by rw [← gform_of]; exact (hW t y u).2)
  have hlo := Qgeo.Bernstein.box_second_partial_fst_le_range d (fun m n => -qc u (C m n))
    (fun x y => -qL u (boxE d C x y)) (qL_boxE_neg d C u) x y (-((a + W) * nsq u)) (-(a * nsq u))
    (fun t => by rw [← gform_of]; linarith [(hW t y u).2])
    (fun t => by rw [← gform_of]; linarith [(hW t y u).1])
  rw [deriv2_neg] at hlo
  rw [abs_le]
  constructor <;> nlinarith

/-- **Lemma `lem:bernsteinmatrix`, `α = (0,2)`**, quadratic form version. -/
theorem gform_d2y_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (d2y (boxE d C) x y)) u| ≤ (d : ℝ) ^ 2 / 2 * W * nsq u := by
  rw [gform_of, qL_d2y]
  have hup := Qgeo.Bernstein.box_second_partial_snd_le_range d (fun m n => qc u (C m n))
    (fun x y => qL u (boxE d C x y)) (qL_boxE d C u) x y (a * nsq u) ((a + W) * nsq u)
    (fun t => by rw [← gform_of]; exact (hW x t u).1)
    (fun t => by rw [← gform_of]; exact (hW x t u).2)
  have hlo := Qgeo.Bernstein.box_second_partial_snd_le_range d (fun m n => -qc u (C m n))
    (fun x y => -qL u (boxE d C x y)) (qL_boxE_neg d C u) x y (-((a + W) * nsq u)) (-(a * nsq u))
    (fun t => by rw [← gform_of]; linarith [(hW x t u).2])
    (fun t => by rw [← gform_of]; linarith [(hW x t u).1])
  rw [deriv2_neg] at hlo
  rw [abs_le]
  constructor <;> nlinarith

/-- **`‖ΔH‖ ≤ d²W`** (main.tex line 815), quadratic form version, with `Δ = ∂ₓ² + ∂ᵧ²` written
through iterated `deriv`. -/
theorem gform_lap_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (x y : ℝ) (u : Fin N → ℂ) :
    |gform (Matrix.of (d2x (boxE d C) x y + d2y (boxE d C) x y)) u|
      ≤ (d : ℝ) ^ 2 * W * nsq u := by
  have h1 := gform_d2x_abs_le d C a W hW x y u
  have h2 := gform_d2y_abs_le d C a W hW x y u
  rw [gform_of] at h1 h2 ⊢
  rw [map_add]
  calc |qL u (d2x (boxE d C) x y) + qL u (d2y (boxE d C) x y)|
      ≤ |qL u (d2x (boxE d C) x y)| + |qL u (d2y (boxE d C) x y)| := abs_add_le _ _
    _ ≤ (d : ℝ) ^ 2 / 2 * W * nsq u + (d : ℝ) ^ 2 / 2 * W * nsq u := add_le_add h1 h2
    _ = (d : ℝ) ^ 2 * W * nsq u := by ring


/-! ## 3b. The same with Mathlib's Laplacian on `ℂ`, in the shape used by `LemmaGFull` -/

section LaplacianBridge

open Filter Topology

theorem tendsto_line' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x e : E) :
    Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
  have h : Continuous fun t : ℝ => x + t • e := by fun_prop
  simpa using h.tendsto 0

/-- Same proof as `MinPrinciple.iteratedFDeriv_two_eq_deriv_deriv` (copied, that module is not
imported). -/
theorem iteratedFDeriv_two_eq_deriv_deriv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (e : E) :
    iteratedFDeriv ℝ 2 f x ![e, e] = deriv (deriv fun t : ℝ => f (x + t • e)) 0 := by
  have h2 : iteratedFDeriv ℝ 2 f x ![e, e] = fderiv ℝ (fderiv ℝ f) x e e := by
    simp [iteratedFDeriv_two_apply]
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id' t).smul_const e).const_add x
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt two_ne_zero
  have hd1 : deriv (fun t : ℝ => f (x + t • e)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (x + t • e) e := by
    filter_upwards [(tendsto_line' x e).eventually hev] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt_of_eq t (hline t) rfl).deriv
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) one_add_one_eq_two.le).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • e)) (fderiv ℝ (fderiv ℝ f) x e) 0 :=
    hD.comp_hasDerivAt_of_eq 0 (hline 0) (by simp)
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • e) e)
      (fderiv ℝ (fderiv ℝ f) x e e) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [h2, hd1.deriv_eq, h4.deriv]

/-- Same as `MinPrinciple.laplacian_eq_sum_second_partials`. -/
theorem laplacian_eq_sum_second_partials' {f : ℂ → ℝ} {x : ℂ} (hf : ContDiffAt ℝ 2 f x) :
    Δ f x = deriv (deriv fun t : ℝ => f (x + t)) 0
      + deriv (deriv fun t : ℝ => f (x + t * Complex.I)) 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_eq_deriv_deriv' hf, Complex.real_smul, mul_one]

theorem deriv2_shift (g : ℝ → ℝ) (a : ℝ) :
    deriv (deriv fun t => g (a + t)) 0 = deriv (deriv g) a := by
  have h : deriv (fun t => g (a + t)) = fun t => deriv g (a + t) :=
    funext fun t => deriv_comp_const_add g a t
  rw [h, deriv_comp_const_add (deriv g) a 0, add_zero]

theorem contDiff_boxC (d : ℕ) (C : ℤ → ℤ → Ent N) :
    ContDiff ℝ 2 (fun k : ℂ => boxE d C k.re k.im) := by
  unfold boxE
  refine ContDiff.sum fun m _ => ContDiff.sum fun n _ => ?_
  have hre : ContDiff ℝ 2 (fun k : ℂ => ((k.re : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have him : ContDiff ℝ 2 (fun k : ℂ => ((k.im : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  exact ((contDiff_const.mul ((contDiff_const.mul hre).add (contDiff_const.mul him))).cexp).smul
    contDiff_const

/-- **`‖ΔH‖ ≤ d²W` with Mathlib's Laplacian** (main.tex line 815), quadratic form version, in
exactly the shape of the hypothesis `hΔ` of `LemmaGFull.lemG_full`, for `H(k) = boxE d C k.re k.im`
viewed as a function on `ℂ`. -/
theorem gform_laplacian_abs_le (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hW : ∀ x y : ℝ, ∀ u : Fin N → ℂ, a * nsq u ≤ gform (Matrix.of (boxE d C x y)) u ∧
      gform (Matrix.of (boxE d C x y)) u ≤ (a + W) * nsq u)
    (k : ℂ) (u : Fin N → ℂ) :
    let H : ℂ → Mat N := fun k => Matrix.of (boxE d C k.re k.im)
    |gform (Matrix.of (Δ (fun k i j => H k i j) k)) u| ≤ (d : ℝ) ^ 2 * W * (star u ⬝ᵥ u).re := by
  intro H
  have hF : ContDiff ℝ 2 (fun k : ℂ => boxE d C k.re k.im) := contDiff_boxC d C
  have hHF : (fun k i j => H k i j) = fun k : ℂ => boxE d C k.re k.im := rfl
  rw [hHF, gform_of]
  have e1 : qL u (Δ (fun k : ℂ => boxE d C k.re k.im) k)
      = Δ (qL u ∘ fun k : ℂ => boxE d C k.re k.im) k :=
    (hF.contDiffAt.laplacian_CLM_comp_left (l := qL u)).symm
  have hG : ContDiffAt ℝ 2 (qL u ∘ fun k : ℂ => boxE d C k.re k.im) k :=
    ((qL u).contDiff.comp hF).contDiffAt
  rw [e1, laplacian_eq_sum_second_partials' hG]
  have l1 : (fun t : ℝ => (qL u ∘ fun k : ℂ => boxE d C k.re k.im) (k + t))
      = fun t => qL u (boxE d C (k.re + t) k.im) := by
    funext t; simp
  have l2 : (fun t : ℝ => (qL u ∘ fun k : ℂ => boxE d C k.re k.im) (k + t * Complex.I))
      = fun t => qL u (boxE d C k.re (k.im + t)) := by
    funext t; simp
  rw [l1, l2,
    show deriv (deriv fun t => qL u (boxE d C (k.re + t) k.im)) 0
      = deriv (deriv fun s => qL u (boxE d C s k.im)) k.re
      from deriv2_shift (fun s => qL u (boxE d C s k.im)) k.re,
    show deriv (deriv fun t => qL u (boxE d C k.re (k.im + t))) 0
      = deriv (deriv fun s => qL u (boxE d C k.re s)) k.im
      from deriv2_shift (fun s => qL u (boxE d C k.re s)) k.im,
    ← qL_d2x, ← qL_d2y, ← map_add, ← gform_of]
  exact gform_lap_abs_le d C a W hW k.re k.im u

end LaplacianBridge

/-! ## 4. Non-vacuity, sharpness, and the moving interval counterexample -/

/-- Coefficients of `cos x` as a `1 × 1` box polynomial of range `1`. -/
def Ccos : ℤ → ℤ → Ent 1 := fun m n =>
  if n = 0 ∧ (m = 1 ∨ m = -1) then fun _ _ => (1 / 2 : ℂ) else 0

theorem boxE_Ccos (x y : ℝ) : boxE 1 Ccos x y = fun _ _ => ((Real.cos x : ℝ) : ℂ) := by
  have hI : Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {-1, 0, 1} := by decide
  unfold boxE
  rw [hI]
  funext i j
  simp [Ccos, Finset.sum_insert, Finset.sum_apply]
  rw [Complex.cos]
  have e1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
  have e2 : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
  rw [e1, e2]
  ring

theorem gform_const (z : ℂ) (u : Fin 1 → ℂ) :
    gform (Matrix.of (fun _ _ => z : Ent 1)) u = (z * (star u ⬝ᵥ u)).re := by
  unfold gform
  simp [dotProduct, mulVec]
  ring_nf

theorem nsq_one (u : Fin 1 → ℂ) : nsq u = Complex.normSq (u 0) := by
  unfold nsq
  simp [dotProduct, Complex.normSq_apply, Complex.mul_re]

theorem gform_Ccos (x y : ℝ) (u : Fin 1 → ℂ) :
    gform (Matrix.of (boxE 1 Ccos x y)) u = Real.cos x * nsq u := by
  rw [boxE_Ccos, gform_const]
  unfold nsq
  rw [Complex.re_ofReal_mul]

/-- `H = cos x` satisfies the hypothesis with `a = -1`, `W = 2`. -/
theorem Ccos_width (x y : ℝ) (u : Fin 1 → ℂ) :
    -1 * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (-1 + 2) * nsq u := by
  rw [gform_Ccos]
  have h0 : 0 ≤ nsq u := by rw [nsq_one]; exact Complex.normSq_nonneg _
  have := Real.neg_one_le_cos x
  have := Real.cos_le_one x
  constructor <;> nlinarith

theorem gform_d2x_Ccos (u : Fin 1 → ℂ) :
    gform (Matrix.of (d2x (boxE 1 Ccos) 0 0)) u = -nsq u := by
  rw [gform_of, qL_d2x]
  have h : (fun t => qL u (boxE 1 Ccos t 0)) = fun t => Real.cos t * nsq u := by
    funext t
    rw [← gform_of, gform_Ccos]
  rw [h]
  have e1 : deriv (fun t => Real.cos t * nsq u) = fun t => -Real.sin t * nsq u := by
    funext t
    exact ((Real.hasDerivAt_cos t).mul_const _).deriv
  have e2 : deriv (fun t => -Real.sin t * nsq u) = fun t => -Real.cos t * nsq u := by
    funext t
    exact ((Real.hasDerivAt_sin t).neg.mul_const _).deriv
  rw [e1, e2]
  simp

/-- **Non-vacuity and sharpness** of `gform_d2x_abs_le`: `H = cos x` (`d = 1`, `a = -1`,
`W = 2`) satisfies every hypothesis, and at `k = 0`, `u = 1` the bound `(d²/2) W ‖u‖² = 1` is
attained. -/
theorem sharp_second_partial :
    (∀ x y : ℝ, ∀ u : Fin 1 → ℂ, -1 * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (-1 + 2) * nsq u) ∧
    |gform (Matrix.of (d2x (boxE 1 Ccos) 0 0)) (fun _ => 1)|
      = ((1 : ℕ) : ℝ) ^ 2 / 2 * 2 * nsq (fun _ : Fin 1 => (1 : ℂ)) := by
  refine ⟨Ccos_width, ?_⟩
  rw [gform_d2x_Ccos, nsq_one]
  simp

/-- **The interval must not move with `k`.** For `H = cos x`, at every `k` the numerical range is
the single point `cos x` (an interval of length `0`), yet `⟨1, ∂ₓ²H(0) 1⟩ = -1 ≠ 0`. So "the
spectrum of `H(k)` lies in an interval of length `W` for every `k`" is not enough; `W` must be the
width of the total spectrum (one interval for all `k`). -/
theorem moving_interval_counterexample :
    (∀ x y : ℝ, ∃ b : ℝ, ∀ u : Fin 1 → ℂ, b * nsq u ≤ gform (Matrix.of (boxE 1 Ccos x y)) u ∧
      gform (Matrix.of (boxE 1 Ccos x y)) u ≤ (b + 0) * nsq u) ∧
    gform (Matrix.of (d2x (boxE 1 Ccos) 0 0)) (fun _ => 1) = -1 := by
  refine ⟨fun x y => ⟨Real.cos x, fun u => ?_⟩, ?_⟩
  · rw [gform_Ccos, add_zero]
    exact ⟨le_rfl, le_rfl⟩
  · rw [gform_d2x_Ccos, nsq_one]
    simp

/-! ## 5. Lemma `lem:gradient`, pointwise -/

section Gradient

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `Q w = w − ⟨ψ, w⟩ψ`, the projection off `ψ`. -/
def Qp (ψ w : V) : V := w - ⟪ψ, w⟫_ℂ • ψ

theorem inner_Qp (ψ w : V) (hψ : ‖ψ‖ = 1) : ⟪ψ, Qp ψ w⟫_ℂ = 0 := by
  unfold Qp
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem norm_Qp_le (ψ w : V) (hψ : ‖ψ‖ = 1) : ‖Qp ψ w‖ ≤ ‖w‖ := by
  have horth : ⟪Qp ψ w, ⟪ψ, w⟫_ℂ • ψ⟫_ℂ = 0 := by
    have h0 : ⟪Qp ψ w, ψ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_Qp ψ w hψ, map_zero]
    rw [inner_smul_right, h0, mul_zero]
  have hsplit : w = Qp ψ w + ⟪ψ, w⟫_ℂ • ψ := by unfold Qp; abel
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [← hsplit] at h
  have : ‖Qp ψ w‖ ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [mul_self_nonneg ‖⟪ψ, w⟫_ℂ • ψ‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Proof of Lemma `lem:gradient`, one direction** (main.tex lines 696 to 697). Hypotheses:
`ψ` a unit eigenvector, `Hψ = Eψ` with `E` real, `H` symmetric, the gap on the range of `Q`, and
the differentiated eigen equation `(∂H)ψ + H∂ψ = (∂E)ψ + E∂ψ`. Proved: `∂E = ⟨ψ, (∂H)ψ⟩`
(Hellmann–Feynman), `(H − E)Q∂ψ = −Q(∂H)ψ`, and `D‖Q∂ψ‖ ≤ ‖(∂H)ψ‖`. -/
theorem gradient_core (H dH : V →L[ℂ] V) (hH : ∀ v w : V, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ)
    (ψ dψ : V) (E : ℝ) (dE : ℂ) (hψ : ‖ψ‖ = 1) (heig : H ψ = (E : ℂ) • ψ)
    (hdiff : dH ψ + H dψ = dE • ψ + (E : ℂ) • dψ) (D : ℝ)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → D * ‖w‖ ≤ ‖H w - (E : ℂ) • w‖) :
    dE = ⟪ψ, dH ψ⟫_ℂ ∧ H (Qp ψ dψ) - (E : ℂ) • Qp ψ dψ = -Qp ψ (dH ψ) ∧
      D * ‖Qp ψ dψ‖ ≤ ‖dH ψ‖ := by
  have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  -- `(H − E)∂ψ = ∂E ψ − (∂H)ψ`
  have hr : H dψ - (E : ℂ) • dψ = dE • ψ - dH ψ := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm (H dψ), hdiff, add_comm]
  -- `⟨ψ, (H − E)∂ψ⟩ = 0`
  have hz : ⟪ψ, H dψ - (E : ℂ) • dψ⟫_ℂ = 0 := by
    rw [inner_sub_right, ← hH, heig, inner_smul_left, inner_smul_right]
    simp
  have hdE : dE = ⟪ψ, dH ψ⟫_ℂ := by
    rw [hr, inner_sub_right, inner_smul_right, hψψ, mul_one, sub_eq_zero] at hz
    exact hz
  have hQ : H (Qp ψ dψ) - (E : ℂ) • Qp ψ dψ = -Qp ψ (dH ψ) := by
    unfold Qp
    rw [map_sub, map_smul, heig, smul_sub, smul_comm (E : ℂ) (⟪ψ, dψ⟫_ℂ) ψ]
    have : H dψ - ⟪ψ, dψ⟫_ℂ • (E : ℂ) • ψ - ((E : ℂ) • dψ - ⟪ψ, dψ⟫_ℂ • (E : ℂ) • ψ)
        = H dψ - (E : ℂ) • dψ := by abel
    rw [this, hr, ← hdE]
    abel
  refine ⟨hdE, hQ, ?_⟩
  have h := hgap (Qp ψ dψ) (inner_Qp ψ dψ hψ)
  rw [hQ, norm_neg] at h
  exact h.trans (norm_Qp_le ψ (dH ψ) hψ)

/-- `tr g = ‖Q∂ₓψ‖² + ‖Q∂ᵧψ‖²` (the trace of the quantum metric `g_ii = ⟨∂ᵢψ, Q∂ᵢψ⟩`). -/
def trg (ψ dψx dψy : V) : ℝ := ‖Qp ψ dψx‖ ^ 2 + ‖Qp ψ dψy‖ ^ 2

/-- **Lemma `lem:gradient`, general constants**: if `‖(∂ᵢH)ψ‖ ≤ Bᵢ` then
`tr g ≤ (Bₓ² + Bᵧ²)/D²`. -/
theorem trace_g_le (H dHx dHy : V →L[ℂ] V) (hH : ∀ v w : V, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ)
    (ψ dψx dψy : V) (E : ℝ) (dEx dEy : ℂ) (hψ : ‖ψ‖ = 1) (heig : H ψ = (E : ℂ) • ψ)
    (hx : dHx ψ + H dψx = dEx • ψ + (E : ℂ) • dψx)
    (hy : dHy ψ + H dψy = dEy • ψ + (E : ℂ) • dψy) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → D * ‖w‖ ≤ ‖H w - (E : ℂ) • w‖)
    (Bx By : ℝ) (hBx : ‖dHx ψ‖ ≤ Bx) (hBy : ‖dHy ψ‖ ≤ By) :
    trg ψ dψx dψy ≤ (Bx ^ 2 + By ^ 2) / D ^ 2 := by
  have h1 := (gradient_core H dHx hH ψ dψx E dEx hψ heig hx D hgap).2.2
  have h2 := (gradient_core H dHy hH ψ dψy E dEy hψ heig hy D hgap).2.2
  have g1 : D * ‖Qp ψ dψx‖ ≤ Bx := h1.trans hBx
  have g2 : D * ‖Qp ψ dψy‖ ≤ By := h2.trans hBy
  have n1 := norm_nonneg (Qp ψ dψx)
  have n2 := norm_nonneg (Qp ψ dψy)
  have s1 : (D * ‖Qp ψ dψx‖) ^ 2 ≤ Bx ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hD.le n1) g1 2
  have s2 : (D * ‖Qp ψ dψy‖) ^ 2 ≤ By ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hD.le n2) g2 2
  rw [le_div_iff₀ (by positivity)]
  unfold trg
  nlinarith

/-- **Lemma `lem:gradient` as stated** (main.tex line 693): with the first order Bernstein bound
`‖∂ᵢH‖ ≤ dW/2` (operator norm, taken as hypothesis), `tr g ≤ d²W²/(2D²)`. -/
theorem trace_g_le_bernstein (H dHx dHy : V →L[ℂ] V)
    (hH : ∀ v w : V, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ)
    (ψ dψx dψy : V) (E : ℝ) (dEx dEy : ℂ) (hψ : ‖ψ‖ = 1) (heig : H ψ = (E : ℂ) • ψ)
    (hx : dHx ψ + H dψx = dEx • ψ + (E : ℂ) • dψx)
    (hy : dHy ψ + H dψy = dEy • ψ + (E : ℂ) • dψy) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ w : V, ⟪ψ, w⟫_ℂ = 0 → D * ‖w‖ ≤ ‖H w - (E : ℂ) • w‖)
    (d W : ℝ) (hBx : ‖dHx‖ ≤ d * W / 2) (hBy : ‖dHy‖ ≤ d * W / 2) :
    trg ψ dψx dψy ≤ d ^ 2 * W ^ 2 / (2 * D ^ 2) := by
  have ex : ‖dHx ψ‖ ≤ d * W / 2 := by
    have := dHx.le_opNorm ψ
    rw [hψ, mul_one] at this
    exact this.trans hBx
  have ey : ‖dHy ψ‖ ≤ d * W / 2 := by
    have := dHy.le_opNorm ψ
    rw [hψ, mul_one] at this
    exact this.trans hBy
  have := trace_g_le H dHx dHy hH ψ dψx dψy E dEx dEy hψ heig hx hy D hD hgap _ _ ex ey
  calc trg ψ dψx dψy ≤ ((d * W / 2) ^ 2 + (d * W / 2) ^ 2) / D ^ 2 := this
    _ = d ^ 2 * W ^ 2 / (2 * D ^ 2) := by field_simp; ring

/-- **Non-vacuity** of `trace_g_le_bernstein`, on `V = ℂ`: `H = 0`, `∂ₓH = ∂ᵧH = 0`, `ψ = 1`,
`E = 0`, `D = 1`, `d = W = 1`. (One dimensional, so `tr g = 0`; equality cases need two levels,
e.g. `H = σ_z`, `∂H = σ_x`, `D = 2`, which is not formalised here.) -/
theorem trace_g_nonvacuous :
    let H : ℂ →L[ℂ] ℂ := 0
    (∀ v w : ℂ, ⟪H v, w⟫_ℂ = ⟪v, H w⟫_ℂ) ∧ ‖(1 : ℂ)‖ = 1 ∧ H 1 = ((0 : ℝ) : ℂ) • (1 : ℂ) ∧
      (H 1 + H 0 = (0 : ℂ) • (1 : ℂ) + ((0 : ℝ) : ℂ) • (0 : ℂ)) ∧
      (∀ w : ℂ, ⟪(1 : ℂ), w⟫_ℂ = 0 → (1 : ℝ) * ‖w‖ ≤ ‖H w - ((0 : ℝ) : ℂ) • w‖) ∧
      ‖H‖ ≤ (1 : ℝ) * 1 / 2 := by
  intro H
  refine ⟨fun v w => by simp [H], by simp, by simp [H], by simp [H], fun w hw => ?_, by simp [H]⟩
  have : w = 0 := by simpa using hw
  simp [this]

end Gradient

end

end Qgeo.BernsteinMatrix

#print axioms Qgeo.BernsteinMatrix.gform_d2x_abs_le
#print axioms Qgeo.BernsteinMatrix.gform_d2y_abs_le
#print axioms Qgeo.BernsteinMatrix.gform_lap_abs_le
#print axioms Qgeo.BernsteinMatrix.gform_laplacian_abs_le
#print axioms Qgeo.BernsteinMatrix.sharp_second_partial
#print axioms Qgeo.BernsteinMatrix.moving_interval_counterexample
#print axioms Qgeo.BernsteinMatrix.gradient_core
#print axioms Qgeo.BernsteinMatrix.trace_g_le
#print axioms Qgeo.BernsteinMatrix.trace_g_le_bernstein
#print axioms Qgeo.BernsteinMatrix.trace_g_nonvacuous
