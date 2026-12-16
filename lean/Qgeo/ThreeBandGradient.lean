import Qgeo.ThreeBand
import Qgeo.ThreeBandWidth
import Qgeo.ThreeBandLemmas
import Qgeo.GradientClosed
import Qgeo.PaperForm
import Qgeo.SimpleNearby

/-!
# The three band model as an instance of the range `d` theory: gradient lemma for the middle band

Paper: `qgeo/paper/main.tex`. Model display line 100 (`H(k) = Σ c_R e^{ik·R}`, `c_{−R} = c_R^†`),
isolated band and direct gap lines 103 to 105, total width `W` line 106, `r = D/W` line 108;
the three band family lines 349 to 357 (matrix `H(k)`, `ρ₁`), Theorem `thm:three`(a) line 363
("the middle band is isolated, its gap is `D = ρ` exactly", `W(ρ)`, `W₀ ≥ 4(κ+1)μ`); Lemma
`lem:gradient` lines 692 to 697 (`tr g ≤ d²W²/(2D²)` at every `k`, hence `Λ²`).

This file joins the explicit model `ThreeBand.H μ κ ρ kx ky` with the general theory of
`PaperForm.RangeDHam` and `GradientClosed`.

## Main results
1. `boxE_C3`: `ThreeBand.H μ κ ρ kx ky` **is** the box polynomial `boxE 1 (C3 μ κ ρ)` (range
   `d = 1`), with the nine hopping matrices `C3 μ κ ρ m n` written out (`C3_values`: the five
   nonzero ones `c_{(0,0)}`, `c_{(±1,0)}`, `c_{(0,±1)}`; the four corners vanish). The hopping
   condition `c_{−R} = c_R^†` (`C3_hop`) follows from Hermiticity of `H`.
2. `Mexact hμ hκ hρ : RangeDHam 3 1`: the model with spectral interval
   `[min_k E₁, max_k E₃]`, i.e. `W = Wtot μ κ ρ` (`ThreeBandWidth.Wtot`), which is exactly the
   paper's `W = max_k E_N − min_k E_1` (line 106), for every `μ > 0`, `κ > 1`, `ρ > 0`. This is the
   best width the files give. Explicit dependence on `μ, κ, ρ`: `W_bounds`,
   `4(κ+1)μ ≤ W₀ ≤ W(ρ) ≤ min(W₀ + 2ρ, 4(κ+1)μ + 2√2 + 2ρ)`; the upper bound `≤ 4(κ+1)μ+2√2+2ρ`
   is new here (the files had only the lower bound on `W₀` and `W − W₀ ≤ 2ρ`).
3. `isolated_middle`: for `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁`, at **every** `k`, `E₂(k)` is an isolated
   simple eigenvalue of `H(k)` with gap `ρ` (`GradientFull.IsolatedSimple`), with unit eigenvector
   `ψ2 μ κ ρ k`: the normalised `Vvec` of `ThreeBandLemmas` where `Vvec ≠ 0` (`ψ2_eq_V`, i.e.
   `k ≠ 0` on the torus), and `e₀ = (1, 0, 0)` where `Vvec = 0` (`k = 0`, `ψ2_eq_e0`).
4. `middle_gradient` (Lemma `lem:gradient`, line 693, at every `k`): a local differentiable unit
   eigenvector field of `E₂` exists, and every such field has `tr g(k) ≤ W²/(2ρ²)`, `W = Wtot μ κ ρ`.
   `middle_gradient_sup` (line 693 "Hence `Λ²`"): a pointwise `tr g` function of the middle band
   exists and every one has `⨆_k tr g ≤ W²/(2ρ²)`. `middle_gradient_explicit`,
   `middle_gradient_sup_explicit`: the same with `W` replaced by `4(κ+1)μ + 2√2 + 2ρ`.
   All statements are about `toEuclideanCLM (ThreeBand.H μ κ ρ k.1 k.2)`; no abstract hypothesis
   is left beyond `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁` (those of `middle_gap`).

## Remarks on the hypotheses of the general theory against the model
* Isolation is needed only pointwise and with an arbitrary pointwise eigenvector choice; the zero
  of `Vvec` at `k = 0` (the zero that carries the Chern number) is therefore no obstacle: at
  `k = 0` the eigenvector `e₀` is used. No global frame is needed, none exists (`|C| = 1`).
* `D = ρ` is the best gap constant at `k = 0` (`spectrum_at_zero`: gaps exactly `ρ` there), so the
  theory cannot give a better `D` for this band.
* `ρ ≤ ρ₁` enters only through `middle_gap`; the width interval (`Mexact`) needs only `ρ > 0`.
* The resulting bound is `W²/(2ρ²) ≥ 8(κ+1)²μ²/ρ²`; nothing is claimed about sharpness.

## Stays on paper
The Chern number, Theorem `thm:three`(b), (c), (d). `max_k tr g` is bounded as a supremum (as in
`GradientClosed.lem_gradient_sup`); attainment is not proved.
-/

namespace Qgeo.ThreeBandGradient

open Polynomial Filter Topology
open Qgeo.ThreeBand Qgeo.ThreeBandWidth Qgeo.ThreeBandLemmas
open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig Qgeo.PaperForm Qgeo.GradientClosed
open Module.End

noncomputable section

/-! ## 1. A Hermitian `3 × 3` matrix with sorted simple spectrum: the operator facts -/

section Bridge

variable {A : Matrix (Fin 3) (Fin 3) ℂ}

theorem eig_root (hA : A.IsHermitian) (i : Fin 3) :
    A.charpoly.eval ((hA.eigenvalues i : ℝ) : ℂ) = 0 := by
  rw [hA.charpoly_eq, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [eval_sub, eval_X, eval_C]
  exact sub_self _

theorem real_root_mem {a b c t : ℝ}
    (h : A.charpoly = (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) * (Polynomial.X - Polynomial.C (c : ℂ)))
    (ht : A.charpoly.eval (t : ℂ) = 0) : t = a ∨ t = b ∨ t = c := by
  rw [h] at ht
  simp only [eval_mul, eval_sub, eval_X, eval_C] at ht
  have ht' : (t - a) * (t - b) * (t - c) = 0 := by exact_mod_cast ht
  rcases mul_eq_zero.1 ht' with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · left; linarith
    · right; left; linarith
  · right; right; linarith

/-- Every eigenvalue of a Hermitian `A` with charpoly `(X−a)(X−b)(X−c)`, `a ≤ b ≤ c`, lies in
`[a, c]` (for any proof `hA` of Hermiticity). -/
theorem eigenvalue_mem (hA : A.IsHermitian) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : A.charpoly = (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) * (Polynomial.X - Polynomial.C (c : ℂ))) (i : Fin 3) :
    a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ c := by
  rcases real_root_mem h (eig_root hA i) with h1 | h1 | h1 <;> rw [h1] <;>
    exact ⟨by linarith, by linarith⟩

theorem charpoly_clm (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ((Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A :
      EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3)) :
        EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)).charpoly = A.charpoly := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.charpoly_toLin A _

/-- **Isolated simple middle eigenvalue from the characteristic polynomial.** If
`A.charpoly = (X−a)(X−b)(X−c)` with `D ≤ b − a`, `D ≤ c − b`, `D > 0`, and `v ≠ 0` is an eigenvector
of `b`, then `IsolatedSimple A b v D`. No Hermiticity is used. -/
theorem isolated_of_sorted {a b c D : ℝ}
    (h : A.charpoly = (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) * (Polynomial.X - Polynomial.C (c : ℂ)))
    (hD : 0 < D) (hab : D ≤ b - a) (hbc : D ≤ c - b)
    (v : EuclideanSpace ℂ (Fin 3)) (hv : v ≠ 0)
    (heig : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A v = (b : ℂ) • v) :
    IsolatedSimple (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A) b v D := by
  obtain ⟨T, hT⟩ : ∃ T, T = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) A := ⟨_, rfl⟩
  rw [← hT] at heig ⊢
  have hcp : (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)).charpoly =
      (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) * (Polynomial.X - Polynomial.C (c : ℂ)) := by
    rw [hT, charpoly_clm, h]
  have hba : b ≠ a := ne_of_gt (by linarith)
  have hbc' : b ≠ c := ne_of_lt (by linarith)
  have hba' : (b : ℂ) ≠ (a : ℂ) := by exact_mod_cast hba
  have hbc'' : (b : ℂ) ≠ (c : ℂ) := by exact_mod_cast hbc'
  refine ⟨?_, ?_⟩
  · have hle : Submodule.span ℂ {v} ≤
        eigenspace (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) (b : ℂ) := by
      rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mem_eigenspace_iff.2 heig
    have h1 : (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) ≠ 0 :=
      mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    have h2 : (Polynomial.X - Polynomial.C (a : ℂ)) * (Polynomial.X - Polynomial.C (b : ℂ)) * (Polynomial.X - Polynomial.C (c : ℂ)) ≠ 0 :=
      mul_ne_zero h1 (X_sub_C_ne_zero _)
    have hmult : (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)).charpoly.rootMultiplicity
        (b : ℂ) = 1 := by
      rw [hcp, rootMultiplicity_mul h2, rootMultiplicity_mul h1, rootMultiplicity_X_sub_C,
        rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
      simp [hba', hbc'']
    have hfin : Module.finrank ℂ
        (eigenspace (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) (b : ℂ)) ≤
        Module.finrank ℂ (Submodule.span ℂ {v}) := by
      rw [finrank_span_singleton hv]
      have := LinearMap.finrank_eigenspace_le
        (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) (b : ℂ)
      rw [hmult] at this
      exact this
    exact (Submodule.eq_of_le_of_finrank_le hle hfin).symm
  · intro μ' hμ hne
    have hroot := (hasEigenvalue_iff_isRoot_charpoly
      (T : EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) μ').1 hμ
    rw [hcp, Polynomial.IsRoot.def] at hroot
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hroot
    rcases mul_eq_zero.1 hroot with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [sub_eq_zero.1 h2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg (by linarith)]
        linarith
      · exact absurd (sub_eq_zero.1 h2) hne
    · rw [sub_eq_zero.1 h1, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith

end Bridge

/-! ## 2. `ThreeBand.H` is a range 1 trigonometric Hamiltonian -/

/-- Coefficients of the constant function `1`. -/
def s1 (m n : ℤ) : ℂ := if m = 0 ∧ n = 0 then 1 else 0

/-- The box sum `Σ_{|m|,|n| ≤ 1} e^{i(m kₓ + n k_y)} s(m, n)` of scalar coefficients. -/
def bsum (x y : ℝ) (s : ℤ → ℤ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ), ∑ n ∈ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ),
    Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ))) * s m n

theorem boxE_apply {N : ℕ} (C' : ℤ → ℤ → Ent N) (x y : ℝ) (i j : Fin N) :
    boxE 1 C' x y i j = bsum x y (fun m n => C' m n i j) := by
  unfold bsum
  simp [BernsteinMatrix.boxE, Finset.sum_apply]

theorem bsum_add (x y : ℝ) (s t : ℤ → ℤ → ℂ) :
    bsum x y (fun m n => s m n + t m n) = bsum x y s + bsum x y t := by
  unfold bsum
  simp only [mul_add, Finset.sum_add_distrib]

theorem bsum_mul (x y : ℝ) (p : ℂ) (s : ℤ → ℤ → ℂ) :
    bsum x y (fun m n => p * s m n) = p * bsum x y s := by
  unfold bsum
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem bsum_s00 (x y : ℝ) : bsum x y LemmaGTrig.s00 = ((LemmaGTrig.dzq x y : ℝ) : ℂ) := by
  have h := congrFun (congrFun (LemmaGTrig.boxE_Cq x y) 0) 0
  rw [boxE_apply] at h
  have hc : (fun m n => LemmaGTrig.Cq m n 0 0) = LemmaGTrig.s00 := by
    funext m n; simp [LemmaGTrig.Cq]
  rw [hc] at h
  rw [h]; simp [LemmaGTrig.Hq]

theorem bsum_s10 (x y : ℝ) : bsum x y LemmaGTrig.s10 = qfun x y := by
  have h := congrFun (congrFun (LemmaGTrig.boxE_Cq x y) 1) 0
  rw [boxE_apply] at h
  have hc : (fun m n => LemmaGTrig.Cq m n 1 0) = LemmaGTrig.s10 := by
    funext m n; simp [LemmaGTrig.Cq]
  rw [hc] at h
  rw [h]; simp [LemmaGTrig.Hq, qfun]

theorem bsum_s01 (x y : ℝ) : bsum x y LemmaGTrig.s01 = (starRingEnd ℂ) (qfun x y) := by
  have h := congrFun (congrFun (LemmaGTrig.boxE_Cq x y) 0) 1
  rw [boxE_apply] at h
  have hc : (fun m n => LemmaGTrig.Cq m n 0 1) = LemmaGTrig.s01 := by
    funext m n; simp [LemmaGTrig.Cq]
  rw [hc] at h
  rw [h]; simp [LemmaGTrig.Hq, qfun, -Complex.ofReal_sin]; ring

theorem bsum_s1 (x y : ℝ) : bsum x y s1 = 1 := by
  unfold bsum
  rw [LemmaGTrig.sum9]
  simp [s1, Finset.sum_insert]

/-- One entry of a hopping matrix as a combination of the four coefficient patterns. -/
def lc (p q r t : ℂ) (m n : ℤ) : ℂ :=
  p * LemmaGTrig.s00 m n + q * s1 m n + r * LemmaGTrig.s10 m n + t * LemmaGTrig.s01 m n

theorem bsum_lc (x y : ℝ) (p q r t : ℂ) :
    bsum x y (lc p q r t) = p * ((LemmaGTrig.dzq x y : ℝ) : ℂ) + q * 1 + r * qfun x y +
      t * (starRingEnd ℂ) (qfun x y) := by
  have e : lc p q r t = fun m n => (fun m n => (fun m n => p * LemmaGTrig.s00 m n + q * s1 m n) m n
      + r * LemmaGTrig.s10 m n) m n + t * LemmaGTrig.s01 m n := rfl
  rw [e, bsum_add, bsum_add, bsum_add, bsum_mul, bsum_mul, bsum_mul, bsum_mul, bsum_s00, bsum_s1,
    bsum_s10, bsum_s01]

/-- The coefficient table: entry `(i, j)` of `c_R` is `lc p q r t R` with `(p, q, r, t)` below,
where `m = −μ (cos kₓ + cos k_y − 3/2) + μ/2`, `q`, `q̄` have the coefficients `s10`, `s01`. -/
def coef (μ κ ρ : ℝ) : Fin 3 → Fin 3 → ℂ × ℂ × ℂ × ℂ :=
  ![![(-(μ : ℂ), (μ : ℂ) / 2, 0, 0), (0, 0, 0, 0), (0, 0, 0, -1)],
    ![(0, 0, 0, 0), ((μ : ℂ), -(μ : ℂ) / 2, 0, 0), (0, (ρ : ℂ), 0, 0)],
    ![(0, 0, -1, 0), (0, (ρ : ℂ), 0, 0), ((κ : ℂ) * μ, -((κ : ℂ) * μ) / 2, 0, 0)]]

/-- **The hopping matrices `c_R` of the three band model** (main.tex line 100 for lines 351 to
353), `R = (m, n)`, `|m|, |n| ≤ 1`. Written out in `C3_values`. -/
def C3 (μ κ ρ : ℝ) : ℤ → ℤ → Ent 3 := fun m n i j =>
  lc (coef μ κ ρ i j).1 (coef μ κ ρ i j).2.1 (coef μ κ ρ i j).2.2.1 (coef μ κ ρ i j).2.2.2 m n

/-- **`ThreeBand.H` is the range 1 box polynomial of `C3`** (main.tex line 100 and lines 351 to
353): `H(k) = Σ_{|m|,|n| ≤ 1} e^{i(m kₓ + n k_y)} c_{(m,n)}`. -/
theorem boxE_C3 (μ κ ρ x y : ℝ) :
    Matrix.of (boxE 1 (C3 μ κ ρ) x y) = ThreeBand.H μ κ ρ x y := by
  ext i j
  rw [Matrix.of_apply, boxE_apply]
  have hlc : (fun m n => C3 μ κ ρ m n i j) = lc (coef μ κ ρ i j).1 (coef μ κ ρ i j).2.1
      (coef μ κ ρ i j).2.2.1 (coef μ κ ρ i j).2.2.2 := rfl
  rw [hlc, bsum_lc]
  fin_cases i <;> fin_cases j <;>
    simp [coef, ThreeBand.H, LemmaGTrig.dzq, mfun] <;> ring

/-- **The hopping matrices, written out**: `c_{(0,0)}`, `c_{(±1,0)}`, `c_{(0,±1)}`; the four
corners `c_{(±1,±1)}` vanish. -/
theorem C3_values (μ κ ρ : ℝ) :
    Matrix.of (C3 μ κ ρ 0 0) =
        !![2 * (μ : ℂ), 0, 0; 0, -2 * (μ : ℂ), (ρ : ℂ); 0, (ρ : ℂ), -2 * (κ : ℂ) * μ] ∧
      Matrix.of (C3 μ κ ρ 1 0) =
        !![-(μ : ℂ) / 2, 0, Complex.I / 2; 0, (μ : ℂ) / 2, 0;
          Complex.I / 2, 0, (κ : ℂ) * μ / 2] ∧
      Matrix.of (C3 μ κ ρ (-1) 0) =
        !![-(μ : ℂ) / 2, 0, -Complex.I / 2; 0, (μ : ℂ) / 2, 0;
          -Complex.I / 2, 0, (κ : ℂ) * μ / 2] ∧
      Matrix.of (C3 μ κ ρ 0 1) =
        !![-(μ : ℂ) / 2, 0, 1 / 2; 0, (μ : ℂ) / 2, 0; -1 / 2, 0, (κ : ℂ) * μ / 2] ∧
      Matrix.of (C3 μ κ ρ 0 (-1)) =
        !![-(μ : ℂ) / 2, 0, -1 / 2; 0, (μ : ℂ) / 2, 0; 1 / 2, 0, (κ : ℂ) * μ / 2] ∧
      C3 μ κ ρ 1 1 = 0 ∧ C3 μ κ ρ 1 (-1) = 0 ∧ C3 μ κ ρ (-1) 1 = 0 ∧ C3 μ κ ρ (-1) (-1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [C3, lc, coef, s1, LemmaGTrig.s00, LemmaGTrig.s10, LemmaGTrig.s01] <;> ring)

theorem C3_herm (μ κ ρ x y : ℝ) : (Matrix.of (boxE 1 (C3 μ κ ρ) x y)).IsHermitian := by
  rw [boxE_C3]; exact H_isHermitian μ κ ρ x y

/-- **Hopping condition `c_{−R} = c_R^†`** (main.tex line 100) for `C3`, on the box. -/
theorem C3_hop (μ κ ρ : ℝ) : BoxHermitian.HermCoeff 1 (C3 μ κ ρ) :=
  BoxHermitian.hermCoeff_of_isHermitian 1 (C3 μ κ ρ) (C3_herm μ κ ρ)

theorem Hop_C3 (μ κ ρ : ℝ) (k : ℝ × ℝ) :
    Hop 1 (C3 μ κ ρ) k = Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2) := by
  show Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (Matrix.of (boxE 1 (C3 μ κ ρ) k.1 k.2)) = _
  rw [boxE_C3]

/-! ## 3. The spectral interval -/

theorem bdd_top {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) : BddAbove (topR μ κ ρ) := by
  obtain ⟨⟨k3, hk3⟩, -⟩ := attain_zero hμ hκ
  exact (sSup_shift (f := fun k : ℝ × ℝ => E3 μ κ ρ k.1 k.2)
    (g := fun k : ℝ × ℝ => E3 μ κ 0 k.1 k.2) hk3.bddAbove
    (fun k => (top_bot_shift hμ hκ hρ k.1 k.2).1)
    (fun k => (top_bot_shift hμ hκ hρ k.1 k.2).2.1)).1

theorem bdd_bot {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) : BddBelow (botR μ κ ρ) := by
  obtain ⟨-, ⟨k1, hk1⟩⟩ := attain_zero hμ hκ
  exact (sInf_shift (f := fun k : ℝ × ℝ => E1 μ κ ρ k.1 k.2)
    (g := fun k : ℝ × ℝ => E1 μ κ 0 k.1 k.2) hk1.bddBelow
    (fun k => (top_bot_shift hμ hκ hρ k.1 k.2).2.2.2)
    (fun k => (top_bot_shift hμ hκ hρ k.1 k.2).2.2.1)).1

theorem eig_mem_E (μ κ ρ x y : ℝ) (hA : (Matrix.of (boxE 1 (C3 μ κ ρ) x y)).IsHermitian)
    (i : Fin 3) : E1 μ κ ρ x y ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ E3 μ κ ρ x y := by
  have hcp : (Matrix.of (boxE 1 (C3 μ κ ρ) x y)).charpoly =
      (Polynomial.X - Polynomial.C ((E1 μ κ ρ x y : ℝ) : ℂ)) * (Polynomial.X - Polynomial.C ((E2 μ κ ρ x y : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C ((E3 μ κ ρ x y : ℝ) : ℂ)) := by
    rw [boxE_C3]; exact E_charpoly μ κ ρ x y
  obtain ⟨h1, h2⟩ := E_sorted μ κ ρ x y
  exact eigenvalue_mem hA h1 h2 hcp i

/-- **The three band model as a `RangeDHam 3 1`** (main.tex lines 100 and 106), for `μ > 0`,
`κ > 1`, `ρ > 0`: hopping matrices `C3 μ κ ρ`, spectral interval `[min_k E₁, max_k E₃]`, so
`W = Wtot μ κ ρ = max_k E₃ − min_k E₁` is the paper's total width (line 106) itself. -/
def Mexact {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) : RangeDHam 3 1 where
  C := C3 μ κ ρ
  hop := C3_hop μ κ ρ
  a := sInf (botR μ κ ρ)
  W := Wtot μ κ ρ
  width x y i := by
    obtain ⟨h1, h2⟩ := eig_mem_E μ κ ρ x y
      (BoxHermitian.isHermitian_of_hermCoeff 1 (C3 μ κ ρ) (C3_hop μ κ ρ) x y) i
    have hb : sInf (botR μ κ ρ) ≤ E1 μ κ ρ x y := csInf_le (bdd_bot hμ hκ hρ) ⟨(x, y), rfl⟩
    have ht : E3 μ κ ρ x y ≤ sSup (topR μ κ ρ) := le_csSup (bdd_top hμ hκ hρ) ⟨(x, y), rfl⟩
    unfold Wtot
    constructor <;> linarith

/-! ### Explicit bounds on `W` -/

theorem Qfun_le_two (x y : ℝ) : Qfun x y ≤ 2 := by
  unfold Qfun
  have := Real.sin_sq_le_one x
  have := Real.sin_sq_le_one y
  linarith

theorem mfun_le {μ : ℝ} (hμ : 0 < μ) (x y : ℝ) : mfun μ x y ≤ 4 * μ := by
  unfold mfun
  have h1 := Real.neg_one_le_cos x
  have h2 := Real.neg_one_le_cos y
  nlinarith [mul_nonneg hμ.le (by linarith : (0 : ℝ) ≤ 2 + Real.cos x + Real.cos y)]

theorem Sroot_le {m Q κ : ℝ} (hκ : 1 < κ) (hm : 0 ≤ m) (hQ2 : Q ≤ 2) :
    Sroot m Q κ ≤ (κ + 1) * m + 2 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hk : 0 ≤ (κ + 1) * m := mul_nonneg (by linarith) hm
  have hpos : 0 ≤ (κ + 1) * m + 2 * Real.sqrt 2 := by linarith
  unfold Sroot
  calc Real.sqrt ((κ + 1) ^ 2 * m ^ 2 + 4 * Q)
      ≤ Real.sqrt (((κ + 1) * m + 2 * Real.sqrt 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hk hs0])
    _ = (κ + 1) * m + 2 * Real.sqrt 2 := Real.sqrt_sq hpos

theorem E3_le_expl {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (x y : ℝ) :
    E3 μ κ ρ x y ≤ 4 * μ + Real.sqrt 2 + ρ := by
  obtain ⟨-, -, z3⟩ := E_zero hμ hκ x y
  obtain ⟨-, t2, -, -⟩ := top_bot_shift hμ hκ hρ x y
  have hm := mfun_nonneg hμ x y
  have hm4 := mfun_le hμ x y
  have hS := Sroot_le hκ hm (Qfun_le_two x y)
  rw [z3] at t2
  unfold tp at t2
  linarith

theorem E1_ge_expl {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (x y : ℝ) :
    -(4 * κ * μ + Real.sqrt 2 + ρ) ≤ E1 μ κ ρ x y := by
  obtain ⟨z1, -, -⟩ := E_zero hμ hκ x y
  obtain ⟨-, -, t3, -⟩ := top_bot_shift hμ hκ hρ x y
  have hm := mfun_nonneg hμ x y
  have hm4 := mfun_le hμ x y
  have hS := Sroot_le hκ hm (Qfun_le_two x y)
  have hk := mul_nonneg (by linarith : (0 : ℝ) ≤ κ) (by linarith : 0 ≤ 4 * μ - mfun μ x y)
  rw [z1] at t3
  unfold tm at t3
  nlinarith

/-- **Explicit width bounds** (main.tex line 363, line 106): for `μ > 0`, `κ > 1`, `ρ > 0`,
`4(κ+1)μ ≤ W₀ ≤ W(ρ) ≤ W₀ + 2ρ` and `W(ρ) ≤ 4(κ+1)μ + 2√2 + 2ρ`. -/
theorem W_bounds {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) :
    4 * (κ + 1) * μ ≤ Wtot μ κ 0 ∧ Wtot μ κ 0 ≤ Wtot μ κ ρ ∧ Wtot μ κ ρ ≤ Wtot μ κ 0 + 2 * ρ ∧
      Wtot μ κ ρ ≤ 4 * (κ + 1) * μ + 2 * Real.sqrt 2 + 2 * ρ := by
  have hs : sSup (topR μ κ ρ) ≤ 4 * μ + Real.sqrt 2 + ρ := by
    unfold topR
    exact csSup_le (Set.range_nonempty _) (by
      rintro _ ⟨k, rfl⟩
      exact E3_le_expl hμ hκ hρ k.1 k.2)
  have hi : -(4 * κ * μ + Real.sqrt 2 + ρ) ≤ sInf (botR μ κ ρ) := by
    unfold botR
    exact le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨k, rfl⟩
      exact E1_ge_expl hμ hκ hρ k.1 k.2)
  obtain ⟨w1, w2⟩ := width_shift hμ hκ hρ.le
  refine ⟨W0_lower hμ hκ, by linarith, by linarith, ?_⟩
  unfold Wtot
  linarith

/-! ## 4. Isolation of the middle band at every `k` -/

/-- The unnormalised eigenvector: `Vvec` (`ThreeBandLemmas`, main.tex line 777) where it does not
vanish, `e₀ = (1, 0, 0)` where it does (that is `k = 0`, `vec_eq_zero_iff_origin`). -/
def uvec (μ κ ρ x y : ℝ) : Fin 3 → ℂ :=
  if Vvec μ κ ρ x y (E2 μ κ ρ x y) = 0 then ![1, 0, 0] else Vvec μ κ ρ x y (E2 μ κ ρ x y)

/-- The unit eigenvector of the middle band at `k`. -/
def ψ2 (μ κ ρ : ℝ) (k : ℝ × ℝ) : EuclideanSpace ℂ (Fin 3) :=
  ((‖WithLp.toLp 2 (uvec μ κ ρ k.1 k.2)‖⁻¹ : ℝ) : ℂ) • WithLp.toLp 2 (uvec μ κ ρ k.1 k.2)

theorem uvec_ne (μ κ ρ x y : ℝ) : uvec μ κ ρ x y ≠ 0 := by
  unfold uvec
  split_ifs with h
  · intro h0
    have := congrFun h0 0
    simp at this
  · exact h

theorem toLp_uvec_ne (μ κ ρ x y : ℝ) : WithLp.toLp 2 (uvec μ κ ρ x y) ≠ 0 := by
  intro h
  apply uvec_ne μ κ ρ x y
  have := congrArg WithLp.ofLp h
  simpa using this

theorem ψ2_norm (μ κ ρ : ℝ) (k : ℝ × ℝ) : ‖ψ2 μ κ ρ k‖ = 1 := by
  unfold ψ2
  have hv := toLp_uvec_ne μ κ ρ k.1 k.2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]

theorem ψ2_ne (μ κ ρ : ℝ) (k : ℝ × ℝ) : ψ2 μ κ ρ k ≠ 0 := by
  intro h
  have := ψ2_norm μ κ ρ k
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem uvec_eig {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (ρ x y : ℝ) :
    (ThreeBand.H μ κ ρ x y).mulVec (uvec μ κ ρ x y) = (E2 μ κ ρ x y : ℂ) • uvec μ κ ρ x y := by
  unfold uvec
  split_ifs with hV
  · obtain ⟨hq, hE⟩ := ((vec_eq_zero_iff hμ hκ ρ x y).2).1 hV
    funext i
    fin_cases i <;>
      simp [ThreeBand.H, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hq, hE]
  · exact (lem_3vec hμ hκ ρ x y).1

theorem ψ2_eig {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (ρ : ℝ) (k : ℝ × ℝ) :
    Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2) (ψ2 μ κ ρ k) =
      (E2 μ κ ρ k.1 k.2 : ℂ) • ψ2 μ κ ρ k := by
  have h1 : Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2)
      (WithLp.toLp 2 (uvec μ κ ρ k.1 k.2)) =
      (E2 μ κ ρ k.1 k.2 : ℂ) • WithLp.toLp 2 (uvec μ κ ρ k.1 k.2) := by
    rw [Matrix.toEuclideanCLM_toLp, uvec_eig hμ hκ ρ k.1 k.2]
    rfl
  unfold ψ2
  rw [map_smul, h1, smul_comm]

/-- Where `Vvec ≠ 0` (equivalently `k ≠ 0` on the torus, for `0 < ρ ≤ ρ₁`), `ψ2` is the
normalised `Vvec` of `ThreeBandLemmas` (main.tex line 777). -/
theorem ψ2_eq_V (μ κ ρ : ℝ) (k : ℝ × ℝ) (hV : Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2) ≠ 0) :
    ψ2 μ κ ρ k = ((‖WithLp.toLp 2 (Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2))‖⁻¹ : ℝ) : ℂ) •
      WithLp.toLp 2 (Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2)) := by
  unfold ψ2 uvec
  simp only [hV, ↓reduceIte]

/-- Where `Vvec = 0` (`k = 0` on the torus), `ψ2` is the normalised `e₀`. -/
theorem ψ2_eq_e0 (μ κ ρ : ℝ) (k : ℝ × ℝ) (hV : Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2) = 0) :
    ψ2 μ κ ρ k = ((‖WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℂ)‖⁻¹ : ℝ) : ℂ) •
      WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℂ) := by
  unfold ψ2 uvec
  simp only [hV, ↓reduceIte]

/-- **The middle band is isolated with gap `ρ` at every `k`** (Theorem `thm:three`(a), main.tex
line 363; isolated band lines 103 to 105), as `IsolatedSimple` for the operator of
`ThreeBand.H μ κ ρ k`: for `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁`, `E₂(k)` is a simple eigenvalue with
eigenvector `ψ2 μ κ ρ k`, and every other eigenvalue is at distance `≥ ρ`. -/
theorem isolated_middle_H {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (k : ℝ × ℝ) :
    IsolatedSimple (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2))
      (E2 μ κ ρ k.1 k.2) (ψ2 μ κ ρ k) ρ := by
  obtain ⟨h12, h23⟩ := E_sorted μ κ ρ k.1 k.2
  obtain ⟨g1, g2, -, -⟩ := middle_gap hμ hκ hρ hρ1 k.1 k.2 h12 h23 (E_charpoly μ κ ρ k.1 k.2)
  exact isolated_of_sorted (E_charpoly μ κ ρ k.1 k.2) hρ g1 g2 (ψ2 μ κ ρ k) (ψ2_ne μ κ ρ k)
    (ψ2_eig hμ hκ ρ k)

/-- `isolated_middle_H` for the operator `Hop 1 (C3 μ κ ρ) k` of the general theory. -/
theorem isolated_middle {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (k : ℝ × ℝ) : IsolatedSimple (Hop 1 (C3 μ κ ρ) k) (E2 μ κ ρ k.1 k.2) (ψ2 μ κ ρ k) ρ := by
  rw [Hop_C3]
  exact isolated_middle_H hμ hκ hρ hρ1 k

/-- With the normalised `Vvec` itself, where it does not vanish. -/
theorem isolated_middle_V {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (k : ℝ × ℝ) (hk : ¬ (Real.cos k.1 = 1 ∧ Real.cos k.2 = 1)) :
    IsolatedSimple (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2))
      (E2 μ κ ρ k.1 k.2)
      (((‖WithLp.toLp 2 (Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2))‖⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2))) ρ := by
  have hV : Vvec μ κ ρ k.1 k.2 (E2 μ κ ρ k.1 k.2) ≠ 0 := fun h =>
    hk ((vec_eq_zero_iff_origin hμ hκ hρ hρ1 k.1 k.2).1 h)
  rw [← ψ2_eq_V μ κ ρ k hV]
  exact isolated_middle_H hμ hκ hρ hρ1 k

/-! ## 5. The gradient lemma for the middle band -/

theorem Hop_Mexact {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (k : ℝ × ℝ) :
    Hop 1 (Mexact hμ hκ hρ).C k =
      Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k.1 k.2) :=
  Hop_C3 μ κ ρ k

theorem bound_Mexact {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) :
    ((1 : ℕ) : ℝ) ^ 2 * (Mexact hμ hκ hρ).W ^ 2 / (2 * ρ ^ 2) = Wtot μ κ ρ ^ 2 / (2 * ρ ^ 2) := by
  rw [Nat.cast_one, one_pow, one_mul]
  rfl

/-- **Lemma `lem:gradient` for the middle band of the three band model** (main.tex line 693, at
every `k`), `D = ρ`, `d = 1`, `W = Wtot μ κ ρ = max_k E₃ − min_k E₁`.
Hypotheses: `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁` (main.tex line 363, those of `middle_gap`).
Conclusion (a): a local unit eigenvector field of `H` through `(E₂(k), ψ2(k))`, with eigenvalue
function `E`, both differentiable at `k`, exists. (b): every eigenvector field `ψ` of an eigenvalue
function `E` near `k`, with `E(k) = E₂(k)`, `‖ψ(k)‖ = 1`, both differentiable at `k`, has
`tr g(k) ≤ W²/(2ρ²)`. -/
theorem middle_gradient {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (k : ℝ × ℝ) :
    (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 3)), E k = E2 μ κ ρ k.1 k.2 ∧
      ψ k = ψ2 μ κ ρ k ∧ DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧
      (∀ᶠ k' in 𝓝 k, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k'.1 k'.2)
        (ψ k') = (E k' : ℂ) • ψ k') ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1)) ∧
    (∀ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 3)), E k = E2 μ κ ρ k.1 k.2 →
      ‖ψ k‖ = 1 → DifferentiableAt ℝ E k → DifferentiableAt ℝ ψ k →
      (∀ᶠ k' in 𝓝 k, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k'.1 k'.2)
        (ψ k') = (E k' : ℂ) • ψ k') →
      trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤ Wtot μ κ ρ ^ 2 / (2 * ρ ^ 2)) := by
  have h := lem_gradient_closed (Mexact hμ hκ hρ) k (E2 μ κ ρ k.1 k.2) (ψ2 μ κ ρ k) ρ hρ
    (ψ2_norm μ κ ρ k) (isolated_middle hμ hκ hρ hρ1 k)
  simp only [Hop_Mexact hμ hκ hρ] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun E ψ a b c e f => ?_⟩
  have := h2 E ψ a b c e f
  rw [bound_Mexact] at this
  exact this

/-- `tr g` of the middle band at every `k`, given pointwise by local fields (as
`GradientClosed.IsTrG`, written for `ThreeBand.H`; main.tex lines 113 to 115). -/
def IsTrGH (μ κ ρ : ℝ) (TG : ℝ × ℝ → ℝ) : Prop :=
  ∀ k, ∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 3)), E k = E2 μ κ ρ k.1 k.2 ∧
    DifferentiableAt ℝ E k ∧ DifferentiableAt ℝ ψ k ∧ (∀ᶠ k' in 𝓝 k, ‖ψ k'‖ = 1) ∧
    (∀ᶠ k' in 𝓝 k, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ) (ThreeBand.H μ κ ρ k'.1 k'.2)
      (ψ k') = (E k' : ℂ) • ψ k') ∧
    TG k = trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))

theorem isTrGH_iff {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (TG : ℝ × ℝ → ℝ) :
    IsTrGH μ κ ρ TG ↔ IsTrG (Mexact hμ hκ hρ) (fun k => E2 μ κ ρ k.1 k.2) TG := by
  unfold IsTrGH IsTrG
  simp only [Hop_Mexact hμ hκ hρ]

/-- **"Hence `Λ² ≤ W²/(2D²)`" for the middle band of the three band model** (main.tex line 693,
`Λ² = max_k tr g` line 121), `D = ρ`, `d = 1`, `W = Wtot μ κ ρ`. Hypotheses: `μ > 0`, `κ > 1`,
`0 < ρ ≤ ρ₁`. Conclusion: a pointwise `tr g` function of the middle band exists, and every one is
bounded above with `⨆_k tr g(k) ≤ W²/(2ρ²)`. -/
theorem middle_gradient_sup {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) :
    (∃ TG, IsTrGH μ κ ρ TG) ∧
    (∀ TG, IsTrGH μ κ ρ TG →
      BddAbove (Set.range TG) ∧ (⨆ k, TG k) ≤ Wtot μ κ ρ ^ 2 / (2 * ρ ^ 2)) := by
  obtain ⟨h1, h2⟩ := lem_gradient_sup (Mexact hμ hκ hρ) ρ hρ (fun k => E2 μ κ ρ k.1 k.2)
    (ψ2 μ κ ρ) (ψ2_norm μ κ ρ) (fun k => isolated_middle hμ hκ hρ hρ1 k)
  refine ⟨?_, fun TG hTG => ?_⟩
  · obtain ⟨TG, hTG⟩ := h1
    exact ⟨TG, (isTrGH_iff hμ hκ hρ TG).2 hTG⟩
  · have := h2 TG ((isTrGH_iff hμ hκ hρ TG).1 hTG)
    rw [bound_Mexact] at this
    exact this

theorem sq_bound {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) :
    Wtot μ κ ρ ^ 2 / (2 * ρ ^ 2) ≤
      (4 * (κ + 1) * μ + 2 * Real.sqrt 2 + 2 * ρ) ^ 2 / (2 * ρ ^ 2) := by
  obtain ⟨w0, w1, -, w3⟩ := W_bounds hμ hκ hρ
  have h0 : 0 ≤ Wtot μ κ ρ := by
    have : 0 ≤ 4 * (κ + 1) * μ := mul_nonneg (by linarith) hμ.le
    linarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 w3 2) (by positivity)

/-- `middle_gradient` (b) with the explicit width `4(κ+1)μ + 2√2 + 2ρ` (main.tex line 693). -/
theorem middle_gradient_explicit {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) (k : ℝ × ℝ)
    (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 3)) (hEk : E k = E2 μ κ ρ k.1 k.2)
    (hψ1 : ‖ψ k‖ = 1) (hEd : DifferentiableAt ℝ E k) (hψd : DifferentiableAt ℝ ψ k)
    (heig : ∀ᶠ k' in 𝓝 k, Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
      (ThreeBand.H μ κ ρ k'.1 k'.2) (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1)) ≤
      (4 * (κ + 1) * μ + 2 * Real.sqrt 2 + 2 * ρ) ^ 2 / (2 * ρ ^ 2) :=
  ((middle_gradient hμ hκ hρ hρ1 k).2 E ψ hEk hψ1 hEd hψd heig).trans (sq_bound hμ hκ hρ)

/-- `middle_gradient_sup` with the explicit width `4(κ+1)μ + 2√2 + 2ρ`. -/
theorem middle_gradient_sup_explicit {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) (TG : ℝ × ℝ → ℝ) (hTG : IsTrGH μ κ ρ TG) :
    (⨆ k, TG k) ≤ (4 * (κ + 1) * μ + 2 * Real.sqrt 2 + 2 * ρ) ^ 2 / (2 * ρ ^ 2) :=
  ((middle_gradient_sup hμ hκ hρ hρ1).2 TG hTG).2.trans (sq_bound hμ hκ hρ)

/-- The general `D ≤ W` (`GradientClosed.gap_le_width`, line 108) for the model: `ρ ≤ W(ρ)`. -/
theorem rho_le_W {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    ρ ≤ Wtot μ κ ρ :=
  gap_le_width (Mexact hμ hκ hρ) (by norm_num) 0 (E2 μ κ ρ (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2)
    (ψ2 μ κ ρ 0) ρ (ψ2_norm μ κ ρ 0) (isolated_middle hμ hκ hρ hρ1 0)

/-! ## 6. Non-vacuity: `μ = 1`, `κ = 2`, `ρ = 1/4` -/

/-- All hypotheses of `isolated_middle_H`, `middle_gradient`, `middle_gradient_sup` and the
explicit forms hold together at `μ = 1`, `κ = 2`, `ρ = 1/4` (`ρ₁ 1 2 = 1/3`); a pointwise `tr g`
function exists there, and the field of part (a) of `middle_gradient` satisfies the hypotheses of
part (b) at `k = 0`. -/
theorem instance_applied :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ ρ₁ 1 2 ∧
    (∃ TG, IsTrGH 1 2 (1 / 4) TG ∧
      (⨆ k, TG k) ≤ Wtot 1 2 (1 / 4) ^ 2 / (2 * (1 / 4) ^ 2) ∧
      (⨆ k, TG k) ≤ (4 * (2 + 1) * 1 + 2 * Real.sqrt 2 + 2 * (1 / 4)) ^ 2 / (2 * (1 / 4) ^ 2)) ∧
    (∃ (E : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin 3)),
      E 0 = E2 1 2 (1 / 4) (0 : ℝ × ℝ).1 (0 : ℝ × ℝ).2 ∧ ‖ψ 0‖ = 1 ∧
      DifferentiableAt ℝ E 0 ∧ DifferentiableAt ℝ ψ 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
        (ThreeBand.H 1 2 (1 / 4) k'.1 k'.2) (ψ k') = (E k' : ℂ) • ψ k') ∧
      trg (ψ 0) (fderiv ℝ ψ 0 (1, 0)) (fderiv ℝ ψ 0 (0, 1)) ≤
        Wtot 1 2 (1 / 4) ^ 2 / (2 * (1 / 4) ^ 2)) := by
  obtain ⟨hμ, hκ, hρ, hρ1⟩ := ThreeBandWidth.nonvacuous
  refine ⟨hμ, hκ, hρ, hρ1, ?_, ?_⟩
  · obtain ⟨⟨TG, hTG⟩, h2⟩ := middle_gradient_sup hμ hκ hρ hρ1
    exact ⟨TG, hTG, (h2 TG hTG).2, middle_gradient_sup_explicit hμ hκ hρ hρ1 TG hTG⟩
  · obtain ⟨⟨E, ψ, hE, hψ, hEd, hψd, heig, hunit⟩, h2⟩ := middle_gradient hμ hκ hρ hρ1 0
    have hψ1 : ‖ψ 0‖ = 1 := by rw [hψ]; exact ψ2_norm _ _ _ 0
    exact ⟨E, ψ, hE, hψ1, hEd, hψd, heig, h2 E ψ hE hψ1 hEd hψd heig⟩

end

end Qgeo.ThreeBandGradient

#print axioms Qgeo.ThreeBandGradient.boxE_C3
#print axioms Qgeo.ThreeBandGradient.C3_values
#print axioms Qgeo.ThreeBandGradient.C3_hop
#print axioms Qgeo.ThreeBandGradient.Mexact
#print axioms Qgeo.ThreeBandGradient.W_bounds
#print axioms Qgeo.ThreeBandGradient.isolated_middle_H
#print axioms Qgeo.ThreeBandGradient.isolated_middle
#print axioms Qgeo.ThreeBandGradient.isolated_middle_V
#print axioms Qgeo.ThreeBandGradient.middle_gradient
#print axioms Qgeo.ThreeBandGradient.middle_gradient_sup
#print axioms Qgeo.ThreeBandGradient.middle_gradient_explicit
#print axioms Qgeo.ThreeBandGradient.middle_gradient_sup_explicit
#print axioms Qgeo.ThreeBandGradient.rho_le_W
#print axioms Qgeo.ThreeBandGradient.instance_applied
