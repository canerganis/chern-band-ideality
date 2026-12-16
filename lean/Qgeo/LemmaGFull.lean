import Qgeo.KyFan
import Qgeo.MinPrinciple
import Qgeo.LemmaGAlgebra

/-!
# Lemma `lem:G` with Step 1 assembled

Paper: `qgeo/paper/main.tex`, Lemma `lem:G` (statement lines 801 to 807, proof lines 808 to 828).
`Qgeo/LemmaGAlgebra.lean` proves Steps 2 to 4 with the Step 1 inequality as a hypothesis;
`Qgeo/KyFan.lean` gives the scalar Ky Fan inequality; `Qgeo/MinPrinciple.lean` the minimum
principle under touching from above and `step1_bound`. This file assembles Step 1
(lines 812 to 817) and removes the Step 1 hypothesis.

## Model
* The disc lives in `ℂ ≅ ℝ²`; `Δ` is Mathlib's Laplacian (`∂²/∂x² + ∂²/∂y²`, see
  `MinPrinciple.laplacian_eq_sum_second_partials`). `lemG` of `LemmaGAlgebra` is stated on
  `LemmaG.Pt = EuclideanSpace ℝ (Fin 2)`; we pass to it through the isometry
  `Complex.orthonormalBasisOneI.repr` (only scalar infima and suprema over circles are transported).
* The family is `H : ℂ → Mat N` with `C²` entries: `ContDiff ℝ 2 (Hf H)`, where
  `Hf H k = (H k i j)_{i,j}` lives in the normed space `Fin N → Fin N → ℂ`. Hermiticity is carried
  by the eigen data `S : ∀ k, SortedEigen (H k)` (any choice of sorted orthonormal eigenvectors;
  `SortedEigen.isHermitian`), and every Hermitian family has such data (`ofHermitian`).
* `ΔH = lapMat H k`, the entrywise Laplacian (`lapMat_apply`).

## What the proof of Step 1 uses about `ΔH`
Only the spread of its numerical range on the open disc:
`⟨u, ΔH u⟩ − ⟨v, ΔH v⟩ ≤ 2K` for unit `u, v` (`step1_touch`, `step1`, `lemG_spread`).
The paper's `‖ΔH‖ ≤ d²W` (Lemma `lem:bernsteinmatrix`, line 815), in the form
`|⟨u, ΔH u⟩| ≤ d²W |u|²`, implies it with `K = d²W` (`lemG_full`). The spread form is strictly
weaker: it is invariant under `H ↦ H + f(k)·1` for any `C²` scalar `f`.

## Findings (none changes the paper's constants)
* The constant `d²Wρ²/2`, the weight `|k − c₀|²`, and `c₁ = 1 − θm/(m−1)`, `c_m = θ/(m−1)`
  come out exactly as written; `Δ v_x ≤ 0` is `c₁ + m c_m = 1`.
* Step 1 needs neither a simple lowest eigenvalue nor an isolated band: the Ky Fan equality holds
  for every choice of eigenvectors. Isolation only makes `D > 0`.
* Continuity of `φ` up to the circle (needed by the minimum principle) follows from the continuity
  of `H` alone, via Ky Fan applied both ways (`continuous_Spart`); no eigenvalue perturbation
  theory is needed. `t` itself need not be continuous (it depends on the eigenvector choice when
  `E₁` is degenerate), which is why `τ₂` is an infimum.
* The `max_∂[(1 − t)w_m + a_m]` of the lemma exists as a finite supremum (`bddAbove_sphere`), so
  the boundedness hypothesis of `LemmaG.lemG` is discharged.
* The bound on `ΔH` is needed only on the open disc; `H` is assumed `C²` on all of `ℂ`
  (the paper's `H` is a trigonometric polynomial).

Stays on paper: Lemma `lem:bernsteinmatrix` itself (that a degree `d` Bloch Hamiltonian of
width `W` has `‖ΔH‖ ≤ d²W`).
-/

namespace Qgeo.LemmaGFull

open Matrix Finset Metric Filter Topology InnerProductSpace Laplacian
open Qgeo.LemmaG
open Qgeo.MinPrinciple (TouchedFromAbove quad contDiff_quad laplacian_quad quad_one_one
  step1_bound laplacian_norm_sq_sub)

noncomputable section

/-! ## 1. Quadratic forms as real linear functionals of the matrix -/

section Forms

variable {N : ℕ}

theorem gform_eq_sum (M : Mat N) (v : Fin N → ℂ) :
    gform M v = (∑ i, ∑ j, star (v i) * M i j * v j).re := by
  unfold gform
  simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- `A ↦ ⟨v, A v⟩` as a real linear map on `Fin N → Fin N → ℂ`. -/
def gformLM (v : Fin N → ℂ) : (Fin N → Fin N → ℂ) →ₗ[ℝ] ℝ where
  toFun A := (∑ i, ∑ j, star (v i) * A i j * v j).re
  map_add' A B := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, Complex.add_re]
  map_smul' r A := by
    simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
    have h : ∀ i j, star (v i) * ((r : ℂ) * A i j) * v j = (r : ℂ) * (star (v i) * A i j * v j) :=
      fun i j => by ring
    simp only [h, ← Finset.mul_sum, Complex.re_ofReal_mul]

/-- The same functional, continuous. -/
def gformCLM (v : Fin N → ℂ) : (Fin N → Fin N → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (gformLM v)

theorem gformCLM_apply (v : Fin N → ℂ) (A : Fin N → Fin N → ℂ) :
    gformCLM v A = gform (Matrix.of A) v := by
  rw [gform_eq_sum]; rfl

/-- `|⟨v, A v⟩| ≤ N² ‖A‖` (sup norm) when every entry of `v` has modulus at most `1`. -/
theorem abs_gform_le (A : Fin N → Fin N → ℂ) (v : Fin N → ℂ) (hv : ∀ r, ‖v r‖ ≤ 1) :
    |gform (Matrix.of A) v| ≤ (N : ℝ) ^ 2 * ‖A‖ := by
  rw [gform_eq_sum]
  calc |(∑ i, ∑ j, star (v i) * Matrix.of A i j * v j).re|
      ≤ ‖∑ i, ∑ j, star (v i) * Matrix.of A i j * v j‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖star (v i) * Matrix.of A i j * v j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ‖A‖ := by
        gcongr with i _ j _
        rw [norm_mul, norm_mul, norm_star]
        have h3 : ‖A i j‖ ≤ ‖A‖ := (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
        have h4 : ‖Matrix.of A i j‖ = ‖A i j‖ := rfl
        rw [h4]
        calc ‖v i‖ * ‖A i j‖ * ‖v j‖ ≤ 1 * ‖A‖ * 1 := by
              gcongr
              · exact hv i
              · exact hv j
          _ = ‖A‖ := by ring
    _ = (N : ℝ) ^ 2 * ‖A‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Forms

/-! ## 2. The family, its entrywise Laplacian -/

section Family

variable {N : ℕ}

/-- The entries of `H(k)` as a point of the normed space `Fin N → Fin N → ℂ`. -/
def Hf (H : ℂ → Mat N) : ℂ → Fin N → Fin N → ℂ := fun k i j => H k i j

/-- `ΔH(k)`, the Laplacian of `H` taken entrywise (`lapMat_apply`). -/
def lapMat (H : ℂ → Mat N) (k : ℂ) : Mat N := Matrix.of (Δ (Hf H) k)

/-- `ΔH(k)` is the matrix of the Laplacians of the entries. -/
theorem lapMat_apply (H : ℂ → Mat N) (k : ℂ) (hH : ContDiffAt ℝ 2 (Hf H) k) (i j : Fin N) :
    lapMat H k i j = Δ (fun k => H k i j) k := by
  have h := hH.laplacian_CLM_comp_left
    (l := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => Fin N → ℂ) i))
  exact h.symm

theorem gform_eq_CLM (H : ℂ → Mat N) (v : Fin N → ℂ) (k : ℂ) :
    gform (H k) v = gformCLM v (Hf H k) := by
  rw [gformCLM_apply]; rfl

theorem gform_lapMat (H : ℂ → Mat N) (v : Fin N → ℂ) (k : ℂ) :
    gform (lapMat H k) v = gformCLM v (Δ (Hf H) k) := by
  rw [gformCLM_apply]; rfl

end Family

/-! ## 3. Unitary matrices, columns, and Ky Fan for sorted eigen data -/

section KyFanSorted

variable {N : ℕ}

theorem row_normSq {W : Mat N} (hW : W ∈ unitaryGroup (Fin N) ℂ) (i : Fin N) :
    ∑ j, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.mp hW) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 := congrArg Complex.re h
  rw [Complex.re_sum] at h1
  simpa [Complex.normSq_apply, Complex.mul_re] using h1

theorem col_normSq {W : Mat N} (hW : W ∈ unitaryGroup (Fin N) ℂ) (j : Fin N) :
    ∑ i, Complex.normSq (W i j) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hW) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h
  have h1 := congrArg Complex.re h
  rw [Complex.re_sum] at h1
  simpa [Complex.normSq_apply, Complex.mul_re] using h1

theorem col_unit {V : Mat N} (hV : V ∈ unitaryGroup (Fin N) ℂ) (j : Fin N) :
    star (fun r => V r j) ⬝ᵥ (fun r => V r j) = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff'.mp hV) j) j
  simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, dotProduct] using h

theorem norm_entry_le_one {V : Mat N} (hV : V ∈ unitaryGroup (Fin N) ℂ) (r j : Fin N) :
    ‖V r j‖ ≤ 1 := by
  have h1 : Complex.normSq (V r j) ≤ 1 := by
    rw [← col_normSq hV j]
    exact Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (V i j)) (Finset.mem_univ r)
  rw [← Complex.sq_norm] at h1
  nlinarith [norm_nonneg (V r j)]

theorem mul_mem_unitary {N : ℕ} {U V : Mat N} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hV : V ∈ unitaryGroup (Fin N) ℂ) : star U * V ∈ unitaryGroup (Fin N) ℂ := by
  rw [mem_unitaryGroup_iff, star_mul, star_star, Matrix.mul_assoc, ← Matrix.mul_assoc V,
    mem_unitaryGroup_iff.mp hV, Matrix.one_mul, mem_unitaryGroup_iff'.mp hU]

variable {H : Mat N}

/-- `⟨v_j, H v_j⟩` for the `j`-th column of any matrix `V`, in the eigenbasis of `S`. -/
theorem gform_col (S : SortedEigen H) (V : Mat N) (j : Fin N) :
    gform H (fun r => V r j) = ∑ i, S.E i * Complex.normSq ((star S.U * V) i j) := by
  rw [S.gform_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [SortedEigen.p, SortedEigen.coef, mulVec, dotProduct, Matrix.mul_apply]

/-- `E_j = ⟨ψ_j, H ψ_j⟩`. -/
theorem E_eq_gform (S : SortedEigen H) (j : Fin N) : S.E j = gform H (fun r => S.U r j) := by
  rw [gform_col S S.U j, S.star_mul_U]
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
  simp

/-- **Ky Fan for sorted eigen data** (main.tex line 815): for every unitary `V`,
`E_1 + … + E_{m+1} ≤ Σ_{j ≤ m} ⟨v_j, H v_j⟩` (Lean index `m`, paper `S_{m+1}`). Proof through
`KyFan.scalar_kyFan` with the doubly substochastic weights `d_i = Σ_{j≤m} |(U*V)_{ij}|²`. -/
theorem kyFan_sorted (S : SortedEigen H) {V : Mat N} (hV : V ∈ unitaryGroup (Fin N) ℂ)
    (m : Fin N) : ∑ i ∈ Iic m, S.E i ≤ ∑ j ∈ Iic m, gform H (fun r => V r j) := by
  have hW := mul_mem_unitary S.U_mem hV
  set W := star S.U * V with hWdef
  rw [Finset.sum_congr rfl (fun j _ => gform_col S V j), Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  set d : Fin N → ℝ := fun i => ∑ j ∈ Iic m, Complex.normSq (W i j) with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hd1 : ∀ i, d i ≤ 1 := by
    intro i
    rw [← row_normSq hW i]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => Complex.normSq_nonneg _)
  have hsum : ∑ i, d i = ((m.val + 1 : ℕ) : ℝ) := by
    simp only [hd]
    rw [Finset.sum_comm]
    simp only [col_normSq hW, Finset.sum_const, Fin.card_Iic, nsmul_eq_mul, mul_one]
  have key := Qgeo.KyFan.scalar_kyFan S.E d S.mono hd0 hd1 hsum
  have hlow : Qgeo.KyFan.lowSum S.E (m.val + 1) = ∑ i ∈ Iic m, S.E i := by
    unfold Qgeo.KyFan.lowSum
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic,
      Fin.le_iff_val_le_val]
    omega
  rw [hlow] at key
  exact key

/-- **Equality in Ky Fan** at the frozen point: the columns of `S.U` give `S_{m+1}` exactly. -/
theorem kyFan_sorted_eq (S : SortedEigen H) (m : Fin N) :
    ∑ j ∈ Iic m, gform H (fun r => S.U r j) = ∑ i ∈ Iic m, S.E i :=
  Finset.sum_congr rfl fun j _ => (E_eq_gform S j).symm

end KyFanSorted

/-! ## 4. Every Hermitian matrix has sorted eigen data -/

section Exists

variable {N : ℕ}

/-- Sorted eigen data of a Hermitian matrix: Mathlib's eigenvector unitary with its columns
permuted by `Tuple.sort` of the eigenvalues. -/
def ofHermitian {H : Mat N} (hH : H.IsHermitian) : SortedEigen H where
  U := (hH.eigenvectorUnitary : Mat N).submatrix id (Tuple.sort hH.eigenvalues)
  U_mem := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      ← star_eq_conjTranspose, submatrix_mul_equiv,
      mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2, submatrix_id_id]
  E := hH.eigenvalues ∘ Tuple.sort hH.eigenvalues
  mono := Tuple.monotone_sort _
  eig := by
    have hspec := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have hVV : star (hH.eigenvectorUnitary : Mat N) * (hH.eigenvectorUnitary : Mat N) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    generalize (hH.eigenvectorUnitary : Mat N) = V at hspec hVV ⊢
    have hHV : H * V = V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      calc H * V = (V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * star V) * V := by
            rw [← hspec]
        _ = V * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (star V * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVV, Matrix.mul_one]
    calc H * V.submatrix id (Tuple.sort hH.eigenvalues)
        = (H * V).submatrix id (Tuple.sort hH.eigenvalues) := by
          rw [submatrix_mul H V id id _ Function.bijective_id, submatrix_id_id]
      _ = (V * diagonal (RCLike.ofReal ∘ hH.eigenvalues)).submatrix id
            (Tuple.sort hH.eigenvalues) := by rw [hHV]
      _ = V.submatrix id (Tuple.sort hH.eigenvalues) *
            (diagonal (RCLike.ofReal ∘ hH.eigenvalues)).submatrix (Tuple.sort hH.eigenvalues)
              (Tuple.sort hH.eigenvalues) := by rw [submatrix_mul_equiv]
      _ = _ := by rw [submatrix_diagonal_equiv]; rfl

theorem exists_sortedEigen {H : Mat N} (hH : H.IsHermitian) : Nonempty (SortedEigen H) :=
  ⟨ofHermitian hH⟩

end Exists

/-! ## 5. Continuity of `S_m` and bounds on the eigenvalues -/

section Continuity

variable {N : ℕ}

theorem gform_sub (H : ℂ → Mat N) (v : Fin N → ℂ) (k k' : ℂ) :
    gform (H k) v - gform (H k') v = gform (Matrix.of (Hf H k - Hf H k')) v := by
  rw [gform_eq_CLM, gform_eq_CLM, ← map_sub, gformCLM_apply]

/-- Ky Fan applied at `k` with the eigenvectors of `k'`:
`S_{m+1}(k) − S_{m+1}(k') ≤ N · N² ‖H(k) − H(k')‖`. -/
theorem Spart_lip (H : ℂ → Mat N) (S : ∀ k, SortedEigen (H k)) (m : Fin N) (k k' : ℂ) :
    ∑ i ∈ Iic m, (S k).E i - ∑ i ∈ Iic m, (S k').E i
      ≤ (N : ℝ) * ((N : ℝ) ^ 2 * ‖Hf H k - Hf H k'‖) := by
  have h1 := kyFan_sorted (S k) (S k').U_mem m
  have h2 := kyFan_sorted_eq (S k') m
  have h3 : ∀ j ∈ Iic m, gform (H k) (fun r => (S k').U r j) - gform (H k') (fun r => (S k').U r j)
      ≤ (N : ℝ) ^ 2 * ‖Hf H k - Hf H k'‖ := by
    intro j _
    rw [gform_sub]
    exact (le_abs_self _).trans
      (abs_gform_le _ _ fun r => norm_entry_le_one (S k').U_mem r j)
  have h4 := Finset.sum_le_card_nsmul _ _ _ h3
  rw [Finset.sum_sub_distrib, nsmul_eq_mul, Fin.card_Iic] at h4
  have hcard : ((m.val + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast m.isLt
  have hB : 0 ≤ (N : ℝ) ^ 2 * ‖Hf H k - Hf H k'‖ := by positivity
  have h5 := mul_le_mul_of_nonneg_right hcard hB
  push_cast at h4 h5
  linarith

/-- `k ↦ S_{m+1}(k)` is continuous when `H` is (main.tex line 815, "`φ` is continuous because
eigenvalues are"); proved from Ky Fan, without eigenvalue perturbation theory. -/
theorem continuous_Spart (H : ℂ → Mat N) (S : ∀ k, SortedEigen (H k)) (hc : Continuous (Hf H))
    (m : Fin N) : Continuous fun k => ∑ i ∈ Iic m, (S k).E i := by
  rw [Metric.continuous_iff]
  intro b ε hε
  have hC : (0 : ℝ) < (N : ℝ) ^ 3 + 1 := by positivity
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hc b (ε / ((N : ℝ) ^ 3 + 1)) (by positivity)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  have h1 := Spart_lip H S m a b
  have h2 := Spart_lip H S m b a
  have h3 := hδ' a ha
  rw [dist_eq_norm] at h3
  rw [norm_sub_rev] at h2
  have hx : ‖Hf H a - Hf H b‖ * ((N : ℝ) ^ 3 + 1) < ε := (lt_div_iff₀ hC).mp h3
  have hx0 := norm_nonneg (Hf H a - Hf H b)
  have e1 : (N : ℝ) * ((N : ℝ) ^ 2 * ‖Hf H a - Hf H b‖) + ‖Hf H a - Hf H b‖ =
      ‖Hf H a - Hf H b‖ * ((N : ℝ) ^ 3 + 1) := by ring
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- `|E_i(k)| ≤ N² ‖H(k)‖`. -/
theorem abs_E_le {H : Mat N} (S : SortedEigen H) (i : Fin N) :
    |S.E i| ≤ (N : ℝ) ^ 2 * ‖(fun a b => H a b : Fin N → Fin N → ℂ)‖ := by
  rw [E_eq_gform S i]
  exact abs_gform_le (fun a b => H a b) _ fun r => norm_entry_le_one S.U_mem r i

end Continuity

/-! ## 6. Step 1: touching from above and the bound at an interior point -/

section Step1

variable {n : ℕ}

/-- The frozen Ky Fan functional of Step 1 (main.tex line 813), as a continuous linear functional
of the matrix: `A ↦ c₁ tr(Π₁ A) + c_m tr(Π_m A) − ⟨e, A e⟩`, with `Π₁`, `Π_m` the projectors onto
the first `1` and `m` columns of `U` (Lean index `m`, paper `m + 1`). -/
def touchCLM (U : Mat (n + 2)) (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ) (m : Fin (n + 2)) :
    (Fin (n + 2) → Fin (n + 2) → ℂ) →L[ℝ] ℝ :=
  c₁ • ∑ j ∈ Iic (0 : Fin (n + 2)), gformCLM (fun r => U r j)
    + cm • ∑ j ∈ Iic m, gformCLM (fun r => U r j) - gformCLM e

theorem touchCLM_apply (U : Mat (n + 2)) (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ) (m : Fin (n + 2))
    (A : Fin (n + 2) → Fin (n + 2) → ℂ) :
    touchCLM U e c₁ cm m A =
      c₁ * ∑ j ∈ Iic (0 : Fin (n + 2)), gformCLM (fun r => U r j) A
        + cm * ∑ j ∈ Iic m, gformCLM (fun r => U r j) A - gformCLM e A := by
  simp [touchCLM]

/-- The touching function `v_x` of Step 1 (main.tex line 813). -/
def vTouch (H : ℂ → Mat (n + 2)) (U : Mat (n + 2)) (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ)
    (m : Fin (n + 2)) (K : ℝ) (c₀ : ℂ) : ℂ → ℝ :=
  (touchCLM U e c₁ cm m ∘ Hf H) - (K / 2) • quad 1 1 c₀

theorem vTouch_apply (H : ℂ → Mat (n + 2)) (U : Mat (n + 2)) (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ)
    (m : Fin (n + 2)) (K : ℝ) (c₀ k : ℂ) :
    vTouch H U e c₁ cm m K c₀ k =
      c₁ * ∑ j ∈ Iic (0 : Fin (n + 2)), gform (H k) (fun r => U r j)
        + cm * ∑ j ∈ Iic m, gform (H k) (fun r => U r j) - gform (H k) e
        - K / 2 * ‖k - c₀‖ ^ 2 := by
  simp only [vTouch, Pi.sub_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    touchCLM_apply, quad_one_one, gform_eq_CLM]

theorem contDiff_vTouch (H : ℂ → Mat (n + 2)) (hC2 : ContDiff ℝ 2 (Hf H)) (U : Mat (n + 2))
    (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ) (m : Fin (n + 2)) (K : ℝ) (c₀ : ℂ) :
    ContDiff ℝ 2 (vTouch H U e c₁ cm m K c₀) :=
  ((touchCLM U e c₁ cm m).contDiff.comp hC2).sub ((contDiff_quad 1 1 c₀).const_smul (K / 2))

theorem laplacian_vTouch (H : ℂ → Mat (n + 2)) (hC2 : ContDiff ℝ 2 (Hf H)) (U : Mat (n + 2))
    (e : Fin (n + 2) → ℂ) (c₁ cm : ℝ) (m : Fin (n + 2)) (K : ℝ) (c₀ k : ℂ) :
    Δ (vTouch H U e c₁ cm m K c₀) k =
      c₁ * ∑ j ∈ Iic (0 : Fin (n + 2)), gform (lapMat H k) (fun r => U r j)
        + cm * ∑ j ∈ Iic m, gform (lapMat H k) (fun r => U r j) - gform (lapMat H k) e
        - 2 * K := by
  have hA : ContDiffAt ℝ 2 (touchCLM U e c₁ cm m ∘ Hf H) k :=
    ((touchCLM U e c₁ cm m).contDiff.comp hC2).contDiffAt
  have hq : ContDiffAt ℝ 2 (quad 1 1 c₀) k := (contDiff_quad 1 1 c₀).contDiffAt
  have hq' : ContDiffAt ℝ 2 ((K / 2) • quad 1 1 c₀) k := hq.const_smul (K / 2)
  unfold vTouch
  rw [hA.laplacian_sub hq', laplacian_smul (K / 2) hq, laplacian_quad,
    hC2.contDiffAt.laplacian_CLM_comp_left]
  simp only [Function.comp_apply, touchCLM_apply, gform_lapMat, smul_eq_mul]
  ring

/-- **Step 1, touching from above** (main.tex lines 812 to 815). For every interior point `x`, the
function `v_x`, built from the spectral projectors frozen at `x`, is `C²`, lies above
`φ − (K/2)|k − c₀|²`, touches it at `x`, and has `Δ v_x ≤ 0` on the open disc. The only
assumption on `ΔH` is the spread bound on the open disc. -/
theorem step1_touch (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (K : ℝ)
    (hC2 : ContDiff ℝ 2 (Hf H)) (c₀ : ℂ) (ρ : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ∀ u v : Fin (n + 2) → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      gform (lapMat H k) u - gform (lapMat H k) v ≤ 2 * K)
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ ((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)) :
    TouchedFromAbove (fun k => (S k).phi θ m e - K / 2 * ‖k - c₀‖ ^ 2) c₀ ρ := by
  intro x hx
  set c₁ : ℝ := 1 - θ * (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ) with hc₁
  set cm : ℝ := θ / ((m : ℕ) : ℝ) with hcm
  have hc₁0 : 0 ≤ c₁ := SortedEigen.c1_nonneg θ m hm hθ1
  have hcm0 : 0 ≤ cm := div_nonneg hθ0 (SortedEigen.m_pos m hm).le
  have hsum : c₁ + (((m : ℕ) : ℝ) + 1) * cm = 1 := SortedEigen.c1_add θ m hm
  refine ⟨ball c₀ ρ, isOpen_ball.mem_nhds hx, vTouch H (S x).U e c₁ cm m K c₀,
    (contDiff_vTouch H hC2 _ e c₁ cm m K c₀).contDiffOn, ?_, ?_, ?_⟩
  · -- `v_x ≥ φ − (K/2)|k − c₀|²` (Ky Fan)
    intro k _
    dsimp only
    rw [vTouch_apply, (S k).phi_eq_KyFan θ m hm e]
    have h0 := kyFan_sorted (S k) (S x).U_mem 0
    have hm' := kyFan_sorted (S k) (S x).U_mem m
    simp only [SortedEigen.Spart]
    have := mul_le_mul_of_nonneg_left h0 hc₁0
    have := mul_le_mul_of_nonneg_left hm' hcm0
    linarith
  · -- equality at `x`
    dsimp only
    rw [vTouch_apply, (S x).phi_eq_KyFan θ m hm e, kyFan_sorted_eq, kyFan_sorted_eq]
    simp only [SortedEigen.Spart, hc₁, hcm]
  · -- `Δ v_x ≤ 0` on the disc
    intro k hk
    rw [laplacian_vTouch H hC2]
    set X : Fin (n + 2) → ℝ := fun j => gform (lapMat H k) (fun r => (S x).U r j) with hX
    set Xe := gform (lapMat H k) e
    have hXj : ∀ j, X j ≤ Xe + 2 * K := fun j => by
      have := hΔ k hk _ e (col_unit (S x).U_mem j) he
      simp only [hX]; linarith
    have hA : ∑ j ∈ Iic (0 : Fin (n + 2)), X j ≤ 1 * (Xe + 2 * K) := by
      have := Finset.sum_le_card_nsmul (Iic (0 : Fin (n + 2))) X (Xe + 2 * K) (fun j _ => hXj j)
      simpa [Fin.card_Iic] using this
    have hB : ∑ j ∈ Iic m, X j ≤ (((m : ℕ) : ℝ) + 1) * (Xe + 2 * K) := by
      have := Finset.sum_le_card_nsmul (Iic m) X (Xe + 2 * K) (fun j _ => hXj j)
      rw [nsmul_eq_mul, Fin.card_Iic] at this
      push_cast at this
      exact this
    have h1 := mul_le_mul_of_nonneg_left hA hc₁0
    have h2 := mul_le_mul_of_nonneg_left hB hcm0
    have h3 : c₁ * (1 * (Xe + 2 * K)) + cm * ((((m : ℕ) : ℝ) + 1) * (Xe + 2 * K)) =
        Xe + 2 * K := by
      have : c₁ * (1 * (Xe + 2 * K)) + cm * ((((m : ℕ) : ℝ) + 1) * (Xe + 2 * K)) =
          (c₁ + (((m : ℕ) : ℝ) + 1) * cm) * (Xe + 2 * K) := by ring
      rw [this, hsum, one_mul]
    linarith

theorem continuous_phi (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hc : Continuous (Hf H)) (e : Fin (n + 2) → ℂ) (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ) :
    Continuous fun k => (S k).phi θ m e := by
  have h : (fun k => (S k).phi θ m e) = fun k =>
      (1 - θ * (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ)) * ∑ i ∈ Iic (0 : Fin (n + 2)), (S k).E i
        + θ / ((m : ℕ) : ℝ) * ∑ i ∈ Iic m, (S k).E i - gformCLM e (Hf H k) := by
    funext k
    rw [(S k).phi_eq_KyFan θ m hm e, ← gform_eq_CLM]
    rfl
  rw [h]
  exact (((continuous_Spart H S hc 0).const_mul _).add ((continuous_Spart H S hc m).const_mul _)).sub
    ((gformCLM e).continuous.comp hc)

theorem sInf_image_eq_iInf (φ : ℂ → ℝ) (s : Set ℂ) : sInf (φ '' s) = ⨅ k : s, φ k := by
  rw [Set.image_eq_range]; rfl

/-- **Step 1** (main.tex line 815, last sentence), the inequality that `LemmaG.lemG` takes as a
hypothesis: `φ(c) − (K/2)|c − c₀|² ≥ min_∂ φ − (K/2)ρ²` for every `c` in the open disc, with
`K` the spread bound of `ΔH`. -/
theorem step1 (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (K : ℝ)
    (hC2 : ContDiff ℝ 2 (Hf H)) (c₀ : ℂ) (ρ : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ∀ u v : Fin (n + 2) → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      gform (lapMat H k) u - gform (lapMat H k) v ≤ 2 * K)
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ ((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)) (c : ℂ) (hc : c ∈ ball c₀ ρ) :
    (⨅ k : sphere c₀ ρ, (S k).phi θ m e) - K / 2 * ρ ^ 2
      ≤ (S c).phi θ m e - K / 2 * ‖c - c₀‖ ^ 2 := by
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (mem_ball.mp hc)
  have h := step1_bound (φ := fun k => (S k).phi θ m e) hρ
    (continuous_phi H S hC2.continuous e m hm θ).continuousOn
    (step1_touch H S K hC2 c₀ ρ hΔ e he m hm θ hθ0 hθ1) c hc
  rw [sInf_image_eq_iInf] at h
  exact h

end Step1

/-! ## 7. Boundedness on the circle -/

section Bounded

variable {n : ℕ}

/-- `(1 − t)w_m + a_m` is bounded on the circle, so the `max_∂` of the lemma is a finite
supremum. -/
theorem bddAbove_sphere (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hc : Continuous (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) (m : Fin (n + 2))
    (hm : 1 ≤ m) (c₀ : ℂ) (ρ : ℝ) :
    ∃ B, ∀ k ∈ sphere c₀ ρ, (1 - (S k).t e) * (S k).w m + (S k).am m e ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_sphere c₀ ρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨4 * (((n + 2 : ℕ) : ℝ) ^ 2 * C), fun k hk => ?_⟩
  set L := ((n + 2 : ℕ) : ℝ) ^ 2 * C with hL
  have hHk : ‖Hf H k‖ ≤ C := hC k hk
  have hE : ∀ i, |(S k).E i| ≤ L := fun i =>
    (abs_E_le (S k) i).trans (mul_le_mul_of_nonneg_left hHk (by positivity))
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hE 0)
  have ht0 : 0 ≤ (S k).t e := (S k).p_nonneg e 0
  have ht1 : (S k).t e ≤ 1 := (S k).p_le_one e he 0
  have hw0 : 0 ≤ (S k).w m := (S k).w_nonneg m hm
  have hw : (S k).w m ≤ 2 * L := by
    unfold SortedEigen.w
    have h1 := hE m; have h2 := hE 1
    rw [abs_le] at h1 h2
    linarith
  have hta : (1 - (S k).t e) * (S k).w m ≤ 2 * L := by nlinarith
  have ha : (S k).am m e ≤ 2 * L := by
    unfold SortedEigen.am
    rw [(S k).posForm_eq]
    calc ∑ i, max ((S k).E i - (S k).E m) 0 * (S k).p e i ≤ ∑ i, 2 * L * (S k).p e i := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ((S k).p_nonneg e i)
          have h1 := hE i; have h2 := hE m
          rw [abs_le] at h1 h2
          exact max_le (by linarith) (by linarith)
      _ = 2 * L := by rw [← Finset.mul_sum, (S k).sum_p e he, mul_one]
  linarith

end Bounded

/-! ## 8. The full lemma -/

section Full

variable {n : ℕ}

/-- The isometry `ℂ ≅ ℝ²` to `LemmaG.Pt`. -/
abbrev T : ℂ ≃ₗᵢ[ℝ] Pt := Complex.orthonormalBasisOneI.repr

/-- Circles correspond under `T`. -/
def toPt (c₀ : ℂ) (ρ : ℝ) (k : sphere c₀ ρ) : sphere (T c₀) ρ :=
  ⟨T k, by rw [mem_sphere, LinearIsometryEquiv.dist_map]; exact k.2⟩

theorem toPt_surj (c₀ : ℂ) (ρ : ℝ) : Function.Surjective (toPt c₀ ρ) := fun p =>
  ⟨⟨T.symm p, by rw [mem_sphere, ← LinearIsometryEquiv.dist_map T, T.apply_symm_apply]; exact p.2⟩,
    Subtype.ext (T.apply_symm_apply p)⟩

theorem iInf_sphere (c₀ : ℂ) (ρ : ℝ) (g : ℂ → ℝ) :
    ⨅ p : sphere (T c₀) ρ, g (T.symm p) = ⨅ k : sphere c₀ ρ, g k :=
  calc ⨅ p : sphere (T c₀) ρ, g (T.symm p)
      = ⨅ k : sphere c₀ ρ, g (T.symm (toPt c₀ ρ k)) :=
        ((toPt_surj c₀ ρ).iInf_comp (fun p : sphere (T c₀) ρ => g (T.symm p))).symm
    _ = ⨅ k : sphere c₀ ρ, g k := by simp [toPt]

theorem iSup_sphere (c₀ : ℂ) (ρ : ℝ) (g : ℂ → ℝ) :
    ⨆ p : sphere (T c₀) ρ, g (T.symm p) = ⨆ k : sphere c₀ ρ, g k :=
  calc ⨆ p : sphere (T c₀) ρ, g (T.symm p)
      = ⨆ k : sphere c₀ ρ, g (T.symm (toPt c₀ ρ k)) :=
        ((toPt_surj c₀ ρ).iSup_comp (fun p : sphere (T c₀) ρ => g (T.symm p))).symm
    _ = ⨆ k : sphere c₀ ρ, g k := by simp [toPt]

theorem mem_ball_T {c₀ c : ℂ} {ρ : ℝ} (hc : c ∈ ball c₀ ρ) : T c ∈ ball (T c₀) ρ := by
  rw [mem_ball, LinearIsometryEquiv.dist_map]; exact hc

/-- **Lemma `lem:G` (main.tex lines 801 to 806), Step 1 discharged, spread form.** `H` has `C²`
entries, sorted eigen data `S` (any choice), and on the open disc the numerical range of `ΔH` has
spread at most `2K`. Then, with `τ₁ = t(c)`, `τ₂ = inf_∂ t` and `t(c) ≤ 1 − θ ≤ τ₂`,
`(τ₂ − τ₁) D ≤ θ w_m(c) + max_∂[(1 − t)w_m + a_m] + Kρ²/2`, `D` the smallest `E₂ − E₁` on
`{c} ∪ ∂D_ρ(c₀)` (the stronger form of line 806). -/
theorem lemG_spread (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (K : ℝ)
    (hC2 : ContDiff ℝ 2 (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ∀ u v : Fin (n + 2) → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      gform (lapMat H k) u - gform (lapMat H k) v ≤ 2 * K)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + K * ρ ^ 2 / 2 := by
  have hK : 0 ≤ K := by have := hΔ c hc e e he he; linarith
  have h1 := step1 H S K hC2 c₀ ρ hΔ e he m hm θ hθ.1.le hθ.2 c hc
  obtain ⟨B, hB⟩ := bddAbove_sphere H S hC2.continuous e he m hm c₀ ρ
  have hcT : T.symm (T c) = c := T.symm_apply_apply c
  have hθ₂' : 1 - θ ≤ ⨅ p : sphere (T c₀) ρ, (S (T.symm p)).t e := by
    rw [iInf_sphere c₀ ρ (fun k => (S k).t e)]; exact hθ₂
  have hθ₁' : (S (T.symm (T c))).t e ≤ 1 - θ := by rw [hcT]; exact hθ₁
  have hMax : BddAbove (Set.range fun p : sphere (T c₀) ρ =>
      (1 - (S (T.symm p)).t e) * (S (T.symm p)).w m + (S (T.symm p)).am m e) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine hB _ ?_
    rw [mem_sphere, ← LinearIsometryEquiv.dist_map T, T.apply_symm_apply]; exact p.2
  have hStep1 : (⨅ p : sphere (T c₀) ρ, (S (T.symm p)).phi θ m e) - 1 ^ 2 * K / 2 * ρ ^ 2
      ≤ (S (T.symm (T c))).phi θ m e - 1 ^ 2 * K / 2 * dist (T c) (T c₀) ^ 2 := by
    rw [iInf_sphere c₀ ρ (fun k => (S k).phi θ m e), hcT, LinearIsometryEquiv.dist_map,
      dist_eq_norm, one_pow, one_mul]
    exact h1
  have key := lemG (fun p => H (T.symm p)) (fun p => S (T.symm p)) e he m hm θ hθ (T c₀) (T c) ρ
    (mem_ball_T hc) 1 K hK hθ₁' hθ₂' hMax hStep1
  rw [iInf_sphere c₀ ρ (fun k => (S k).t e), iInf_sphere c₀ ρ (fun k => (S k).E 1 - (S k).E 0),
    iSup_sphere c₀ ρ (fun k => (1 - (S k).t e) * (S k).w m + (S k).am m e), hcT,
    one_pow, one_mul] at key
  exact key

/-- **Lemma `lem:G` as briefed** (main.tex lines 801 to 806): the single analytic hypothesis on
`H` is that of Lemma `lem:bernsteinmatrix` used in line 815, `‖ΔH‖ ≤ d²W` in the operator norm,
written as `|⟨u, ΔH u⟩| ≤ d²W |u|²` (equivalent for the Hermitian `ΔH`), and required on the
open disc only. -/
theorem lemG_full (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hC2 : ContDiff ℝ 2 (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ) (d W : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ∀ u : Fin (n + 2) → ℂ,
      |gform (lapMat H k) u| ≤ d ^ 2 * W * (star u ⬝ᵥ u).re)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + d ^ 2 * W * ρ ^ 2 / 2 := by
  refine lemG_spread H S (d ^ 2 * W) hC2 e he m hm θ hθ c₀ c ρ hc ?_ hθ₁ hθ₂
  intro k hk u v hu hv
  have h1 := hΔ k hk u
  have h2 := hΔ k hk v
  rw [hu, Complex.one_re, mul_one] at h1
  rw [hv, Complex.one_re, mul_one] at h2
  rw [abs_le] at h1 h2
  linarith

/-- **The `m = 2` corollary** (main.tex line 806): if `τ₂ ≥ 1/2` and `τ₁ < τ₂`, then
`(τ₂ − τ₁) D ≤ max_∂ a₂ + d²Wρ²/2`, under the same single hypothesis on `ΔH`. -/
theorem lemG_m2_full (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hC2 : ContDiff ℝ 2 (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ) (d W : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ∀ u : Fin (n + 2) → ℂ,
      |gform (lapMat H k) u| ≤ d ^ 2 * W * (star u ⬝ᵥ u).re)
    (hhalf : 1 / 2 ≤ ⨅ k : sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : sphere c₀ ρ, (S k).am 1 e) + d ^ 2 * W * ρ ^ 2 / 2 := by
  have hspread : ∀ k ∈ ball c₀ ρ, ∀ u v : Fin (n + 2) → ℂ, star u ⬝ᵥ u = 1 →
      star v ⬝ᵥ v = 1 → gform (lapMat H k) u - gform (lapMat H k) v ≤ 2 * (d ^ 2 * W) := by
    intro k hk u v hu hv
    have h1 := hΔ k hk u
    have h2 := hΔ k hk v
    rw [hu, Complex.one_re, mul_one] at h1
    rw [hv, Complex.one_re, mul_one] at h2
    rw [abs_le] at h1 h2
    linarith
  have hK : 0 ≤ d ^ 2 * W := by have := hspread c hc e e he he; linarith
  obtain ⟨B, hB⟩ := bddAbove_sphere H S hC2.continuous e he 1 le_rfl c₀ ρ
  have hcT : T.symm (T c) = c := T.symm_apply_apply c
  have hStep1 : ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (⨅ p : sphere (T c₀) ρ, (S (T.symm p)).phi θ 1 e) - 1 ^ 2 * (d ^ 2 * W) / 2 * ρ ^ 2
        ≤ (S (T.symm (T c))).phi θ 1 e - 1 ^ 2 * (d ^ 2 * W) / 2 * dist (T c) (T c₀) ^ 2 := by
    intro θ hθ
    have hθ' : θ ≤ (((1 : Fin (n + 2)) : ℕ) : ℝ) / ((((1 : Fin (n + 2)) : ℕ) : ℝ) + 1) := by
      simp only [Fin.val_one, Nat.cast_one]; linarith [hθ.2]
    have h1 := step1 H S (d ^ 2 * W) hC2 c₀ ρ hspread e he 1 le_rfl θ hθ.1.le hθ' c hc
    rw [iInf_sphere c₀ ρ (fun k => (S k).phi θ 1 e), hcT, LinearIsometryEquiv.dist_map,
      dist_eq_norm, one_pow, one_mul]
    exact h1
  have hhalf' : 1 / 2 ≤ ⨅ p : sphere (T c₀) ρ, (S (T.symm p)).t e := by
    rw [iInf_sphere c₀ ρ (fun k => (S k).t e)]; exact hhalf
  have hlt' : (S (T.symm (T c))).t e < ⨅ p : sphere (T c₀) ρ, (S (T.symm p)).t e := by
    rw [iInf_sphere c₀ ρ (fun k => (S k).t e), hcT]; exact hlt
  have hMax : BddAbove (Set.range fun p : sphere (T c₀) ρ => (S (T.symm p)).am 1 e) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨p, rfl⟩
    have hp : T.symm p ∈ sphere c₀ ρ := by
      rw [mem_sphere, ← LinearIsometryEquiv.dist_map T, T.apply_symm_apply]; exact p.2
    have := hB _ hp
    rw [(S (T.symm p)).w_one, mul_zero, zero_add] at this
    exact this
  have key := lemG_m2 (fun p => H (T.symm p)) (fun p => S (T.symm p)) e he (T c₀) (T c) ρ
    (mem_ball_T hc) 1 (d ^ 2 * W) hK hStep1 hhalf' hlt' hMax
  rw [iInf_sphere c₀ ρ (fun k => (S k).t e), iInf_sphere c₀ ρ (fun k => (S k).E 1 - (S k).E 0),
    iSup_sphere c₀ ρ (fun k => (S k).am 1 e), hcT, one_pow, one_mul] at key
  exact key

end Full

/-! ## 9. The operator norm form of the hypothesis -/

section OpNorm

variable {N : ℕ}

theorem re_dot_self_eq (u : Fin N → ℂ) :
    (star u ⬝ᵥ u).re = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
  have h3 : inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N)) (WithLp.toLp 2 u) =
      ((‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm] at h3
  rw [h3, Complex.ofReal_re]

theorem re_dot_self_nonneg (u : Fin N → ℂ) : 0 ≤ (star u ⬝ᵥ u).re := by
  rw [re_dot_self_eq]; positivity

/-- `|⟨u, A u⟩| ≤ ‖A‖_op |u|²`, the operator norm on `ℂᴺ` with its Euclidean norm. -/
theorem abs_gform_le_opNorm (A : Mat N) (u : Fin N → ℂ) :
    |gform A u| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * (star u ⬝ᵥ u).re := by
  have h1 : gform A u = (inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u))).re := by
    rw [Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]; rfl
  rw [h1, re_dot_self_eq]
  calc |(inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u))).re|
      ≤ ‖inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))
          (Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u))‖ := Complex.abs_re_le_norm _
    _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A (WithLp.toLp 2 u)‖ := norm_inner_le_norm _ _
    _ ≤ ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ *
          (‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ * ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
        ring

/-- **Lemma `lem:G`, operator norm form** (main.tex line 815: "By Lemma `lem:bernsteinmatrix`,
`‖ΔH‖ ≤ d²W`", the operator norm as the paper states at line 836). -/
theorem lemG_opNorm {n : ℕ} (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hC2 : ContDiff ℝ 2 (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ) (d W : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lapMat H k)‖ ≤ d ^ 2 * W)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + d ^ 2 * W * ρ ^ 2 / 2 :=
  lemG_full H S hC2 e he m hm θ hθ c₀ c ρ hc d W (fun k hk u =>
    (abs_gform_le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (hΔ k hk) (re_dot_self_nonneg u)))
    hθ₁ hθ₂

/-- The `m = 2` corollary, operator norm form. -/
theorem lemG_m2_opNorm {n : ℕ} (H : ℂ → Mat (n + 2)) (S : ∀ k, SortedEigen (H k))
    (hC2 : ContDiff ℝ 2 (Hf H)) (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ) (d W : ℝ)
    (hΔ : ∀ k ∈ ball c₀ ρ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lapMat H k)‖ ≤ d ^ 2 * W)
    (hhalf : 1 / 2 ≤ ⨅ k : sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : sphere c₀ ρ, (S k).am 1 e) + d ^ 2 * W * ρ ^ 2 / 2 :=
  lemG_m2_full H S hC2 e he c₀ c ρ hc d W (fun k hk u =>
    (abs_gform_le_opNorm _ u).trans (mul_le_mul_of_nonneg_right (hΔ k hk) (re_dot_self_nonneg u)))
    hhalf hlt

end OpNorm

/-! ## 10. Non-vacuity: a two band family with band inversion

`H(k) = Re k σ_x + Im k σ_y + (1 − |k|²) σ_z`, i.e. `[[d_z, k̄], [k, −d_z]]` with
`d_z = 1 − |k|²`. It is `C²`, not constant, `ΔH = diag(−4, 4) ≠ 0` (so `‖ΔH‖ = 4 = d²W` with
`d = 2`, `W = 1`), its gap never closes, and with `e = e₁`, `c₀ = c = 0`, `ρ = 2`:
`t(0) < 1/2 ≤ t` on the circle (band inversion). All hypotheses of `step1`, `lemG_spread`,
`lemG_full`, `lemG_m2_full` hold together (`instance_hyps`, `lemG_full_instance`,
`lemG_m2_full_instance`). -/

section Instance

/-- `d_z(k) = 1 − |k|²`. -/
def dz (k : ℂ) : ℝ := 1 - ‖k‖ ^ 2

/-- The two band family. -/
def Hband (k : ℂ) : Mat 2 := !![((dz k : ℝ) : ℂ), starRingEnd ℂ k; k, -((dz k : ℝ) : ℂ)]

theorem Hband_herm (k : ℂ) : (Hband k).IsHermitian := by
  show (Hband k)ᴴ = Hband k
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hband, Matrix.conjTranspose_apply]

/-- Sorted eigen data for the family (Mathlib's eigenvectors, sorted). -/
def Sband (k : ℂ) : SortedEigen (Hband k) := ofHermitian (Hband_herm k)

/-- `e = e₁`. -/
def eUp : Fin 2 → ℂ := Pi.single 0 1

theorem eUp_unit : star eUp ⬝ᵥ eUp = 1 := by
  simp [eUp, dotProduct, Fin.sum_univ_two]

theorem contDiff_dz : ContDiff ℝ 2 dz := contDiff_const.sub (contDiff_norm_sq ℝ)

theorem contDiff_Hband : ContDiff ℝ 2 (Hf Hband) := by
  have hdz : ContDiff ℝ 2 (fun k : ℂ => ((dz k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_dz
  have hid : ContDiff ℝ 2 (fun k : ℂ => k) := contDiff_id
  have hconj : ContDiff ℝ 2 (fun k : ℂ => starRingEnd ℂ k) := Complex.conjCLE.contDiff
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j
  · exact hdz
  · exact hconj
  · exact hid
  · exact hdz.neg

theorem lap_dz (k : ℂ) : Δ dz k = -4 := by
  have h : dz = (fun _ : ℂ => (1 : ℝ)) - quad 1 1 0 := by
    funext k; simp [dz, quad_one_one]
  rw [h, (contDiffAt_const (c := (1 : ℝ))).laplacian_sub (contDiff_quad 1 1 0).contDiffAt, laplacian_quad]
  norm_num [laplacian_const]

theorem lap_id (k : ℂ) : Δ (fun z : ℂ => z) k = 0 :=
  (show ContDiffAt ℂ 2 (fun z : ℂ => z) k from contDiffAt_id).harmonicAt.2.eq_of_nhds

theorem lapMat_Hband (k : ℂ) (i j : Fin 2) :
    lapMat Hband k i j = !![(-4 : ℂ), 0; 0, 4] i j := by
  rw [lapMat_apply _ _ contDiff_Hband.contDiffAt]
  have h00 : Δ (fun k => ((dz k : ℝ) : ℂ)) k = -4 := by
    have h : (fun k => ((dz k : ℝ) : ℂ)) = Complex.ofRealCLM ∘ dz := rfl
    rw [h, contDiff_dz.contDiffAt.laplacian_CLM_comp_left]
    simp [lap_dz]
  fin_cases i <;> fin_cases j
  · show Δ (fun k => Hband k 0 0) k = -4
    exact h00
  · show Δ (fun k => Hband k 0 1) k = 0
    have h : (fun k => Hband k 0 1) = Complex.conjCLE ∘ (fun z : ℂ => z) := by
      funext z; simp [Hband]
    rw [h, laplacian_CLE_comp_left]
    simp [lap_id]
  · show Δ (fun k => Hband k 1 0) k = 0
    exact lap_id k
  · show Δ (fun k => Hband k 1 1) k = 4
    have h : (fun k => Hband k 1 1) = -(fun k => ((dz k : ℝ) : ℂ)) := by
      funext z; simp [Hband]
    rw [h, laplacian_neg]
    simp [h00]

theorem gform_lap_Hband (k : ℂ) (u : Fin 2 → ℂ) :
    gform (lapMat Hband k) u = 4 * (Complex.normSq (u 1) - Complex.normSq (u 0)) := by
  rw [gform_eq_sum]
  simp only [Fin.sum_univ_two, lapMat_Hband]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

theorem dot_self_two (u : Fin 2 → ℂ) :
    (star u ⬝ᵥ u).re = Complex.normSq (u 0) + Complex.normSq (u 1) := by
  simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply, Complex.mul_re] <;> ring

/-- `|⟨u, ΔH u⟩| ≤ 2²·1·|u|²`: the hypothesis of `lemG_full` with `d = 2`, `W = 1`. -/
theorem lap_bound_Hband (k : ℂ) (u : Fin 2 → ℂ) :
    |gform (lapMat Hband k) u| ≤ (2 : ℝ) ^ 2 * 1 * (star u ⬝ᵥ u).re := by
  rw [gform_lap_Hband, dot_self_two]
  have h0 := Complex.normSq_nonneg (u 0)
  have h1 := Complex.normSq_nonneg (u 1)
  rw [abs_le]
  constructor <;> nlinarith

/-- `ΔH` is not zero, so the constant `K = d²W` is exercised. -/
theorem lapMat_Hband_ne_zero (k : ℂ) : lapMat Hband k ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [lapMat_Hband] at this
  norm_num at this

theorem Hband_nonconst : Hband 0 ≠ Hband 1 := by
  intro h
  have := congrFun (congrFun h 1) 0
  simp [Hband] at this

theorem trace_eq_sum {N : ℕ} {H : Mat N} (S : SortedEigen H) :
    H.trace = ∑ i, (S.E i : ℂ) := by
  conv_lhs => rw [S.H_eq]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, S.star_mul_U, Matrix.one_mul,
    Matrix.trace_diagonal]

/-- For any sorted eigen data of `H(k)`: `E₂ ≥ 0` and `d_z = E₂(1 − 2t)`. -/
theorem t_relation (k : ℂ) (S : SortedEigen (Hband k)) :
    0 ≤ S.E 1 ∧ dz k = S.E 1 * (1 - 2 * S.t eUp) := by
  have htr := congrArg Complex.re (trace_eq_sum S)
  rw [Matrix.trace_fin_two, Fin.sum_univ_two] at htr
  simp [Hband] at htr
  have hg := S.gform_eq eUp
  rw [Fin.sum_univ_two] at hg
  have hge : gform (Hband k) eUp = dz k := by
    rw [gform_eq_sum]; simp [eUp, Fin.sum_univ_two, Hband]
  have hs := S.sum_p eUp eUp_unit
  rw [Fin.sum_univ_two] at hs
  have hmono : S.E 0 ≤ S.E 1 := S.mono (Fin.zero_le 1)
  have hE0 : S.E 0 = -S.E 1 := by linarith
  have hp1 : S.p eUp 1 = 1 - S.p eUp 0 := by linarith
  rw [hE0, hp1] at hg
  unfold SortedEigen.t
  refine ⟨by linarith, ?_⟩
  rw [← hge, hg]
  ring

theorem t_center : (Sband 0).t eUp < 1 / 2 := by
  obtain ⟨h0, h1⟩ := t_relation 0 (Sband 0)
  have hdz : dz 0 = 1 := by simp [dz]
  rw [hdz] at h1
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hcon)]

theorem t_circle (k : ℂ) (hk : k ∈ sphere (0 : ℂ) 2) : 1 / 2 < (Sband k).t eUp := by
  obtain ⟨h0, h1⟩ := t_relation k (Sband k)
  have hn : ‖k‖ = 2 := mem_sphere_zero_iff_norm.mp hk
  have hdz : dz k = -3 := by rw [dz, hn]; norm_num
  rw [hdz] at h1
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hcon)]

theorem sphere_two_nonempty : Nonempty (sphere (0 : ℂ) 2) :=
  (NormedSpace.sphere_nonempty.mpr (by norm_num)).to_subtype

theorem half_le_iInf : 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp := by
  have := sphere_two_nonempty
  exact le_ciInf fun k => (t_circle k k.2).le

/-- **Non-vacuity.** All hypotheses of `step1_touch`, `step1`, `lemG_spread` (with `K = 4`),
`lemG_full` and `lemG_m2_full` (with `d = 2`, `W = 1`, `m = 2`, i.e. Lean index `1`,
`θ = 1/2`, `e = e₁`, `c₀ = c = 0`, `ρ = 2`) hold together for the non-constant family `Hband`,
whose `ΔH` is not zero. -/
theorem instance_hyps :
    ContDiff ℝ 2 (Hf Hband) ∧ Hband 0 ≠ Hband 1 ∧ (∀ k, lapMat Hband k ≠ 0) ∧
    (∀ k ∈ ball (0 : ℂ) 2, ∀ u : Fin 2 → ℂ,
      |gform (lapMat Hband k) u| ≤ (2 : ℝ) ^ 2 * 1 * (star u ⬝ᵥ u).re) ∧
    (∀ k ∈ ball (0 : ℂ) 2, ∀ u v : Fin 2 → ℂ, star u ⬝ᵥ u = 1 → star v ⬝ᵥ v = 1 →
      gform (lapMat Hband k) u - gform (lapMat Hband k) v ≤ 2 * 4) ∧
    star eUp ⬝ᵥ eUp = 1 ∧ (1 : Fin 2) ≥ 1 ∧
    (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) ((((1 : Fin 2) : ℕ) : ℝ) / ((((1 : Fin 2) : ℕ) : ℝ) + 1)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) 2 ∧
    (Sband 0).t eUp ≤ 1 - 1 / 2 ∧ 1 - 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp ∧
    1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp ∧
    (Sband 0).t eUp < ⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp := by
  refine ⟨contDiff_Hband, Hband_nonconst, lapMat_Hband_ne_zero, fun k _ u => lap_bound_Hband k u,
    ?_, eUp_unit, le_rfl, ?_, mem_ball_self (by norm_num), by linarith [t_center],
    by linarith [half_le_iInf], half_le_iInf, lt_of_lt_of_le t_center half_le_iInf⟩
  · intro k _ u v hu hv
    rw [gform_lap_Hband, gform_lap_Hband]
    have hu' := dot_self_two u
    have hv' := dot_self_two v
    rw [hu, Complex.one_re] at hu'
    rw [hv, Complex.one_re] at hv'
    have := Complex.normSq_nonneg (u 0); have := Complex.normSq_nonneg (u 1)
    have := Complex.normSq_nonneg (v 0); have := Complex.normSq_nonneg (v 1)
    nlinarith
  · simp only [Fin.val_one, Nat.cast_one]
    exact ⟨by norm_num, by norm_num⟩

/-- `lemG_full` applied to the instance (its conclusion for `Hband`). -/
theorem lemG_full_instance :
    ((⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp) - (Sband 0).t eUp)
        * min ((Sband 0).E 1 - (Sband 0).E 0)
            (⨅ k : sphere (0 : ℂ) 2, ((Sband k).E 1 - (Sband k).E 0))
      ≤ 1 / 2 * (Sband 0).w 1
        + (⨆ k : sphere (0 : ℂ) 2, ((1 - (Sband k).t eUp) * (Sband k).w 1 + (Sband k).am 1 eUp))
        + (2 : ℝ) ^ 2 * 1 * 2 ^ 2 / 2 := by
  obtain ⟨hC2, -, -, hΔ, -, he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := instance_hyps
  exact lemG_full Hband Sband hC2 eUp he 1 le_rfl (1 / 2) hθ 0 0 2 hc 2 1 hΔ hθ₁ hθ₂

/-- `lemG_m2_full` applied to the instance. -/
theorem lemG_m2_full_instance :
    ((⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp) - (Sband 0).t eUp)
        * min ((Sband 0).E 1 - (Sband 0).E 0)
            (⨅ k : sphere (0 : ℂ) 2, ((Sband k).E 1 - (Sband k).E 0))
      ≤ (⨆ k : sphere (0 : ℂ) 2, (Sband k).am 1 eUp) + (2 : ℝ) ^ 2 * 1 * 2 ^ 2 / 2 := by
  obtain ⟨hC2, -, -, hΔ, -, he, -, -, hc, -, -, hhalf, hlt⟩ := instance_hyps
  exact lemG_m2_full Hband Sband hC2 eUp he 0 0 2 hc 2 1 hΔ hhalf hlt

/-- `step1` applied to the instance (`K = 4`, `m = 2`, `θ = 1/2`). -/
theorem step1_instance :
    (⨅ k : sphere (0 : ℂ) 2, (Sband k).phi (1 / 2) 1 eUp) - 4 / 2 * 2 ^ 2
      ≤ (Sband 0).phi (1 / 2) 1 eUp - 4 / 2 * ‖(0 : ℂ) - 0‖ ^ 2 := by
  obtain ⟨hC2, -, -, -, hspread, he, -, hθ, hc, -⟩ := instance_hyps
  exact step1 Hband Sband 4 hC2 0 2 hspread eUp he 1 le_rfl (1 / 2) hθ.1.le hθ.2 0 hc

/-- The operator norm hypothesis of `lemG_opNorm` for the instance: `‖ΔH‖_op ≤ 2²·1`. -/
theorem opNorm_lap_Hband (k : ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (lapMat Hband k)‖ ≤ (2 : ℝ) ^ 2 * 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
  obtain ⟨v, rfl⟩ : ∃ v, x = WithLp.toLp 2 v := ⟨WithLp.ofLp x, rfl⟩
  rw [Matrix.toEuclideanCLM_toLp]
  have hw0 : (lapMat Hband k *ᵥ v) 0 = -4 * v 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lapMat_Hband]
  have hw1 : (lapMat Hband k *ᵥ v) 1 = 4 * v 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, lapMat_Hband]
  have h3 : (star (lapMat Hband k *ᵥ v) ⬝ᵥ (lapMat Hband k *ᵥ v)).re =
      16 * (star v ⬝ᵥ v).re := by
    rw [dot_self_two, dot_self_two, hw0, hw1]
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring
  rw [re_dot_self_eq, re_dot_self_eq] at h3
  have ha := norm_nonneg (WithLp.toLp 2 (lapMat Hband k *ᵥ v) : EuclideanSpace ℂ (Fin 2))
  have hb := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin 2))
  nlinarith

/-- `lemG_opNorm` applied to the instance. -/
theorem lemG_opNorm_instance :
    ((⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp) - (Sband 0).t eUp)
        * min ((Sband 0).E 1 - (Sband 0).E 0)
            (⨅ k : sphere (0 : ℂ) 2, ((Sband k).E 1 - (Sband k).E 0))
      ≤ 1 / 2 * (Sband 0).w 1
        + (⨆ k : sphere (0 : ℂ) 2, ((1 - (Sband k).t eUp) * (Sband k).w 1 + (Sband k).am 1 eUp))
        + (2 : ℝ) ^ 2 * 1 * 2 ^ 2 / 2 := by
  obtain ⟨hC2, -, -, -, -, he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := instance_hyps
  exact lemG_opNorm Hband Sband hC2 eUp he 1 le_rfl (1 / 2) hθ 0 0 2 hc 2 1
    (fun k _ => opNorm_lap_Hband k) hθ₁ hθ₂

/-- `lemG_m2_opNorm` applied to the instance. -/
theorem lemG_m2_opNorm_instance :
    ((⨅ k : sphere (0 : ℂ) 2, (Sband k).t eUp) - (Sband 0).t eUp)
        * min ((Sband 0).E 1 - (Sband 0).E 0)
            (⨅ k : sphere (0 : ℂ) 2, ((Sband k).E 1 - (Sband k).E 0))
      ≤ (⨆ k : sphere (0 : ℂ) 2, (Sband k).am 1 eUp) + (2 : ℝ) ^ 2 * 1 * 2 ^ 2 / 2 := by
  obtain ⟨hC2, -, -, -, -, he, -, -, hc, -, -, hhalf, hlt⟩ := instance_hyps
  exact lemG_m2_opNorm Hband Sband hC2 eUp he 0 0 2 hc 2 1 (fun k _ => opNorm_lap_Hband k)
    hhalf hlt

end Instance

end

end Qgeo.LemmaGFull

#print axioms Qgeo.LemmaGFull.gformCLM_apply
#print axioms Qgeo.LemmaGFull.abs_gform_le
#print axioms Qgeo.LemmaGFull.lapMat_apply
#print axioms Qgeo.LemmaGFull.row_normSq
#print axioms Qgeo.LemmaGFull.col_normSq
#print axioms Qgeo.LemmaGFull.kyFan_sorted
#print axioms Qgeo.LemmaGFull.kyFan_sorted_eq
#print axioms Qgeo.LemmaGFull.ofHermitian
#print axioms Qgeo.LemmaGFull.exists_sortedEigen
#print axioms Qgeo.LemmaGFull.Spart_lip
#print axioms Qgeo.LemmaGFull.continuous_Spart
#print axioms Qgeo.LemmaGFull.step1_touch
#print axioms Qgeo.LemmaGFull.continuous_phi
#print axioms Qgeo.LemmaGFull.step1
#print axioms Qgeo.LemmaGFull.bddAbove_sphere
#print axioms Qgeo.LemmaGFull.iInf_sphere
#print axioms Qgeo.LemmaGFull.lemG_spread
#print axioms Qgeo.LemmaGFull.lemG_full
#print axioms Qgeo.LemmaGFull.lemG_m2_full
#print axioms Qgeo.LemmaGFull.abs_gform_le_opNorm
#print axioms Qgeo.LemmaGFull.lemG_opNorm
#print axioms Qgeo.LemmaGFull.lemG_m2_opNorm
#print axioms Qgeo.LemmaGFull.lapMat_Hband
#print axioms Qgeo.LemmaGFull.t_center
#print axioms Qgeo.LemmaGFull.t_circle
#print axioms Qgeo.LemmaGFull.instance_hyps
#print axioms Qgeo.LemmaGFull.lemG_full_instance
#print axioms Qgeo.LemmaGFull.lemG_m2_full_instance
#print axioms Qgeo.LemmaGFull.step1_instance
#print axioms Qgeo.LemmaGFull.opNorm_lap_Hband
#print axioms Qgeo.LemmaGFull.lemG_opNorm_instance
#print axioms Qgeo.LemmaGFull.lemG_m2_opNorm_instance
