import Qgeo.BandMetric
import Qgeo.CorollariesClosed
import Qgeo.KyFan

/-!
# Extremal bands: the lowest and highest sorted eigenvalue as the band energy

Paper: `qgeo/paper/main.tex`, Section `Setting and definitions`: the model (line 100, `H` `2π`
periodic, line 102), the sorted eigenvalues `E₁(k) ≤ … ≤ E_N(k)` (line 102), the isolated band and
its direct gap `D` (lines 102 to 106), extremal bands `n = 1` or `n = N` (line 110), `tr g`
(lines 113 to 115), `Λ² = max_k tr g` (line 121) and `Λ² ≤ d²W²/(2D²)` (line 693).

`Qgeo.BandMetric` assumed that the band energy `E₀` is continuous and `2π` periodic. This file
removes those assumptions for the extremal bands, which are the paper's sorted `E₁` and `E_N`.

## Definitions
* `Esort M k i = KyFan.eigAsc (H(k)) i`: the paper's `E_{i+1}(k)` (line 102), Mathlib's sorted
  eigenvalues read increasingly. `ψsort M k i`: the matching vector of Mathlib's orthonormal
  eigenbasis.
* `E1 M h k = Esort M k 0` (lowest band), `EN M h k = Esort M k (N − 1)` (highest band).

## Main results
* (1) `E1_continuous`, `E1_periodic_x`, `E1_periodic_y`, and `EN_…` likewise. Proof: the extremal
  eigenvalues are `1`-Lipschitz in the operator norm (`eigAsc_zero_lipschitz`, Rayleigh, and
  `E_N(A) = −E₁(−A)`, `eigAsc_neg`), and they depend on `H(k)` only.
* (2) `isolated_of_sorted`: on any finite dimensional space, a sorted eigenvalue at distance `≥ D > 0`
  from all others is simple, with `IsolatedSimple` for the matching unit eigenvector.
  `E1_isolated`, `EN_isolated`: the paper's gap (`E₂ − E₁ ≥ D`, resp. `E_N − E_{N−1} ≥ D`, at every
  `k`) gives every hypothesis of `GradientClosed.lem_gradient_sup` and `BandMetric.LsqBand_isMax`.
* (3) `lowest_band`, `highest_band`: with only the paper's hypotheses (a range `d` model and the
  gap), `tr g` of the band is unique, continuous and `2π` periodic, `Λ² = max_k tr g` is attained in
  `[0, 2π]²`, and `Λ² ≤ d²W²/(2D²)`.
* (4) `periodic_of_continuous`: every continuous `E₀` with `IsolatedSimple` (nonzero eigenvector) at
  every `k` is `2π` periodic. `LsqBand_isMax_of_continuous`: periodicity drops out of
  `LsqBand_isMax`.

## Instances
* `Mrot`: `E₁ = −1`, `E₂ = 1` at every `k` (`rot_E1`, `rot_E2`), so the gap is `D = 2` for both
  extremal bands; `rot_lowest`, `rot_highest` apply (3); the top band is `Erot`, `Λ² = 1/4`.

## What stays on paper / implicit in the paper
* `N ≥ 2` (a gap needs a neighbour); `D` is any positive lower bound of the gap at every `k`, the
  paper's `D = min_k` being the largest one.
* The eigenvector `ψ₀` needs no regularity: it is Mathlib's basis vector at each `k`.
* `Mrot` has `C = 0`; the instances show consistency, not the `|C| = 1` class.
-/

namespace Qgeo.ExtremalBand

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig Qgeo.PaperForm Qgeo.GradientClosed
open Qgeo.BandMetric
open Module.End Filter Topology
open scoped InnerProductSpace

noncomputable section

/-! ## 1. Operator level -/

section Operator

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {N : ℕ}

/-- Sorted eigenvalues depend on the operator only. -/
theorem eigAsc_congr {A B : V →L[ℂ] V} (h : A = B) (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (hn : Module.finrank ℂ V = N) (i : Fin N) :
    KyFan.eigAsc hA hn i = KyFan.eigAsc hB hn i := by
  subst h
  rfl

/-- One side of the Lipschitz bound for the lowest eigenvalue: `E₁(A) ≤ E₁(B) + ‖A − B‖`. -/
theorem eigAsc_zero_le (A B : V →L[ℂ] V) (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (hn : Module.finrank ℂ V = N) (h1N : 1 ≤ N) :
    KyFan.eigAsc hA hn ⟨0, h1N⟩ ≤ KyFan.eigAsc hB hn ⟨0, h1N⟩ + ‖A - B‖ := by
  have hu : ‖KyFan.ascBasis hB hn ⟨0, h1N⟩‖ = 1 := (KyFan.ascBasis hB hn).orthonormal.1 _
  have h1 := KyFan.rayleigh hA hn h1N hu
  have hBu := KyFan.apply_ascBasis hB hn ⟨0, h1N⟩
  have hsplit : (A : V →ₗ[ℂ] V) (KyFan.ascBasis hB hn ⟨0, h1N⟩)
      = (B : V →ₗ[ℂ] V) (KyFan.ascBasis hB hn ⟨0, h1N⟩)
        + (A - B) (KyFan.ascBasis hB hn ⟨0, h1N⟩) := by
    simp
  have huu : ⟪KyFan.ascBasis hB hn ⟨0, h1N⟩, KyFan.ascBasis hB hn ⟨0, h1N⟩⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  rw [hsplit, inner_add_right, hBu, inner_smul_right, huu, mul_one, Complex.add_re,
    Complex.ofReal_re] at h1
  have hb : (⟪KyFan.ascBasis hB hn ⟨0, h1N⟩, (A - B) (KyFan.ascBasis hB hn ⟨0, h1N⟩)⟫_ℂ).re
      ≤ ‖A - B‖ := by
    calc (⟪KyFan.ascBasis hB hn ⟨0, h1N⟩, (A - B) (KyFan.ascBasis hB hn ⟨0, h1N⟩)⟫_ℂ).re
        ≤ ‖⟪KyFan.ascBasis hB hn ⟨0, h1N⟩, (A - B) (KyFan.ascBasis hB hn ⟨0, h1N⟩)⟫_ℂ‖ :=
          Complex.re_le_norm _
      _ ≤ ‖KyFan.ascBasis hB hn ⟨0, h1N⟩‖ * ‖(A - B) (KyFan.ascBasis hB hn ⟨0, h1N⟩)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖KyFan.ascBasis hB hn ⟨0, h1N⟩‖ * (‖A - B‖ * ‖KyFan.ascBasis hB hn ⟨0, h1N⟩‖) := by
          gcongr
          exact (A - B).le_opNorm _
      _ = ‖A - B‖ := by rw [hu]; ring
  linarith

/-- **The lowest eigenvalue is `1`-Lipschitz in the operator norm**: `|E₁(A) − E₁(B)| ≤ ‖A − B‖`. -/
theorem eigAsc_zero_lipschitz (A B : V →L[ℂ] V) (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (hn : Module.finrank ℂ V = N) (h1N : 1 ≤ N) :
    |KyFan.eigAsc hA hn ⟨0, h1N⟩ - KyFan.eigAsc hB hn ⟨0, h1N⟩| ≤ ‖A - B‖ := by
  have h1 := eigAsc_zero_le A B hA hB hn h1N
  have h2 := eigAsc_zero_le B A hB hA hn h1N
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- `−A` is symmetric. -/
theorem isSymmetric_neg {A : V →L[ℂ] V} (hA : (A : V →ₗ[ℂ] V).IsSymmetric) :
    ((-A : V →L[ℂ] V) : V →ₗ[ℂ] V).IsSymmetric := by
  intro x y
  change ⟪-(A x), y⟫_ℂ = ⟪x, -(A y)⟫_ℂ
  rw [inner_neg_left, inner_neg_right]
  rw [show ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ from hA x y]

/-- **`E_i(−A) = −E_{N+1−i}(A)`** (sorted eigenvalues of `−A`); the paper's "via `−H`" (line 110). -/
theorem eigAsc_neg {A : V →L[ℂ] V} (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hn : Module.finrank ℂ V = N) (i : Fin N) :
    KyFan.eigAsc (isSymmetric_neg hA) hn i = -KyFan.eigAsc hA hn i.rev := by
  have h := KyFan.eigAsc_eq_of_basis (isSymmetric_neg hA) hn
    ((KyFan.ascBasis hA hn).reindex Fin.revPerm) (fun i => -KyFan.eigAsc hA hn i.rev)
    (fun i j hij => neg_le_neg (KyFan.eigAsc_monotone hA hn (Fin.rev_le_rev.mpr hij)))
    (fun i => by
      simp only [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
      change -((A : V →ₗ[ℂ] V) (KyFan.ascBasis hA hn i.rev)) = _
      rw [KyFan.apply_ascBasis, Complex.ofReal_neg, neg_smul])
  exact congrFun h i

theorem rev_zero_eq (h1N : 1 ≤ N) : Fin.rev (⟨0, h1N⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
  Fin.ext (by simp [Fin.val_rev])

/-- Rayleigh from above: `Re⟨u, A u⟩ ≤ E_N(A)` for a unit vector `u`. -/
theorem rayleigh_top {A : V →L[ℂ] V} (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hn : Module.finrank ℂ V = N) (h1N : 1 ≤ N) {u : V} (hu : ‖u‖ = 1) :
    (⟪u, A u⟫_ℂ).re ≤ KyFan.eigAsc hA hn ⟨N - 1, by omega⟩ := by
  have h := KyFan.rayleigh (isSymmetric_neg hA) hn h1N hu
  rw [eigAsc_neg hA hn, rev_zero_eq] at h
  change _ ≤ (⟪u, -(A u)⟫_ℂ).re at h
  rw [inner_neg_right, Complex.neg_re] at h
  linarith

/-- **The highest eigenvalue is `1`-Lipschitz**: `|E_N(A) − E_N(B)| ≤ ‖A − B‖`. -/
theorem eigAsc_top_lipschitz (A B : V →L[ℂ] V) (hA : (A : V →ₗ[ℂ] V).IsSymmetric)
    (hB : (B : V →ₗ[ℂ] V).IsSymmetric) (hn : Module.finrank ℂ V = N) (h1N : 1 ≤ N) :
    |KyFan.eigAsc hA hn ⟨N - 1, by omega⟩ - KyFan.eigAsc hB hn ⟨N - 1, by omega⟩| ≤ ‖A - B‖ := by
  have h := eigAsc_zero_lipschitz (-A) (-B) (isSymmetric_neg hA) (isSymmetric_neg hB) hn h1N
  rw [eigAsc_neg hA hn, eigAsc_neg hB hn, rev_zero_eq] at h
  have e1 : ‖-A - -B‖ = ‖A - B‖ := by rw [neg_sub_neg, norm_sub_rev]
  rw [e1] at h
  calc |KyFan.eigAsc hA hn ⟨N - 1, by omega⟩ - KyFan.eigAsc hB hn ⟨N - 1, by omega⟩|
      = |-KyFan.eigAsc hA hn ⟨N - 1, by omega⟩ - -KyFan.eigAsc hB hn ⟨N - 1, by omega⟩| := by
        rw [neg_sub_neg]
        exact abs_sub_comm _ _
    _ ≤ ‖A - B‖ := h

/-- Coefficients of an eigenvector in the sorted eigenbasis: `(E_j − c)⟨b_j, w⟩ = 0`. -/
theorem coeff_eq {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) (hn : Module.finrank ℂ V = N) {w : V}
    {c : ℂ} (hw : T w = c • w) (j : Fin N) :
    ((KyFan.eigAsc hT hn j : ℂ) - c) * ⟪KyFan.ascBasis hT hn j, w⟫_ℂ = 0 := by
  have h1 : ⟪T (KyFan.ascBasis hT hn j), w⟫_ℂ = ⟪KyFan.ascBasis hT hn j, T w⟫_ℂ := hT _ _
  rw [KyFan.apply_ascBasis, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  linear_combination h1

theorem eq_zero_of_coeff (b : OrthonormalBasis (Fin N) ℂ V) {w : V}
    (h : ∀ j, ⟪b j, w⟫_ℂ = 0) : w = 0 := by
  rw [← b.sum_repr' w]
  simp [h]

/-- **A sorted eigenvalue at distance `≥ D > 0` from all others is isolated and simple**
(main.tex lines 102 to 105, the paper's isolated band, read at one `k`): the eigenspace is spanned
by the matching vector of the sorted orthonormal eigenbasis, and every other eigenvalue is at
distance `≥ D`. -/
theorem isolated_of_sorted (A : V →L[ℂ] V) {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (hAT : (A : V →ₗ[ℂ] V) = T)
    (hn : Module.finrank ℂ V = N) (i : Fin N) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ j, j ≠ i → D ≤ |KyFan.eigAsc hT hn j - KyFan.eigAsc hT hn i|) :
    IsolatedSimple A (KyFan.eigAsc hT hn i) (KyFan.ascBasis hT hn i) D := by
  unfold IsolatedSimple
  rw [hAT]
  have hne : ∀ j, j ≠ i → (KyFan.eigAsc hT hn j : ℂ) - (KyFan.eigAsc hT hn i : ℂ) ≠ 0 := by
    intro j hj h
    have h2 := hgap j hj
    have h3 : KyFan.eigAsc hT hn j = KyFan.eigAsc hT hn i := by
      exact_mod_cast sub_eq_zero.1 h
    rw [h3, sub_self, abs_zero] at h2
    linarith
  refine ⟨?_, ?_⟩
  · ext w
    rw [mem_eigenspace_iff, Submodule.mem_span_singleton]
    constructor
    · intro hw
      refine ⟨⟪KyFan.ascBasis hT hn i, w⟫_ℂ, ?_⟩
      have hz : ∀ j, j ≠ i → ⟪KyFan.ascBasis hT hn j, w⟫_ℂ = 0 := fun j hj =>
        (mul_eq_zero.1 (coeff_eq hT hn hw j)).resolve_left (hne j hj)
      conv_rhs => rw [← (KyFan.ascBasis hT hn).sum_repr' w]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [hz j hj, zero_smul]) (by simp)]
    · rintro ⟨a, rfl⟩
      rw [map_smul, KyFan.apply_ascBasis]
      exact smul_comm _ _ _
  · intro c hc hci
    obtain ⟨w, hw, hw0⟩ := hc.exists_hasEigenvector
    rw [mem_eigenspace_iff] at hw
    obtain ⟨j, hj⟩ : ∃ j, ⟪KyFan.ascBasis hT hn j, w⟫_ℂ ≠ 0 := by
      by_contra hcon
      exact hw0 (eq_zero_of_coeff _ fun j => by_contra fun h => hcon ⟨j, h⟩)
    have hcj : c = KyFan.eigAsc hT hn j := by
      have h4 := (mul_eq_zero.1 (coeff_eq hT hn hw j)).resolve_right hj
      linear_combination -h4
    have hji : j ≠ i := by
      rintro rfl
      exact hci hcj
    rw [hcj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hgap j hji

/-- Lowest sorted eigenvalue with gap `E₂ − E₁ ≥ D` is isolated and simple. -/
theorem isolated_low (A : V →L[ℂ] V) {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (hAT : (A : V →ₗ[ℂ] V) = T)
    (hn : Module.finrank ℂ V = N) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : D ≤ KyFan.eigAsc hT hn ⟨1, hN⟩ - KyFan.eigAsc hT hn ⟨0, by omega⟩) :
    IsolatedSimple A (KyFan.eigAsc hT hn ⟨0, by omega⟩) (KyFan.ascBasis hT hn ⟨0, by omega⟩) D := by
  apply isolated_of_sorted A hT hAT hn ⟨0, by omega⟩ D hD
  intro j hj
  have hj0 : 1 ≤ j.val := by
    rcases Nat.eq_zero_or_pos j.val with h | h
    · exact absurd (Fin.ext h : j = ⟨0, by omega⟩) hj
    · exact h
  have hmono : KyFan.eigAsc hT hn ⟨1, hN⟩ ≤ KyFan.eigAsc hT hn j :=
    KyFan.eigAsc_monotone hT hn (Fin.le_iff_val_le_val.2 hj0)
  exact le_trans (by linarith) (le_abs_self _)

/-- Highest sorted eigenvalue with gap `E_N − E_{N−1} ≥ D` is isolated and simple. -/
theorem isolated_high (A : V →L[ℂ] V) {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric)
    (hAT : (A : V →ₗ[ℂ] V) = T)
    (hn : Module.finrank ℂ V = N) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : D ≤ KyFan.eigAsc hT hn ⟨N - 1, by omega⟩ - KyFan.eigAsc hT hn ⟨N - 2, by omega⟩) :
    IsolatedSimple A (KyFan.eigAsc hT hn ⟨N - 1, by omega⟩)
      (KyFan.ascBasis hT hn ⟨N - 1, by omega⟩) D := by
  apply isolated_of_sorted A hT hAT hn ⟨N - 1, by omega⟩ D hD
  intro j hj
  have hj0 : j.val ≤ N - 2 := by
    have h1 := j.isLt
    have h2 : j.val ≠ N - 1 := fun h => hj (Fin.ext h)
    omega
  have hmono : KyFan.eigAsc hT hn j ≤ KyFan.eigAsc hT hn ⟨N - 2, by omega⟩ :=
    KyFan.eigAsc_monotone hT hn (Fin.le_iff_val_le_val.2 hj0)
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

end Operator

/-- A real function squeezed by a continuous operator family is continuous. -/
theorem continuous_of_lip {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {f : ℝ × ℝ → ℝ} {H : ℝ × ℝ → V →L[ℂ] V} (hH : Continuous H)
    (h : ∀ a b, |f a - f b| ≤ ‖H a - H b‖) : Continuous f := by
  rw [Metric.continuous_iff] at hH ⊢
  intro b ε hε
  obtain ⟨δ, hδ, hb⟩ := hH b ε hε
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [Real.dist_eq]
  exact (h a b).trans_lt (by rw [← dist_eq_norm]; exact hb a ha)

/-! ## 2. The model: sorted bands -/

variable {N d : ℕ}

theorem hnE : Module.finrank ℂ (EuclideanSpace ℂ (Fin N)) = N := finrank_euclideanSpace_fin

/-- **The paper's sorted eigenvalues** `E₁(k) ≤ … ≤ E_N(k)` (main.tex line 102):
`Esort M k i = E_{i+1}(k)`. -/
def Esort (M : RangeDHam N d) (k : ℝ × ℝ) (i : Fin N) : ℝ :=
  KyFan.eigAsc (Hop_symm M k) hnE i

/-- The matching orthonormal eigenbasis vector (Mathlib's choice; no regularity in `k`). -/
def ψsort (M : RangeDHam N d) (k : ℝ × ℝ) (i : Fin N) : EuclideanSpace ℂ (Fin N) :=
  KyFan.ascBasis (Hop_symm M k) hnE i

/-- The lowest band `E₁` (main.tex lines 102, 110). -/
def E1 (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) : ℝ := Esort M k ⟨0, h⟩

/-- The highest band `E_N` (main.tex lines 102, 110). -/
def EN (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) : ℝ := Esort M k ⟨N - 1, by omega⟩

theorem Esort_mono (M : RangeDHam N d) (k : ℝ × ℝ) : Monotone (Esort M k) :=
  KyFan.eigAsc_monotone _ _

theorem ψsort_norm (M : RangeDHam N d) (k : ℝ × ℝ) (i : Fin N) : ‖ψsort M k i‖ = 1 :=
  (KyFan.ascBasis _ _).orthonormal.1 i

theorem Esort_eig (M : RangeDHam N d) (k : ℝ × ℝ) (i : Fin N) :
    Hop d M.C k (ψsort M k i) = (Esort M k i : ℂ) • ψsort M k i :=
  KyFan.apply_ascBasis _ _ i

/-- Every sorted eigenvalue lies in `[a, a + W]` (main.tex line 106). -/
theorem Esort_mem_width (M : RangeDHam N d) (k : ℝ × ℝ) (i : Fin N) :
    M.a ≤ Esort M k i ∧ Esort M k i ≤ M.a + M.W := by
  refine Qgeo.CorollariesClosed.eig_mem_width M k _ (hasEigenvalue_of_hasEigenvector
    (hasEigenvector_iff.2 ⟨mem_eigenspace_iff.2 (Esort_eig M k i), fun h => ?_⟩))
  have h1 := ψsort_norm M k i
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Sorted eigenvalues are invariant under any translation that leaves `H` invariant. -/
theorem Esort_translate (M : RangeDHam N d) (v : ℝ × ℝ)
    (hH : ∀ k, Hop d M.C (k + v) = Hop d M.C k) (k : ℝ × ℝ) (i : Fin N) :
    Esort M (k + v) i = Esort M k i :=
  eigAsc_congr (hH k) _ _ _ i

/-- **(1) `E₁` is continuous** (main.tex line 102; the paper uses it silently). -/
theorem E1_continuous (M : RangeDHam N d) (h : 0 < N) : Continuous (E1 M h) :=
  continuous_of_lip (Hop_continuous M) fun a b =>
    eigAsc_zero_lipschitz (Hop d M.C a) (Hop d M.C b) (Hop_symm M a) (Hop_symm M b) hnE h

/-- **(1) `E₁` is `2π` periodic in `kₓ`** (main.tex line 102). -/
theorem E1_periodic_x (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) :
    E1 M h (k + (2 * Real.pi, 0)) = E1 M h k :=
  Esort_translate M _ (Hop_periodic_x M.C) k _

/-- **(1) `E₁` is `2π` periodic in `k_y`** (main.tex line 102). -/
theorem E1_periodic_y (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) :
    E1 M h (k + (0, 2 * Real.pi)) = E1 M h k :=
  Esort_translate M _ (Hop_periodic_y M.C) k _

/-- **(1) `E_N` is continuous** (main.tex lines 102, 110). -/
theorem EN_continuous (M : RangeDHam N d) (h : 0 < N) : Continuous (EN M h) :=
  continuous_of_lip (Hop_continuous M) fun a b =>
    eigAsc_top_lipschitz (Hop d M.C a) (Hop d M.C b) (Hop_symm M a) (Hop_symm M b) hnE h

/-- **(1) `E_N` is `2π` periodic in `kₓ`** (main.tex line 102). -/
theorem EN_periodic_x (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) :
    EN M h (k + (2 * Real.pi, 0)) = EN M h k :=
  Esort_translate M _ (Hop_periodic_x M.C) k _

/-- **(1) `E_N` is `2π` periodic in `k_y`** (main.tex line 102). -/
theorem EN_periodic_y (M : RangeDHam N d) (h : 0 < N) (k : ℝ × ℝ) :
    EN M h (k + (0, 2 * Real.pi)) = EN M h k :=
  Esort_translate M _ (Hop_periodic_y M.C) k _

/-! ## 3. The paper's gap gives `IsolatedSimple` -/

/-- **(2) Lowest band**: if `E₂(k) − E₁(k) ≥ D > 0` at every `k` (main.tex line 104 with `n = 1`,
only the upper neighbour exists), then at every `k`, `E₁(k)` is a simple eigenvalue with unit
eigenvector `ψsort M k 0` and every other eigenvalue at distance `≥ D`. -/
theorem E1_isolated (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ k, D ≤ Esort M k ⟨1, hN⟩ - Esort M k ⟨0, by omega⟩) (k : ℝ × ℝ) :
    IsolatedSimple (Hop d M.C k) (E1 M (by omega) k) (ψsort M k ⟨0, by omega⟩) D := by
  exact isolated_low (Hop d M.C k) (Hop_symm M k) rfl hnE hN D hD (hgap k)

/-- **(2) Highest band**: if `E_N(k) − E_{N−1}(k) ≥ D > 0` at every `k` (main.tex line 104 with
`n = N`), then `E_N(k)` is simple with unit eigenvector `ψsort M k (N − 1)` and gap `D`. -/
theorem EN_isolated (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ k, D ≤ Esort M k ⟨N - 1, by omega⟩ - Esort M k ⟨N - 2, by omega⟩) (k : ℝ × ℝ) :
    IsolatedSimple (Hop d M.C k) (EN M (by omega) k) (ψsort M k ⟨N - 1, by omega⟩) D := by
  exact isolated_high (Hop d M.C k) (Hop_symm M k) rfl hnE hN D hD (hgap k)

/-! ## 4. The consequence with the paper's hypotheses only -/

/-- **(3) Lowest band, paper's hypotheses only** (main.tex lines 100 to 110, 113 to 115, 121, 693).
Hypotheses: `M : RangeDHam N d` (lines 100, 106), `N ≥ 2`, and the gap `E₂(k) − E₁(k) ≥ D > 0` at
every `k` (line 104, `n = 1`). Then: the band has exactly one pointwise `tr g` (`trgBand`), it is
continuous and `2π` periodic, `Λ² = max_k tr g` is attained at a point of `[0, 2π]²` (line 121), and
`Λ² ≤ d²W²/(2D²)` (line 693). -/
theorem lowest_band (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ k, D ≤ Esort M k ⟨1, hN⟩ - Esort M k ⟨0, by omega⟩) :
    (∃! TG, IsTrG M (E1 M (by omega)) TG) ∧
    Continuous (trgBand M (E1 M (by omega))) ∧
    (∀ k, trgBand M (E1 M (by omega)) (k + (2 * Real.pi, 0)) = trgBand M (E1 M (by omega)) k) ∧
    (∀ k, trgBand M (E1 M (by omega)) (k + (0, 2 * Real.pi)) = trgBand M (E1 M (by omega)) k) ∧
    (∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand M (E1 M (by omega)) k ≤ trgBand M (E1 M (by omega)) k₀) ∧
      LsqBand M (E1 M (by omega)) = trgBand M (E1 M (by omega)) k₀) ∧
    LsqBand M (E1 M (by omega)) ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) := by
  have h0 : 0 < N := by omega
  have hψ : ∀ k, ‖ψsort M k ⟨0, h0⟩‖ = 1 := fun k => ψsort_norm M k _
  have hiso := E1_isolated M hN D hD hgap
  have hc := E1_continuous M h0
  exact ⟨band_trg_existsUnique M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso,
    trgBand_continuous M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso hc,
    trgBand_periodic_x M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso (E1_periodic_x M h0),
    trgBand_periodic_y M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso (E1_periodic_y M h0),
    LsqBand_isMax M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso hc (E1_periodic_x M h0) (E1_periodic_y M h0),
    (LsqBand_le M D hD (E1 M h0) (fun k => ψsort M k ⟨0, h0⟩) hψ hiso).2⟩

/-- **(3) Highest band, paper's hypotheses only** (main.tex lines 100 to 110, 113 to 115, 121,
693). Hypotheses: `M : RangeDHam N d`, `N ≥ 2`, the gap `E_N(k) − E_{N−1}(k) ≥ D > 0` at every `k`
(line 104, `n = N`). Conclusions as in `lowest_band`. -/
theorem highest_band (M : RangeDHam N d) (hN : 2 ≤ N) (D : ℝ) (hD : 0 < D)
    (hgap : ∀ k, D ≤ Esort M k ⟨N - 1, by omega⟩ - Esort M k ⟨N - 2, by omega⟩) :
    (∃! TG, IsTrG M (EN M (by omega)) TG) ∧
    Continuous (trgBand M (EN M (by omega))) ∧
    (∀ k, trgBand M (EN M (by omega)) (k + (2 * Real.pi, 0)) = trgBand M (EN M (by omega)) k) ∧
    (∀ k, trgBand M (EN M (by omega)) (k + (0, 2 * Real.pi)) = trgBand M (EN M (by omega)) k) ∧
    (∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand M (EN M (by omega)) k ≤ trgBand M (EN M (by omega)) k₀) ∧
      LsqBand M (EN M (by omega)) = trgBand M (EN M (by omega)) k₀) ∧
    LsqBand M (EN M (by omega)) ≤ (d : ℝ) ^ 2 * M.W ^ 2 / (2 * D ^ 2) := by
  have h0 : 0 < N := by omega
  have hψ : ∀ k, ‖ψsort M k ⟨N - 1, by omega⟩‖ = 1 := fun k => ψsort_norm M k _
  have hiso := EN_isolated M hN D hD hgap
  have hc := EN_continuous M h0
  exact ⟨band_trg_existsUnique M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso,
    trgBand_continuous M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso hc,
    trgBand_periodic_x M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso (EN_periodic_x M h0),
    trgBand_periodic_y M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso (EN_periodic_y M h0),
    LsqBand_isMax M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso hc (EN_periodic_x M h0) (EN_periodic_y M h0),
    (LsqBand_le M D hD (EN M h0) (fun k => ψsort M k ⟨N - 1, by omega⟩) hψ hiso).2⟩

/-! ## 5. Instance: the rotating model -/

theorem Hrot_shift (k : ℝ × ℝ) (v : V2) : Hrot (k + (Real.pi, 0)) v = -Hrot k v := by
  rw [Hrot_apply, Hrot_apply]
  have h1 : (k + (Real.pi, 0)).1 = k.1 + Real.pi := rfl
  rw [h1, Real.cos_add_pi, Real.sin_add_pi]
  simp only [Complex.ofReal_neg, neg_smul, neg_add]

/-- `ψrot (k + (π, 0))` is a unit eigenvector of `H(k)` for `−1`. -/
theorem Hrot_eig_neg (k : ℝ × ℝ) :
    Hrot k (ψrot (k + (Real.pi, 0))) = -ψrot (k + (Real.pi, 0)) := by
  have h := Hrot_eig (k + (Real.pi, 0))
  rw [Hrot_shift] at h
  simp only [Erot, Complex.ofReal_one, one_smul] at h
  exact neg_eq_iff_eq_neg.1 h

/-- **`E₁ = −1` for `Mrot`** at every `k` (the brief's check value). -/
theorem rot_E1 (k : ℝ × ℝ) : Esort Mrot k ⟨0, by norm_num⟩ = -1 := by
  have hle : Esort Mrot k ⟨0, by norm_num⟩ ≤ -1 := by
    have hu := GaugeFree.ψrot_norm (k + (Real.pi, 0))
    have h1 := KyFan.rayleigh (Hop_symm Mrot k) hnE (by norm_num) hu
    have he : (Hop 1 Mrot.C k : V2 →ₗ[ℂ] V2) (ψrot (k + (Real.pi, 0)))
        = -ψrot (k + (Real.pi, 0)) := by
      change Hop 1 Mrot.C k _ = _
      rw [Mrot_eig']
      exact Hrot_eig_neg k
    rw [he, inner_neg_right, Complex.neg_re, inner_self_eq_norm_sq_to_K, hu] at h1
    convert h1 using 1
    all_goals first | rfl | norm_num
  have h2 := (Esort_mem_width Mrot k ⟨0, by norm_num⟩).1
  have ha : Mrot.a = -1 := rfl
  linarith

/-- **`E₂ = 1` for `Mrot`** at every `k`. -/
theorem rot_E2 (k : ℝ × ℝ) : Esort Mrot k ⟨1, by norm_num⟩ = 1 := by
  have hge : 1 ≤ Esort Mrot k ⟨1, by norm_num⟩ := by
    have hu := GaugeFree.ψrot_norm k
    have h1 := rayleigh_top (Hop_symm Mrot k) hnE (by norm_num) hu
    rw [Mrot_eig', Hrot_eig] at h1
    simp only [Erot, Complex.ofReal_one, one_smul] at h1
    rw [inner_self_eq_norm_sq_to_K, hu] at h1
    convert h1 using 1
    all_goals first | rfl | norm_num
  have h2 := (Esort_mem_width Mrot k ⟨1, by norm_num⟩).2
  have ha : Mrot.a + Mrot.W = 1 := by
    show (-1 : ℝ) + 2 = 1
    norm_num
  linarith

/-- **Non-vacuity of (1) to (3) for the lowest band**: `Mrot`, `N = 2`, `D = 2`; the gap
hypothesis of `E1_isolated` and `lowest_band` holds (`E₂ − E₁ = 2`), `E₁ = −1`, and `lowest_band`
applies: `Λ² ≤ 1/2`. -/
theorem rot_lowest :
    (∀ k, (2 : ℝ) ≤ Esort Mrot k ⟨1, by norm_num⟩ - Esort Mrot k ⟨0, by omega⟩) ∧
    E1 Mrot (by norm_num) = (fun _ => -1) ∧
    Continuous (trgBand Mrot (E1 Mrot (by norm_num))) ∧
    (∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      LsqBand Mrot (E1 Mrot (by norm_num)) = trgBand Mrot (E1 Mrot (by norm_num)) k₀) ∧
    LsqBand Mrot (E1 Mrot (by norm_num)) ≤ 1 / 2 := by
  have hgap : ∀ k, (2 : ℝ) ≤ Esort Mrot k ⟨1, by norm_num⟩ - Esort Mrot k ⟨0, by omega⟩ := by
    intro k
    rw [rot_E1, rot_E2]
    norm_num
  obtain ⟨-, hc, -, -, ⟨k₀, hk₀, -, hL⟩, hle⟩ := lowest_band Mrot le_rfl 2 two_pos hgap
  have hW : ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) = 1 / 2 := by
    show ((1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ 2 / (2 * 2 ^ 2) = 1 / 2
    norm_num
  refine ⟨hgap, funext fun k => rot_E1 k, hc, ⟨k₀, hk₀, hL⟩, ?_⟩
  rw [← hW]
  exact hle

/-- **Non-vacuity of (1) to (3) for the highest band**: `Mrot`, `D = 2`; the gap hypothesis of
`EN_isolated` and `highest_band` holds, `E_N = Erot = 1`, and `Λ² = 1/4` (`BandMetric.rot_LsqBand`). -/
theorem rot_highest :
    (∀ k, (2 : ℝ) ≤ Esort Mrot k ⟨2 - 1, by omega⟩ - Esort Mrot k ⟨2 - 2, by omega⟩) ∧
    EN Mrot (by norm_num) = Erot ∧
    Continuous (trgBand Mrot (EN Mrot (by norm_num))) ∧
    LsqBand Mrot (EN Mrot (by norm_num)) = 1 / 4 ∧
    LsqBand Mrot (EN Mrot (by norm_num)) ≤ ((1 : ℕ) : ℝ) ^ 2 * Mrot.W ^ 2 / (2 * 2 ^ 2) := by
  have hgap : ∀ k, (2 : ℝ) ≤ Esort Mrot k ⟨2 - 1, by omega⟩ - Esort Mrot k ⟨2 - 2, by omega⟩ := by
    intro k
    show (2 : ℝ) ≤ Esort Mrot k ⟨1, by norm_num⟩ - Esort Mrot k ⟨0, by norm_num⟩
    rw [rot_E1, rot_E2]
    norm_num
  have hEN : EN Mrot (by norm_num) = Erot := funext fun k => rot_E2 k
  obtain ⟨-, hc, -, -, -, hle⟩ := highest_band Mrot le_rfl 2 two_pos hgap
  refine ⟨hgap, hEN, hc, ?_, hle⟩
  rw [hEN]
  exact rot_LsqBand.1

/-! ## 6. (4) Continuity forces periodicity -/

/-- **(4) A continuous band energy is periodic** (the remark of `BandMetric`'s report; main.tex
line 102, `H` periodic). Hypotheses: `M : RangeDHam N d` (lines 100, 106); `0 < D`; at every `k`,
`E₀ k` a simple eigenvalue of `H(k)` with eigenvector `ψ₀ k ≠ 0` and gap `≥ D` (lines 102 to 105, as
in `lem_gradient_sup`); `E₀` continuous; `v` a period of `H`. Then `E₀(k + v) = E₀(k)`.
Proof: `f(k) = E₀(k + v) − E₀(k)` takes values in `{0} ∪ {|t| ≥ D}`; if it vanishes somewhere it
vanishes everywhere (clopen set); otherwise it has one sign and `|E₀(k + nv) − E₀(k)| ≥ nD`,
contradicting `E₀ ∈ [a, a + W]`. `ψ₀ k ≠ 0` cannot be dropped: with `ψ₀ = 0` the hypothesis only
says that `E₀ k` avoids the spectrum. -/
theorem periodic_of_continuous (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ψ₀ k ≠ 0)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (hc : Continuous E₀)
    (v : ℝ × ℝ) (hH : ∀ k, Hop d M.C (k + v) = Hop d M.C k) (k : ℝ × ℝ) :
    E₀ (k + v) = E₀ k := by
  have heig : ∀ k, HasEigenvalue (Hop d M.C k : EuclideanSpace ℂ (Fin N) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin N)) (E₀ k : ℂ) := fun k =>
    hasEigenvalue_of_hasEigenvector (hasEigenvector_iff.2
      ⟨by rw [(hiso k).1]; exact Submodule.mem_span_singleton_self _, hψ₀ k⟩)
  have hbd : ∀ k, M.a ≤ E₀ k ∧ E₀ k ≤ M.a + M.W := fun k =>
    Qgeo.CorollariesClosed.eig_mem_width M k _ (heig k)
  set f : ℝ × ℝ → ℝ := fun k => E₀ (k + v) - E₀ k with hf
  have hfc : Continuous f := (hc.comp (continuous_id.add continuous_const)).sub hc
  have hdich : ∀ k, f k = 0 ∨ D ≤ |f k| := by
    intro k
    by_cases h : E₀ (k + v) = E₀ k
    · left
      simp only [hf, h, sub_self]
    · right
      have h1 := heig (k + v)
      rw [hH k] at h1
      have h2 := (hiso k).2 _ h1 (fun h' => h (by exact_mod_cast h'))
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2
      exact h2
  -- the zero set is clopen
  have hZ : IsClopen {k | f k = 0} := by
    refine ⟨isClosed_eq hfc continuous_const, ?_⟩
    have he : {k | f k = 0} = {k | |f k| < D} := by
      ext k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        rw [h, abs_zero]
        exact hD
      · intro h
        rcases hdich k with h' | h'
        · exact h'
        · linarith
    rw [he]
    exact isOpen_lt (continuous_abs.comp hfc) continuous_const
  by_cases hne : ({k | f k = 0} : Set (ℝ × ℝ)).Nonempty
  · have hall := hZ.eq_univ hne
    have hk : k ∈ {k | f k = 0} := by rw [hall]; exact Set.mem_univ k
    exact sub_eq_zero.1 hk
  · exfalso
    have hnz : ∀ k, f k ≠ 0 := fun k h => hne ⟨k, h⟩
    have hP : IsClopen {k | 0 < f k} := by
      refine ⟨?_, isOpen_lt continuous_const hfc⟩
      have he : {k | 0 < f k} = {k | D ≤ f k} := by
        ext k
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro h
          rcases hdich k with h' | h'
          · exact absurd h' (hnz k)
          · rwa [abs_of_pos h] at h'
        · intro h
          linarith
      rw [he]
      exact isClosed_le continuous_const hfc
    -- iterate along `v`
    have hiter : ∀ s : ℝ, (∀ k, s ≤ f k) → ∀ n : ℕ, E₀ 0 + n * s ≤ E₀ ((n : ℝ) • v) := by
      intro s hs n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hs ((n : ℝ) • v)
        have h2 : ((n + 1 : ℕ) : ℝ) • v = (n : ℝ) • v + v := by
          push_cast
          rw [add_smul, one_smul]
        rw [h2]
        simp only [hf] at h1
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (M.W / D)
    have hnD : M.W < n * D := by
      rwa [div_lt_iff₀ hD] at hn
    by_cases hpos : ({k | 0 < f k} : Set (ℝ × ℝ)).Nonempty
    · have hall := hP.eq_univ hpos
      have hs : ∀ k, D ≤ f k := by
        intro k
        have hk : k ∈ {k | 0 < f k} := by rw [hall]; exact Set.mem_univ k
        rcases hdich k with h' | h'
        · exact absurd h' (hnz k)
        · rwa [abs_of_pos hk] at h'
      have h1 := hiter D hs n
      have h2 := hbd 0
      have h3 := hbd ((n : ℝ) • v)
      linarith
    · have hs : ∀ k, D ≤ -f k := by
        intro k
        have hk : ¬ 0 < f k := fun h => hpos ⟨k, h⟩
        have hk' : f k < 0 := lt_of_le_of_ne (not_lt.1 hk) (hnz k)
        rcases hdich k with h' | h'
        · exact absurd h' (hnz k)
        · rwa [abs_of_neg hk'] at h'
      -- apply the same iteration to `-E₀`
      have hiter' : ∀ n : ℕ, E₀ ((n : ℝ) • v) + n * D ≤ E₀ 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 := hs ((n : ℝ) • v)
          have h2 : ((n + 1 : ℕ) : ℝ) • v = (n : ℝ) • v + v := by
            push_cast
            rw [add_smul, one_smul]
          rw [h2]
          simp only [hf] at h1
          push_cast
          linarith
      have h1 := hiter' n
      have h2 := hbd 0
      have h3 := hbd ((n : ℝ) • v)
      linarith

/-- **(4), applied**: `Λ² = max_k tr g` (main.tex line 121) for any continuous `E₀` under the
hypotheses of `lem_gradient_sup` (lines 100, 102 to 106): the periodicity hypotheses of
`BandMetric.LsqBand_isMax` are dropped. -/
theorem LsqBand_isMax_of_continuous (M : RangeDHam N d) (D : ℝ) (hD : 0 < D) (E₀ : ℝ × ℝ → ℝ)
    (ψ₀ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (hψ₀ : ∀ k, ‖ψ₀ k‖ = 1)
    (hiso : ∀ k, IsolatedSimple (Hop d M.C k) (E₀ k) (ψ₀ k) D) (hE₀ : Continuous E₀) :
    ∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand M E₀ k ≤ trgBand M E₀ k₀) ∧ LsqBand M E₀ = trgBand M E₀ k₀ := by
  have hne : ∀ k, ψ₀ k ≠ 0 := fun k h => by
    have h1 := hψ₀ k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  exact LsqBand_isMax M D hD E₀ ψ₀ hψ₀ hiso hE₀
    (periodic_of_continuous M D hD E₀ ψ₀ hne hiso hE₀ _ (Hop_periodic_x M.C))
    (periodic_of_continuous M D hD E₀ ψ₀ hne hiso hE₀ _ (Hop_periodic_y M.C))

/-- **Non-vacuity of (4)**: `Mrot`, `D = 2`, `E₀ = Erot` (continuous), `ψ₀ = ψrot`; all hypotheses
of `periodic_of_continuous` and `LsqBand_isMax_of_continuous` hold together. -/
theorem rot_periodic :
    (∀ k, ψrot k ≠ 0) ∧ (∀ k, IsolatedSimple (Hop 1 Mrot.C k) (Erot k) (ψrot k) 2) ∧
    Continuous Erot ∧ (∀ k, Erot (k + (2 * Real.pi, 0)) = Erot k) ∧
    ∃ k₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi),
      (∀ k, trgBand Mrot Erot k ≤ trgBand Mrot Erot k₀) ∧ LsqBand Mrot Erot = trgBand Mrot Erot k₀ := by
  have hne : ∀ k, ψrot k ≠ 0 := fun k h => by
    have h1 := GaugeFree.ψrot_norm k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hc : Continuous Erot := continuous_const
  exact ⟨hne, Mrot_isolated, hc,
    periodic_of_continuous Mrot 2 two_pos Erot ψrot hne Mrot_isolated hc _ (Hop_periodic_x Mrot.C),
    LsqBand_isMax_of_continuous Mrot 2 two_pos Erot ψrot GaugeFree.ψrot_norm Mrot_isolated hc⟩

end

end Qgeo.ExtremalBand

#print axioms Qgeo.ExtremalBand.eigAsc_zero_lipschitz
#print axioms Qgeo.ExtremalBand.eigAsc_top_lipschitz
#print axioms Qgeo.ExtremalBand.eigAsc_neg
#print axioms Qgeo.ExtremalBand.isolated_of_sorted
#print axioms Qgeo.ExtremalBand.E1_continuous
#print axioms Qgeo.ExtremalBand.E1_periodic_x
#print axioms Qgeo.ExtremalBand.E1_periodic_y
#print axioms Qgeo.ExtremalBand.EN_continuous
#print axioms Qgeo.ExtremalBand.EN_periodic_x
#print axioms Qgeo.ExtremalBand.EN_periodic_y
#print axioms Qgeo.ExtremalBand.E1_isolated
#print axioms Qgeo.ExtremalBand.EN_isolated
#print axioms Qgeo.ExtremalBand.lowest_band
#print axioms Qgeo.ExtremalBand.highest_band
#print axioms Qgeo.ExtremalBand.rot_E1
#print axioms Qgeo.ExtremalBand.rot_E2
#print axioms Qgeo.ExtremalBand.rot_lowest
#print axioms Qgeo.ExtremalBand.rot_highest
#print axioms Qgeo.ExtremalBand.periodic_of_continuous
#print axioms Qgeo.ExtremalBand.LsqBand_isMax_of_continuous
#print axioms Qgeo.ExtremalBand.rot_periodic
