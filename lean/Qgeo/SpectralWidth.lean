import Qgeo.BernsteinMatrix
import Qgeo.BernsteinFirst
import Qgeo.BernsteinAll
import Qgeo.GradientFull
import Qgeo.GradientTrig
import Qgeo.LemmaGFull
import Qgeo.LemmaGTrig

/-!
# The width hypothesis is the total spectral width

Paper: `qgeo/paper/main.tex`, line 106 (`W = max_k E_N − min_k E_1`, the total spectral width) and
the proof of Lemma `lem:bernsteinmatrix` (lines 688 to 690, "`‖H(k) − E_c‖ ≤ W/2` for all `k`").

The files `BernsteinAll`, `GradientTrig`, `LemmaGTrig` state their results under the width
hypothesis `hW` on the quadratic form: `a‖u‖² ≤ Re⟨u, H(k)u⟩ ≤ (a + W)‖u‖²` for all `k`, `u`. This
file proves that for Hermitian `H(k)` this is the same as "every eigenvalue of every `H(k)` lies in
`[a, a + W]`", and restates the three lemmas under the spectral hypothesis.

## Results

* `form_iff_diag`: for `A = U diag(λ) U*` with `U` unitary, the two sided form bound
  `a‖u‖² ≤ Re⟨u, Au⟩ ≤ b‖u‖²` (all `u`) holds iff `a ≤ λ_i ≤ b` for all `i`. Both directions.
* `form_iff_eigenvalues`: the same for a Hermitian `A` with Mathlib's eigenvalues
  `hA.eigenvalues` (spectral theorem), in exactly the shape of `hW` (`BernsteinMatrix.gform`,
  `nsq`).
* `form_iff_sorted`, `form_iff_sorted_ends`: the same for sorted eigen data `S : SortedEigen A`
  (the data `LemmaGFull` uses); with `N = n + 2` and `E` sorted, it is `a ≤ E₁ ∧ E_N ≤ b` (paper
  indices), the paper's reading `min_k E_1 ≥ a`, `max_k E_N ≤ a + W`, i.e. `W ≥ max E_N − min E_1`.
* Restatements under the spectral hypothesis:
  `opNorm_pd_le_spec` (Lemma `lem:bernsteinmatrix`, line 686), with corollary
  `opNorm_pd_le_spec_pos` which drops `0 ≤ W` when `N ≥ 1`;
  `lem_gradient_trig_spec` (Lemma `lem:gradient`, line 693);
  `lemG_trig_spec`, `lemG_m2_trig_spec` (Lemma `lem:G`, lines 801 to 806).
* Non-vacuity: `bernstein_spec_instance`, `gradient_spec_instance`, `lemG_spec_instance`
  (all hypotheses of each restated theorem hold together for the instances of the imported files,
  transported through the equivalence), each followed by the theorem applied to it.
* `opNorm_N0_counterexample`: for `N = 0` the spectral hypothesis is vacuous, and with `W < 0` the
  operator norm bound fails; so `0 ≤ W` (or `N ≥ 1`) is genuinely needed in `opNorm_pd_le_spec`.

## Stays on paper
* The definitions of the imported files: the box model `boxE`, the derivative conventions, the
  hypotheses on `ψ`, `E`, `S` of `GradientTrig` and `LemmaGTrig`.
* Lean needs only `W ≥ max_k E_N − min_k E_1` (some interval of length `W` containing the total
  spectrum); the paper's equality is one admissible choice of `(a, W)`.
-/

namespace Qgeo.SpectralWidth

open Matrix Finset Metric Filter Topology
open Qgeo.LemmaG (SortedEigen)

noncomputable section

variable {N : ℕ}

/-! ## 1. Quadratic form bound ↔ eigenvalue bound -/

/-- `‖u‖²` as the sum of the weights `|(U* u)_i|²`, for unitary `U`. -/
theorem nsq_eq_sum (U : BernsteinMatrix.Mat N) (hU : U * star U = 1) (u : Fin N → ℂ) :
    BernsteinMatrix.nsq u = ∑ i, Complex.normSq ((star U *ᵥ u) i) := by
  have h := LemmaG.quad_diag U (fun _ => (1 : ℝ)) u
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hU, Matrix.one_mulVec,
    one_mul] at h
  exact h

theorem sum_single_normSq (E : Fin N → ℝ) (i : Fin N) :
    ∑ j, E j * Complex.normSq ((Pi.single i (1 : ℂ) : Fin N → ℂ) j) = E i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  simp

/-- **Form bound ↔ eigenvalue bound** (main.tex line 106, lines 688 to 690), for a unitarily
diagonalised matrix `A = U diag(λ) U*`: `a‖u‖² ≤ Re⟨u, Au⟩ ≤ b‖u‖²` for all `u` iff every `λ_i ∈ [a, b]`. -/
theorem form_iff_diag (U : BernsteinMatrix.Mat N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (E : Fin N → ℝ) (A : BernsteinMatrix.Mat N)
    (hA : A = U * diagonal (fun i => (E i : ℂ)) * star U) (a b : ℝ) :
    (∀ u : Fin N → ℂ, a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform A u ∧
      BernsteinMatrix.gform A u ≤ b * BernsteinMatrix.nsq u) ↔ ∀ i, a ≤ E i ∧ E i ≤ b := by
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hg : ∀ u, BernsteinMatrix.gform A u = ∑ i, E i * Complex.normSq ((star U *ᵥ u) i) := by
    intro u
    rw [hA]
    exact LemmaG.quad_diag U E u
  constructor
  · intro h i
    have hc : star U *ᵥ (U *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ)) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    have h1 := h (U *ᵥ (Pi.single i (1 : ℂ) : Fin N → ℂ))
    have h2 : ∑ j, Complex.normSq ((Pi.single i (1 : ℂ) : Fin N → ℂ) j) = 1 := by
      simpa using sum_single_normSq (fun _ => (1 : ℝ)) i
    rw [hg, nsq_eq_sum U hUU, hc, sum_single_normSq, h2] at h1
    constructor <;> linarith [h1.1, h1.2]
  · intro h u
    rw [hg, nsq_eq_sum U hUU, Finset.mul_sum, Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (h i).1 (Complex.normSq_nonneg _)
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (h i).2 (Complex.normSq_nonneg _)

/-- **Form bound ↔ eigenvalue bound, Hermitian matrix, Mathlib's eigenvalues** (main.tex line 106 and
lines 688 to 690): for Hermitian `A`, `a‖u‖² ≤ Re⟨u, Au⟩ ≤ b‖u‖²` for all `u` (the shape of `hW`)
iff every eigenvalue of `A` lies in `[a, b]`. -/
theorem form_iff_eigenvalues {A : BernsteinMatrix.Mat N} (hA : A.IsHermitian) (a b : ℝ) :
    (∀ u : Fin N → ℂ, a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform A u ∧
      BernsteinMatrix.gform A u ≤ b * BernsteinMatrix.nsq u) ↔
      ∀ i, a ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ b := by
  have hs := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hs
  exact form_iff_diag _ hA.eigenvectorUnitary.2 hA.eigenvalues A hs a b

/-- **Form bound ↔ eigenvalue bound, sorted eigen data** (the data of `LemmaGFull`; main.tex
line 106, line 799 for the sorted eigenvalues). -/
theorem form_iff_sorted {A : BernsteinMatrix.Mat N} (S : SortedEigen A) (a b : ℝ) :
    (∀ u : Fin N → ℂ, a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform A u ∧
      BernsteinMatrix.gform A u ≤ b * BernsteinMatrix.nsq u) ↔ ∀ i, a ≤ S.E i ∧ S.E i ≤ b :=
  form_iff_diag S.U S.U_mem S.E A S.H_eq a b

/-- With sorted eigenvalues, all of them lie in `[a, b]` iff the lowest is `≥ a` and the highest
is `≤ b` (Lean `E 0`, `E (last)` are the paper's `E₁`, `E_N`). -/
theorem all_iff_ends {n : ℕ} (E : Fin (n + 1) → ℝ) (hE : Monotone E) (a b : ℝ) :
    (∀ i, a ≤ E i ∧ E i ≤ b) ↔ a ≤ E 0 ∧ E (Fin.last n) ≤ b := by
  constructor
  · intro h
    exact ⟨(h 0).1, (h (Fin.last n)).2⟩
  · intro h i
    exact ⟨h.1.trans (hE (Fin.zero_le i)), (hE (Fin.le_last i)).trans h.2⟩

/-- **Form bound ↔ `a ≤ E₁` and `E_N ≤ b`**, sorted eigen data, `N = n + 2` (main.tex line 106:
`W = max_k E_N − min_k E_1`). -/
theorem form_iff_sorted_ends {n : ℕ} {A : BernsteinMatrix.Mat (n + 2)} (S : SortedEigen A)
    (a b : ℝ) :
    (∀ u : Fin (n + 2) → ℂ, a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform A u ∧
      BernsteinMatrix.gform A u ≤ b * BernsteinMatrix.nsq u) ↔
      a ≤ S.E 0 ∧ S.E (Fin.last (n + 1)) ≤ b :=
  (form_iff_sorted S a b).trans (all_iff_ends S.E S.mono a b)

/-! ## 2. Lemma `lem:bernsteinmatrix` under the spectral hypothesis -/

open Qgeo.BernsteinMatrix in
/-- **Lemma `lem:bernsteinmatrix`** (main.tex lines 685 to 690) with the paper's `W`: if every
`H(k)` is Hermitian and every eigenvalue of every `H(k)` lies in `[a, a + W]` (the total spectrum
in one interval of length `W`), then `‖∂ₓ^i ∂ᵧ^j H(k)‖ ≤ d^{i+j} W/2`. `0 ≤ W` is needed only when
`N = 0` (see `opNorm_N0_counterexample`, `opNorm_pd_le_spec_pos`). -/
theorem opNorm_pd_le_spec (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ) (hW0 : 0 ≤ W)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (hspec : ∀ x y : ℝ, ∀ i, a ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ a + W)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 :=
  BernsteinAll.opNorm_pd_le d C a W hW0
    (fun x y => (form_iff_eigenvalues (hH x y) a (a + W)).2 (hspec x y)) hH i j hij x y

open Qgeo.BernsteinMatrix in
/-- `0 ≤ W` follows from the spectral hypothesis when `N ≥ 1`. -/
theorem W_nonneg_of_spec (d : ℕ) (C : ℤ → ℤ → Ent (N + 1)) (a W : ℝ)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (hspec : ∀ x y : ℝ, ∀ i, a ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ a + W) :
    0 ≤ W := by
  have h := hspec 0 0 0
  linarith [h.1, h.2]

open Qgeo.BernsteinMatrix in
/-- **Lemma `lem:bernsteinmatrix`, `N ≥ 1`**: no separate `0 ≤ W`. -/
theorem opNorm_pd_le_spec_pos (d : ℕ) (C : ℤ → ℤ → Ent (N + 1)) (a W : ℝ)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (hspec : ∀ x y : ℝ, ∀ i, a ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ a + W)
    (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv i (fun s => iteratedDeriv j (fun t => boxE d C s t) y) x))‖
      ≤ (d : ℝ) ^ (i + j) * W / 2 :=
  opNorm_pd_le_spec d C a W (W_nonneg_of_spec d C a W hH hspec) hH hspec i j hij x y

open Qgeo.BernsteinMatrix in
/-- **`0 ≤ W` cannot be dropped for `N = 0`**: with `N = 0`, `d = 1`, `C = 0`, `a = 0`, `W = −2`,
Hermiticity and the spectral hypothesis hold (vacuously), and the operator norm `0` of the
`∂ₓ` partial exceeds `d W/2 = −1`. -/
theorem opNorm_N0_counterexample :
    ∃ hH : ∀ x y : ℝ, (Matrix.of (boxE 1 (0 : ℤ → ℤ → Ent 0) x y)).IsHermitian,
      (∀ x y : ℝ, ∀ i, (0 : ℝ) ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ 0 + (-2)) ∧
      ¬ ‖Matrix.toEuclideanCLM (n := Fin 0) (𝕜 := ℂ)
          (Matrix.of (iteratedDeriv 1 (fun s => iteratedDeriv 0
            (fun t => boxE 1 (0 : ℤ → ℤ → Ent 0) s t) (0 : ℝ)) (0 : ℝ)))‖
        ≤ ((1 : ℕ) : ℝ) ^ (1 + 0) * (-2) / 2 := by
  refine ⟨fun x y => Matrix.IsHermitian.ext fun i _ => i.elim0, fun x y i => i.elim0, ?_⟩
  have h := norm_nonneg (Matrix.toEuclideanCLM (n := Fin 0) (𝕜 := ℂ)
          (Matrix.of (iteratedDeriv 1 (fun s => iteratedDeriv 0
            (fun t => boxE 1 (0 : ℤ → ℤ → Ent 0) s t) (0 : ℝ)) (0 : ℝ))))
  intro hle
  linarith

/-- **Non-vacuity of `opNorm_pd_le_spec`, `opNorm_pd_le_spec_pos`**: `H = cos x` (`N = 1`,
`d = 1`, `a = −1`, `W = 2`) is Hermitian with every eigenvalue in `[−1, 1]`; with
`(i, j) = (1, 1)`. -/
theorem bernstein_spec_instance :
    ∃ hH : ∀ x y : ℝ, (Matrix.of (BernsteinMatrix.boxE 1 BernsteinMatrix.Ccos x y)).IsHermitian,
      (∀ x y : ℝ, ∀ i, (-1 : ℝ) ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ -1 + 2) ∧
      ((1 : ℕ), (1 : ℕ)) ≠ (0, 0) ∧ (0 : ℝ) ≤ 2 :=
  ⟨BernsteinFirst.Ccos_hermitian,
    fun x y => (form_iff_eigenvalues (BernsteinFirst.Ccos_hermitian x y) (-1) (-1 + 2)).1
      (BernsteinMatrix.Ccos_width x y), by decide, by norm_num⟩

/-- `opNorm_pd_le_spec_pos` applied to the instance. -/
theorem bernstein_spec_applied (x y : ℝ) :
    ‖Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ)
        (Matrix.of (iteratedDeriv 1 (fun s => iteratedDeriv 1
          (fun t => BernsteinMatrix.boxE 1 BernsteinMatrix.Ccos s t) y) x))‖
      ≤ ((1 : ℕ) : ℝ) ^ (1 + 1) * 2 / 2 := by
  obtain ⟨hH, hspec, hij, -⟩ := bernstein_spec_instance
  exact opNorm_pd_le_spec_pos (N := 0) 1 BernsteinMatrix.Ccos (-1) 2 hH hspec 1 1 hij x y

/-! ## 3. Lemma `lem:gradient` under the spectral hypothesis -/

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig in
/-- **Lemma `lem:gradient`** (main.tex line 693) with the paper's `W`: every `H(k)` Hermitian with
every eigenvalue in `[a, a + W]`; the remaining hypotheses as in `GradientTrig.lem_gradient_trig`.
Then `tr g(k) ≤ d²W²/(2D²)`. -/
theorem lem_gradient_trig_spec (d : ℕ) (C : ℤ → ℤ → Ent N) (a W : ℝ)
    (hH : ∀ x y : ℝ, (Matrix.of (boxE d C x y)).IsHermitian)
    (hspec : ∀ x y : ℝ, ∀ i, a ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ a + W)
    (ψ : ℝ × ℝ → EuclideanSpace ℂ (Fin N)) (E : ℝ × ℝ → ℝ) (k : ℝ × ℝ) (D : ℝ) (hD : 0 < D)
    (hψ1 : ‖ψ k‖ = 1) (hiso : IsolatedSimple (Hop d C k) (E k) (ψ k) D)
    (hψd : DifferentiableAt ℝ ψ k) (hEd : DifferentiableAt ℝ E k)
    (heig : ∀ᶠ k' in 𝓝 k, Hop d C k' (ψ k') = (E k' : ℂ) • ψ k') :
    trg (ψ k) (fderiv ℝ ψ k (1, 0)) (fderiv ℝ ψ k (0, 1))
      ≤ (d : ℝ) ^ 2 * W ^ 2 / (2 * D ^ 2) :=
  lem_gradient_trig d C a W
    (fun x y => (form_iff_eigenvalues (hH x y) a (a + W)).2 (hspec x y)) hH ψ E k D hD hψ1 hiso
    hψd hEd heig

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig in
/-- **Non-vacuity of `lem_gradient_trig_spec`**: the rotating family
`H(k) = cos kₓ σ_z + sin kₓ σ_x` (`boxE 1 Crot`), Hermitian with every eigenvalue in `[−1, 1]`
(`a = −1`, `W = 2`), with the eigen data of `GradientTrig.trig_nonvacuous` at `k = 0`, `D = 2`. -/
theorem gradient_spec_instance :
    ∃ hH : ∀ x y : ℝ, (Matrix.of (boxE 1 Crot x y)).IsHermitian,
      (∀ x y : ℝ, ∀ i, (-1 : ℝ) ≤ (hH x y).eigenvalues i ∧ (hH x y).eigenvalues i ≤ -1 + 2) ∧
      ‖ψrot 0‖ = 1 ∧ IsolatedSimple (Hop 1 Crot 0) (Erot 0) (ψrot 0) 2 ∧
      DifferentiableAt ℝ ψrot 0 ∧ DifferentiableAt ℝ Erot 0 ∧
      (∀ᶠ k' in 𝓝 (0 : ℝ × ℝ), Hop 1 Crot k' (ψrot k') = (Erot k' : ℂ) • ψrot k') := by
  obtain ⟨-, hW, hH, h1, h2, h3, h4, h5⟩ := trig_nonvacuous
  exact ⟨hH, fun x y => (form_iff_eigenvalues (hH x y) (-1) (-1 + 2)).1 (hW x y),
    h1, h2, h3, h4, h5⟩

open Qgeo.BernsteinMatrix Qgeo.GradientFull Qgeo.GradientTrig in
/-- `lem_gradient_trig_spec` applied to the instance: `tr g(0) ≤ 1/2`. -/
theorem gradient_spec_applied :
    trg (ψrot 0) (fderiv ℝ ψrot 0 (1, 0)) (fderiv ℝ ψrot 0 (0, 1))
      ≤ ((1 : ℕ) : ℝ) ^ 2 * 2 ^ 2 / (2 * 2 ^ 2) := by
  obtain ⟨hH, hspec, h1, h2, h3, h4, h5⟩ := gradient_spec_instance
  exact lem_gradient_trig_spec 1 Crot (-1) 2 hH hspec ψrot Erot 0 2 two_pos h1 h2 h3 h4 h5

/-! ## 4. Lemma `lem:G` under the spectral hypothesis, on the lemma's own eigen data -/

section LemmaG

variable {n : ℕ}

open Qgeo.LemmaGTrig

/-- The spectral hypothesis on the sorted eigen data gives the form hypothesis `hW`. -/
theorem hW_of_sorted (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (S : ∀ k, SortedEigen (Htrig d C k))
    (hspec : ∀ k : ℂ, a ≤ (S k).E 0 ∧ (S k).E (Fin.last (n + 1)) ≤ a + W) :
    ∀ x y : ℝ, ∀ u : Fin (n + 2) → ℂ,
      a * BernsteinMatrix.nsq u ≤ BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u ∧
      BernsteinMatrix.gform (Matrix.of (BernsteinMatrix.boxE d C x y)) u
        ≤ (a + W) * BernsteinMatrix.nsq u := fun x y =>
  (form_iff_sorted_ends (S ⟨x, y⟩) a (a + W)).2 (hspec ⟨x, y⟩)

/-- **Lemma `lem:G`** (main.tex lines 801 to 806) with the paper's `W`, stated on the sorted eigen
data `S` the lemma already uses: `a ≤ E₁(k)` and `E_N(k) ≤ a + W` for every `k` (Lean
`(S k).E 0`, `(S k).E (Fin.last (n+1))`), i.e. `W ≥ max_k E_N − min_k E_1`. Other hypotheses as
in `LemmaGTrig.lemG_trig`. -/
theorem lemG_trig_spec (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (S : ∀ k, SortedEigen (Htrig d C k))
    (hspec : ∀ k : ℂ, a ≤ (S k).E 0 ∧ (S k).E (Fin.last (n + 1)) ≤ a + W)
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + (d : ℝ) ^ 2 * W * ρ ^ 2 / 2 :=
  lemG_trig d C a W (hW_of_sorted d C a W S hspec) S e he m hm θ hθ c₀ c ρ hc hθ₁ hθ₂

/-- **The `m = 2` corollary** (main.tex line 806) with the paper's `W`, on the sorted eigen data. -/
theorem lemG_m2_trig_spec (d : ℕ) (C : ℤ → ℤ → BernsteinMatrix.Ent (n + 2)) (a W : ℝ)
    (S : ∀ k, SortedEigen (Htrig d C k))
    (hspec : ∀ k : ℂ, a ≤ (S k).E 0 ∧ (S k).E (Fin.last (n + 1)) ≤ a + W)
    (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1)
    (c₀ c : ℂ) (ρ : ℝ) (hc : c ∈ ball c₀ ρ)
    (hhalf : 1 / 2 ≤ ⨅ k : sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : sphere c₀ ρ, (S k).t e) :
    ((⨅ k : sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : sphere c₀ ρ, (S k).am 1 e) + (d : ℝ) ^ 2 * W * ρ ^ 2 / 2 :=
  lemG_m2_trig d C a W (hW_of_sorted d C a W S hspec) S e he c₀ c ρ hc hhalf hlt

/-- **Non-vacuity of `lemG_trig_spec` and `lemG_m2_trig_spec`**: for the two band family `Hqk`
(`boxE 1 Cq`) with its sorted eigen data `Sq`, `−6 ≤ E₁(k)` and `E₂(k) ≤ 6` for every `k`
(`a = −6`, `W = 12`), and the other hypotheses of `LemmaGTrig.instance_hyps` hold together. -/
theorem lemG_spec_instance :
    (∀ k : ℂ, (-6 : ℝ) ≤ (Sq k).E 0 ∧ (Sq k).E (Fin.last 1) ≤ -6 + 12) ∧
    star LemmaGFull.eUp ⬝ᵥ LemmaGFull.eUp = 1 ∧ (1 : Fin 2) ≥ 1 ∧
    (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) ((((1 : Fin 2) : ℕ) : ℝ) / ((((1 : Fin 2) : ℕ) : ℝ) + 1)) ∧
    (0 : ℂ) ∈ ball (0 : ℂ) 3 ∧
    (Sq 0).t LemmaGFull.eUp ≤ 1 - 1 / 2 ∧
    1 - 1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    1 / 2 ≤ ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp ∧
    (Sq 0).t LemmaGFull.eUp < ⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp := by
  obtain ⟨-, hW, rest⟩ := instance_hyps
  exact ⟨fun k => (form_iff_sorted_ends (Sq k) (-6) (-6 + 12)).1 (hW k.re k.im), rest⟩

/-- `lemG_trig_spec` applied to the instance. -/
theorem lemG_spec_applied :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ 1 / 2 * (Sq 0).w 1
        + (⨆ k : sphere (0 : ℂ) 3,
            ((1 - (Sq k).t LemmaGFull.eUp) * (Sq k).w 1 + (Sq k).am 1 LemmaGFull.eUp))
        + ((1 : ℕ) : ℝ) ^ 2 * 12 * 3 ^ 2 / 2 := by
  obtain ⟨hspec, he, -, hθ, hc, hθ₁, hθ₂, -, -⟩ := lemG_spec_instance
  exact lemG_trig_spec 1 Cq (-6) 12 Sq hspec LemmaGFull.eUp he 1 le_rfl (1 / 2) hθ 0 0 3 hc
    hθ₁ hθ₂

/-- `lemG_m2_trig_spec` applied to the instance. -/
theorem lemG_m2_spec_applied :
    ((⨅ k : sphere (0 : ℂ) 3, (Sq k).t LemmaGFull.eUp) - (Sq 0).t LemmaGFull.eUp)
        * min ((Sq 0).E 1 - (Sq 0).E 0) (⨅ k : sphere (0 : ℂ) 3, ((Sq k).E 1 - (Sq k).E 0))
      ≤ (⨆ k : sphere (0 : ℂ) 3, (Sq k).am 1 LemmaGFull.eUp)
        + ((1 : ℕ) : ℝ) ^ 2 * 12 * 3 ^ 2 / 2 := by
  obtain ⟨hspec, he, -, -, hc, -, -, hhalf, hlt⟩ := lemG_spec_instance
  exact lemG_m2_trig_spec 1 Cq (-6) 12 Sq hspec LemmaGFull.eUp he 0 0 3 hc hhalf hlt

end LemmaG

end

end Qgeo.SpectralWidth

#print axioms Qgeo.SpectralWidth.form_iff_diag
#print axioms Qgeo.SpectralWidth.form_iff_eigenvalues
#print axioms Qgeo.SpectralWidth.form_iff_sorted
#print axioms Qgeo.SpectralWidth.form_iff_sorted_ends
#print axioms Qgeo.SpectralWidth.opNorm_pd_le_spec
#print axioms Qgeo.SpectralWidth.opNorm_pd_le_spec_pos
#print axioms Qgeo.SpectralWidth.opNorm_N0_counterexample
#print axioms Qgeo.SpectralWidth.bernstein_spec_instance
#print axioms Qgeo.SpectralWidth.bernstein_spec_applied
#print axioms Qgeo.SpectralWidth.lem_gradient_trig_spec
#print axioms Qgeo.SpectralWidth.gradient_spec_instance
#print axioms Qgeo.SpectralWidth.gradient_spec_applied
#print axioms Qgeo.SpectralWidth.lemG_trig_spec
#print axioms Qgeo.SpectralWidth.lemG_m2_trig_spec
#print axioms Qgeo.SpectralWidth.lemG_spec_instance
#print axioms Qgeo.SpectralWidth.lemG_spec_applied
#print axioms Qgeo.SpectralWidth.lemG_m2_spec_applied
