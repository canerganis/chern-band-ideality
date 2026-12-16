import Mathlib

/-!
# The two band Hamiltonian `H = h₀·1 + h·σ`

This file ties the bare numbers `min|h|`, `max|h|` used elsewhere in the project to the
concrete `2 × 2` Bloch Hamiltonian of `qgeo/paper/main.tex`, Section "Two bands"
(lines 123 to 128) and Section "Physical reading" (line 256).

* `H h₀ h = h₀·1 + h₁σ_x + h₂σ_y + h₃σ_z` is Hermitian, `(H - h₀)² = |h|²·1`, and its
  spectrum is exactly `{h₀ + |h|, h₀ - |h|}` (stated through `spectrum ℂ`, through
  `Module.End.HasEigenvalue (Matrix.toLin' H)`, and through `det (μ·1 - H) = 0`).
* For `h ≠ 0`, `(1 ± n·σ)/2` with `n = h/|h|` are the orthogonal eigenprojectors.
* For a family over an arbitrary index type `K` (the Brillouin zone), the paper's
  direct gap `D` and total width `W` (line 104 and line 106) satisfy `D ≤ 2 min|h|`,
  `W ≥ 2 max|h|`, hence `D/W ≤ r_h` (line 128 and line 256), with equality
  `D = 2 min|h|`, `W = 2 max|h|` when `h₀ = 0` (line 128).

Vectors `h ∈ ℝ³` are functions `Fin 3 → ℝ`, indices `0, 1, 2` standing for `x, y, z`;
`|h|` is `hnorm h = √((h 0)² + (h 1)² + (h 2)²)`, the Euclidean length.
-/

namespace Qgeo.TwoBand

open Matrix

/-! ## Pauli matrices -/

/-- Pauli matrix `σ_x`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_self : pauliY * pauliY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_self : pauliZ * pauliZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliY_mul_pauliX : pauliY * pauliX = -(pauliX * pauliY) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliX : pauliZ * pauliX = -(pauliX * pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliZ_mul_pauliY : pauliZ * pauliY = -(pauliY * pauliZ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliX_conjTranspose : pauliXᴴ = pauliX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

lemma pauliY_conjTranspose : pauliYᴴ = pauliY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

lemma pauliZ_conjTranspose : pauliZᴴ = pauliZ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

lemma trace_pauliX : pauliX.trace = 0 := by simp [pauliX, Matrix.trace_fin_two]

lemma trace_pauliY : pauliY.trace = 0 := by simp [pauliY, Matrix.trace_fin_two]

lemma trace_pauliZ : pauliZ.trace = 0 := by simp [pauliZ, Matrix.trace_fin_two]

/-! ## The Hamiltonian -/

/-- `|h| = √(h_x² + h_y² + h_z²)`, the Euclidean length of `h ∈ ℝ³`. -/
noncomputable def hnorm (h : Fin 3 → ℝ) : ℝ := Real.sqrt (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2)

lemma hnorm_nonneg (h : Fin 3 → ℝ) : 0 ≤ hnorm h := Real.sqrt_nonneg _

lemma hnorm_sq (h : Fin 3 → ℝ) : hnorm h ^ 2 = h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma hnorm_pos {h : Fin 3 → ℝ} (hh : h ≠ 0) : 0 < hnorm h := by
  unfold hnorm
  apply Real.sqrt_pos.mpr
  by_contra hle
  rw [not_lt] at hle
  apply hh
  have e0 : h 0 ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]) (sq_nonneg _)
  have e1 : h 1 ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]) (sq_nonneg _)
  have e2 : h 2 ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg (h 0), sq_nonneg (h 1), sq_nonneg (h 2)]) (sq_nonneg _)
  have z0 : h 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp e0
  have z1 : h 1 = 0 := pow_eq_zero_iff two_ne_zero |>.mp e1
  have z2 : h 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp e2
  funext i
  fin_cases i <;> simp [z0, z1, z2]

/-- `h·σ = h_x σ_x + h_y σ_y + h_z σ_z`. -/
noncomputable def hdot (h : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  h 0 • pauliX + h 1 • pauliY + h 2 • pauliZ

/-- The two band Bloch Hamiltonian `H = h₀·1 + h·σ` (paper line 124). -/
noncomputable def H (h₀ : ℝ) (h : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  h₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ) + hdot h

lemma hdot_conjTranspose (h : Fin 3 → ℝ) : (hdot h)ᴴ = hdot h := by
  simp [hdot, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, pauliX_conjTranspose,
    pauliY_conjTranspose, pauliZ_conjTranspose]

lemma hdot_mul_self (h : Fin 3 → ℝ) :
    hdot h * hdot h = (hnorm h ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [hnorm_sq]
  simp only [hdot, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, pauliX_mul_self,
    pauliY_mul_self, pauliZ_mul_self, pauliY_mul_pauliX, pauliZ_mul_pauliX, pauliZ_mul_pauliY]
  module

lemma trace_hdot (h : Fin 3 → ℝ) : (hdot h).trace = 0 := by
  simp [hdot, Matrix.trace_add, Matrix.trace_smul, trace_pauliX, trace_pauliY, trace_pauliZ]

/-- `H` is Hermitian (paper line 100, `c_{-R} = c_R^†`, specialised to line 124). -/
theorem H_isHermitian (h₀ : ℝ) (h : Fin 3 → ℝ) : (H h₀ h).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [H, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hdot_conjTranspose]

/-- `(H - h₀)² = |h|²·1`. -/
theorem H_sub_sq (h₀ : ℝ) (h : Fin 3 → ℝ) :
    (H h₀ h - h₀ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ^ 2
      = (hnorm h ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [H, add_sub_cancel_left, pow_two]
  exact hdot_mul_self h

/-- The characteristic determinant: `det (μ·1 - H) = (μ - h₀)² - |h|²`. -/
theorem det_smul_one_sub_H (h₀ : ℝ) (h : Fin 3 → ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H h₀ h).det
      = (μ - h₀) ^ 2 - ((hnorm h : ℝ) : ℂ) ^ 2 := by
  have hs : ((hnorm h : ℝ) : ℂ) ^ 2 = ((h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 : ℝ) : ℂ) := by
    rw [← hnorm_sq]; push_cast; ring
  rw [hs, Matrix.det_fin_two]
  simp [H, hdot, pauliX, pauliY, pauliZ, Complex.ext_iff, pow_two]
  refine ⟨?_, ?_⟩ <;> ring

/-- Eigenvalues through `det`: `det (μ·1 - H) = 0` iff `μ = h₀ ± |h|`
(paper line 256: "the eigenvalues are `h₀ ± |h|`"). -/
theorem det_eq_zero_iff (h₀ : ℝ) (h : Fin 3 → ℝ) (μ : ℂ) :
    (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - H h₀ h).det = 0
      ↔ μ = ((h₀ + hnorm h : ℝ) : ℂ) ∨ μ = ((h₀ - hnorm h : ℝ) : ℂ) := by
  rw [det_smul_one_sub_H, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg]
  push_cast
  constructor
  · rintro (e | e)
    · left; linear_combination e
    · right; linear_combination e
  · rintro (e | e)
    · left; linear_combination e
    · right; linear_combination e

/-- The spectrum of `H` is exactly `{h₀ + |h|, h₀ - |h|}` (paper line 256). -/
theorem mem_spectrum_H_iff (h₀ : ℝ) (h : Fin 3 → ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (H h₀ h)
      ↔ μ = ((h₀ + hnorm h : ℝ) : ℂ) ∨ μ = ((h₀ - hnorm h : ℝ) : ℂ) := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, det_eq_zero_iff]

theorem spectrum_H (h₀ : ℝ) (h : Fin 3 → ℝ) :
    spectrum ℂ (H h₀ h) = {((h₀ + hnorm h : ℝ) : ℂ), ((h₀ - hnorm h : ℝ) : ℂ)} := by
  ext μ
  rw [mem_spectrum_H_iff]
  simp

/-- Eigenvalues as `Module.End.HasEigenvalue` of the linear map `ℂ² → ℂ²` given by `H`:
`μ` is an eigenvalue iff `μ = h₀ ± |h|` (paper line 256). -/
theorem hasEigenvalue_H_iff (h₀ : ℝ) (h : Fin 3 → ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' (H h₀ h)) μ
      ↔ μ = ((h₀ + hnorm h : ℝ) : ℂ) ∨ μ = ((h₀ - hnorm h : ℝ) : ℂ) := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin', mem_spectrum_H_iff]

/-! ## Eigenprojectors -/

/-- `P₊ = (1 + n·σ)/2` with `n = h/|h|` (paper lines 113 and 124). -/
noncomputable def Pplus (h : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (hnorm h)⁻¹ • hdot h)

/-- `P₋ = (1 - n·σ)/2` with `n = h/|h|`. -/
noncomputable def Pminus (h : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℝ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - (hnorm h)⁻¹ • hdot h)

/-- `n·σ = (h/|h|)·σ` is literally `hdot` of the unit vector `n`. -/
lemma hdot_n (h : Fin 3 → ℝ) : hdot (fun i => h i / hnorm h) = (hnorm h)⁻¹ • hdot h := by
  simp only [hdot, smul_add, smul_smul, div_eq_mul_inv]
  module

/-- `P₊` is the orthogonal projector onto the upper eigenspace: idempotent, Hermitian,
trace one, and `H P₊ = (h₀ + |h|) P₊` (paper lines 113, 124). -/
theorem Pplus_spec (h₀ : ℝ) {h : Fin 3 → ℝ} (hh : h ≠ 0) :
    Pplus h * Pplus h = Pplus h ∧ (Pplus h)ᴴ = Pplus h ∧ (Pplus h).trace = 1 ∧
      H h₀ h * Pplus h = (h₀ + hnorm h) • Pplus h := by
  have ha : hnorm h ≠ 0 := (hnorm_pos hh).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pplus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      hdot_mul_self]
    match_scalars <;> field_simp <;> ring
  · simp [Pplus, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hdot_conjTranspose]
  · simp [Pplus, Matrix.trace_add, Matrix.trace_smul, trace_hdot]
  · simp only [H, Pplus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      hdot_mul_self]
    match_scalars <;> field_simp

/-- `P₋` is the orthogonal projector onto the lower eigenspace: idempotent, Hermitian,
trace one, and `H P₋ = (h₀ - |h|) P₋`. -/
theorem Pminus_spec (h₀ : ℝ) {h : Fin 3 → ℝ} (hh : h ≠ 0) :
    Pminus h * Pminus h = Pminus h ∧ (Pminus h)ᴴ = Pminus h ∧ (Pminus h).trace = 1 ∧
      H h₀ h * Pminus h = (h₀ - hnorm h) • Pminus h := by
  have ha : hnorm h ≠ 0 := (hnorm_pos hh).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Pminus, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, one_mul, mul_one,
      hdot_mul_self]
    match_scalars <;> field_simp <;> ring
  · simp [Pminus, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hdot_conjTranspose]
  · simp [Pminus, Matrix.trace_sub, Matrix.trace_smul, trace_hdot]
  · simp only [H, Pminus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul,
      mul_one, hdot_mul_self]
    match_scalars <;> field_simp <;> ring

/-- The two projectors are complementary and orthogonal: `P₊ + P₋ = 1`, `P₊ P₋ = 0`. -/
theorem Pplus_add_Pminus (h : Fin 3 → ℝ) : Pplus h + Pminus h = 1 := by
  simp only [Pplus, Pminus]
  module

theorem Pplus_mul_Pminus {h : Fin 3 → ℝ} (hh : h ≠ 0) : Pplus h * Pminus h = 0 := by
  have ha : hnorm h ≠ 0 := (hnorm_pos hh).ne'
  simp only [Pplus, Pminus, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub, one_mul,
    mul_one, hdot_mul_self]
  match_scalars <;> field_simp <;> ring

/-! ## Gap and width over a Brillouin zone -/

section Family

variable {K : Type*}

/-- Upper band `E₊(k) = h₀(k) + |h(k)|`, an eigenvalue of `H (h₀ k) (h k)`
(`mem_spectrum_H_iff`). -/
noncomputable def Eplus (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) (k : K) : ℝ := h₀ k + hnorm (h k)

/-- Lower band `E₋(k) = h₀(k) - |h(k)|`. -/
noncomputable def Eminus (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) (k : K) : ℝ := h₀ k - hnorm (h k)

/-- The two bands are exactly the spectrum of `H (h₀ k) (h k)` at each `k`. -/
theorem spectrum_H_family (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) (k : K) :
    spectrum ℂ (H (h₀ k) (h k)) = {((Eplus h₀ h k : ℝ) : ℂ), ((Eminus h₀ h k : ℝ) : ℂ)} :=
  spectrum_H (h₀ k) (h k)

lemma Eplus_sub_Eminus (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) (k : K) :
    Eplus h₀ h k - Eminus h₀ h k = 2 * hnorm (h k) := by
  simp only [Eplus, Eminus]; ring

/-- Direct gap bound (paper line 104 for `N = 2`, and line 256): any `D` with
`D ≤ E₊(k) - E₋(k)` for every `k` (in particular the paper's
`D = min_k (E₂ - E₁)`) satisfies `D ≤ 2 min|h|`, whatever `h₀` is. -/
theorem directGap_le (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) {lo : ℝ}
    (hlo : IsLeast (Set.range fun k => hnorm (h k)) lo) {D : ℝ}
    (hD : ∀ k, D ≤ Eplus h₀ h k - Eminus h₀ h k) : D ≤ 2 * lo := by
  obtain ⟨k₀, hk₀⟩ := hlo.1
  have := hD k₀
  rw [Eplus_sub_Eminus] at this
  simp only at hk₀
  rw [← hk₀]; exact this

/-- The same for an indirect lower bound `Δ ≤ E₊(k) - E₋(k')` for all `k, k'`. -/
theorem indirectGap_le (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) {lo : ℝ}
    (hlo : IsLeast (Set.range fun k => hnorm (h k)) lo) {Δ : ℝ}
    (hΔ : ∀ k k', Δ ≤ Eplus h₀ h k - Eminus h₀ h k') : Δ ≤ 2 * lo :=
  directGap_le h₀ h hlo fun k => hΔ k k

/-- Width bound (paper line 106 and line 256): any `W` with `E₊(k) - E₋(k') ≤ W` for all
`k, k'` (in particular the paper's `W = max_k E₂ - min_k E₁`) satisfies `W ≥ 2 max|h|`,
whatever `h₀` is. -/
theorem le_width (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) {hi : ℝ}
    (hhi : IsGreatest (Set.range fun k => hnorm (h k)) hi) {W : ℝ}
    (hW : ∀ k k', Eplus h₀ h k - Eminus h₀ h k' ≤ W) : 2 * hi ≤ W := by
  obtain ⟨k₁, hk₁⟩ := hhi.1
  have := hW k₁ k₁
  rw [Eplus_sub_Eminus] at this
  simp only at hk₁
  rw [← hk₁]; exact this

/-- Gap ratio (paper line 128 "in general `r ≤ r_h`", line 256 "`D/W ≤ r_h`"): for any
identity term `h₀`, with `lo = min|h|`, `hi = max|h| > 0`, every direct gap lower bound
`D` and every width upper bound `W` satisfy `D / W ≤ lo / hi`. -/
theorem gap_ratio_le (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) {lo hi : ℝ}
    (hlo : IsLeast (Set.range fun k => hnorm (h k)) lo)
    (hhi : IsGreatest (Set.range fun k => hnorm (h k)) hi) (hhi0 : 0 < hi) {D W : ℝ}
    (hD : ∀ k, D ≤ Eplus h₀ h k - Eminus h₀ h k)
    (hW : ∀ k k', Eplus h₀ h k - Eminus h₀ h k' ≤ W) : D / W ≤ lo / hi := by
  have hD' := directGap_le h₀ h hlo hD
  have hW' := le_width h₀ h hhi hW
  have hlo0 : 0 ≤ lo := by
    obtain ⟨k₀, hk₀⟩ := hlo.1
    simp only at hk₀
    rw [← hk₀]; exact hnorm_nonneg _
  have hWpos : 0 < W := by linarith
  rw [div_le_div_iff₀ hWpos hhi0]
  nlinarith [mul_le_mul_of_nonneg_right hD' hhi0.le, mul_le_mul_of_nonneg_left hW' hlo0]

/-- The paper's literal definitions (lines 104, 106): `D = min_k (E₊ - E₋)`,
`W = max_k E₊ - min_k E₋`. Then `D ≤ 2 min|h|`, `2 max|h| ≤ W` and `D/W ≤ r_h`
(line 256), for any `h₀`. -/
theorem paper_gap_ratio (h₀ : K → ℝ) (h : K → Fin 3 → ℝ) {lo hi : ℝ}
    (hlo : IsLeast (Set.range fun k => hnorm (h k)) lo)
    (hhi : IsGreatest (Set.range fun k => hnorm (h k)) hi) (hhi0 : 0 < hi)
    {D Emax Emin : ℝ}
    (hDdef : IsLeast (Set.range fun k => Eplus h₀ h k - Eminus h₀ h k) D)
    (hEmax : IsGreatest (Set.range (Eplus h₀ h)) Emax)
    (hEmin : IsLeast (Set.range (Eminus h₀ h)) Emin) :
    D ≤ 2 * lo ∧ 2 * hi ≤ Emax - Emin ∧ D / (Emax - Emin) ≤ lo / hi := by
  have hD : ∀ k, D ≤ Eplus h₀ h k - Eminus h₀ h k := fun k => hDdef.2 ⟨k, rfl⟩
  have hW : ∀ k k', Eplus h₀ h k - Eminus h₀ h k' ≤ Emax - Emin := fun k k' => by
    have h1 : Eplus h₀ h k ≤ Emax := hEmax.2 ⟨k, rfl⟩
    have h2 : Emin ≤ Eminus h₀ h k' := hEmin.2 ⟨k', rfl⟩
    linarith
  exact ⟨directGap_le h₀ h hlo hD, le_width h₀ h hhi hW, gap_ratio_le h₀ h hlo hhi hhi0 hD hW⟩

/-- For `h₀ = 0` (paper line 128): the direct gap is exactly `2 min|h|`, the top band
maximum is `max|h|`, the bottom band minimum is `-max|h|`, so `W = 2 max|h|`, and the
set of all differences `E₊(k) - E₋(k')` has maximum `2 max|h|`. -/
theorem h0_zero_exact (h : K → Fin 3 → ℝ) {lo hi : ℝ}
    (hlo : IsLeast (Set.range fun k => hnorm (h k)) lo)
    (hhi : IsGreatest (Set.range fun k => hnorm (h k)) hi) :
    IsLeast (Set.range fun k => Eplus (fun _ => 0) h k - Eminus (fun _ => 0) h k) (2 * lo) ∧
    IsGreatest (Set.range (Eplus (fun _ => 0) h)) hi ∧
    IsLeast (Set.range (Eminus (fun _ => 0) h)) (-hi) ∧
    IsGreatest {x | ∃ k k', x = Eplus (fun _ => 0) h k - Eminus (fun _ => 0) h k'}
      (2 * hi) := by
  obtain ⟨⟨k₀, hk₀⟩, hlob⟩ := hlo
  obtain ⟨⟨k₁, hk₁⟩, hhib⟩ := hhi
  simp only at hk₀ hk₁
  have lob : ∀ k, lo ≤ hnorm (h k) := fun k => hlob ⟨k, rfl⟩
  have hib : ∀ k, hnorm (h k) ≤ hi := fun k => hhib ⟨k, rfl⟩
  refine ⟨⟨⟨k₀, ?_⟩, ?_⟩, ⟨⟨k₁, ?_⟩, ?_⟩, ⟨⟨k₁, ?_⟩, ?_⟩, ⟨⟨k₁, k₁, ?_⟩, ?_⟩⟩
  · simp only [Eplus, Eminus]; rw [hk₀]; ring
  · rintro _ ⟨k, rfl⟩
    simp only [Eplus, Eminus]; linarith [lob k]
  · simp only [Eplus]; rw [hk₁]; ring
  · rintro _ ⟨k, rfl⟩
    simp only [Eplus]; linarith [hib k]
  · simp only [Eminus]; rw [hk₁]; ring
  · rintro _ ⟨k, rfl⟩
    simp only [Eminus]; linarith [hib k]
  · simp only [Eplus, Eminus]; rw [hk₁]; ring
  · rintro _ ⟨k, k', rfl⟩
    simp only [Eplus, Eminus]; linarith [hib k, hib k']

end Family

end Qgeo.TwoBand

#print axioms Qgeo.TwoBand.H_isHermitian
#print axioms Qgeo.TwoBand.H_sub_sq
#print axioms Qgeo.TwoBand.det_eq_zero_iff
#print axioms Qgeo.TwoBand.mem_spectrum_H_iff
#print axioms Qgeo.TwoBand.spectrum_H
#print axioms Qgeo.TwoBand.hasEigenvalue_H_iff
#print axioms Qgeo.TwoBand.hdot_n
#print axioms Qgeo.TwoBand.Pplus_spec
#print axioms Qgeo.TwoBand.Pminus_spec
#print axioms Qgeo.TwoBand.Pplus_add_Pminus
#print axioms Qgeo.TwoBand.Pplus_mul_Pminus
#print axioms Qgeo.TwoBand.spectrum_H_family
#print axioms Qgeo.TwoBand.directGap_le
#print axioms Qgeo.TwoBand.indirectGap_le
#print axioms Qgeo.TwoBand.le_width
#print axioms Qgeo.TwoBand.gap_ratio_le
#print axioms Qgeo.TwoBand.paper_gap_ratio
#print axioms Qgeo.TwoBand.h0_zero_exact
