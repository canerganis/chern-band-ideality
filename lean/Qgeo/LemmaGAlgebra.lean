import Mathlib

/-!
# Lemma `lem:G` (gap from one circle): the spectral algebra

Paper: `qgeo/paper/main.tex`, lines 799 to 830 (definitions at 799, the lemma at 801 to 807, its
proof Steps 1 to 4 at 808 to 828, the remark at 830).

What is formalised here.
* Part A. Sorted orthonormal eigen data of a Hermitian matrix (a unitary `U` whose columns are the
  eigenvectors `ψ_i`, with `H * U = U * diagonal E`, `E` monotone), the quadratic form identity
  `⟨e, f(H) e⟩ = Σ f(E_i) |c_i|²`, and the identification of the genuine continuous functional
  calculus `cfc f H` with `U diag(f ∘ E) U*` for *every* sorted eigenbasis (not only Mathlib's).
* Part B. The quantities of line 799 (`t`, `g_e`, `a_m`, `w_m`) and of line 809/810 (`S_m`, `Ē`,
  `φ`); the identity `a_m = Σ_{i>m}(E_i − E_m)|c_i|²`; Step 2 (lines 819 to 823) and Step 3
  (line 825) at a point; the identity `φ = c₁S₁ + c_mS_m − g_e` with `c₁ ≥ 0`, `c₁ + m c_m = 1`
  (line 810, used in line 815).
* Part C. Step 4 (line 827): the displayed inequality of the lemma (line 804) in the stronger form
  of line 806, with the Step 1 inequality (line 815, last sentence) as a hypothesis; the `m = 2`
  corollary (line 806) including `τ₂ = 1`.
* Part D. Non-vacuity: a two-band family satisfying all hypotheses of Step 4 together, with
  equality in the conclusion.
* Part E. The remark at line 830: the pencil `[[0,0,−q̄],[0,0,ρ],[−q,ρ,0]]`, its spectrum and
  eigenbasis, the middle-band quantities at `q = 0` and on `|q| = R`, left side positive, right
  side zero, and which steps of the proof fail for the middle band.

Indices: Lean `Fin (n+2)` index `j` is the paper's band `j+1`. So `E 0, E 1` are the paper's
`E₁, E₂`, and the paper's `m ∈ {2,…,N}` is a Lean index `m` with `1 ≤ m` (paper `m` = `m.val+1`).

Stays on paper: Step 1 (Ky Fan, the Bernstein bound `‖ΔH‖ ≤ d²W`, and the minimum principle); it
enters here only as the single inequality `φ(c) − (d²W/2)|c−c₀|² ≥ min_∂φ − (d²W/2)ρ²`.
-/

namespace Qgeo.LemmaG

open Matrix Finset

noncomputable section

/-- Complex `N × N` matrices. -/
abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

/-! ## Part A. Sorted orthonormal eigen data -/

/-- Sorted orthonormal eigen data of `H`: the columns `ψ_i` of the unitary `U` are eigenvectors,
`H ψ_i = E_i ψ_i`, with `E_1 ≤ … ≤ E_N` (paper line 799: "eigenvalues in increasing order"). -/
structure SortedEigen {N : ℕ} (H : Mat N) where
  U : Mat N
  U_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ
  E : Fin N → ℝ
  mono : Monotone E
  eig : H * U = U * diagonal (fun i => (E i : ℂ))

/-- The quadratic form `g_e = ⟨e, He⟩` (paper line 799). -/
def gform {N : ℕ} (H : Mat N) (e : Fin N → ℂ) : ℝ := (star e ⬝ᵥ (H *ᵥ e)).re

/-- `⟨e, (H − μ)_+ e⟩`, where `x_+ = max x 0` is applied by the continuous functional calculus
(paper line 799). -/
def posForm {N : ℕ} (H : Mat N) (μ : ℝ) (e : Fin N → ℂ) : ℝ :=
  (star e ⬝ᵥ (cfc (fun x : ℝ => max x 0) (H - (μ : ℂ) • (1 : Mat N)) *ᵥ e)).re

/-- Quadratic form of a unitarily diagonalised matrix. -/
theorem quad_diag {N : ℕ} (U : Mat N) (d : Fin N → ℝ) (e : Fin N → ℂ) :
    (star e ⬝ᵥ ((U * diagonal (fun i => (d i : ℂ)) * star U) *ᵥ e)).re
      = ∑ i, d i * Complex.normSq ((star U *ᵥ e) i) := by
  have h1 : (U * diagonal (fun i => (d i : ℂ)) * star U) *ᵥ e
      = U *ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ (star U *ᵥ e)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : star e ᵥ* U = star (star U *ᵥ e) := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [h1, Matrix.dotProduct_mulVec, h2]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

/-- Two unitary diagonalisations of the same matrix give the same `f(H)`, for every `f`. -/
theorem conj_diag_unique {N : ℕ} (V U : Mat N) (lam E : Fin N → ℝ)
    (hV : star V * V = 1) (hV' : V * star V = 1) (hU : U * star U = 1)
    (h : V * diagonal (fun j => (lam j : ℂ)) * star V * U = U * diagonal (fun i => (E i : ℂ)))
    (f : ℝ → ℝ) :
    V * diagonal (fun j => (f (lam j) : ℂ)) * star V
      = U * diagonal (fun i => (f (E i) : ℂ)) * star U := by
  have hW : diagonal (fun j => (lam j : ℂ)) * (star V * U)
      = (star V * U) * diagonal (fun i => (E i : ℂ)) := by
    calc diagonal (fun j => (lam j : ℂ)) * (star V * U)
        = star V * (V * diagonal (fun j => (lam j : ℂ)) * star V * U) := by
          simp only [← Matrix.mul_assoc, hV, Matrix.one_mul]
      _ = (star V * U) * diagonal (fun i => (E i : ℂ)) := by rw [h, Matrix.mul_assoc]
  have hF : diagonal (fun j => (f (lam j) : ℂ)) * (star V * U)
      = (star V * U) * diagonal (fun i => (f (E i) : ℂ)) := by
    ext j i
    have hji := congrFun (congrFun hW j) i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hji ⊢
    by_cases h0 : (star V * U) j i = 0
    · rw [h0, mul_zero, zero_mul]
    · have hl : (lam j : ℂ) = E i := mul_right_cancel₀ h0 (by rw [hji]; ring)
      have hl' : lam j = E i := by exact_mod_cast hl
      rw [hl']; ring
  calc V * diagonal (fun j => (f (lam j) : ℂ)) * star V
      = V * diagonal (fun j => (f (lam j) : ℂ)) * star V * (U * star U) := by
        rw [hU, Matrix.mul_one]
    _ = V * (diagonal (fun j => (f (lam j) : ℂ)) * (star V * U)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = V * ((star V * U) * diagonal (fun i => (f (E i) : ℂ))) * star U := by rw [hF]
    _ = (V * star V) * U * diagonal (fun i => (f (E i) : ℂ)) * star U := by
        simp only [Matrix.mul_assoc]
    _ = U * diagonal (fun i => (f (E i) : ℂ)) * star U := by rw [hV', Matrix.one_mul]

namespace SortedEigen

variable {N : ℕ} {H : Mat N} (S : SortedEigen H)

theorem U_mul_star : S.U * star S.U = 1 := Matrix.mem_unitaryGroup_iff.mp S.U_mem

theorem star_mul_U : star S.U * S.U = 1 := Matrix.mem_unitaryGroup_iff'.mp S.U_mem

theorem H_eq : H = S.U * diagonal (fun i => (S.E i : ℂ)) * star S.U := by
  calc H = H * (S.U * star S.U) := by rw [S.U_mul_star, Matrix.mul_one]
    _ = H * S.U * star S.U := by rw [Matrix.mul_assoc]
    _ = _ := by rw [S.eig]

include S in
/-- A matrix with sorted orthonormal eigen data is Hermitian. -/
theorem isHermitian : H.IsHermitian := by
  have hd : (diagonal (fun i => (S.E i : ℂ)))ᴴ = diagonal (fun i => (S.E i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1
  have h := S.H_eq
  unfold Matrix.IsHermitian
  calc Hᴴ = (S.U * diagonal (fun i => (S.E i : ℂ)) * star S.U)ᴴ := by rw [← h]
    _ = S.U * diagonal (fun i => (S.E i : ℂ)) * star S.U := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hd, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = H := h.symm

/-- The continuous functional calculus of `H`, computed in any sorted orthonormal eigenbasis. -/
theorem cfc_eq (f : ℝ → ℝ) :
    cfc f H = S.U * diagonal (fun i => (f (S.E i) : ℂ)) * star S.U := by
  have hH := S.isHermitian
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [hH.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hV : star (hH.eigenvectorUnitary : Mat N) * hH.eigenvectorUnitary = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hV' : (hH.eigenvectorUnitary : Mat N) * star (hH.eigenvectorUnitary : Mat N) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hrel : (hH.eigenvectorUnitary : Mat N) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
      star (hH.eigenvectorUnitary : Mat N) * S.U = S.U * diagonal (fun i => (S.E i : ℂ)) := by
    rw [← hspec]; exact S.eig
  exact conj_diag_unique _ _ hH.eigenvalues S.E hV hV' S.U_mul_star hrel f

/-- Shifting by a scalar keeps the eigenbasis. -/
def shift (μ : ℝ) : SortedEigen (H - (μ : ℂ) • (1 : Mat N)) where
  U := S.U
  U_mem := S.U_mem
  E := fun i => S.E i - μ
  mono := fun _ _ hab => sub_le_sub_right (S.mono hab) μ
  eig := by
    rw [Matrix.sub_mul, S.eig, Matrix.smul_mul, Matrix.one_mul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul,
      Complex.ofReal_sub]
    ring

/-- `c_i = ⟨ψ_i, e⟩` (paper line 819). -/
def coef (e : Fin N → ℂ) (i : Fin N) : ℂ := (star S.U *ᵥ e) i

/-- `|c_i|²`. -/
def p (e : Fin N → ℂ) (i : Fin N) : ℝ := Complex.normSq (S.coef e i)

theorem p_nonneg (e : Fin N → ℂ) (i : Fin N) : 0 ≤ S.p e i := Complex.normSq_nonneg _

theorem gform_eq (e : Fin N → ℂ) : gform H e = ∑ i, S.E i * S.p e i := by
  have h := quad_diag S.U S.E e
  rw [← S.H_eq] at h
  exact h

theorem sum_p (e : Fin N → ℂ) (he : star e ⬝ᵥ e = 1) : ∑ i, S.p e i = 1 := by
  have h := quad_diag S.U (fun _ => (1 : ℝ)) e
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, S.U_mul_star,
    Matrix.one_mulVec, he, one_mul, Complex.one_re] at h
  exact h.symm

theorem p_le_one (e : Fin N → ℂ) (he : star e ⬝ᵥ e = 1) (i : Fin N) : S.p e i ≤ 1 := by
  rw [← S.sum_p e he]
  exact Finset.single_le_sum (fun j _ => S.p_nonneg e j) (Finset.mem_univ i)

/-- `⟨e, (H − μ)_+ e⟩ = Σ_i (E_i − μ)_+ |c_i|²`. -/
theorem posForm_eq (μ : ℝ) (e : Fin N → ℂ) :
    posForm H μ e = ∑ i, max (S.E i - μ) 0 * S.p e i := by
  unfold posForm
  rw [(S.shift μ).cfc_eq]
  exact quad_diag S.U (fun i => max (S.E i - μ) 0) e

/-- Sorted eigen data from a unitary conjugation. -/
@[simps]
def ofConj (U : Mat N) (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) (E : Fin N → ℝ)
    (hE : Monotone E) : SortedEigen (U * diagonal (fun i => (E i : ℂ)) * star U) where
  U := U
  U_mem := hU
  E := E
  mono := hE
  eig := by rw [Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.mul_one]

end SortedEigen

/-! ## Part B. The quantities of the lemma and Steps 2, 3 at a point -/

namespace SortedEigen

variable {n : ℕ} {H : Mat (n + 2)} (S : SortedEigen H)

/-- `t = |⟨e, ψ₁⟩|²` (paper line 799). -/
def t (e : Fin (n + 2) → ℂ) : ℝ := S.p e 0

/-- `w_m = E_m − E_2` (paper line 799). -/
def w (m : Fin (n + 2)) : ℝ := S.E m - S.E 1

/-- `a_m = ⟨e, (H − E_m)_+ e⟩` (paper line 799), by the continuous functional calculus. -/
def am (m : Fin (n + 2)) (e : Fin (n + 2) → ℂ) : ℝ := posForm H (S.E m) e

/-- `S_m = E_1 + … + E_m` (paper line 809). -/
def Spart (j : Fin (n + 2)) : ℝ := ∑ i ∈ Iic j, S.E i

/-- `Ē = (S_m − E_1)/(m − 1)` (paper line 809). -/
def Ebar (m : Fin (n + 2)) : ℝ := (S.Spart m - S.E 0) / ((m : ℕ) : ℝ)

/-- `φ = (1 − θ)E_1 + θĒ − g_e` (paper line 810). -/
def phi (θ : ℝ) (m : Fin (n + 2)) (e : Fin (n + 2) → ℂ) : ℝ :=
  (1 - θ) * S.E 0 + θ * S.Ebar m - gform H e

theorem one_le_of_ne_zero {i : Fin (n + 2)} (hi : i ≠ 0) : (1 : Fin (n + 2)) ≤ i := by
  rw [Fin.le_iff_val_le_val, Fin.val_one]
  have : (i : ℕ) ≠ 0 := by
    intro h; apply hi; ext; simp [h]
  omega

theorem one_le_succ (j : Fin (n + 1)) : (1 : Fin (n + 2)) ≤ j.succ := by
  rw [Fin.le_iff_val_le_val, Fin.val_one, Fin.val_succ]; omega

/-- **Line 799, `a_m`.** `a_m = Σ_{i>m} (E_i − E_m)|c_i|²`. -/
theorem am_eq (m : Fin (n + 2)) (e : Fin (n + 2) → ℂ) :
    S.am m e = ∑ i ∈ Ioi m, (S.E i - S.E m) * S.p e i := by
  unfold am
  rw [S.posForm_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => m < i)]
  have h1 : Finset.univ.filter (fun i => m < i) = Ioi m := by ext; simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ m < i), max (S.E i - S.E m) 0 * S.p e i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    have := S.mono hi
    rw [max_eq_right (by linarith)]; ring
  rw [h1, h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := S.mono (le_of_lt (Finset.mem_Ioi.mp hi))
  rw [max_eq_left (by linarith)]

theorem am_nonneg (m : Fin (n + 2)) (e : Fin (n + 2) → ℂ) : 0 ≤ S.am m e := by
  unfold am; rw [S.posForm_eq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (S.p_nonneg e i)

theorem w_nonneg (m : Fin (n + 2)) (hm : 1 ≤ m) : 0 ≤ S.w m := sub_nonneg.mpr (S.mono hm)

theorem gap_nonneg : 0 ≤ S.E 1 - S.E 0 := sub_nonneg.mpr (S.mono (Fin.zero_le _))

theorem Spart_sub (m : Fin (n + 2)) : S.Spart m - S.E 0 = ∑ i ∈ (Iic m).erase 0, S.E i := by
  unfold Spart
  rw [← Finset.add_sum_erase _ _ (Finset.mem_Iic.mpr (Fin.zero_le m))]
  ring

theorem card_erase_Iic (m : Fin (n + 2)) : ((Iic m).erase 0).card = (m : ℕ) := by
  rw [Finset.card_erase_of_mem (Finset.mem_Iic.mpr (Fin.zero_le m)), Fin.card_Iic]
  simp

theorem m_pos (m : Fin (n + 2)) (hm : 1 ≤ m) : (0 : ℝ) < ((m : ℕ) : ℝ) := by
  have : 1 ≤ (m : ℕ) := by
    rw [Fin.le_iff_val_le_val, Fin.val_one] at hm; exact hm
  exact_mod_cast this

theorem Ebar_le (m : Fin (n + 2)) (hm : 1 ≤ m) : S.Ebar m ≤ S.E m := by
  have hpos := m_pos m hm
  have hsum : ∑ i ∈ (Iic m).erase 0, S.E i ≤ ((Iic m).erase 0).card • S.E m :=
    Finset.sum_le_card_nsmul _ _ _
      (fun i hi => S.mono (Finset.mem_Iic.mp (Finset.mem_of_mem_erase hi)))
  rw [card_erase_Iic, nsmul_eq_mul] at hsum
  unfold Ebar
  rw [S.Spart_sub, div_le_iff₀ hpos]
  linarith

theorem le_Ebar (m : Fin (n + 2)) (hm : 1 ≤ m) : S.E 1 ≤ S.Ebar m := by
  have hpos := m_pos m hm
  have hsum : ((Iic m).erase 0).card • S.E 1 ≤ ∑ i ∈ (Iic m).erase 0, S.E i :=
    Finset.card_nsmul_le_sum _ _ _
      (fun i hi => S.mono (one_le_of_ne_zero (Finset.ne_of_mem_erase hi)))
  rw [card_erase_Iic, nsmul_eq_mul] at hsum
  unfold Ebar
  rw [S.Spart_sub, le_div_iff₀ hpos]
  linarith

theorem erase_Iic_one : (Iic (1 : Fin (n + 2))).erase 0 = {1} := by
  ext i
  simp only [Finset.mem_erase, Finset.mem_Iic, Finset.mem_singleton, ne_eq, Fin.ext_iff,
    Fin.le_iff_val_le_val, Fin.val_one, Fin.val_zero]
  omega

/-- For the paper's `m = 2`, `Ē = E₂`. -/
theorem Ebar_one : S.Ebar 1 = S.E 1 := by
  unfold Ebar
  rw [S.Spart_sub, erase_Iic_one, Finset.sum_singleton, Fin.val_one, Nat.cast_one, div_one]

theorem w_one : S.w 1 = 0 := by unfold w; ring

/-- **Step 2, the identity (line 821).**
`g_e − E₁ = (E₂ − E₁)(1 − t) + Σ_{i≥2}(E_i − E₂)|c_i|²`. -/
theorem step2_identity (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) :
    gform H e - S.E 0 = (S.E 1 - S.E 0) * (1 - S.t e)
      + ∑ j : Fin (n + 1), (S.E j.succ - S.E 1) * S.p e j.succ := by
  have hs := S.sum_p e he
  rw [Fin.sum_univ_succ] at hs
  rw [S.gform_eq, Fin.sum_univ_succ]
  have h0 : S.t e = 1 - ∑ j : Fin (n + 1), S.p e j.succ := by unfold t; linarith
  rw [h0]
  have h0' : S.p e 0 = 1 - ∑ j : Fin (n + 1), S.p e j.succ := by linarith
  rw [h0']
  have : ∑ j : Fin (n + 1), (S.E j.succ - S.E 1) * S.p e j.succ
      = ∑ j : Fin (n + 1), S.E j.succ * S.p e j.succ
        - S.E 1 * ∑ j : Fin (n + 1), S.p e j.succ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem step2_tail_nonneg (e : Fin (n + 2) → ℂ) :
    0 ≤ ∑ j : Fin (n + 1), (S.E j.succ - S.E 1) * S.p e j.succ :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (sub_nonneg.mpr (S.mono (one_le_succ j))) (S.p_nonneg e _)

/-- **Step 2, the inequality (line 821).** `g_e − E₁ ≥ (E₂ − E₁)(1 − t)`. -/
theorem step2_lower (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) :
    (S.E 1 - S.E 0) * (1 - S.t e) ≤ gform H e - S.E 0 := by
  rw [S.step2_identity e he]
  linarith [S.step2_tail_nonneg e]

/-- **Step 2 at a point (line 823).** `φ ≤ −(1 − θ − t)(E₂ − E₁) + θ w_m` for `θ ≥ 0`. -/
theorem step2_phi (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (m : Fin (n + 2)) (hm : 1 ≤ m) :
    S.phi θ m e ≤ -(1 - θ - S.t e) * (S.E 1 - S.E 0) + θ * S.w m := by
  have h1 := S.step2_lower e he
  have h3 : θ * S.Ebar m ≤ θ * S.E m := mul_le_mul_of_nonneg_left (S.Ebar_le m hm) hθ
  unfold phi w
  linarith

/-- **Step 3 at a point (line 825).**
`−φ ≤ (E₂ − E₁)(1 − t − θ) + (1 − t) w_m + a_m` for `θ ≥ 0`. -/
theorem step3 (e : Fin (n + 2) → ℂ) (he : star e ⬝ᵥ e = 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (m : Fin (n + 2)) (hm : 1 ≤ m) :
    -S.phi θ m e ≤ (S.E 1 - S.E 0) * (1 - S.t e - θ) + (1 - S.t e) * S.w m + S.am m e := by
  have hid := S.step2_identity e he
  have h3 : θ * S.E 1 ≤ θ * S.Ebar m := mul_le_mul_of_nonneg_left (S.le_Ebar m hm) hθ
  have htail : ∑ j : Fin (n + 1), (S.E j.succ - S.E 1) * S.p e j.succ
      ≤ (1 - S.t e) * S.w m + S.am m e := by
    have hs := S.sum_p e he
    rw [Fin.sum_univ_succ] at hs
    have h1t : 1 - S.t e = ∑ j : Fin (n + 1), S.p e j.succ := by unfold t; linarith
    have ha : S.am m e = ∑ i, max (S.E i - S.E m) 0 * S.p e i := S.posForm_eq _ e
    have hterm : ∑ j : Fin (n + 1), (S.E j.succ - S.E 1) * S.p e j.succ ≤
        ∑ j : Fin (n + 1), (S.w m * S.p e j.succ + max (S.E j.succ - S.E m) 0 * S.p e j.succ) := by
      apply Finset.sum_le_sum
      intro j _
      have hp := S.p_nonneg e j.succ
      have hmx : S.E j.succ - S.E m ≤ max (S.E j.succ - S.E m) 0 := le_max_left _ _
      have : S.E j.succ - S.E 1 ≤ S.w m + max (S.E j.succ - S.E m) 0 := by unfold w; linarith
      have := mul_le_mul_of_nonneg_right this hp
      linarith
    have hp0 : 0 ≤ max (S.E 0 - S.E m) 0 * S.p e 0 :=
      mul_nonneg (le_max_right _ _) (S.p_nonneg e 0)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hterm
    rw [Fin.sum_univ_succ] at ha
    rw [ha, h1t]
    linarith
  unfold phi
  linarith

/-- **Line 810.** `φ = c₁S₁ + c_mS_m − g_e` with `c₁ = 1 − θm/(m−1)`, `c_m = θ/(m−1)`
(paper `m` = Lean `m.val + 1`). -/
theorem phi_eq_KyFan (θ : ℝ) (m : Fin (n + 2)) (hm : 1 ≤ m) (e : Fin (n + 2) → ℂ) :
    S.phi θ m e = (1 - θ * (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ)) * S.Spart 0
      + θ / ((m : ℕ) : ℝ) * S.Spart m - gform H e := by
  have hS0 : S.Spart 0 = S.E 0 := by
    have : Iic (0 : Fin (n + 2)) = {0} := by
      ext i; simp only [Finset.mem_Iic, Finset.mem_singleton]
      exact Fin.le_zero_iff
    unfold Spart; rw [this, Finset.sum_singleton]
  have hpos := (m_pos m hm).ne'
  unfold phi Ebar
  rw [hS0]
  field_simp
  ring

/-- **Line 810.** `c₁ ≥ 0` for `θ ≤ (m−1)/m`. -/
theorem c1_nonneg (θ : ℝ) (m : Fin (n + 2)) (hm : 1 ≤ m)
    (hθ : θ ≤ ((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)) :
    0 ≤ 1 - θ * (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ) := by
  have hpos := m_pos m hm
  rw [le_div_iff₀ (by positivity)] at hθ
  rw [sub_nonneg, div_le_one hpos]
  exact hθ

/-- **Line 815.** `c₁ + m c_m = 1` (paper `m` = Lean `m.val + 1`). -/
theorem c1_add (θ : ℝ) (m : Fin (n + 2)) (hm : 1 ≤ m) :
    (1 - θ * (((m : ℕ) : ℝ) + 1) / ((m : ℕ) : ℝ)) + (((m : ℕ) : ℝ) + 1) * (θ / ((m : ℕ) : ℝ))
      = 1 := by
  have hpos := (m_pos m hm).ne'
  field_simp
  ring

end SortedEigen

/-! ## Part C. Step 4 and the lemma -/

/-- The parameter plane `ℝ²`. -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ}

/-- **Step 4 (line 827), general form.** With `τ₂` any lower bound of `t` on the circle, `D` any
lower bound of `E₂ − E₁` on `{c} ∪ ∂D_ρ(c₀)`, `M` any upper bound of `(1 − t)w_m + a_m` on the
circle, the Step 1 inequality (line 815) as hypothesis, and `t(c) ≤ 1 − θ ≤ τ₂`:
`(τ₂ − τ₁) D ≤ θ w_m(c) + M + d²Wρ²/2`. Only `θ ≥ 0` is used; `θ ≤ (m−1)/m` enters Step 1 only. -/
theorem step4 (H : Pt → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (e : Fin (n + 2) → ℂ)
    (he : star e ⬝ᵥ e = 1) (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ) (hθ : 0 ≤ θ)
    (c₀ c : Pt) (ρ : ℝ) (hc : c ∈ Metric.ball c₀ ρ) (d W : ℝ) (hW : 0 ≤ W)
    (τ₂ D M : ℝ)
    (hτ₂ : ∀ k ∈ Metric.sphere c₀ ρ, τ₂ ≤ (S k).t e)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ τ₂)
    (hDc : D ≤ (S c).E 1 - (S c).E 0)
    (hDb : ∀ k ∈ Metric.sphere c₀ ρ, D ≤ (S k).E 1 - (S k).E 0)
    (hM : ∀ k ∈ Metric.sphere c₀ ρ, (1 - (S k).t e) * (S k).w m + (S k).am m e ≤ M)
    (hStep1 : (⨅ k : Metric.sphere c₀ ρ, (S k).phi θ m e) - d ^ 2 * W / 2 * ρ ^ 2
        ≤ (S c).phi θ m e - d ^ 2 * W / 2 * dist c c₀ ^ 2) :
    (τ₂ - (S c).t e) * D ≤ θ * (S c).w m + M + d ^ 2 * W * ρ ^ 2 / 2 := by
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hc)
  haveI : Nonempty (Metric.sphere c₀ ρ) := (NormedSpace.sphere_nonempty.mpr hρ.le).to_subtype
  have hlow : ∀ k : Metric.sphere c₀ ρ, -(D * (1 - τ₂ - θ)) - M ≤ (S k).phi θ m e := by
    rintro ⟨k, hk⟩
    have h3 := (S k).step3 e he θ hθ m hm
    have hτ := hτ₂ k hk
    have hD := hDb k hk
    have hgap := (S k).gap_nonneg
    have hMk := hM k hk
    have hA : ((S k).E 1 - (S k).E 0) * (1 - (S k).t e - θ) ≤ D * (1 - τ₂ - θ) := by
      nlinarith [mul_nonneg hgap (sub_nonneg.mpr hτ),
        mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hθ₂)]
    linarith
  have hinf : -(D * (1 - τ₂ - θ)) - M ≤ ⨅ k : Metric.sphere c₀ ρ, (S k).phi θ m e :=
    le_ciInf hlow
  have h2 := (S c).step2_phi e he θ hθ m hm
  have hgc : 0 ≤ 1 - θ - (S c).t e := by linarith
  have hB : -(1 - θ - (S c).t e) * ((S c).E 1 - (S c).E 0) ≤ -(1 - θ - (S c).t e) * D := by
    nlinarith [mul_nonneg hgc (sub_nonneg.mpr hDc)]
  have hK : 0 ≤ d ^ 2 * W / 2 * dist c c₀ ^ 2 := by positivity
  linarith

/-- **Lemma `lem:G` (lines 801 to 806), stronger form of line 806.** With `τ₁ = t(c)`,
`τ₂ = min_∂ t`, `D = min_{{c} ∪ ∂} (E₂ − E₁)`, and `max_∂[(1 − t)w_m + a_m]` (a `⨆` over the
circle, assumed bounded above, as it is for continuous data), and the Step 1 inequality:
`(τ₂ − τ₁) D ≤ θ w_m(c) + max_∂[(1 − t)w_m + a_m] + d²Wρ²/2`. -/
theorem lemG (H : Pt → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (e : Fin (n + 2) → ℂ)
    (he : star e ⬝ᵥ e = 1) (m : Fin (n + 2)) (hm : 1 ≤ m) (θ : ℝ)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) (((m : ℕ) : ℝ) / (((m : ℕ) : ℝ) + 1)))
    (c₀ c : Pt) (ρ : ℝ) (hc : c ∈ Metric.ball c₀ ρ) (d W : ℝ) (hW : 0 ≤ W)
    (hθ₁ : (S c).t e ≤ 1 - θ) (hθ₂ : 1 - θ ≤ ⨅ k : Metric.sphere c₀ ρ, (S k).t e)
    (hMax : BddAbove (Set.range fun k : Metric.sphere c₀ ρ =>
      (1 - (S k).t e) * (S k).w m + (S k).am m e))
    (hStep1 : (⨅ k : Metric.sphere c₀ ρ, (S k).phi θ m e) - d ^ 2 * W / 2 * ρ ^ 2
        ≤ (S c).phi θ m e - d ^ 2 * W / 2 * dist c c₀ ^ 2) :
    ((⨅ k : Metric.sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : Metric.sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ θ * (S c).w m
        + (⨆ k : Metric.sphere c₀ ρ, ((1 - (S k).t e) * (S k).w m + (S k).am m e))
        + d ^ 2 * W * ρ ^ 2 / 2 := by
  have hbt : BddBelow (Set.range fun k : Metric.sphere c₀ ρ => (S k).t e) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (S k).p_nonneg e 0⟩
  have hbg : BddBelow (Set.range fun k : Metric.sphere c₀ ρ => ((S k).E 1 - (S k).E 0)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (S k).gap_nonneg⟩
  refine step4 H S e he m hm θ hθ.1.le c₀ c ρ hc d W hW _ _ _ ?_ hθ₁ hθ₂ (min_le_left _ _) ?_ ?_
    hStep1
  · intro k hk; exact ciInf_le hbt ⟨k, hk⟩
  · intro k hk; exact (min_le_right _ _).trans (ciInf_le hbg ⟨k, hk⟩)
  · intro k hk; exact le_ciSup hMax ⟨k, hk⟩

/-- **The `m = 2` corollary (line 806), including `τ₂ = 1`.** If `τ₂ ≥ 1/2` and `τ₁ < τ₂`, then
`(τ₂ − τ₁) D ≤ max_∂ a₂ + d²Wρ²/2`. Since `w₂ = 0` the right side does not depend on `θ`, so the
single choice `θ = min(1/2, 1 − τ₁)` works in all cases; no limit `θ → 0` is needed when `τ₂ = 1`.
The Step 1 inequality is assumed for every `θ ∈ (0, 1/2]`, as line 815 provides. -/
theorem lemG_m2 (H : Pt → Mat (n + 2)) (S : ∀ k, SortedEigen (H k)) (e : Fin (n + 2) → ℂ)
    (he : star e ⬝ᵥ e = 1) (c₀ c : Pt) (ρ : ℝ) (hc : c ∈ Metric.ball c₀ ρ) (d W : ℝ)
    (hW : 0 ≤ W)
    (hStep1 : ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2),
      (⨅ k : Metric.sphere c₀ ρ, (S k).phi θ 1 e) - d ^ 2 * W / 2 * ρ ^ 2
        ≤ (S c).phi θ 1 e - d ^ 2 * W / 2 * dist c c₀ ^ 2)
    (hhalf : 1 / 2 ≤ ⨅ k : Metric.sphere c₀ ρ, (S k).t e)
    (hlt : (S c).t e < ⨅ k : Metric.sphere c₀ ρ, (S k).t e)
    (hMax : BddAbove (Set.range fun k : Metric.sphere c₀ ρ => (S k).am 1 e)) :
    ((⨅ k : Metric.sphere c₀ ρ, (S k).t e) - (S c).t e)
        * min ((S c).E 1 - (S c).E 0) (⨅ k : Metric.sphere c₀ ρ, ((S k).E 1 - (S k).E 0))
      ≤ (⨆ k : Metric.sphere c₀ ρ, (S k).am 1 e) + d ^ 2 * W * ρ ^ 2 / 2 := by
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hc)
  haveI : Nonempty (Metric.sphere c₀ ρ) := (NormedSpace.sphere_nonempty.mpr hρ.le).to_subtype
  have hbt : BddBelow (Set.range fun k : Metric.sphere c₀ ρ => (S k).t e) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (S k).p_nonneg e 0⟩
  have hbg : BddBelow (Set.range fun k : Metric.sphere c₀ ρ => ((S k).E 1 - (S k).E 0)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (S k).gap_nonneg⟩
  obtain ⟨k₀⟩ := (inferInstance : Nonempty (Metric.sphere c₀ ρ))
  have hτk : ∀ k ∈ Metric.sphere c₀ ρ, (⨅ k : Metric.sphere c₀ ρ, (S k).t e) ≤ (S k).t e :=
    fun k hk => ciInf_le hbt ⟨k, hk⟩
  have hτ₂le : (⨅ k : Metric.sphere c₀ ρ, (S k).t e) ≤ 1 :=
    (hτk k₀ k₀.2).trans ((S k₀).p_le_one e he 0)
  generalize (⨅ k : Metric.sphere c₀ ρ, (S k).t e) = τ₂ at hτk hτ₂le hhalf hlt ⊢
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (1 / 2) (1 - (S c).t e) := ⟨_, rfl⟩
  have hθpos : 0 < θ := by rw [hθ]; exact lt_min (by norm_num) (by linarith)
  have hθle : θ ≤ 1 / 2 := by rw [hθ]; exact min_le_left _ _
  have hθ₁ : (S c).t e ≤ 1 - θ := by
    have : θ ≤ 1 - (S c).t e := by rw [hθ]; exact min_le_right _ _
    linarith
  have hθ₂ : 1 - θ ≤ τ₂ := by
    have : 1 - τ₂ ≤ θ := by rw [hθ]; exact le_min (by linarith) (by linarith)
    linarith
  have h := step4 H S e he 1 le_rfl θ hθpos.le c₀ c ρ hc d W hW τ₂
    (min ((S c).E 1 - (S c).E 0) (⨅ k : Metric.sphere c₀ ρ, ((S k).E 1 - (S k).E 0)))
    (⨆ k : Metric.sphere c₀ ρ, (S k).am 1 e)
    hτk hθ₁ hθ₂ (min_le_left _ _)
    (fun k hk => (min_le_right _ _).trans (ciInf_le hbg ⟨k, hk⟩))
    (fun k hk => by rw [(S k).w_one, mul_zero, zero_add]; exact le_ciSup hMax ⟨k, hk⟩)
    (hStep1 θ ⟨hθpos, hθle⟩)
  rw [(S c).w_one, mul_zero, zero_add] at h
  exact h

/-! ## Part D. Non-vacuity: a two-band family with equality in Step 4 -/

/-- The swap matrix. -/
def swapU : Mat 2 := !![0, 1; 1, 0]

theorem swapU_mem : swapU ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

open Classical in
/-- Eigenvector frame: swapped at the centre `0`, standard elsewhere. -/
def Uex (k : Pt) : Mat 2 := if k = 0 then swapU else 1

theorem Uex_mem (k : Pt) : Uex k ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold Uex; split_ifs
  · exact swapU_mem
  · exact one_mem _

/-- Sorted eigenvalues `0 ≤ 1`. -/
def Eex : Fin 2 → ℝ := ![0, 1]

theorem Eex_mono : Monotone Eex := by
  rw [Fin.monotone_iff_le_succ]
  intro i; fin_cases i; simp [Eex]

/-- The family `H(k) = U(k) diag(0,1) U(k)*`: `diag(1,0)` at `0`, `diag(0,1)` elsewhere. -/
def Hex (k : Pt) : Mat 2 := Uex k * diagonal (fun i => (Eex i : ℂ)) * star (Uex k)

def Sex (k : Pt) : SortedEigen (Hex k) := SortedEigen.ofConj (Uex k) (Uex_mem k) Eex Eex_mono

theorem Sex_E (k : Pt) : (Sex k).E = Eex := rfl

theorem Sex_U (k : Pt) : (Sex k).U = Uex k := rfl

/-- `e = e₁`. -/
def eex : Fin 2 → ℂ := Pi.single 0 1

theorem eex_unit : star eex ⬝ᵥ eex = 1 := by
  simp [eex, dotProduct, Fin.sum_univ_two]

theorem p_ex_zero (i : Fin 2) : (Sex 0).p eex i = if i = 0 then 0 else 1 := by
  fin_cases i <;>
    simp [SortedEigen.p, SortedEigen.coef, Sex_U, Uex, swapU, eex, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.star_apply]

theorem p_ex_ne {k : Pt} (hk : k ≠ 0) (i : Fin 2) : (Sex k).p eex i = if i = 0 then 1 else 0 := by
  fin_cases i <;>
    simp [SortedEigen.p, SortedEigen.coef, Sex_U, Uex, hk, eex, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.one_apply]

theorem phi_ex (θ : ℝ) (k : Pt) : (Sex k).phi θ 1 eex = θ - (Sex k).p eex 1 := by
  unfold SortedEigen.phi
  rw [SortedEigen.Ebar_one, (Sex k).gform_eq, Fin.sum_univ_two]
  simp [Sex_E, Eex]

theorem am_ex (k : Pt) : (Sex k).am 1 eex = 0 := by
  rw [SortedEigen.am_eq]
  have : Ioi (1 : Fin 2) = ∅ := by
    decide
  rw [this, Finset.sum_empty]

theorem gap_ex (k : Pt) : (Sex k).E 1 - (Sex k).E 0 = 1 := by simp [Sex_E, Eex]

theorem sphere_ne {k : Pt} (hk : k ∈ Metric.sphere (0 : Pt) 1) : k ≠ 0 :=
  Metric.ne_of_mem_sphere hk one_ne_zero

/-- **Non-vacuity of `step4`, with equality.** All hypotheses of `step4` hold together for the
family `Hex`, `e = e₁`, `c = c₀ = 0`, `ρ = 1`, `m = 1` (paper `m = 2`), `θ = 1/2`, `d = 1`,
`W = 2`, `τ₂ = 1`, `D = 1`, `M = 0`; here `τ₁ = 0 < τ₂`, and both sides equal `1`. -/
theorem step4_instance :
    ((1 : ℝ) - (Sex 0).t eex) * 1 ≤ 1 / 2 * (Sex 0).w 1 + 0 + 1 ^ 2 * 2 * 1 ^ 2 / 2 ∧
    ((1 : ℝ) - (Sex 0).t eex) * 1 = 1 / 2 * (Sex 0).w 1 + 0 + 1 ^ 2 * 2 * 1 ^ 2 / 2 := by
  haveI : Nonempty (Metric.sphere (0 : Pt) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have ht0 : (Sex 0).t eex = 0 := by simp [SortedEigen.t, p_ex_zero]
  have hphi : (fun k : Metric.sphere (0 : Pt) 1 => (Sex k).phi (1 / 2) 1 eex)
      = fun _ => (1 / 2 : ℝ) := by
    funext k
    rw [phi_ex, p_ex_ne (sphere_ne k.2)]; simp
  refine ⟨step4 Hex Sex eex eex_unit 1 le_rfl (1 / 2) (by norm_num) 0 0 1 (by simp) 1 2
    (by norm_num) 1 1 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · intro k hk; simp [SortedEigen.t, p_ex_ne (sphere_ne hk)]
  · rw [ht0]; norm_num
  · norm_num
  · exact (gap_ex 0).ge
  · intro k _; exact (gap_ex k).ge
  · intro k hk; rw [(Sex k).w_one, am_ex]; simp
  · rw [hphi, ciInf_const, phi_ex, p_ex_zero]; norm_num
  · rw [ht0, (Sex 0).w_one]; norm_num

/-- **Non-vacuity of `lemG`.** Same family, `θ = 1/2 ∈ (0, (m−1)/m]` with paper `m = 2`. -/
theorem lemG_instance :
    ((⨅ k : Metric.sphere (0 : Pt) 1, (Sex k).t eex) - (Sex 0).t eex)
        * min ((Sex 0).E 1 - (Sex 0).E 0)
            (⨅ k : Metric.sphere (0 : Pt) 1, ((Sex k).E 1 - (Sex k).E 0))
      ≤ 1 / 2 * (Sex 0).w 1
        + (⨆ k : Metric.sphere (0 : Pt) 1, ((1 - (Sex k).t eex) * (Sex k).w 1 + (Sex k).am 1 eex))
        + 1 ^ 2 * 2 * 1 ^ 2 / 2 := by
  haveI : Nonempty (Metric.sphere (0 : Pt) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have ht0 : (Sex 0).t eex = 0 := by simp [SortedEigen.t, p_ex_zero]
  have hphi : (fun k : Metric.sphere (0 : Pt) 1 => (Sex k).phi (1 / 2) 1 eex)
      = fun _ => (1 / 2 : ℝ) := by
    funext k
    rw [phi_ex, p_ex_ne (sphere_ne k.2)]; simp
  have hM : (fun k : Metric.sphere (0 : Pt) 1 =>
      (1 - (Sex k).t eex) * (Sex k).w 1 + (Sex k).am 1 eex) = fun _ => (0 : ℝ) := by
    funext k; rw [(Sex k).w_one, am_ex]; simp
  refine lemG Hex Sex eex eex_unit 1 le_rfl (1 / 2) ⟨by norm_num, by norm_num⟩ 0 0 1
    (by simp) 1 2 (by norm_num) ?_ ?_ ?_ ?_
  · rw [ht0]; norm_num
  · refine le_ciInf fun k => ?_
    simp [SortedEigen.t, p_ex_ne (sphere_ne k.2)]
  · rw [hM]; exact ⟨0, by rintro _ ⟨k, rfl⟩; exact le_rfl⟩
  · rw [hphi, ciInf_const, phi_ex, p_ex_zero]; norm_num

/-- **Non-vacuity of `lemG_m2`, in the limiting case `τ₂ = 1`.** -/
theorem lemG_m2_instance :
    ((⨅ k : Metric.sphere (0 : Pt) 1, (Sex k).t eex) - (Sex 0).t eex)
        * min ((Sex 0).E 1 - (Sex 0).E 0)
            (⨅ k : Metric.sphere (0 : Pt) 1, ((Sex k).E 1 - (Sex k).E 0))
      ≤ (⨆ k : Metric.sphere (0 : Pt) 1, (Sex k).am 1 eex) + 1 ^ 2 * 2 * 1 ^ 2 / 2 := by
  haveI : Nonempty (Metric.sphere (0 : Pt) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  have ht0 : (Sex 0).t eex = 0 := by simp [SortedEigen.t, p_ex_zero]
  have htau : (⨅ k : Metric.sphere (0 : Pt) 1, (Sex k).t eex) = 1 := by
    have : (fun k : Metric.sphere (0 : Pt) 1 => (Sex k).t eex) = fun _ => (1 : ℝ) := by
      funext k; simp [SortedEigen.t, p_ex_ne (sphere_ne k.2)]
    rw [this, ciInf_const]
  refine lemG_m2 Hex Sex eex eex_unit 0 0 1 (by simp) 1 2 (by norm_num) ?_ ?_ ?_ ?_
  · intro θ _
    have hphi : (fun k : Metric.sphere (0 : Pt) 1 => (Sex k).phi θ 1 eex) = fun _ => θ := by
      funext k
      rw [phi_ex, p_ex_ne (sphere_ne k.2)]; simp
    rw [hphi, ciInf_const, phi_ex, p_ex_zero]; norm_num
  · rw [htau]; norm_num
  · rw [htau, ht0]; norm_num
  · exact ⟨0, by rintro _ ⟨k, rfl⟩; exact (am_ex k).le⟩

/-! ## Part E. The remark at line 830: the pencil -/

section Pencil

variable (q : ℂ) (r : ℝ)

/-- The pencil `[[0,0,−q̄],[0,0,ρ],[−q,ρ,0]]` of line 830 (here `ρ` is called `r`; the circle
radius is `R`). -/
def pencil : Mat 3 := !![0, 0, -(starRingEnd ℂ q); 0, 0, (r : ℂ); -q, (r : ℂ), 0]

/-- `s = √(|q|² + ρ²)`. -/
def sp : ℝ := Real.sqrt (Complex.normSq q + r ^ 2)

def ap : ℝ := 1 / (Real.sqrt 2 * sp q r)

def bp : ℝ := 1 / sp q r

/-- Orthonormal eigenvectors (columns): `(−q̄, ρ, −s)/(√2 s)`, `(ρ, q, 0)/s`, `(−q̄, ρ, s)/(√2 s)`. -/
def Up : Mat 3 :=
  !![-(starRingEnd ℂ q) * (ap q r : ℂ), (r : ℂ) * (bp q r : ℂ), -(starRingEnd ℂ q) * (ap q r : ℂ);
     (r : ℂ) * (ap q r : ℂ), q * (bp q r : ℂ), (r : ℂ) * (ap q r : ℂ);
     -((sp q r : ℂ) * (ap q r : ℂ)), 0, (sp q r : ℂ) * (ap q r : ℂ)]

/-- Sorted eigenvalues `−s ≤ 0 ≤ s`. -/
def Ep : Fin 3 → ℝ := ![-(sp q r), 0, sp q r]

theorem sp_sq : sp q r ^ 2 = Complex.normSq q + r ^ 2 :=
  Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg q) (sq_nonneg r))

theorem sp_nonneg : 0 ≤ sp q r := Real.sqrt_nonneg _

theorem sp_pos (hr : 0 < r) : 0 < sp q r :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg q) (pow_pos hr 2))

theorem hS : q * starRingEnd ℂ q + (r : ℂ) ^ 2 = (sp q r : ℂ) ^ 2 := by
  rw [Complex.mul_conj]; exact_mod_cast (sp_sq q r).symm

theorem hS' : (Complex.normSq q : ℂ) + (r : ℂ) ^ 2 = (sp q r : ℂ) ^ 2 := by
  exact_mod_cast (sp_sq q r).symm

theorem ha_real (hr : 0 < r) : 2 * ap q r ^ 2 * sp q r ^ 2 = 1 := by
  have hs0 : sp q r ≠ 0 := (sp_pos q r hr).ne'
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold ap; rw [div_pow, mul_pow, h2]; field_simp

theorem ha (hr : 0 < r) : 2 * (ap q r : ℂ) ^ 2 * (sp q r : ℂ) ^ 2 = 1 := by
  exact_mod_cast ha_real q r hr

theorem hb (hr : 0 < r) : (bp q r : ℂ) ^ 2 * (sp q r : ℂ) ^ 2 = 1 := by
  have hs0 : sp q r ≠ 0 := (sp_pos q r hr).ne'
  have : bp q r ^ 2 * sp q r ^ 2 = 1 := by unfold bp; field_simp
  exact_mod_cast this

theorem Up_mem (hr : 0 < r) : Up q r ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h1 := hS q r
  have h1' := hS' q r
  have h2 := ha q r hr
  have h3 := hb q r hr
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Up, Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Matrix.one_apply] <;>
    first
    | ring1
    | linear_combination (ap q r : ℂ) ^ 2 * h1 + h2
    | linear_combination (ap q r : ℂ) ^ 2 * h1' + h2
    | linear_combination (bp q r : ℂ) ^ 2 * h1 + h3
    | linear_combination (bp q r : ℂ) ^ 2 * h1' + h3
    | linear_combination (ap q r : ℂ) ^ 2 * h1

theorem pencil_eig :
    pencil q r * Up q r = Up q r * diagonal (fun i => (Ep q r i : ℂ)) := by
  have h1 := hS q r
  have h1' := hS' q r
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pencil, Up, Ep, Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal] <;>
    first
    | ring1
    | linear_combination (ap q r : ℂ) * h1

theorem Ep_mono : Monotone (Ep q r) := by
  rw [Fin.monotone_iff_le_succ]
  have := sp_nonneg q r
  intro i; fin_cases i <;> simp [Ep] <;> linarith

/-- **Spectrum of the pencil (line 830).** For `ρ > 0`: eigenvalues `−s, 0, s`,
`s = √(|q|² + ρ²)`, with the orthonormal eigenbasis `Up`. -/
def pencilEigen (hr : 0 < r) : SortedEigen (pencil q r) where
  U := Up q r
  U_mem := Up_mem q r hr
  E := Ep q r
  mono := Ep_mono q r
  eig := pencil_eig q r

theorem pencilEigen_E (hr : 0 < r) : (pencilEigen q r hr).E = Ep q r := rfl

theorem pencilEigen_U (hr : 0 < r) : (pencilEigen q r hr).U = Up q r := rfl

theorem pencil_spectral (hr : 0 < r) :
    pencil q r = Up q r * diagonal (fun i => (Ep q r i : ℂ)) * star (Up q r) ∧
    Up q r ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ Ep q r = ![-(sp q r), 0, sp q r] :=
  ⟨(pencilEigen q r hr).H_eq, Up_mem q r hr, rfl⟩

/-- **The pencil is affine in `q = x + iy`**, so `ΔH = 0`: the Laplacian constant that plays the
role of `d²W` in Step 1 is `0` for this family. -/
theorem pencil_affine :
    pencil q r = pencil 0 r
      + (q.re : ℂ) • !![0, 0, -1; 0, 0, 0; -1, 0, 0]
      + (q.im : ℂ) • !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pencil, Complex.ext_iff]

/-- `e = e₂` (paper line 830). -/
def e2 : Fin 3 → ℂ := Pi.single 1 1

theorem e2_unit : star e2 ⬝ᵥ e2 = 1 := by
  simp [e2, dotProduct, Fin.sum_univ_three]

variable (hr : 0 < r)

/-- Middle-band analogue of `t`: `|⟨e₂, ψ₂⟩|²`. -/
def tMid (q : ℂ) : ℝ := (pencilEigen q r hr).p e2 1

/-- Middle-band analogue of `E₂ − E₁`: the gap `E₃ − E₂` above the middle band. -/
def gapUp (q : ℂ) : ℝ := (pencilEigen q r hr).E 2 - (pencilEigen q r hr).E 1

/-- Middle-band analogue of `w_m` with the only admissible `m = 3`: `E₃ − E₃`. -/
def wUp (q : ℂ) : ℝ := (pencilEigen q r hr).E 2 - (pencilEigen q r hr).E 2

/-- Middle-band analogue of `a_m` with `m = 3`: `⟨e, (H − E₃)_+ e⟩`. -/
def aUp (q : ℂ) : ℝ := (pencilEigen q r hr).am 2 e2

/-- Middle-band analogue of `φ` with `m = 3`: `(1 − θ)E₂ + θE₃ − g_e`. -/
def phiMid (θ : ℝ) (q : ℂ) : ℝ :=
  (1 - θ) * (pencilEigen q r hr).E 1 + θ * (pencilEigen q r hr).E 2 - gform (pencil q r) e2

theorem coef_e2_one : (pencilEigen q r hr).coef e2 1 = starRingEnd ℂ q * (bp q r : ℂ) := by
  simp [SortedEigen.coef, pencilEigen_U, Up, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.star_apply]

theorem tMid_eq (q : ℂ) : tMid r hr q = Complex.normSq q / (Complex.normSq q + r ^ 2) := by
  unfold tMid
  rw [SortedEigen.p, coef_e2_one, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal,
    ← sp_sq]
  unfold bp; ring

theorem gform_e2 (q : ℂ) : gform (pencil q r) e2 = 0 := by
  simp [gform, pencil, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem gapUp_eq (q : ℂ) : gapUp r hr q = sp q r := by
  simp [gapUp, pencilEigen_E, Ep]

theorem wUp_eq (q : ℂ) : wUp r hr q = 0 := by simp [wUp]

theorem aUp_eq (q : ℂ) : aUp r hr q = 0 := by
  unfold aUp
  rw [SortedEigen.am_eq]
  have : Ioi (2 : Fin 3) = ∅ := by
    decide
  rw [this, Finset.sum_empty]

theorem phiMid_eq (θ : ℝ) (q : ℂ) : phiMid r hr θ q = θ * sp q r := by
  simp [phiMid, gform_e2, pencilEigen_E, Ep]

theorem sp_zero (hr : 0 < r) : sp 0 r = r := by
  simp [sp, Real.sqrt_sq hr.le]

theorem sp_sphere {R : ℝ} {q : ℂ} (hq : q ∈ Metric.sphere (0 : ℂ) R) :
    sp q r = Real.sqrt (R ^ 2 + r ^ 2) := by
  rw [mem_sphere_zero_iff_norm] at hq
  simp [sp, Complex.normSq_eq_norm_sq, hq]

theorem normSq_sphere {R : ℝ} {q : ℂ} (hq : q ∈ Metric.sphere (0 : ℂ) R) :
    Complex.normSq q = R ^ 2 := by
  rw [mem_sphere_zero_iff_norm] at hq
  rw [Complex.normSq_eq_norm_sq, hq]

/-- `τ₁ = t(0) = 0` for the middle band. -/
theorem tau1_mid : tMid r hr 0 = 0 := by rw [tMid_eq]; simp

/-- `τ₂ = min_{|q|=R} t = R²/(R² + ρ²)` for the middle band. -/
theorem tau2_mid (R : ℝ) (hR : 0 ≤ R) :
    (⨅ q : Metric.sphere (0 : ℂ) R, tMid r hr q) = R ^ 2 / (R ^ 2 + r ^ 2) := by
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) := (NormedSpace.sphere_nonempty.mpr hR).to_subtype
  have : (fun q : Metric.sphere (0 : ℂ) R => tMid r hr q) = fun _ => R ^ 2 / (R ^ 2 + r ^ 2) := by
    funext q; rw [tMid_eq, normSq_sphere q.2]
  rw [this, ciInf_const]

/-- `τ₂ ≥ 1/2` exactly when `R ≥ ρ` (the hypothesis of the `m = 2` corollary). -/
theorem tau2_half (hr : 0 < r) (R : ℝ) (hR : r ≤ R) : 1 / 2 ≤ R ^ 2 / (R ^ 2 + r ^ 2) := by
  have hR0 : 0 < R := hr.trans_le hR
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hR) (by linarith : (0 : ℝ) ≤ R + r)]

/-- `D = min_{{0} ∪ circle}(E₃ − E₂) = ρ`. -/
theorem D_mid (R : ℝ) (hR : 0 ≤ R) :
    min (gapUp r hr 0) (⨅ q : Metric.sphere (0 : ℂ) R, gapUp r hr q) = r := by
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) := (NormedSpace.sphere_nonempty.mpr hR).to_subtype
  have : (fun q : Metric.sphere (0 : ℂ) R => gapUp r hr q) = fun _ => Real.sqrt (R ^ 2 + r ^ 2) := by
    funext q; rw [gapUp_eq, sp_sphere r q.2]
  rw [this, ciInf_const, gapUp_eq, sp_zero r hr]
  apply min_eq_left
  rw [Real.le_sqrt hr.le (by positivity)]
  nlinarith

/-- **Remark, line 830: left side.** For `R ≥ ρ > 0`, the middle-band left side
`(τ₂ − τ₁) D = ρR²/(R² + ρ²)` is positive. -/
theorem remark830_lhs (R : ℝ) (hR : r ≤ R) :
    ((⨅ q : Metric.sphere (0 : ℂ) R, tMid r hr q) - tMid r hr 0)
        * min (gapUp r hr 0) (⨅ q : Metric.sphere (0 : ℂ) R, gapUp r hr q)
      = r * R ^ 2 / (R ^ 2 + r ^ 2) ∧
    0 < ((⨅ q : Metric.sphere (0 : ℂ) R, tMid r hr q) - tMid r hr 0)
        * min (gapUp r hr 0) (⨅ q : Metric.sphere (0 : ℂ) R, gapUp r hr q) := by
  have hR0 : 0 ≤ R := hr.le.trans hR
  rw [tau2_mid r hr R hR0, tau1_mid, D_mid r hr R hR0]
  have hRpos : 0 < R := hr.trans_le hR
  constructor
  · ring
  · rw [sub_zero]; positivity

/-- **Remark, line 830: right side.** For every `θ`, the middle-band analogue of the right side,
`θ w(0) + max_{|q|=R}[(1 − t)w + a]` plus the Laplacian term (which is `0`, see
`pencil_affine`), vanishes. -/
theorem remark830_rhs (R : ℝ) (hR : 0 ≤ R) (θ : ℝ) :
    θ * wUp r hr 0
      + (⨆ q : Metric.sphere (0 : ℂ) R, ((1 - tMid r hr q) * wUp r hr q + aUp r hr q)) = 0 := by
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) := (NormedSpace.sphere_nonempty.mpr hR).to_subtype
  have : (fun q : Metric.sphere (0 : ℂ) R => (1 - tMid r hr q) * wUp r hr q + aUp r hr q)
      = fun _ => (0 : ℝ) := by
    funext q; rw [wUp_eq, aUp_eq]; ring
  rw [this, ciSup_const, wUp_eq]; ring

/-- **Where extremality enters: Step 2 fails for the middle band.** At `q = 0`,
`g_e − E₂ = 0 < (E₃ − E₂)(1 − t) = ρ`, and the Step 2 conclusion
`φ ≤ −(1 − θ − τ₁)D + θ w` fails for every `θ`. -/
theorem analog_step2_fails (θ : ℝ) :
    gform (pencil 0 r) e2 - (pencilEigen 0 r hr).E 1 < gapUp r hr 0 * (1 - tMid r hr 0) ∧
    -(1 - θ - tMid r hr 0) * gapUp r hr 0 + θ * wUp r hr 0 < phiMid r hr θ 0 := by
  rw [gform_e2, tau1_mid, gapUp_eq, sp_zero r hr, wUp_eq, phiMid_eq, sp_zero r hr]
  simp only [pencilEigen_E, Ep]
  constructor
  · simp; exact hr
  · nlinarith

/-- **Where extremality enters: Step 1 also fails for the middle band.** The middle-band `φ`
equals `θ s(q)`; with the Laplacian constant `0` of this affine pencil, the Step 1 conclusion
`φ(0) ≥ min_{|q|=R} φ` fails for every `θ > 0`, `R > 0`. -/
theorem analog_step1_fails (θ : ℝ) (hθ : 0 < θ) (R : ℝ) (hR : 0 < R) :
    phiMid r hr θ 0 < ⨅ q : Metric.sphere (0 : ℂ) R, phiMid r hr θ q := by
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) := (NormedSpace.sphere_nonempty.mpr hR.le).to_subtype
  have : (fun q : Metric.sphere (0 : ℂ) R => phiMid r hr θ q)
      = fun _ => θ * Real.sqrt (R ^ 2 + r ^ 2) := by
    funext q; rw [phiMid_eq, sp_sphere r q.2]
  rw [this, ciInf_const, phiMid_eq, sp_zero r hr]
  apply mul_lt_mul_of_pos_left _ hθ
  rw [Real.lt_sqrt hr.le]
  nlinarith

/-- **Step 3 survives for the middle band** (at every `q`, for every `θ`). -/
theorem analog_step3_holds (θ : ℝ) (q : ℂ) :
    -phiMid r hr θ q
      ≤ gapUp r hr q * (1 - tMid r hr q - θ) + (1 - tMid r hr q) * wUp r hr q + aUp r hr q := by
  rw [phiMid_eq, gapUp_eq, wUp_eq, aUp_eq]
  have ht : tMid r hr q ≤ 1 := (pencilEigen q r hr).p_le_one e2 e2_unit 1
  have hs := sp_nonneg q r
  nlinarith [mul_nonneg hs (sub_nonneg.mpr ht)]

/-- Literal reading of the remark: `a₂ = ⟨e, (H − E₂)_+ e⟩` taken at the middle band itself
(paper `m = 2`, no shift to the band above). -/
def aLit (q : ℂ) : ℝ := (pencilEigen q r hr).am 1 e2

theorem coef_e2_two : (pencilEigen q r hr).coef e2 2 = (r : ℂ) * (ap q r : ℂ) := by
  simp [SortedEigen.coef, pencilEigen_U, Up, e2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.star_apply]

/-- `a₂ = ρ²/(2s)` for the middle band of the pencil. -/
theorem aLit_eq (q : ℂ) : aLit r hr q = r ^ 2 / (2 * sp q r) := by
  unfold aLit
  rw [SortedEigen.am_eq]
  have hI : Ioi (1 : Fin 3) = {2} := by decide
  rw [hI, Finset.sum_singleton]
  have hg : (pencilEigen q r hr).E 2 - (pencilEigen q r hr).E 1 = sp q r := gapUp_eq r hr q
  rw [hg, SortedEigen.p, coef_e2_two, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_ofReal]
  have hs0 : 0 < sp q r := sp_pos q r hr
  rw [eq_div_iff (by positivity)]
  linear_combination r ^ 2 * ha_real q r hr

/-- **Remark, line 830, literal reading.** If `a₂` is kept as `⟨e, (H − E₂)_+ e⟩` (no shift of
`m`), the right side does *not* vanish: `max_{|q|=R} a₂ = ρ²/(2√(R²+ρ²)) > 0`. The middle-band
inequality still fails for `R ≥ ρ`: this value is strictly below the left side `ρR²/(R²+ρ²)`. -/
theorem remark830_literal (R : ℝ) (hR : r ≤ R) :
    (⨆ q : Metric.sphere (0 : ℂ) R, aLit r hr q) = r ^ 2 / (2 * Real.sqrt (R ^ 2 + r ^ 2)) ∧
    0 < r ^ 2 / (2 * Real.sqrt (R ^ 2 + r ^ 2)) ∧
    r ^ 2 / (2 * Real.sqrt (R ^ 2 + r ^ 2)) < r * R ^ 2 / (R ^ 2 + r ^ 2) := by
  have hRpos : 0 < R := hr.trans_le hR
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) :=
    (NormedSpace.sphere_nonempty.mpr hRpos.le).to_subtype
  have hfun : (fun q : Metric.sphere (0 : ℂ) R => aLit r hr q)
      = fun _ => r ^ 2 / (2 * Real.sqrt (R ^ 2 + r ^ 2)) := by
    funext q; rw [aLit_eq, sp_sphere r q.2]
  have hspos : 0 < Real.sqrt (R ^ 2 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨by rw [hfun, ciSup_const], by positivity, ?_⟩
  have hs2 : Real.sqrt (R ^ 2 + r ^ 2) ^ 2 = R ^ 2 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hs2R : Real.sqrt (R ^ 2 + r ^ 2) < 2 * R := by
    rw [Real.sqrt_lt' (by positivity)]
    nlinarith [mul_self_le_mul_self hr.le hR, pow_pos hRpos 2]
  have key : r * Real.sqrt (R ^ 2 + r ^ 2) < 2 * R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hR hspos.le, mul_lt_mul_of_pos_left hs2R hRpos]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos hr hspos) (sub_pos.mpr key)]

/-- The `S`-form analogue of `φ` (line 810) for the middle band: `c₁ S₂ + c₃ S₃ − g_e`, with
`S₂ = E₁ + E₂`, `S₃ = E₁ + E₂ + E₃` (for a middle band this is *not* the `E`-form
`(1 − θ)E₂ + θE₃ − g_e`). -/
def phiS (c₁ c₃ : ℝ) (q : ℂ) : ℝ :=
  c₁ * ((pencilEigen q r hr).E 0 + (pencilEigen q r hr).E 1)
    + c₃ * ((pencilEigen q r hr).E 0 + (pencilEigen q r hr).E 1 + (pencilEigen q r hr).E 2)
    - gform (pencil q r) e2

theorem phiS_eq (c₁ c₃ : ℝ) (q : ℂ) : phiS r hr c₁ c₃ q = -(c₁ * sp q r) := by
  simp [phiS, gform_e2, pencilEigen_E, Ep] <;> ring

/-- In the `S`-form the Step 1 conclusion holds for the pencil (`c₁ ≥ 0`). -/
theorem analogS_step1_holds (c₁ c₃ : ℝ) (hc₁ : 0 ≤ c₁) (R : ℝ) (hR : 0 ≤ R) :
    (⨅ q : Metric.sphere (0 : ℂ) R, phiS r hr c₁ c₃ q) ≤ phiS r hr c₁ c₃ 0 := by
  haveI : Nonempty (Metric.sphere (0 : ℂ) R) := (NormedSpace.sphere_nonempty.mpr hR).to_subtype
  have hfun : (fun q : Metric.sphere (0 : ℂ) R => phiS r hr c₁ c₃ q)
      = fun _ => -(c₁ * Real.sqrt (R ^ 2 + r ^ 2)) := by
    funext q; rw [phiS_eq, sp_sphere r q.2]
  rw [hfun, ciInf_const, phiS_eq, sp_zero r hr]
  have h : r ≤ Real.sqrt (R ^ 2 + r ^ 2) := by
    rw [Real.le_sqrt hr.le (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h hc₁]

/-- In the `S`-form the Step 2 conclusion at `q = 0` and the Step 3 conclusion at a point of the
circle `|q| = R ≥ ρ` cannot both hold, whatever `c₁, c₃, θ`. -/
theorem analogS_steps23_incompatible (c₁ c₃ θ R : ℝ) (hR : r ≤ R) (q : ℂ)
    (hq : q ∈ Metric.sphere (0 : ℂ) R) :
    ¬ (phiS r hr c₁ c₃ 0 ≤ -(1 - θ - tMid r hr 0) * gapUp r hr 0 + θ * wUp r hr 0 ∧
       -phiS r hr c₁ c₃ q ≤ gapUp r hr q * (1 - tMid r hr q - θ)
          + (1 - tMid r hr q) * wUp r hr q + aUp r hr q) := by
  rintro ⟨h2, h3⟩
  rw [phiS_eq, sp_zero r hr, tau1_mid, gapUp_eq, sp_zero r hr, wUp_eq] at h2
  rw [phiS_eq, gapUp_eq, wUp_eq, aUp_eq, tMid_eq, normSq_sphere hq] at h3
  have hspos := sp_pos q r hr
  have hhalf := tau2_half r hr R hR
  have hc : 1 - θ ≤ c₁ := by nlinarith
  have hc' : c₁ ≤ 1 - R ^ 2 / (R ^ 2 + r ^ 2) - θ := by
    by_contra hcon
    push_neg at hcon
    have := mul_lt_mul_of_pos_left hcon hspos
    linarith
  linarith

end Pencil

-- Non-vacuity of the literal and `S`-form statements: `ρ = R = 1`, `c₁ = c₃ = 0`, `θ = 1/2`,
-- `q = 1`.
example : (⨆ q : Metric.sphere (0 : ℂ) 1, aLit 1 one_pos q)
      = (1 : ℝ) ^ 2 / (2 * Real.sqrt (1 ^ 2 + 1 ^ 2)) ∧
    (⨅ q : Metric.sphere (0 : ℂ) 1, phiS 1 one_pos 0 0 q) ≤ phiS 1 one_pos 0 0 0 ∧
    ¬ (phiS 1 one_pos 0 0 0 ≤ -(1 - 1 / 2 - tMid 1 one_pos 0) * gapUp 1 one_pos 0
          + 1 / 2 * wUp 1 one_pos 0 ∧
       -phiS 1 one_pos 0 0 1 ≤ gapUp 1 one_pos 1 * (1 - tMid 1 one_pos 1 - 1 / 2)
          + (1 - tMid 1 one_pos 1) * wUp 1 one_pos 1 + aUp 1 one_pos 1) :=
  ⟨(remark830_literal 1 one_pos 1 le_rfl).1, analogS_step1_holds 1 one_pos 0 0 le_rfl 1 zero_le_one,
    analogS_steps23_incompatible 1 one_pos 0 0 (1 / 2) 1 le_rfl 1 (by simp)⟩

-- Non-vacuity of the Part E statements: `ρ = 1`, `R = 1`, `θ = 1/2`.
example : 0 < ((⨅ q : Metric.sphere (0 : ℂ) 1, tMid 1 one_pos q) - tMid 1 one_pos 0)
    * min (gapUp 1 one_pos 0) (⨅ q : Metric.sphere (0 : ℂ) 1, gapUp 1 one_pos q) ∧
    1 / 2 * wUp 1 one_pos 0
      + (⨆ q : Metric.sphere (0 : ℂ) 1,
          ((1 - tMid 1 one_pos q) * wUp 1 one_pos q + aUp 1 one_pos q)) = 0 ∧
    phiMid 1 one_pos (1 / 2) 0 < ⨅ q : Metric.sphere (0 : ℂ) 1, phiMid 1 one_pos (1 / 2) q :=
  ⟨(remark830_lhs 1 one_pos 1 le_rfl).2, remark830_rhs 1 one_pos 1 zero_le_one (1 / 2),
    analog_step1_fails 1 one_pos (1 / 2) (by norm_num) 1 one_pos⟩

/-- Non-vacuity of the pointwise Steps 2 and 3 and of `phi_eq_KyFan`, `c1_nonneg`. -/
example : (Sex 0).phi (1 / 2) 1 eex ≤ -(1 - 1 / 2 - (Sex 0).t eex) * ((Sex 0).E 1 - (Sex 0).E 0)
      + 1 / 2 * (Sex 0).w 1 ∧
    -(Sex 0).phi (1 / 2) 1 eex ≤ ((Sex 0).E 1 - (Sex 0).E 0) * (1 - (Sex 0).t eex - 1 / 2)
      + (1 - (Sex 0).t eex) * (Sex 0).w 1 + (Sex 0).am 1 eex ∧
    0 ≤ 1 - (1 / 2 : ℝ) * ((((1 : Fin 2) : ℕ) : ℝ) + 1) / (((1 : Fin 2) : ℕ) : ℝ) :=
  ⟨(Sex 0).step2_phi eex eex_unit (1 / 2) (by norm_num) 1 le_rfl,
    (Sex 0).step3 eex eex_unit (1 / 2) (by norm_num) 1 le_rfl,
    SortedEigen.c1_nonneg (1 / 2) 1 le_rfl (by norm_num)⟩

end

end Qgeo.LemmaG

#print axioms Qgeo.LemmaG.SortedEigen.cfc_eq
#print axioms Qgeo.LemmaG.SortedEigen.am_eq
#print axioms Qgeo.LemmaG.SortedEigen.posForm_eq
#print axioms Qgeo.LemmaG.SortedEigen.step2_identity
#print axioms Qgeo.LemmaG.SortedEigen.step2_lower
#print axioms Qgeo.LemmaG.SortedEigen.step2_phi
#print axioms Qgeo.LemmaG.SortedEigen.step3
#print axioms Qgeo.LemmaG.SortedEigen.phi_eq_KyFan
#print axioms Qgeo.LemmaG.SortedEigen.c1_nonneg
#print axioms Qgeo.LemmaG.SortedEigen.c1_add
#print axioms Qgeo.LemmaG.step4
#print axioms Qgeo.LemmaG.lemG
#print axioms Qgeo.LemmaG.lemG_m2
#print axioms Qgeo.LemmaG.step4_instance
#print axioms Qgeo.LemmaG.lemG_instance
#print axioms Qgeo.LemmaG.lemG_m2_instance
#print axioms Qgeo.LemmaG.pencil_spectral
#print axioms Qgeo.LemmaG.pencil_affine
#print axioms Qgeo.LemmaG.tau1_mid
#print axioms Qgeo.LemmaG.tau2_mid
#print axioms Qgeo.LemmaG.tau2_half
#print axioms Qgeo.LemmaG.D_mid
#print axioms Qgeo.LemmaG.remark830_lhs
#print axioms Qgeo.LemmaG.remark830_rhs
#print axioms Qgeo.LemmaG.analog_step2_fails
#print axioms Qgeo.LemmaG.analog_step1_fails
#print axioms Qgeo.LemmaG.analog_step3_holds
#print axioms Qgeo.LemmaG.aLit_eq
#print axioms Qgeo.LemmaG.remark830_literal
#print axioms Qgeo.LemmaG.analogS_step1_holds
#print axioms Qgeo.LemmaG.analogS_steps23_incompatible
