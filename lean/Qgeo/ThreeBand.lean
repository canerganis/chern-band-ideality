import Mathlib

/-!
# The three band family: spectral part of Theorem `thm:three`

Paper: `qgeo/paper/main.tex`, Section `sec:three` (lines 349 to 372) and Appendix `app:three`
(lines 710 to 789), and `qgeo/paper/app_three_band.tex` (Lemma `appT:lem:elem`, lines 31 to 47;
Proposition `appT:prop:flat`, lines 55 to 81).

The matrix is (main.tex line 351 to 353), with `q = sin kx + i sin ky`,
`m = μ (2 - cos kx - cos ky)`:
```
H(k) = [[ m, 0, -conj q ], [ 0, -m, ρ ], [ -q, ρ, -κ m ]].
```

Eigenvalues are handled without any ordering API: a sorted triple `E₁ ≤ E₂ ≤ E₃` is called
*the spectrum of `A`* when `A.charpoly = (X - E₁)(X - E₂)(X - E₃)`.  Such a triple exists
(`exists_sorted_spectrum`, from Mathlib's spectral theorem for Hermitian matrices) and is unique
(it is the sorted multiset of roots of the characteristic polynomial).  Every main theorem
quantifies over all such triples.

The paper's proof of the gap uses Cauchy interlacing (Lemma `lem:3interl`).  Here interlacing is
replaced by explicit sign evaluations of the shifted characteristic cubic
`F(s) = det((s - m) - H)` at `s = -ρ, 0, ρ, 2m, ρ + 2m, ρ²/((κ-1)m)`.
-/

namespace Qgeo.ThreeBand

open Complex Polynomial

/-! ## The family -/

/-- `m(k) = μ (2 - cos kx - cos ky)` (main.tex line 351). -/
noncomputable def mfun (μ kx ky : ℝ) : ℝ := μ * (2 - Real.cos kx - Real.cos ky)

/-- `q(k) = sin kx + i sin ky` (main.tex line 351). -/
noncomputable def qfun (kx ky : ℝ) : ℂ := (Real.sin kx : ℂ) + (Real.sin ky : ℂ) * I

/-- `|q(k)|² = sin² kx + sin² ky`. -/
noncomputable def Qfun (kx ky : ℝ) : ℝ := Real.sin kx ^ 2 + Real.sin ky ^ 2

/-- The paper's Bloch Hamiltonian `H(k)` (main.tex lines 352 to 353). -/
noncomputable def H (μ κ ρ kx ky : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(mfun μ kx ky : ℂ), 0, -(starRingEnd ℂ) (qfun kx ky);
     0, -(mfun μ kx ky : ℂ), (ρ : ℂ);
     -(qfun kx ky), (ρ : ℂ), -((κ : ℂ) * (mfun μ kx ky : ℂ))]

/-- The flat band Hamiltonian `H' = H + m·1` of Theorem `thm:three`(d) (main.tex line 370). -/
noncomputable def Hflat (μ κ ρ kx ky : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  H μ κ ρ kx ky + Matrix.scalar (Fin 3) (mfun μ kx ky : ℂ)

/-- `c_κ = (1 + √(1 + 8/(κ-1)))/4` (main.tex line 357). -/
noncomputable def cκ (κ : ℝ) : ℝ := (1 + Real.sqrt (1 + 8 / (κ - 1))) / 4

/-- `ρ₁ = 2μ / ((κ+3)μ² + c_κ)` (main.tex line 357). -/
noncomputable def ρ₁ (μ κ : ℝ) : ℝ := 2 * μ / ((κ + 3) * μ ^ 2 + cκ κ)

/-- The shifted characteristic cubic `F(s) = f(s - m)` of Lemma `lem:3char`
(main.tex line 731), as a function of `m`, `Q = |q|²`, `ρ`, `κ`. -/
def Fcub (m Q ρ κ s : ℝ) : ℝ := s * ((s - 2 * m) * (s + (κ - 1) * m) - Q) - ρ ^ 2 * (s - 2 * m)

/-! ## Characteristic polynomial and Hermitian structure -/

theorem H_isHermitian (μ κ ρ kx ky : ℝ) : (H μ κ ρ kx ky).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H, Matrix.conjTranspose_apply, qfun, Complex.conj_ofReal]

theorem Hflat_isHermitian (μ κ ρ kx ky : ℝ) : (Hflat μ κ ρ kx ky).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Hflat, H, Matrix.conjTranspose_apply, qfun, Complex.conj_ofReal]

/-- The same matrix with `sin kx`, `sin ky` replaced by arbitrary reals `a`, `b`. -/
noncomputable def Hgen (m a b ρ κ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(m : ℂ), 0, -(starRingEnd ℂ) ((a : ℂ) + (b : ℂ) * I);
     0, -(m : ℂ), (ρ : ℂ);
     -((a : ℂ) + (b : ℂ) * I), (ρ : ℂ), -((κ : ℂ) * (m : ℂ))]

lemma H_eq_Hgen (μ κ ρ kx ky : ℝ) :
    H μ κ ρ kx ky = Hgen (mfun μ kx ky) (Real.sin kx) (Real.sin ky) ρ κ := rfl

lemma charpoly_Hgen_eval (m a b ρ κ E : ℝ) :
    (Hgen m a b ρ κ).charpoly.eval (E : ℂ) = ((Fcub m (a ^ 2 + b ^ 2) ρ κ (E + m) : ℝ) : ℂ) := by
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  simp only [Hgen, Fcub, Matrix.scalar_apply, Matrix.sub_apply, Matrix.diagonal_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
    Matrix.cons_val_fin_one, map_add, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
  simp
  push_cast
  first
  | (ring_nf; simp only [Complex.I_sq]; ring)
  | (apply Complex.ext <;> simp <;> ring)

/-- Lemma `lem:3char` (main.tex lines 723 to 733): `det(E - H) = F(E + m)` for real `E`. -/
theorem charpoly_H_eval (μ κ ρ kx ky E : ℝ) :
    (H μ κ ρ kx ky).charpoly.eval (E : ℂ) =
      ((Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E + mfun μ kx ky) : ℝ) : ℂ) := by
  rw [H_eq_Hgen, charpoly_Hgen_eval]
  rfl

/-- `det(σ - H') = F(σ)` for real `σ`. -/
theorem charpoly_Hflat_eval (μ κ ρ kx ky σ : ℝ) :
    (Hflat μ κ ρ kx ky).charpoly.eval (σ : ℂ) =
      ((Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ : ℝ) : ℂ) := by
  rw [Matrix.eval_charpoly]
  have h : Matrix.scalar (Fin 3) (σ : ℂ) - Hflat μ κ ρ kx ky =
      Matrix.scalar (Fin 3) (((σ - mfun μ kx ky : ℝ)) : ℂ) - H μ κ ρ kx ky := by
    simp only [Hflat, Complex.ofReal_sub, map_sub]
    abel
  rw [h, ← Matrix.eval_charpoly, charpoly_H_eval, sub_add_cancel]

lemma sort3 (a b c : ℝ) (f : ℝ → ℂ[X]) :
    ∃ x y z : ℝ, x ≤ y ∧ y ≤ z ∧ f a * f b * f c = f x * f y * f z := by
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  · exact ⟨a, b, c, hab, hbc, by ring⟩
  · exact ⟨a, b, c, hab, hbc, by ring⟩
  · exact ⟨a, c, b, hac, hbc, by ring⟩
  · exact ⟨c, a, b, hac, hab, by ring⟩
  · exact ⟨b, a, c, hab, hac, by ring⟩
  · exact ⟨b, c, a, hbc, hac, by ring⟩
  · exact ⟨c, b, a, hbc, hab, by ring⟩
  · exact ⟨c, b, a, hbc, hab, by ring⟩

/-- Every Hermitian `3 × 3` complex matrix has a sorted real spectrum in the sense used here. -/
theorem exists_sorted_spectrum {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) :
    ∃ E₁ E₂ E₃ : ℝ, E₁ ≤ E₂ ∧ E₂ ≤ E₃ ∧
      A.charpoly = (X - C (E₁ : ℂ)) * (X - C (E₂ : ℂ)) * (X - C (E₃ : ℂ)) := by
  have h := hA.charpoly_eq
  rw [Fin.prod_univ_three] at h
  obtain ⟨x, y, z, h1, h2, hp⟩ :=
    sort3 (hA.eigenvalues 0) (hA.eigenvalues 1) (hA.eigenvalues 2) (fun r => X - C (r : ℂ))
  exact ⟨x, y, z, h1, h2, h.trans hp⟩

lemma factor_of_charpoly {A : Matrix (Fin 3) (Fin 3) ℂ} {f : ℝ → ℝ}
    (hev : ∀ σ : ℝ, A.charpoly.eval (σ : ℂ) = ((f σ : ℝ) : ℂ)) {a b c : ℝ}
    (h : A.charpoly = (X - C (a : ℂ)) * (X - C (b : ℂ)) * (X - C (c : ℂ))) (σ : ℝ) :
    f σ = (σ - a) * (σ - b) * (σ - c) := by
  have h1 := congrArg (Polynomial.eval (σ : ℂ)) h
  rw [hev] at h1
  simp only [eval_mul, eval_sub, eval_X, eval_C] at h1
  exact_mod_cast h1

/-! ## Root location for a monic cubic with sorted real roots -/

section Cubic

variable {r₁ r₂ r₃ x : ℝ}

lemma loc_nonneg (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (h : 0 ≤ (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ ≤ x ∧ (x ≤ r₂ ∨ r₃ ≤ x) := by
  constructor
  · by_contra hx
    push Not at hx
    have a : 0 < (x - r₁) * (x - r₂) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have : (x - r₁) * (x - r₂) * (x - r₃) < 0 := mul_neg_of_pos_of_neg a (by linarith)
    linarith
  · by_contra hx
    push Not at hx
    obtain ⟨h1, h2⟩ := hx
    have a : 0 < (x - r₁) * (x - r₂) := mul_pos (by linarith) (by linarith)
    have : (x - r₁) * (x - r₂) * (x - r₃) < 0 := mul_neg_of_pos_of_neg a (by linarith)
    linarith

lemma loc_nonpos (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (h : (x - r₁) * (x - r₂) * (x - r₃) ≤ 0) :
    x ≤ r₁ ∨ (r₂ ≤ x ∧ x ≤ r₃) := by
  by_contra hx
  push Not at hx
  obtain ⟨h1, h2⟩ := hx
  rcases le_or_gt r₂ x with h3 | h3
  · have h4 := h2 h3
    have a : 0 < (x - r₁) * (x - r₂) := mul_pos (by linarith) (by linarith)
    have : 0 < (x - r₁) * (x - r₂) * (x - r₃) := mul_pos a (by linarith)
    linarith
  · have a : (x - r₁) * (x - r₂) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have : 0 < (x - r₁) * (x - r₂) * (x - r₃) := mul_pos_of_neg_of_neg a (by linarith)
    linarith

lemma loc_pos (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (h : 0 < (x - r₁) * (x - r₂) * (x - r₃)) :
    r₁ < x ∧ (x < r₂ ∨ r₃ < x) := by
  constructor
  · by_contra hx
    push Not at hx
    have a : 0 ≤ (x - r₁) * (x - r₂) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have : (x - r₁) * (x - r₂) * (x - r₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a (by linarith)
    linarith
  · by_contra hx
    push Not at hx
    obtain ⟨h1, h2⟩ := hx
    rcases le_total x r₁ with h3 | h3
    · have a : 0 ≤ (x - r₁) * (x - r₂) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have : (x - r₁) * (x - r₂) * (x - r₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a (by linarith)
      linarith
    · have a : 0 ≤ (x - r₁) * (x - r₂) := mul_nonneg (by linarith) (by linarith)
      have : (x - r₁) * (x - r₂) * (x - r₃) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos a (by linarith)
      linarith

lemma loc_neg (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃) (h : (x - r₁) * (x - r₂) * (x - r₃) < 0) :
    x < r₁ ∨ (r₂ < x ∧ x < r₃) := by
  by_contra hx
  push Not at hx
  obtain ⟨h1, h2⟩ := hx
  rcases lt_or_ge r₂ x with h3 | h3
  · have h4 := h2 h3
    have a : 0 ≤ (x - r₁) * (x - r₂) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ (x - r₁) * (x - r₂) * (x - r₃) := mul_nonneg a (by linarith)
    linarith
  · have a : (x - r₁) * (x - r₂) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have : 0 ≤ (x - r₁) * (x - r₂) * (x - r₃) :=
      mul_nonneg_of_nonpos_of_nonpos a (by linarith)
    linarith

end Cubic

/-! ## The constant `c_κ` -/

lemma cκ_facts {κ : ℝ} (hκ : 1 < κ) : 1 / 2 < cκ κ ∧ (κ - 1) * (2 * cκ κ ^ 2 - cκ κ) = 1 := by
  have hk1 : 0 < κ - 1 := by linarith
  unfold cκ
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (1 + 8 / (κ - 1)) := ⟨_, rfl⟩
  rw [← ht]
  have h8 : 0 < 8 / (κ - 1) := by positivity
  have htsq : t ^ 2 = 1 + 8 / (κ - 1) := by rw [ht]; exact Real.sq_sqrt (by positivity)
  have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
  have ht1 : 1 < t := by nlinarith
  have h88 : (κ - 1) * (8 / (κ - 1)) = 8 := by field_simp
  refine ⟨by linarith, ?_⟩
  linear_combination ((κ - 1) / 8) * htsq + (1 / 8) * h88

/-! ## The core sign-test argument (replaces interlacing) -/

/-- Real core of Theorem `thm:three`(a): for sorted roots `r₁ ≤ r₂ ≤ r₃` of the shifted cubic
`F`, under the paper's hypotheses and the lattice inequality of Lemma `lem:3lattice`. -/
theorem gap_core {μ κ ρ m Q r₁ r₂ r₃ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ * ((κ + 3) * μ ^ 2 + cκ κ) ≤ 2 * μ)
    (hm : 0 ≤ m) (hQ : 0 ≤ Q) (hlat : m * (2 * μ - m) ≤ μ ^ 2 * Q) (hm0 : m = 0 → Q = 0)
    (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₁ ≤ -ρ ∧ 0 ≤ r₂ ∧ r₂ ≤ 2 * m ∧ ρ ≤ r₂ - r₁ ∧ ρ ≤ r₃ - r₂ ∧
      (0 < m → ρ < r₂ - r₁ ∧ ρ < r₃ - r₂) := by
  obtain ⟨hc, hcq⟩ := cκ_facts hκ
  have hk1 : 0 < κ - 1 := by linarith
  have hFm : Fcub m Q ρ κ (-ρ) = ρ * (Q + 2 * (κ - 1) * m ^ 2 + (κ - 1) * m * ρ) := by
    unfold Fcub; ring
  have hF0 : Fcub m Q ρ κ 0 = 2 * m * ρ ^ 2 := by unfold Fcub; ring
  have hF2m : Fcub m Q ρ κ (2 * m) = -(2 * m * Q) := by unfold Fcub; ring
  have hFr : Fcub m Q ρ κ (ρ + 2 * m) =
      (κ + 3) * m * ρ ^ 2 + 2 * (κ + 1) * m ^ 2 * ρ - (ρ + 2 * m) * Q := by
    unfold Fcub; ring
  -- s₁ ≤ -ρ
  have h1 : r₁ ≤ -ρ := by
    have : 0 ≤ Fcub m Q ρ κ (-ρ) := by
      rw [hFm]
      apply mul_nonneg hρ.le
      have := mul_nonneg hk1.le (sq_nonneg m)
      have := mul_nonneg (mul_nonneg hk1.le hm) hρ.le
      linarith
    rw [hF] at this
    exact (loc_nonneg h12 h23 this).1
  -- s₂ ≤ 2m ≤ s₃
  have h2m : r₂ ≤ 2 * m ∧ 2 * m ≤ r₃ := by
    have : Fcub m Q ρ κ (2 * m) ≤ 0 := by
      rw [hF2m]
      have := mul_nonneg hm hQ
      linarith
    rw [hF] at this
    rcases loc_nonpos h12 h23 this with h | h
    · exfalso; linarith
    · exact h
  by_cases hreg : (κ + 3) * m * ρ ≤ Q
  · -- region I
    have hr3 : ρ + 2 * m ≤ r₃ := by
      have : Fcub m Q ρ κ (ρ + 2 * m) ≤ 0 := by
        rw [hFr]
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ ρ + 2 * m)
          (by linarith : 0 ≤ Q - (κ + 3) * m * ρ)
        have := mul_nonneg (sq_nonneg m) hρ.le
        nlinarith
      rw [hF] at this
      rcases loc_nonpos h12 h23 this with h | h
      · exfalso; linarith
      · exact h.2
    have h20 : 0 ≤ r₂ := by
      have : 0 ≤ Fcub m Q ρ κ 0 := by rw [hF0]; positivity
      rw [hF] at this
      rcases (loc_nonneg h12 h23 this).2 with h | h
      · exact h
      · exfalso; linarith
    refine ⟨h1, h20, h2m.1, by linarith, by linarith, fun hm' => ?_⟩
    have h20' : 0 < r₂ := by
      have : 0 < Fcub m Q ρ κ 0 := by rw [hF0]; positivity
      rw [hF] at this
      rcases (loc_pos h12 h23 this).2 with h | h
      · exact h
      · exfalso; linarith
    have hQ' : 0 < Q := by
      have : 0 < (κ + 3) * m * ρ := by
        have : 0 < κ + 3 := by linarith
        positivity
      linarith
    have h2m' : r₂ < 2 * m := by
      have : Fcub m Q ρ κ (2 * m) < 0 := by
        rw [hF2m]
        have := mul_pos hm' hQ'
        linarith
      rw [hF] at this
      rcases loc_neg h12 h23 this with h | h
      · exfalso; linarith
      · exact h.1
    constructor <;> linarith
  · -- region II
    push Not at hreg
    have hmpos : 0 < m := by
      rcases hm.lt_or_eq with h | h
      · exact h
      · exfalso
        have hQ0 := hm0 h.symm
        rw [← h] at hreg
        linarith
    have hmc : cκ κ * ρ < m := by
      have h3 : m * (2 * μ - m) < m * (μ ^ 2 * (κ + 3) * ρ) := by
        have := mul_lt_mul_of_pos_left hreg (by positivity : 0 < μ ^ 2)
        nlinarith
      have h4 : 2 * μ - m < μ ^ 2 * (κ + 3) * ρ := lt_of_mul_lt_mul_left h3 hmpos.le
      nlinarith
    obtain ⟨a, ha_def⟩ : ∃ a, a = ρ ^ 2 / ((κ - 1) * m) := ⟨_, rfl⟩
    have hkm : 0 < (κ - 1) * m := mul_pos hk1 hmpos
    have ha : a * ((κ - 1) * m) = ρ ^ 2 := by rw [ha_def]; exact div_mul_cancel₀ _ hkm.ne'
    have ha0 : 0 < a := by rw [ha_def]; positivity
    have hkey : (κ - 1) * m * (2 * m - ρ) - ρ ^ 2 =
        (κ - 1) * (m - cκ κ * ρ) * (2 * m + 2 * cκ κ * ρ - ρ) := by
      linear_combination ρ ^ 2 * hcq
    have hpos : 0 < (κ - 1) * (m - cκ κ * ρ) * (2 * m + 2 * cκ κ * ρ - ρ) := by
      apply mul_pos (mul_pos hk1 (by linarith))
      have := mul_lt_mul_of_pos_right hc hρ
      linarith
    have hagap : a < 2 * m - ρ := by
      have e : (2 * m - ρ - a) * ((κ - 1) * m) = (κ - 1) * m * (2 * m - ρ) - ρ ^ 2 := by
        linear_combination -ha
      have : 0 < (2 * m - ρ - a) * ((κ - 1) * m) := by rw [e, hkey]; exact hpos
      nlinarith
    have hFa : Fcub m Q ρ κ a ≤ 0 := by
      have e : Fcub m Q ρ κ a = a ^ 2 * (a - 2 * m) - a * Q := by
        unfold Fcub; linear_combination (a - 2 * m) * ha
      rw [e]
      have := mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ 2 * m - a)
      have := mul_nonneg ha0.le hQ
      nlinarith
    have hr2a : r₂ ≤ a := by
      rw [hF] at hFa
      rcases loc_nonpos h12 h23 hFa with h | h
      · exfalso; linarith
      · exact h.1
    have h20' : 0 < r₂ := by
      have : 0 < Fcub m Q ρ κ 0 := by rw [hF0]; positivity
      rw [hF] at this
      rcases (loc_pos h12 h23 this).2 with h | h
      · exact h
      · exfalso; linarith
    exact ⟨h1, h20'.le, h2m.1, by linarith, by linarith, fun _ => ⟨by linarith, by linarith⟩⟩

/-- At `m = 0` (hence `Q = 0`) the sorted roots are exactly `-ρ, 0, ρ`. -/
theorem core_zero {κ ρ r₁ r₂ r₃ : ℝ} (hρ : 0 < ρ) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub 0 0 ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃))
    (h1 : r₁ ≤ -ρ) (h20 : 0 ≤ r₂) (h2m : r₂ ≤ 2 * 0) :
    r₁ = -ρ ∧ r₂ = 0 ∧ r₃ = ρ := by
  have hr2 : r₂ = 0 := by linarith
  subst hr2
  have hp := hF ρ
  have hm := hF (-ρ)
  unfold Fcub at hp hm
  have hp' : (ρ - r₁) * ρ * (ρ - r₃) = 0 := by linear_combination -hp
  have hm' : (-ρ - r₁) * (-ρ) * (-ρ - r₃) = 0 := by linear_combination -hm
  refine ⟨?_, rfl, ?_⟩
  · rcases mul_eq_zero.mp hm' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · linarith
      · exfalso; linarith
    · exfalso; linarith
  · rcases mul_eq_zero.mp hp' with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exfalso; linarith
      · exfalso; linarith
    · linarith

/-! ## Facts about `m` and `|q|²` at a lattice momentum -/

lemma mfun_eq (μ kx ky : ℝ) :
    mfun μ kx ky = μ * ((1 - Real.cos kx) + (1 - Real.cos ky)) := by
  unfold mfun; ring

lemma mfun_nonneg {μ : ℝ} (hμ : 0 < μ) (kx ky : ℝ) : 0 ≤ mfun μ kx ky := by
  rw [mfun_eq]
  have := Real.cos_le_one kx
  have := Real.cos_le_one ky
  apply mul_nonneg hμ.le
  linarith

lemma Qfun_nonneg (kx ky : ℝ) : 0 ≤ Qfun kx ky := by
  unfold Qfun; positivity

/-- Lemma `lem:3lattice` (main.tex lines 748 to 753), multiplied by `μ²`. -/
lemma lattice (μ kx ky : ℝ) :
    mfun μ kx ky * (2 * μ - mfun μ kx ky) ≤ μ ^ 2 * Qfun kx ky := by
  have hα : 0 ≤ 1 - Real.cos kx := by linarith [Real.cos_le_one kx]
  have hβ : 0 ≤ 1 - Real.cos ky := by linarith [Real.cos_le_one ky]
  have := mul_nonneg (mul_nonneg (sq_nonneg μ) hα) hβ
  rw [mfun_eq]
  unfold Qfun
  rw [Real.sin_sq, Real.sin_sq]
  nlinarith

lemma mfun_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) (kx ky : ℝ) :
    mfun μ kx ky = 0 ↔ (Real.cos kx = 1 ∧ Real.cos ky = 1) := by
  have h1 := Real.cos_le_one kx
  have h2 := Real.cos_le_one ky
  rw [mfun_eq]
  constructor
  · intro h
    have h' : (1 - Real.cos kx) + (1 - Real.cos ky) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h hμ.ne'
      · exact h
    constructor <;> linarith
  · rintro ⟨h3, h4⟩
    rw [h3, h4]; ring

lemma Qfun_of_mfun_zero {μ : ℝ} (hμ : 0 < μ) {kx ky : ℝ} (h : mfun μ kx ky = 0) :
    Qfun kx ky = 0 := by
  obtain ⟨h1, h2⟩ := (mfun_eq_zero_iff hμ kx ky).mp h
  unfold Qfun
  rw [Real.sin_sq, Real.sin_sq, h1, h2]; ring

lemma ρ_bound {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    ρ * ((κ + 3) * μ ^ 2 + cκ κ) ≤ 2 * μ := by
  have hc := (cκ_facts hκ).1
  have hpos : 0 < (κ + 3) * μ ^ 2 + cκ κ := by
    have : 0 < (κ + 3) * μ ^ 2 := by
      have : 0 < κ + 3 := by linarith
      positivity
    linarith
  unfold ρ₁ at hρ1
  exact (le_div_iff₀ hpos).mp hρ1

/-- The sorted spectrum of `H(k)`, shifted by `m`, consists of the sorted roots of `F`. -/
lemma shifted_factor {μ κ ρ kx ky E₁ E₂ E₃ : ℝ}
    (h : (H μ κ ρ kx ky).charpoly = (X - C (E₁ : ℂ)) * (X - C (E₂ : ℂ)) * (X - C (E₃ : ℂ)))
    (σ : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ =
      (σ - (E₁ + mfun μ kx ky)) * (σ - (E₂ + mfun μ kx ky)) * (σ - (E₃ + mfun μ kx ky)) := by
  have := factor_of_charpoly (f := fun E => Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E + mfun μ kx ky))
    (fun E => charpoly_H_eval μ κ ρ kx ky E) h (σ - mfun μ kx ky)
  simp only [sub_add_cancel] at this
  rw [this]; ring

/-! ## Main theorem 1: the gap of the middle band (Theorem `thm:three`(a)) -/

/-- **Theorem `thm:three`(a), gap part** (main.tex line 363, proof lines 783 to 787).
For `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁` and every `k`, if `E₁ ≤ E₂ ≤ E₃` is the spectrum of `H(k)`
(the charpoly factors as `(X - E₁)(X - E₂)(X - E₃)`), then both gaps of the middle band are at
least `ρ`, and both are strictly larger than `ρ` unless `cos kx = cos ky = 1`, i.e. unless
`k = 0` on the torus.  Also `E₂ ≥ -m(k)` (Lemma `lem:3interl`(1), lower half, obtained here by a
sign test).
Covers: "isolated, its gap is `D = ρ` ..., attained at `k = 0` and nowhere else" (for the
equality at `k = 0` see `spectrum_at_zero` and `gap_isLeast`).
Does not cover: the Chern number `|C| = 1`, the width statement `|W(ρ) - W₀| ≤ 2ρ`,
`W₀ ≥ 4(κ+1)μ`. -/
theorem middle_gap {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (kx ky : ℝ) {E₁ E₂ E₃ : ℝ} (h12 : E₁ ≤ E₂) (h23 : E₂ ≤ E₃)
    (h : (H μ κ ρ kx ky).charpoly = (X - C (E₁ : ℂ)) * (X - C (E₂ : ℂ)) * (X - C (E₃ : ℂ))) :
    ρ ≤ E₂ - E₁ ∧ ρ ≤ E₃ - E₂ ∧ -mfun μ kx ky ≤ E₂ ∧
      (¬ (Real.cos kx = 1 ∧ Real.cos ky = 1) → ρ < E₂ - E₁ ∧ ρ < E₃ - E₂) := by
  have hc := gap_core hμ hκ hρ (ρ_bound hμ hκ hρ1) (mfun_nonneg hμ kx ky) (Qfun_nonneg kx ky)
    (lattice μ kx ky) (Qfun_of_mfun_zero hμ) (by linarith) (by linarith) (shifted_factor h)
  obtain ⟨-, h20, -, hg1, hg2, hstrict⟩ := hc
  refine ⟨by linarith, by linarith, by linarith, fun hk => ?_⟩
  have hm : 0 < mfun μ kx ky := by
    rcases (mfun_nonneg hμ kx ky).lt_or_eq with h' | h'
    · exact h'
    · exact absurd ((mfun_eq_zero_iff hμ kx ky).mp h'.symm) hk
  obtain ⟨a1, a2⟩ := hstrict hm
  constructor <;> linarith

/-- **Theorem `thm:three`(a), the point `k = 0`** (main.tex line 784): where
`cos kx = cos ky = 1`, the spectrum of `H(k)` is exactly `(-ρ, 0, ρ)`, so both gaps equal `ρ`.
Holds for every `ρ > 0` (no `ρ ≤ ρ₁` needed). -/
theorem spectrum_at_zero {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    {kx ky : ℝ} (hk : Real.cos kx = 1 ∧ Real.cos ky = 1) {E₁ E₂ E₃ : ℝ}
    (h12 : E₁ ≤ E₂) (h23 : E₂ ≤ E₃)
    (h : (H μ κ ρ kx ky).charpoly = (X - C (E₁ : ℂ)) * (X - C (E₂ : ℂ)) * (X - C (E₃ : ℂ))) :
    E₁ = -ρ ∧ E₂ = 0 ∧ E₃ = ρ := by
  have hm : mfun μ kx ky = 0 := (mfun_eq_zero_iff hμ kx ky).mpr hk
  have hQ : Qfun kx ky = 0 := Qfun_of_mfun_zero hμ hm
  have hF := shifted_factor h
  rw [hm, hQ] at hF
  simp only [add_zero] at hF
  have hFm : ∀ σ, Fcub 0 0 ρ κ σ = σ * (σ - ρ) * (σ + ρ) := fun σ => by unfold Fcub; ring
  have hroot : ∀ E, (E = E₁ ∨ E = E₂ ∨ E = E₃) → E = 0 ∨ E = ρ ∨ E = -ρ := by
    intro E hE
    have h0 : E * (E - ρ) * (E + ρ) = 0 := by
      rw [← hFm, hF]
      rcases hE with rfl | rfl | rfl <;> ring
    rcases mul_eq_zero.mp h0 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · left; exact h
      · right; left; linarith
    · right; right; linarith
  have hρ3 : 0 < ρ ^ 3 := by positivity
  have hv1 : 0 < Fcub 0 0 ρ κ (-ρ / 2) := by rw [hFm]; nlinarith
  have hv2 : Fcub 0 0 ρ κ (ρ / 2) < 0 := by rw [hFm]; nlinarith
  rw [hF] at hv1 hv2
  obtain ⟨a1, a2⟩ := loc_pos h12 h23 hv1
  have b3 : ρ / 2 < E₃ ∧ E₂ < ρ / 2 := by
    rcases loc_neg h12 h23 hv2 with h | h
    · exfalso; linarith
    · exact ⟨h.2, h.1⟩
  have b2 : -ρ / 2 < E₂ := by
    rcases a2 with h | h
    · exact h
    · exfalso; linarith
  rcases hroot E₁ (Or.inl rfl) with e | e | e <;>
    rcases hroot E₂ (Or.inr (Or.inl rfl)) with f | f | f <;>
    rcases hroot E₃ (Or.inr (Or.inr rfl)) with g | g | g <;>
    first
    | exact ⟨e, f, g⟩
    | (exfalso; linarith)

/-- **The gap is exactly `ρ`** (Theorem `thm:three`(a), main.tex line 363: "its gap is `D = ρ`
exactly").  `D` is read as the minimum over `k` of the smaller direct gap of the middle band;
the set below is the set of these smaller gaps over all `k ∈ ℝ²` and all sorted spectra. -/
theorem gap_isLeast {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    IsLeast {g : ℝ | ∃ kx ky E₁ E₂ E₃ : ℝ, E₁ ≤ E₂ ∧ E₂ ≤ E₃ ∧
      (H μ κ ρ kx ky).charpoly = (X - C (E₁ : ℂ)) * (X - C (E₂ : ℂ)) * (X - C (E₃ : ℂ)) ∧
      g = min (E₂ - E₁) (E₃ - E₂)} ρ := by
  constructor
  · obtain ⟨E₁, E₂, E₃, h12, h23, h⟩ := exists_sorted_spectrum (H_isHermitian μ κ ρ 0 0)
    obtain ⟨e1, e2, e3⟩ := spectrum_at_zero hμ hκ hρ (kx := 0) (ky := 0)
      ⟨Real.cos_zero, Real.cos_zero⟩ h12 h23 h
    refine ⟨0, 0, E₁, E₂, E₃, h12, h23, h, ?_⟩
    rw [e1, e2, e3]; simp
  · rintro g ⟨kx, ky, E₁, E₂, E₃, h12, h23, h, rfl⟩
    obtain ⟨g1, g2, -⟩ := middle_gap hμ hκ hρ hρ1 kx ky h12 h23 h
    exact le_min g1 g2

/-! ## Main theorem 2: elementary bounds (Lemma `appT:lem:elem`) -/

lemma one_sub_cos_lower (x : ℝ) : x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - Real.cos x := by
  have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (x / 2)
    have h2 := Real.sin_sq_add_cos_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at h1
    linarith
  rcases le_or_gt 12 (x ^ 2) with hx | hx
  · have : x ^ 2 / 2 - x ^ 4 / 24 ≤ 0 := by nlinarith [sq_nonneg x]
    have := Real.cos_le_one x
    linarith
  · obtain ⟨y, hy⟩ : ∃ y, y = |x| / 2 := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hy2 : y ^ 2 = x ^ 2 / 4 := by rw [hy, div_pow, sq_abs]; ring
    have hy4 : y ^ 4 = x ^ 4 / 16 := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2]; ring
    have hs : Real.sin (x / 2) ^ 2 = Real.sin y ^ 2 := by
      rw [hy]
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, neg_div, Real.sin_neg, neg_sq]
    have hsin := Real.sin_ge_sub_cube hy0
    have hpos : 0 ≤ y - y ^ 3 / 6 := by
      have : y ^ 3 = y * y ^ 2 := by ring
      rw [this, hy2]
      nlinarith
    have hsq := mul_self_le_mul_self hpos hsin
    have e : (y - y ^ 3 / 6) * (y - y ^ 3 / 6) = y ^ 2 - y ^ 4 / 3 + y ^ 6 / 36 := by ring
    have h6 : 0 ≤ y ^ 6 := by positivity
    have : Real.sin y * Real.sin y = Real.sin y ^ 2 := by ring
    nlinarith

lemma one_sub_cos_upper (x : ℝ) : 1 - Real.cos x ≤ x ^ 2 / 2 := by
  have := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

lemma sin_sq_lower (x : ℝ) : x ^ 2 - x ^ 4 / 3 ≤ Real.sin x ^ 2 := by
  have h := one_sub_cos_lower (2 * x)
  have h1 := Real.cos_sq x
  have h2 := Real.sin_sq_add_cos_sq x
  have e : (2 * x) ^ 2 / 2 - (2 * x) ^ 4 / 24 = 2 * x ^ 2 - 2 * x ^ 4 / 3 := by ring
  linarith

/-- **Lemma `appT:lem:elem` (B1)** (app_three_band.tex line 38):
`(μλ²/2)(1 - λ²/12) ≤ m ≤ μλ²/2` with `λ² = kx² + ky²`.  Proved for all real `k`
(the paper states it for `λ ≤ 1`; the proof given there works for all `k`). -/
theorem elem_B1 {μ : ℝ} (hμ : 0 < μ) (kx ky : ℝ) :
    μ * (kx ^ 2 + ky ^ 2) / 2 * (1 - (kx ^ 2 + ky ^ 2) / 12) ≤ mfun μ kx ky ∧
      mfun μ kx ky ≤ μ * (kx ^ 2 + ky ^ 2) / 2 := by
  have l1 := one_sub_cos_lower kx
  have l2 := one_sub_cos_lower ky
  have u1 := one_sub_cos_upper kx
  have u2 := one_sub_cos_upper ky
  have hsum : (kx ^ 2 + ky ^ 2) / 2 - (kx ^ 2 + ky ^ 2) ^ 2 / 24 ≤
      (1 - Real.cos kx) + (1 - Real.cos ky) := by
    nlinarith [mul_nonneg (sq_nonneg kx) (sq_nonneg ky)]
  have hsum' : (1 - Real.cos kx) + (1 - Real.cos ky) ≤ (kx ^ 2 + ky ^ 2) / 2 := by linarith
  rw [mfun_eq]
  constructor
  · have := mul_le_mul_of_nonneg_left hsum hμ.le
    nlinarith
  · have := mul_le_mul_of_nonneg_left hsum' hμ.le
    nlinarith

/-- **Lemma `appT:lem:elem` (B2)** (app_three_band.tex line 39):
`λ²(1 - λ²/3) ≤ |q|² ≤ λ²` for all `k`, and `|q|² ≥ 2λ²/3` when `λ ≤ 1`. -/
theorem elem_B2 (kx ky : ℝ) :
    (kx ^ 2 + ky ^ 2) * (1 - (kx ^ 2 + ky ^ 2) / 3) ≤ Qfun kx ky ∧
      Qfun kx ky ≤ kx ^ 2 + ky ^ 2 ∧
      (kx ^ 2 + ky ^ 2 ≤ 1 → 2 * (kx ^ 2 + ky ^ 2) / 3 ≤ Qfun kx ky) := by
  have l1 := sin_sq_lower kx
  have l2 := sin_sq_lower ky
  have u1 := Real.sin_sq_le_sq (x := kx)
  have u2 := Real.sin_sq_le_sq (x := ky)
  have hlow : (kx ^ 2 + ky ^ 2) * (1 - (kx ^ 2 + ky ^ 2) / 3) ≤ Qfun kx ky := by
    unfold Qfun
    nlinarith [mul_nonneg (sq_nonneg kx) (sq_nonneg ky)]
  refine ⟨hlow, by unfold Qfun; linarith, fun hl => ?_⟩
  have : 0 ≤ kx ^ 2 + ky ^ 2 := by positivity
  nlinarith

/-- **Lemma `appT:lem:elem` (B3)** (app_three_band.tex line 40): with
`γ = (cos kx + cos ky)/2`, `χ = (cos kx - cos ky)/2`: `1 - λ²/4 ≤ γ ≤ 1` and `|χ| ≤ λ²/4`,
for all `k`. -/
theorem elem_B3 (kx ky : ℝ) :
    1 - (kx ^ 2 + ky ^ 2) / 4 ≤ (Real.cos kx + Real.cos ky) / 2 ∧
      (Real.cos kx + Real.cos ky) / 2 ≤ 1 ∧
      |(Real.cos kx - Real.cos ky) / 2| ≤ (kx ^ 2 + ky ^ 2) / 4 := by
  have u1 := one_sub_cos_upper kx
  have u2 := one_sub_cos_upper ky
  have c1 := Real.cos_le_one kx
  have c2 := Real.cos_le_one ky
  have s1 := sq_nonneg kx
  have s2 := sq_nonneg ky
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma `appT:lem:elem` (B4), algebraic part** (app_three_band.tex line 41): for `λ ≤ 1`,
`|conj q · χ + q · γ| ≤ |q|(|χ| + γ) ≤ 5λ/4`.  The left side equals `∂_z̄ |q|²`
(see `dzb_normSq`). -/
theorem elem_B4 (kx ky : ℝ) (hl : kx ^ 2 + ky ^ 2 ≤ 1) :
    ‖(starRingEnd ℂ) (qfun kx ky) * (((Real.cos kx - Real.cos ky) / 2 : ℝ) : ℂ) +
        qfun kx ky * (((Real.cos kx + Real.cos ky) / 2 : ℝ) : ℂ)‖ ≤
      ‖qfun kx ky‖ * (|(Real.cos kx - Real.cos ky) / 2| + (Real.cos kx + Real.cos ky) / 2) ∧
    ‖qfun kx ky‖ * (|(Real.cos kx - Real.cos ky) / 2| + (Real.cos kx + Real.cos ky) / 2) ≤
      5 / 4 * Real.sqrt (kx ^ 2 + ky ^ 2) := by
  obtain ⟨g1, g2, hχ⟩ := elem_B3 kx ky
  have hγ0 : 0 ≤ (Real.cos kx + Real.cos ky) / 2 := by linarith
  have hq2 : ‖qfun kx ky‖ ^ 2 = Qfun kx ky := by
    rw [Complex.sq_norm, qfun, Complex.normSq_add_mul_I]; rfl
  have hl0 : 0 ≤ kx ^ 2 + ky ^ 2 := by positivity
  have hlsq := Real.sq_sqrt hl0
  have hln := Real.sqrt_nonneg (kx ^ 2 + ky ^ 2)
  have hqle : ‖qfun kx ky‖ ≤ Real.sqrt (kx ^ 2 + ky ^ 2) := by
    have hQ := (elem_B2 kx ky).2.1
    rw [← Real.sqrt_sq (norm_nonneg (qfun kx ky))]
    exact Real.sqrt_le_sqrt (by rw [hq2]; exact hQ)
  constructor
  · refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hγ0]
    ring
  · have hsum : |(Real.cos kx - Real.cos ky) / 2| + (Real.cos kx + Real.cos ky) / 2 ≤
        (kx ^ 2 + ky ^ 2) / 4 + 1 := by linarith
    have hs0 : 0 ≤ |(Real.cos kx - Real.cos ky) / 2| + (Real.cos kx + Real.cos ky) / 2 := by
      have := abs_nonneg ((Real.cos kx - Real.cos ky) / 2); linarith
    calc ‖qfun kx ky‖ * (|(Real.cos kx - Real.cos ky) / 2| + (Real.cos kx + Real.cos ky) / 2)
        ≤ Real.sqrt (kx ^ 2 + ky ^ 2) * ((kx ^ 2 + ky ^ 2) / 4 + 1) :=
          mul_le_mul hqle hsum hs0 hln
      _ ≤ 5 / 4 * Real.sqrt (kx ^ 2 + ky ^ 2) := by nlinarith

/-! ### The `∂_z̄` identities of Lemma `appT:lem:elem` -/

/-- `∂_z̄ f = (∂_x f + i ∂_y f)/2` for `f : ℝ → ℝ → ℂ`, via one-variable derivatives. -/
noncomputable def dzb (f : ℝ → ℝ → ℂ) (kx ky : ℝ) : ℂ :=
  (deriv (fun t => f t ky) kx + I * deriv (fun t => f kx t) ky) / 2

/-- **Lemma `appT:lem:elem`, `∂_z̄ m = μ q / 2`** (app_three_band.tex line 34). -/
theorem dzb_m (μ kx ky : ℝ) :
    dzb (fun x y => (mfun μ x y : ℂ)) kx ky = (μ : ℂ) * qfun kx ky / 2 := by
  have hx : HasDerivAt (fun t => mfun μ t ky) (μ * Real.sin kx) kx := by
    have := ((Real.hasDerivAt_cos kx).const_sub (2 : ℝ)).sub_const (Real.cos ky)
    have := this.const_mul μ
    unfold mfun
    convert this using 1; ring
  have hy : HasDerivAt (fun t => mfun μ kx t) (μ * Real.sin ky) ky := by
    have := ((Real.hasDerivAt_cos ky).const_sub (2 - Real.cos kx))
    have := this.const_mul μ
    unfold mfun
    convert this using 1; ring
  unfold dzb
  rw [hx.ofReal_comp.deriv, hy.ofReal_comp.deriv, qfun]
  push_cast
  ring

/-- **Lemma `appT:lem:elem`, `∂_z̄ q = χ`** (app_three_band.tex line 34). -/
theorem dzb_q (kx ky : ℝ) :
    dzb (fun x y => qfun x y) kx ky = (((Real.cos kx - Real.cos ky) / 2 : ℝ) : ℂ) := by
  have hx : HasDerivAt (fun t => qfun t ky) (Real.cos kx : ℂ) kx := by
    unfold qfun
    exact (Real.hasDerivAt_sin kx).ofReal_comp.add_const _
  have hy : HasDerivAt (fun t => qfun kx t) ((Real.cos ky : ℂ) * I) ky := by
    unfold qfun
    exact ((Real.hasDerivAt_sin ky).ofReal_comp.mul_const I).const_add _
  unfold dzb
  rw [hx.deriv, hy.deriv]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Lemma `appT:lem:elem`, `∂_z̄ q̄ = γ`** (app_three_band.tex line 34). -/
theorem dzb_qbar (kx ky : ℝ) :
    dzb (fun x y => (starRingEnd ℂ) (qfun x y)) kx ky =
      (((Real.cos kx + Real.cos ky) / 2 : ℝ) : ℂ) := by
  have e : ∀ x y, (starRingEnd ℂ) (qfun x y) = (Real.sin x : ℂ) - (Real.sin y : ℂ) * I := by
    intro x y
    simp only [qfun, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [e]
  have hx : HasDerivAt (fun t => (Real.sin t : ℂ) - (Real.sin ky : ℂ) * I) (Real.cos kx : ℂ) kx :=
    (Real.hasDerivAt_sin kx).ofReal_comp.sub_const _
  have hy : HasDerivAt (fun t => (Real.sin kx : ℂ) - (Real.sin t : ℂ) * I)
      (-((Real.cos ky : ℂ) * I)) ky :=
    ((Real.hasDerivAt_sin ky).ofReal_comp.mul_const I).const_sub _
  unfold dzb
  rw [hx.deriv, hy.deriv]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- **Lemma `appT:lem:elem`, `∂_z̄ |q|² = q̄ χ + q γ`** (app_three_band.tex line 34). -/
theorem dzb_normSq (kx ky : ℝ) :
    dzb (fun x y => (Qfun x y : ℂ)) kx ky =
      (starRingEnd ℂ) (qfun kx ky) * (((Real.cos kx - Real.cos ky) / 2 : ℝ) : ℂ) +
        qfun kx ky * (((Real.cos kx + Real.cos ky) / 2 : ℝ) : ℂ) := by
  have hx : HasDerivAt (fun t => Qfun t ky) (2 * Real.sin kx * Real.cos kx) kx := by
    unfold Qfun
    have := ((Real.hasDerivAt_sin kx).pow 2).add_const (Real.sin ky ^ 2)
    convert this using 1; push_cast; ring
  have hy : HasDerivAt (fun t => Qfun kx t) (2 * Real.sin ky * Real.cos ky) ky := by
    unfold Qfun
    have := ((Real.hasDerivAt_sin ky).pow 2).const_add (Real.sin kx ^ 2)
    convert this using 1; push_cast; ring
  unfold dzb
  rw [hx.ofReal_comp.deriv, hy.ofReal_comp.deriv]
  simp only [qfun, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  first
  | (ring_nf; simp only [Complex.I_sq]; ring)
  | (apply Complex.ext <;> simp <;> ring)

/-! ## Main theorem 3: the flat band (Proposition `appT:prop:flat`) -/

lemma flat_factor {μ κ ρ kx ky s₁ s₂ s₃ : ℝ}
    (h : (Hflat μ κ ρ kx ky).charpoly = (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ)) * (X - C (s₃ : ℂ)))
    (σ : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ = (σ - s₁) * (σ - s₂) * (σ - s₃) :=
  factor_of_charpoly (f := fun σ => Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ)
    (fun σ => charpoly_Hflat_eval μ κ ρ kx ky σ) h σ

/-- `D₀ ≥ (κ-1) m ρ` for `ρ ≤ ρ₁` (proof of Proposition `appT:prop:flat`(1),
app_three_band.tex line 70). -/
lemma D0_bound {μ κ ρ m Q : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ * ((κ + 3) * μ ^ 2 + cκ κ) ≤ 2 * μ) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hlat : m * (2 * μ - m) ≤ μ ^ 2 * Q) :
    (κ - 1) * m * ρ ≤ Q + 2 * (κ - 1) * m ^ 2 := by
  have hc := (cκ_facts hκ).1
  have hk1 : 0 < κ - 1 := by linarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hρμ : 0 ≤ ρ * μ ^ 2 := by positivity
  have hρ4 : ρ ≤ 4 * μ := by
    have : 0 ≤ ρ * ((κ + 3) * μ ^ 2) := by
      have : 0 < κ + 3 := by linarith
      positivity
    have := mul_lt_mul_of_pos_left hc hρ
    nlinarith
  have hT : (κ - 1) * ρ * μ ^ 2 ≤ 2 * μ := by
    have := mul_nonneg hρ.le (by linarith : (0 : ℝ) ≤ cκ κ)
    nlinarith
  rcases le_or_gt m (2 * μ) with hm2 | hm2
  · have hid : 2 * μ * ((2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m) - (κ - 1) * ρ * μ ^ 2) =
        (2 * μ - m) * (2 * μ - (κ - 1) * ρ * μ ^ 2) +
          m * ((κ - 1) * μ ^ 2 * (4 * μ - ρ)) := by ring
    have h0 : 0 ≤ 2 * μ * ((2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m) - (κ - 1) * ρ * μ ^ 2) := by
      rw [hid]
      apply add_nonneg
      · exact mul_nonneg (by linarith) (by linarith)
      · apply mul_nonneg hm
        apply mul_nonneg (mul_nonneg hk1.le hμ2.le)
        linarith
    have hg : (κ - 1) * ρ * μ ^ 2 ≤ 2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m := by
      have := (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * μ)).mp h0
      linarith
    have h3 := mul_le_mul_of_nonneg_left hg hm
    have : μ ^ 2 * ((κ - 1) * m * ρ) ≤ μ ^ 2 * (Q + 2 * (κ - 1) * m ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hμ2
  · have := mul_nonneg (mul_nonneg hk1.le hm) (by linarith : (0 : ℝ) ≤ 2 * m - ρ)
    nlinarith

/-- **Proposition `appT:prop:flat`(1)** (app_three_band.tex line 58). For `0 < ρ ≤ ρ₁` and every
`k`, if `s₁ ≤ s₂ ≤ s₃` is the spectrum of `H' = H + m·1`, then `s₁ ≤ -ρ`, `0 ≤ s₂ ≤ ρ`,
`s₃ ≥ ρ`, and at `k = 0` (`cos kx = cos ky = 1`) `(s₁, s₂, s₃) = (-ρ, 0, ρ)`.
Covers item (1) completely.  Consequently `min s₂ = 0`, `max s₁ = -ρ`, `min s₃ = ρ`
(the first part of item (4)). -/
theorem flat_location {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (kx ky : ℝ) {s₁ s₂ s₃ : ℝ} (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (h : (Hflat μ κ ρ kx ky).charpoly = (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ)) * (X - C (s₃ : ℂ))) :
    s₁ ≤ -ρ ∧ 0 ≤ s₂ ∧ s₂ ≤ ρ ∧ ρ ≤ s₃ ∧
      (Real.cos kx = 1 ∧ Real.cos ky = 1 → s₁ = -ρ ∧ s₂ = 0 ∧ s₃ = ρ) := by
  have hρb := ρ_bound hμ hκ hρ1
  have hF := flat_factor h
  obtain ⟨h1, h20, h2m, -, -, -⟩ := gap_core hμ hκ hρ hρb (mfun_nonneg hμ kx ky)
    (Qfun_nonneg kx ky) (lattice μ kx ky) (Qfun_of_mfun_zero hμ) h12 h23 hF
  have hD := D0_bound hμ hκ hρ hρb (mfun_nonneg hμ kx ky) (Qfun_nonneg kx ky) (lattice μ kx ky)
  have hFr : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ ≤ 0 := by
    have e : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ =
        ρ * ((κ - 1) * mfun μ kx ky * ρ - (Qfun kx ky + 2 * (κ - 1) * mfun μ kx ky ^ 2)) := by
      unfold Fcub; ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith)
  rw [hF] at hFr
  have hloc : s₂ ≤ ρ ∧ ρ ≤ s₃ := by
    rcases loc_nonpos h12 h23 hFr with h' | h'
    · exfalso; linarith
    · exact h'
  refine ⟨h1, h20, hloc.1, hloc.2, fun hk => ?_⟩
  have hm : mfun μ kx ky = 0 := (mfun_eq_zero_iff hμ kx ky).mpr hk
  have hQ : Qfun kx ky = 0 := Qfun_of_mfun_zero hμ hm
  rw [hm] at h2m
  exact core_zero hρ h12 h23 (fun σ => by have := hF σ; rw [hm, hQ] at this; exact this)
    h1 h20 h2m

/-- The two pointwise bounds behind `C_w` (proof of Proposition `appT:prop:flat`(2),
app_three_band.tex line 72): `s₂ |q|² ≤ 2 m ρ²` and `s₂ (κ-1) m ≤ ρ²`. -/
theorem flat_s2_pointwise {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) (kx ky : ℝ) {s₁ s₂ s₃ : ℝ} (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (h : (Hflat μ κ ρ kx ky).charpoly = (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ)) * (X - C (s₃ : ℂ))) :
    s₂ * Qfun kx ky ≤ 2 * mfun μ kx ky * ρ ^ 2 ∧
      s₂ * ((κ - 1) * mfun μ kx ky) ≤ ρ ^ 2 := by
  have hF := flat_factor h
  have hk1 : 0 < κ - 1 := by linarith
  set m := mfun μ kx ky with hm_def
  set Q := Qfun kx ky with hQ_def
  have hm0 : 0 ≤ m := mfun_nonneg hμ kx ky
  obtain ⟨h1, h20, h2m, -, -, -⟩ := gap_core hμ hκ hρ (ρ_bound hμ hκ hρ1) hm0
    (Qfun_nonneg kx ky) (lattice μ kx ky) (Qfun_of_mfun_zero hμ) h12 h23 hF
  constructor
  · have h0 : Fcub m Q ρ κ s₂ = 0 := by rw [hF]; ring
    unfold Fcub at h0
    have a1 := mul_nonneg (mul_nonneg h20 (by linarith : 0 ≤ 2 * m - s₂))
      (by nlinarith : 0 ≤ s₂ + (κ - 1) * m)
    have a2 := mul_nonneg (sq_nonneg ρ) h20
    nlinarith
  · rcases hm0.lt_or_eq with hmp | hmz
    · obtain ⟨a, ha_def⟩ : ∃ a, a = ρ ^ 2 / ((κ - 1) * m) := ⟨_, rfl⟩
      have hkm : 0 < (κ - 1) * m := mul_pos hk1 hmp
      have ha : a * ((κ - 1) * m) = ρ ^ 2 := by rw [ha_def]; exact div_mul_cancel₀ _ hkm.ne'
      have ha0 : 0 < a := by rw [ha_def]; positivity
      have hr2a : s₂ ≤ a := by
        rcases le_or_gt a (2 * m) with hle | hgt
        · have hFa : Fcub m Q ρ κ a ≤ 0 := by
            have e : Fcub m Q ρ κ a = a ^ 2 * (a - 2 * m) - a * Q := by
              unfold Fcub; linear_combination (a - 2 * m) * ha
            rw [e]
            have := mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ 2 * m - a)
            have := mul_nonneg ha0.le (Qfun_nonneg kx ky)
            nlinarith
          rw [hF] at hFa
          rcases loc_nonpos h12 h23 hFa with h' | h'
          · exfalso; linarith
          · exact h'.1
        · linarith
      calc s₂ * ((κ - 1) * m) ≤ a * ((κ - 1) * m) := mul_le_mul_of_nonneg_right hr2a hkm.le
        _ = ρ ^ 2 := ha
    · rw [← hmz, mul_zero, mul_zero]; positivity

lemma one_sub_cos_ge_of_sq {x : ℝ} (hx : |x| ≤ Real.pi) (h : 1 / 2 ≤ x ^ 2) :
    23 / 96 ≤ 1 - Real.cos x := by
  have hl := one_sub_cos_lower x
  have hpi := Real.pi_lt_d2
  have hx2 : x ^ 2 ≤ Real.pi ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hp2 : Real.pi ^ 2 < 11 := by
    have := Real.pi_pos
    nlinarith
  have : 0 ≤ (x ^ 2 - 1 / 2) * (23 / 2 - x ^ 2) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **Proposition `appT:prop:flat`(2), explicit bound** (app_three_band.tex lines 59 to 63 and
72; main.tex line 370): for `0 < ρ ≤ ρ₁` and every `k ∈ [-π, π]²`, the middle eigenvalue of
`H' = H + m·1` satisfies `0 ≤ s₂ ≤ max(3μ/2, 4.2/((κ-1)μ)) ρ²` (here `4.2 = 21/5`).
Together with `s₂ = 0` at `k = 0` (`flat_location`) this gives the width bound
`w(ρ) = max_k s₂ - min_k s₂ ≤ max(3μ/2, 4.2/((κ-1)μ)) ρ²`.
Covers: the bound `w ≤ C_w ρ²` with the paper's explicit upper bound for `C_w`.
Does not cover: `C_w` as the supremum `sup_{k≠0} min(2m/|q|², 1/((κ-1)m))` (the two
pointwise inequalities behind it are `flat_s2_pointwise`), item (3) (limit of `w/ρ²`) and the
indirect gap `ρ - w(ρ)` of item (4).  The restriction to the square `[-π, π]²` is harmless by
`2π`-periodicity of `H`, which is not formalised here. -/
theorem flat_width {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    {kx ky : ℝ} (hx : |kx| ≤ Real.pi) (hy : |ky| ≤ Real.pi) {s₁ s₂ s₃ : ℝ}
    (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
    (h : (Hflat μ κ ρ kx ky).charpoly = (X - C (s₁ : ℂ)) * (X - C (s₂ : ℂ)) * (X - C (s₃ : ℂ))) :
    0 ≤ s₂ ∧ s₂ ≤ max (3 * μ / 2) (21 / 5 / ((κ - 1) * μ)) * ρ ^ 2 := by
  obtain ⟨-, h20, -, -, -⟩ := flat_location hμ hκ hρ hρ1 kx ky h12 h23 h
  obtain ⟨p1, p2⟩ := flat_s2_pointwise hμ hκ hρ hρ1 kx ky h12 h23 h
  have hk1 : 0 < κ - 1 := by linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  refine ⟨h20, ?_⟩
  rcases le_or_gt (kx ^ 2 + ky ^ 2) 1 with hl | hl
  · -- `|k| ≤ 1`: use `s₂ |q|² ≤ 2 m ρ²` and `2m ≤ (3μ/2)|q|²`
    obtain ⟨-, hmU⟩ := elem_B1 hμ kx ky
    obtain ⟨-, -, hQl⟩ := elem_B2 kx ky
    have hQ0 := Qfun_nonneg kx ky
    have h2m : 2 * mfun μ kx ky ≤ 3 * μ / 2 * Qfun kx ky := by
      have := hQl hl
      nlinarith
    have hb : s₂ ≤ 3 * μ / 2 * ρ ^ 2 := by
      rcases hQ0.lt_or_eq with hQp | hQz
      · have : s₂ * Qfun kx ky ≤ (3 * μ / 2 * ρ ^ 2) * Qfun kx ky := by nlinarith
        exact le_of_mul_le_mul_right this hQp
      · have hl0 : kx ^ 2 + ky ^ 2 ≤ 0 := by have := hQl hl; linarith
        have hm0 : mfun μ kx ky ≤ 0 := by nlinarith
        have hm00 : mfun μ kx ky = 0 := le_antisymm hm0 (mfun_nonneg hμ kx ky)
        have hk : Real.cos kx = 1 ∧ Real.cos ky = 1 := (mfun_eq_zero_iff hμ kx ky).mp hm00
        obtain ⟨-, hs2, -⟩ := (flat_location hμ hκ hρ hρ1 kx ky h12 h23 h).2.2.2.2 hk
        rw [hs2]; positivity
    calc s₂ ≤ 3 * μ / 2 * ρ ^ 2 := hb
      _ ≤ max (3 * μ / 2) (21 / 5 / ((κ - 1) * μ)) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hρ2.le
  · -- `|k| ≥ 1` in the square: `m ≥ (23/96) μ` and `s₂ (κ-1) m ≤ ρ²`
    have hmL : 23 / 96 * μ ≤ mfun μ kx ky := by
      rw [mfun_eq]
      have c1 := Real.cos_le_one kx
      have c2 := Real.cos_le_one ky
      rcases le_or_gt (1 / 2) (kx ^ 2) with hx2 | hx2
      · have := one_sub_cos_ge_of_sq hx hx2
        nlinarith
      · have := one_sub_cos_ge_of_sq hy (by linarith)
        nlinarith
    have hkμ : 0 < (κ - 1) * μ := mul_pos hk1 hμ
    have hb : s₂ * ((κ - 1) * μ) ≤ 21 / 5 * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hmL (mul_nonneg h20 hk1.le)
      nlinarith
    have hb' : s₂ ≤ 21 / 5 / ((κ - 1) * μ) * ρ ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hkμ]
      linarith
    calc s₂ ≤ 21 / 5 / ((κ - 1) * μ) * ρ ^ 2 := hb'
      _ ≤ max (3 * μ / 2) (21 / 5 / ((κ - 1) * μ)) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hρ2.le

end Qgeo.ThreeBand

#print axioms Qgeo.ThreeBand.exists_sorted_spectrum
#print axioms Qgeo.ThreeBand.middle_gap
#print axioms Qgeo.ThreeBand.spectrum_at_zero
#print axioms Qgeo.ThreeBand.gap_isLeast
#print axioms Qgeo.ThreeBand.elem_B1
#print axioms Qgeo.ThreeBand.elem_B2
#print axioms Qgeo.ThreeBand.elem_B3
#print axioms Qgeo.ThreeBand.elem_B4
#print axioms Qgeo.ThreeBand.dzb_m
#print axioms Qgeo.ThreeBand.dzb_q
#print axioms Qgeo.ThreeBand.dzb_qbar
#print axioms Qgeo.ThreeBand.dzb_normSq
#print axioms Qgeo.ThreeBand.flat_location
#print axioms Qgeo.ThreeBand.flat_s2_pointwise
#print axioms Qgeo.ThreeBand.flat_width
