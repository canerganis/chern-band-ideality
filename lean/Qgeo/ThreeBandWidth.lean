import Qgeo.ThreeBand

/-!
# The three band family: total width and the flat band gaps

Paper: `qgeo/paper/main.tex`, Theorem `thm:three` (statement lines 361 to 372, proof of (a)
lines 783 to 789, in particular the width paragraph line 789) and `qgeo/paper/app_three_band.tex`
(first paragraph of Subsection `appT:sec:flat`, line 53; Proposition `appT:prop:flat`, lines 55
to 81).

This file proves the eigenvalue statements of Theorem `thm:three`(a) and (d) that are not in
`Qgeo/ThreeBand.lean`:

* (a) `|W(ρ) - W₀| ≤ 2ρ` (in fact `0 ≤ W(ρ) - W₀ ≤ 2ρ`, for every `ρ ≥ 0`) and `W₀ ≥ 4(κ+1)μ`;
* (d) `H' = H + m·1` has the same direct gaps as `H` at every `k` (for every real `ρ`);
* (d) the lower indirect gap of `H'` is exactly `ρ` (for every `ρ > 0`), the upper indirect gap
  is exactly `ρ - w(ρ)` with `0 ≤ w(ρ) < ρ` (for `0 < ρ ≤ ρ₁`);
* (d) `w(ρ)/ρ² → b* = sup_{k ≠ 0} 2m/D₀` as `ρ → 0⁺`, with `μ ≤ b* ≤ C_w ≤
  max(3μ/2, 4.2/((κ-1)μ))`, and an explicit two sided bound behind the limit.

`W(ρ)` is defined for every `ρ` as `sSup - sInf` of bounded ranges; attainment of these extrema
is proved for `ρ = 0` and `0 < ρ ≤ ρ₁` (the paper's range), not for `ρ > ρ₁`.

## Modelling

* **Eigenvalues.** `spec3 A` is a sorted real triple `(E₁, E₂, E₃)` with
  `A.charpoly = (X - E₁)(X - E₂)(X - E₃)`, chosen by `Classical.epsilon`; it exists for
  Hermitian `A` (`spec3_spec`, from `exists_sorted_spectrum`) and is unique
  (`isSortedSpec_unique`, from `sorted_unique`).  `E1 E2 E3` are the sorted eigenvalues of
  `H(k)`, `S1 S2 S3` those of `H'(k)`.
* **Torus.** A function of `k` on the torus is a function on `ℝ²` that depends on `k` only
  through `cos kx, sin kx, cos ky, sin ky` (`Periodic2`); its range over `ℝ²` is its range over
  the torus.  Extrema are `sSup`/`sInf` of these ranges, and attainment is proved
  (`IsGreatest`/`IsLeast`), by continuity of the sorted eigenvalues (`roots_continuousAt`, a
  sign test argument at simple roots) and compactness of `[-π, π]²` (`attain_max`, `attain_min`).
* `W(ρ) = sup_k E₃ - inf_k E₁` (`Wtot`), `W₀ = W(0)`; `w(ρ) = sup_k s₂ - inf_k s₂` (`wflat`);
  lower and upper indirect gaps `inf s₂ - sup s₁`, `inf s₃ - sup s₂` (`lowerGap`, `upperGap`);
  `b* = sSup {2m/D₀ : m(k) > 0}` (`bstar`); `m(k) > 0` is `k ≠ 0` on the torus
  (`mfun_eq_zero_iff`).

What stays on paper: the Chern number, (b), (c), and "same eigenprojectors, `T`, `C`" of (d).
-/

namespace Qgeo.ThreeBandWidth

open Polynomial Filter Topology Set
open Qgeo.ThreeBand

/-! ## 1. A sorted real triple of roots is unique -/

lemma sorted_ends {a b c a' b' c' : ℝ} (_h1 : a ≤ b) (_h2 : b ≤ c) (h1' : a' ≤ b') (h2' : b' ≤ c')
    (h : ∀ σ : ℝ, (σ - a) * (σ - b) * (σ - c) = (σ - a') * (σ - b') * (σ - c')) :
    a' ≤ a ∧ c ≤ c' := by
  constructor
  · by_contra hlt
    push Not at hlt
    have e := h a
    have p : 0 < (a - a') * (a - b') := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    have n : (a - a') * (a - b') * (a - c') < 0 := mul_neg_of_pos_of_neg p (by linarith)
    have z : (a - a) * (a - b) * (a - c) = 0 := by ring
    linarith
  · by_contra hlt
    push Not at hlt
    have e := h c
    have p : 0 < (c - a') * (c - b') := mul_pos (by linarith) (by linarith)
    have n : 0 < (c - a') * (c - b') * (c - c') := mul_pos p (by linarith)
    have z : (c - a) * (c - b) * (c - c) = 0 := by ring
    linarith

/-- Two sorted real triples with the same monic cubic are equal. -/
theorem sorted_unique {a b c a' b' c' : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) (h1' : a' ≤ b')
    (h2' : b' ≤ c')
    (h : ∀ σ : ℝ, (σ - a) * (σ - b) * (σ - c) = (σ - a') * (σ - b') * (σ - c')) :
    a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨p1, p2⟩ := sorted_ends h1 h2 h1' h2' h
  obtain ⟨q1, q2⟩ := sorted_ends h1' h2' h1 h2 (fun σ => (h σ).symm)
  have hsum : a + b + c = a' + b' + c' := by
    have e1 := h 1
    have e2 := h (-1)
    have e0 := h 0
    linear_combination (-(1 : ℝ) / 2) * e1 + (-(1 : ℝ) / 2) * e2 + e0
  refine ⟨le_antisymm q1 p1, ?_, le_antisymm p2 q2⟩
  linarith

/-! ## 2. The sorted spectrum as a function -/

/-- `e = (E₁, E₂, E₃)` is the sorted spectrum of `A`. -/
def IsSortedSpec (A : Matrix (Fin 3) (Fin 3) ℂ) (e : ℝ × ℝ × ℝ) : Prop :=
  e.1 ≤ e.2.1 ∧ e.2.1 ≤ e.2.2 ∧
    A.charpoly = (X - C ((e.1 : ℝ) : ℂ)) * (X - C ((e.2.1 : ℝ) : ℂ)) * (X - C ((e.2.2 : ℝ) : ℂ))

/-- The sorted spectrum of a `3 × 3` matrix (meaningful for Hermitian `A`). -/
noncomputable def spec3 (A : Matrix (Fin 3) (Fin 3) ℂ) : ℝ × ℝ × ℝ :=
  Classical.epsilon (IsSortedSpec A)

theorem spec3_spec {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) :
    IsSortedSpec A (spec3 A) := by
  obtain ⟨a, b, c, h1, h2, h⟩ := exists_sorted_spectrum hA
  exact Classical.epsilon_spec (p := IsSortedSpec A) ⟨(a, b, c), h1, h2, h⟩

/-- The sorted spectrum is unique. -/
theorem isSortedSpec_unique {A : Matrix (Fin 3) (Fin 3) ℂ} {e e' : ℝ × ℝ × ℝ}
    (he : IsSortedSpec A e) (he' : IsSortedSpec A e') : e = e' := by
  obtain ⟨h1, h2, h⟩ := he
  obtain ⟨h1', h2', h'⟩ := he'
  have hσ : ∀ σ : ℝ, (σ - e.1) * (σ - e.2.1) * (σ - e.2.2) =
      (σ - e'.1) * (σ - e'.2.1) * (σ - e'.2.2) := by
    intro σ
    have := congrArg (Polynomial.eval (σ : ℂ)) (h.symm.trans h')
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    exact_mod_cast this
  obtain ⟨x, y, z⟩ := sorted_unique h1 h2 h1' h2' hσ
  exact Prod.ext x (Prod.ext y z)

/-- A sorted real factorisation of the characteristic function identifies `spec3`. -/
theorem spec3_eq_of {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hev : ∀ σ : ℝ, A.charpoly.eval (σ : ℂ) = ((f σ : ℝ) : ℂ)) {a b c : ℝ} (h1 : a ≤ b)
    (h2 : b ≤ c) (hf : ∀ σ, f σ = (σ - a) * (σ - b) * (σ - c)) : spec3 A = (a, b, c) := by
  obtain ⟨g1, g2, g⟩ := spec3_spec hA
  have hfac := factor_of_charpoly hev g
  obtain ⟨x, y, z⟩ := sorted_unique g1 g2 h1 h2 (fun σ => (hfac σ).symm.trans (hf σ))
  exact Prod.ext x (Prod.ext y z)

/-! ## 3. The eigenvalue functions of `H` and `H'` -/

/-- Sorted eigenvalues of `H(k)`. -/
noncomputable def eH (μ κ ρ kx ky : ℝ) : ℝ × ℝ × ℝ := spec3 (H μ κ ρ kx ky)
noncomputable def E1 (μ κ ρ kx ky : ℝ) : ℝ := (eH μ κ ρ kx ky).1
noncomputable def E2 (μ κ ρ kx ky : ℝ) : ℝ := (eH μ κ ρ kx ky).2.1
noncomputable def E3 (μ κ ρ kx ky : ℝ) : ℝ := (eH μ κ ρ kx ky).2.2

/-- Sorted eigenvalues `s₁ ≤ s₂ ≤ s₃` of the flat band Hamiltonian `H'(k) = H(k) + m(k)·1`. -/
noncomputable def eF (μ κ ρ kx ky : ℝ) : ℝ × ℝ × ℝ := spec3 (Hflat μ κ ρ kx ky)
noncomputable def S1 (μ κ ρ kx ky : ℝ) : ℝ := (eF μ κ ρ kx ky).1
noncomputable def S2 (μ κ ρ kx ky : ℝ) : ℝ := (eF μ κ ρ kx ky).2.1
noncomputable def S3 (μ κ ρ kx ky : ℝ) : ℝ := (eF μ κ ρ kx ky).2.2

lemma E_sorted (μ κ ρ kx ky : ℝ) :
    E1 μ κ ρ kx ky ≤ E2 μ κ ρ kx ky ∧ E2 μ κ ρ kx ky ≤ E3 μ κ ρ kx ky := by
  obtain ⟨h1, h2, -⟩ := spec3_spec (H_isHermitian μ κ ρ kx ky)
  exact ⟨h1, h2⟩

lemma E_charpoly (μ κ ρ kx ky : ℝ) :
    (H μ κ ρ kx ky).charpoly = (X - C ((E1 μ κ ρ kx ky : ℝ) : ℂ)) *
      (X - C ((E2 μ κ ρ kx ky : ℝ) : ℂ)) * (X - C ((E3 μ κ ρ kx ky : ℝ) : ℂ)) := by
  obtain ⟨-, -, h⟩ := spec3_spec (H_isHermitian μ κ ρ kx ky)
  exact h

lemma E_factor (μ κ ρ kx ky σ : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ =
      (σ - (E1 μ κ ρ kx ky + mfun μ kx ky)) * (σ - (E2 μ κ ρ kx ky + mfun μ kx ky)) *
        (σ - (E3 μ κ ρ kx ky + mfun μ kx ky)) :=
  shifted_factor (E_charpoly μ κ ρ kx ky) σ

/-- The spectrum of `H'` is the spectrum of `H` shifted by `m`, for every real `ρ`. -/
theorem eF_eq (μ κ ρ kx ky : ℝ) :
    eF μ κ ρ kx ky = (E1 μ κ ρ kx ky + mfun μ kx ky, E2 μ κ ρ kx ky + mfun μ kx ky,
      E3 μ κ ρ kx ky + mfun μ kx ky) := by
  obtain ⟨h1, h2⟩ := E_sorted μ κ ρ kx ky
  exact spec3_eq_of (Hflat_isHermitian μ κ ρ kx ky) (charpoly_Hflat_eval μ κ ρ kx ky)
    (by linarith) (by linarith) (E_factor μ κ ρ kx ky)

lemma S1_eq (μ κ ρ kx ky : ℝ) : S1 μ κ ρ kx ky = E1 μ κ ρ kx ky + mfun μ kx ky := by
  unfold S1; rw [eF_eq]

lemma S2_eq (μ κ ρ kx ky : ℝ) : S2 μ κ ρ kx ky = E2 μ κ ρ kx ky + mfun μ kx ky := by
  unfold S2; rw [eF_eq]

lemma S3_eq (μ κ ρ kx ky : ℝ) : S3 μ κ ρ kx ky = E3 μ κ ρ kx ky + mfun μ kx ky := by
  unfold S3; rw [eF_eq]

lemma S_sorted (μ κ ρ kx ky : ℝ) :
    S1 μ κ ρ kx ky ≤ S2 μ κ ρ kx ky ∧ S2 μ κ ρ kx ky ≤ S3 μ κ ρ kx ky := by
  obtain ⟨h1, h2⟩ := E_sorted μ κ ρ kx ky
  rw [S1_eq, S2_eq, S3_eq]
  constructor <;> linarith

lemma S_charpoly (μ κ ρ kx ky : ℝ) :
    (Hflat μ κ ρ kx ky).charpoly = (X - C ((S1 μ κ ρ kx ky : ℝ) : ℂ)) *
      (X - C ((S2 μ κ ρ kx ky : ℝ) : ℂ)) * (X - C ((S3 μ κ ρ kx ky : ℝ) : ℂ)) := by
  obtain ⟨-, -, h⟩ := spec3_spec (Hflat_isHermitian μ κ ρ kx ky)
  exact h

lemma S_factor (μ κ ρ kx ky σ : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ σ =
      (σ - S1 μ κ ρ kx ky) * (σ - S2 μ κ ρ kx ky) * (σ - S3 μ κ ρ kx ky) := by
  rw [S1_eq, S2_eq, S3_eq]
  exact E_factor μ κ ρ kx ky σ

/-- **Theorem `thm:three`(d), first sentence, spectral part** (main.tex line 370;
app_three_band.tex line 53): `H' = H + m·1` has the same direct gaps as `H` at every `k`, for
every real `μ, κ, ρ`; its eigenvalues are `s_j = E_j + m`.  The statement about eigenprojectors,
`T` and `C` stays on paper. -/
theorem flat_same_direct_gaps (μ κ ρ kx ky : ℝ) :
    S2 μ κ ρ kx ky - S1 μ κ ρ kx ky = E2 μ κ ρ kx ky - E1 μ κ ρ kx ky ∧
      S3 μ κ ρ kx ky - S2 μ κ ρ kx ky = E3 μ κ ρ kx ky - E2 μ κ ρ kx ky := by
  rw [S1_eq, S2_eq, S3_eq]
  constructor <;> ring

/-! ## 4. Root location for every `ρ > 0` (Lemma `lem:3interl`(1) and `lem:3sign`(1)) -/

/-- For every `ρ > 0` (no `ρ ≤ ρ₁`): `s₁ ≤ -ρ`, `0 ≤ s₂ ≤ 2m ≤ s₃`. -/
theorem loc_all {κ ρ m Q r₁ r₂ r₃ : ℝ} (hκ : 1 < κ) (hρ : 0 < ρ) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hm0 : m = 0 → Q = 0) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₁ ≤ -ρ ∧ 0 ≤ r₂ ∧ r₂ ≤ 2 * m ∧ 2 * m ≤ r₃ := by
  have hk1 : 0 < κ - 1 := by linarith
  have h1 : r₁ ≤ -ρ := by
    have : 0 ≤ Fcub m Q ρ κ (-ρ) := by
      have e : Fcub m Q ρ κ (-ρ) = ρ * (Q + 2 * (κ - 1) * m ^ 2 + (κ - 1) * m * ρ) := by
        unfold Fcub; ring
      rw [e]
      apply mul_nonneg hρ.le
      have := mul_nonneg hk1.le (sq_nonneg m)
      have := mul_nonneg (mul_nonneg hk1.le hm) hρ.le
      linarith
    rw [hF] at this
    exact (loc_nonneg h12 h23 this).1
  have h2m : r₂ ≤ 2 * m ∧ 2 * m ≤ r₃ := by
    have : Fcub m Q ρ κ (2 * m) ≤ 0 := by
      have e : Fcub m Q ρ κ (2 * m) = -(2 * m * Q) := by unfold Fcub; ring
      rw [e]
      have := mul_nonneg hm hQ
      linarith
    rw [hF] at this
    rcases loc_nonpos h12 h23 this with h | h
    · exfalso; linarith
    · exact h
  have h20 : 0 ≤ r₂ := by
    have : 0 ≤ Fcub m Q ρ κ 0 := by
      have e : Fcub m Q ρ κ 0 = 2 * m * ρ ^ 2 := by unfold Fcub; ring
      rw [e]; positivity
    rw [hF] at this
    rcases (loc_nonneg h12 h23 this).2 with h | h
    · exact h
    · exfalso
      have hm' : m = 0 := le_antisymm (by linarith [h2m.2]) hm
      have hQ' := hm0 hm'
      have hv : Fcub m Q ρ κ (ρ / 2) < 0 := by
        rw [hm', hQ']
        unfold Fcub
        nlinarith [pow_pos hρ 3]
      rw [hF] at hv
      rcases loc_neg h12 h23 hv with h' | h'
      · linarith
      · linarith [h'.2]
  exact ⟨h1, h20, h2m.1, h2m.2⟩

/-! ## 5. The spectrum at `ρ = 0` (Lemma `lem:3rho0`) -/

/-- `√((κ+1)² m² + 4|q|²)`. -/
noncomputable def Sroot (m Q κ : ℝ) : ℝ := Real.sqrt ((κ + 1) ^ 2 * m ^ 2 + 4 * Q)
/-- `ε₊ + m` (shifted upper eigenvalue at `ρ = 0`). -/
noncomputable def tp (m Q κ : ℝ) : ℝ := ((3 - κ) * m + Sroot m Q κ) / 2
/-- `ε₋ + m` (shifted lower eigenvalue at `ρ = 0`). -/
noncomputable def tm (m Q κ : ℝ) : ℝ := ((3 - κ) * m - Sroot m Q κ) / 2

lemma Sroot_sq {m Q κ : ℝ} (hQ : 0 ≤ Q) : Sroot m Q κ ^ 2 = (κ + 1) ^ 2 * m ^ 2 + 4 * Q :=
  Real.sq_sqrt (by positivity)

lemma Sroot_ge {m Q κ : ℝ} (hQ : 0 ≤ Q) : (κ + 1) * m ≤ Sroot m Q κ := by
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  have e : ((κ + 1) * m) ^ 2 = (κ + 1) ^ 2 * m ^ 2 := by ring
  rw [e]
  linarith

lemma Fcub_zero_factor (m Q κ σ : ℝ) (hQ : 0 ≤ Q) :
    Fcub m Q 0 κ σ = (σ - tm m Q κ) * (σ - 0) * (σ - tp m Q κ) := by
  have hS := Sroot_sq (m := m) (κ := κ) hQ
  unfold Fcub tp tm
  linear_combination (σ / 4) * hS

lemma tp_tm_facts {m Q κ : ℝ} (hκ : 1 < κ) (hm : 0 ≤ m) (hQ : 0 ≤ Q) :
    2 * m ≤ tp m Q κ ∧ tm m Q κ ≤ -((κ - 1) * m) ∧ 2 * m ≤ tp m Q κ - tm m Q κ := by
  have hS := Sroot_ge (m := m) (κ := κ) hQ
  have hk := mul_nonneg (by linarith : (0 : ℝ) ≤ κ - 1) hm
  unfold tp tm
  refine ⟨by linarith, by linarith, by linarith⟩

/-- At `ρ = 0` the sorted spectrum of `H(k)` is `(ε₋, -m, ε₊)`. -/
theorem E_zero {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (kx ky : ℝ) :
    E1 μ κ 0 kx ky = tm (mfun μ kx ky) (Qfun kx ky) κ - mfun μ kx ky ∧
      E2 μ κ 0 kx ky = -mfun μ kx ky ∧
      E3 μ κ 0 kx ky = tp (mfun μ kx ky) (Qfun kx ky) κ - mfun μ kx ky := by
  have hm := mfun_nonneg hμ kx ky
  have hQ := Qfun_nonneg kx ky
  obtain ⟨a1, a2, -⟩ := tp_tm_facts hκ hm hQ
  have hk : 0 ≤ (κ - 1) * mfun μ kx ky := mul_nonneg (by linarith) hm
  have heq : eH μ κ 0 kx ky = (tm (mfun μ kx ky) (Qfun kx ky) κ - mfun μ kx ky, -mfun μ kx ky,
      tp (mfun μ kx ky) (Qfun kx ky) κ - mfun μ kx ky) := by
    refine spec3_eq_of (H_isHermitian μ κ 0 kx ky) (charpoly_H_eval μ κ 0 kx ky) ?_ ?_ ?_
    · linarith
    · linarith
    · intro E
      show Fcub _ _ _ _ (E + mfun μ kx ky) = _
      rw [Fcub_zero_factor _ _ _ _ hQ]
      ring
  unfold E1 E2 E3
  rw [heq]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 6. Pointwise motion of the extreme eigenvalues (replaces Weyl's inequality) -/

/-- Real core: for every `ρ > 0`, `t₊ ≤ s₃ ≤ t₊ + ρ` and `t₋ - ρ ≤ s₁ ≤ t₋`, where `t±` are the
extreme shifted roots at `ρ = 0`.  Proof by sign tests of `F_ρ(s) = F₀(s) - ρ²(s - 2m)`. -/
theorem shift_core {κ ρ m Q r₁ r₂ r₃ : ℝ} (hκ : 1 < κ) (hρ : 0 < ρ) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (hm0 : m = 0 → Q = 0) (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    tp m Q κ ≤ r₃ ∧ r₃ ≤ tp m Q κ + ρ ∧ tm m Q κ - ρ ≤ r₁ ∧ r₁ ≤ tm m Q κ := by
  obtain ⟨l1, l2, l3, -⟩ := loc_all hκ hρ hm hQ hm0 h12 h23 hF
  obtain ⟨a1, a2, a3⟩ := tp_tm_facts hκ hm hQ
  have hk : 0 ≤ (κ - 1) * m := mul_nonneg (by linarith) hm
  have hG : ∀ σ, Fcub m Q ρ κ σ =
      (σ - tm m Q κ) * (σ - 0) * (σ - tp m Q κ) - ρ ^ 2 * (σ - 2 * m) := by
    intro σ
    rw [← Fcub_zero_factor m Q κ σ hQ]
    unfold Fcub; ring
  set p := tp m Q κ
  set q := tm m Q κ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have v : Fcub m Q ρ κ p ≤ 0 := by
      rw [hG]
      have : 0 ≤ ρ ^ 2 * (p - 2 * m) := mul_nonneg (sq_nonneg ρ) (by linarith)
      have e : (p - q) * (p - 0) * (p - p) = 0 := by ring
      linarith
    rw [hF] at v
    rcases loc_nonpos h12 h23 v with h | h
    · exfalso; linarith
    · exact h.2
  · have v : 0 ≤ Fcub m Q ρ κ (p + ρ) := by
      rw [hG]
      have e : (p + ρ - q) * (p + ρ - 0) * (p + ρ - p) - ρ ^ 2 * (p + ρ - 2 * m) =
          ρ * ((p - q) * (p + ρ) + 2 * m * ρ) := by ring
      rw [e]
      apply mul_nonneg hρ.le
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ p - q) (by linarith : (0 : ℝ) ≤ p + ρ)
      have := mul_nonneg hm hρ.le
      linarith
    rw [hF] at v
    rcases (loc_nonneg h12 h23 v).2 with h | h
    · exfalso; linarith
    · exact h
  · have v : Fcub m Q ρ κ (q - ρ) ≤ 0 := by
      rw [hG]
      have e : (q - ρ - q) * (q - ρ - 0) * (q - ρ - p) - ρ ^ 2 * (q - ρ - 2 * m) =
          -(ρ * ((-q) * (p - q) + ρ * (p - q - 2 * m))) := by ring
      rw [e]
      have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ -q) (by linarith : (0 : ℝ) ≤ p - q)
      have h2 := mul_nonneg hρ.le (by linarith : (0 : ℝ) ≤ p - q - 2 * m)
      have h3 := mul_nonneg hρ.le (add_nonneg h1 h2)
      linarith
    rw [hF] at v
    rcases loc_nonpos h12 h23 v with h | h
    · exact h
    · exfalso; linarith [h.1]
  · have v : 0 ≤ Fcub m Q ρ κ q := by
      rw [hG]
      have e : (q - q) * (q - 0) * (q - p) = 0 := by ring
      have : ρ ^ 2 * (q - 2 * m) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ρ) (by linarith)
      linarith
    rw [hF] at v
    exact (loc_nonneg h12 h23 v).1

/-- For every `ρ > 0` and every `k`: `E₃(0) ≤ E₃(ρ) ≤ E₃(0) + ρ` and
`E₁(0) - ρ ≤ E₁(ρ) ≤ E₁(0)`. -/
theorem top_bot_shift {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (kx ky : ℝ) :
    E3 μ κ 0 kx ky ≤ E3 μ κ ρ kx ky ∧ E3 μ κ ρ kx ky ≤ E3 μ κ 0 kx ky + ρ ∧
      E1 μ κ 0 kx ky - ρ ≤ E1 μ κ ρ kx ky ∧ E1 μ κ ρ kx ky ≤ E1 μ κ 0 kx ky := by
  obtain ⟨z1, -, z3⟩ := E_zero hμ hκ kx ky
  obtain ⟨g1, g2⟩ := E_sorted μ κ ρ kx ky
  obtain ⟨c1, c2, c3, c4⟩ := shift_core hκ hρ (mfun_nonneg hμ kx ky) (Qfun_nonneg kx ky)
    (Qfun_of_mfun_zero hμ) (by linarith) (by linarith) (E_factor μ κ ρ kx ky)
  rw [z1, z3]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 7. Periodicity and attainment on the torus -/

lemma exists_rep (x : ℝ) :
    ∃ y ∈ Icc (-Real.pi) Real.pi, Real.cos y = Real.cos x ∧ Real.sin y = Real.sin x := by
  refine ⟨toIcoMod Real.two_pi_pos (-Real.pi) x, ?_, ?_, ?_⟩
  · have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) x
    exact ⟨h.1, by linarith [h.2]⟩
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.cos_sub_int_mul_two_pi]
  · rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Real.sin_sub_int_mul_two_pi]

/-- `g` is a function on the torus: it depends on `k` only through `cos kᵢ, sin kᵢ`. -/
def Periodic2 (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ a b c d : ℝ, Real.cos c = Real.cos a → Real.sin c = Real.sin a →
    Real.cos d = Real.cos b → Real.sin d = Real.sin b → g (c, d) = g (a, b)

lemma H_congr {μ κ ρ a b c d : ℝ} (h1 : Real.cos c = Real.cos a) (h2 : Real.sin c = Real.sin a)
    (h3 : Real.cos d = Real.cos b) (h4 : Real.sin d = Real.sin b) :
    H μ κ ρ c d = H μ κ ρ a b := by
  unfold H mfun qfun; rw [h1, h2, h3, h4]

lemma Hflat_congr {μ κ ρ a b c d : ℝ} (h1 : Real.cos c = Real.cos a)
    (h2 : Real.sin c = Real.sin a) (h3 : Real.cos d = Real.cos b)
    (h4 : Real.sin d = Real.sin b) : Hflat μ κ ρ c d = Hflat μ κ ρ a b := by
  unfold Hflat H mfun qfun; rw [h1, h2, h3, h4]

lemma per_H (μ κ ρ : ℝ) (φ : Matrix (Fin 3) (Fin 3) ℂ → ℝ) :
    Periodic2 (fun k => φ (H μ κ ρ k.1 k.2)) := by
  unfold Periodic2
  intro a b c d h1 h2 h3 h4
  show φ (H μ κ ρ c d) = φ (H μ κ ρ a b)
  rw [H_congr h1 h2 h3 h4]

lemma per_Hflat (μ κ ρ : ℝ) (φ : Matrix (Fin 3) (Fin 3) ℂ → ℝ) :
    Periodic2 (fun k => φ (Hflat μ κ ρ k.1 k.2)) := by
  unfold Periodic2
  intro a b c d h1 h2 h3 h4
  show φ (Hflat μ κ ρ c d) = φ (Hflat μ κ ρ a b)
  rw [Hflat_congr h1 h2 h3 h4]

lemma box_nonempty : (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi).Nonempty :=
  ⟨(0, 0), mk_mem_prod ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
    ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩

/-- A continuous function on the torus attains its maximum. -/
lemma attain_max {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hper : Periodic2 g) :
    ∃ k : ℝ × ℝ, IsGreatest (range g) (g k) := by
  obtain ⟨k, -, hk⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)).exists_isMaxOn
      box_nonempty hg.continuousOn
  refine ⟨k, mem_range_self k, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  obtain ⟨c, hc, c1, s1⟩ := exists_rep a
  obtain ⟨d, hd, c2, s2⟩ := exists_rep b
  rw [← hper a b c d c1 s1 c2 s2]
  exact isMaxOn_iff.mp hk (c, d) (mk_mem_prod hc hd)

/-- A continuous function on the torus attains its minimum. -/
lemma attain_min {g : ℝ × ℝ → ℝ} (hg : Continuous g) (hper : Periodic2 g) :
    ∃ k : ℝ × ℝ, IsLeast (range g) (g k) := by
  obtain ⟨k, -, hk⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi)).exists_isMinOn
      box_nonempty hg.continuousOn
  refine ⟨k, mem_range_self k, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  obtain ⟨c, hc, c1, s1⟩ := exists_rep a
  obtain ⟨d, hd, c2, s2⟩ := exists_rep b
  rw [← hper a b c d c1 s1 c2 s2]
  exact isMinOn_iff.mp hk (c, d) (mk_mem_prod hc hd)

/-! ## 8. Continuity of simple sorted roots -/

/-- Six sign tests locate the three roots of a monic cubic. -/
lemma six_point {r₁ r₂ r₃ p₁ p₂ p₃ p₄ p₅ p₆ : ℝ} (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (o1 : p₁ < p₂) (o2 : p₂ < p₃) (o3 : p₃ < p₄) (o4 : p₄ < p₅) (o5 : p₅ < p₆)
    (f1 : (p₁ - r₁) * (p₁ - r₂) * (p₁ - r₃) < 0) (f2 : 0 < (p₂ - r₁) * (p₂ - r₂) * (p₂ - r₃))
    (f3 : 0 < (p₃ - r₁) * (p₃ - r₂) * (p₃ - r₃)) (f4 : (p₄ - r₁) * (p₄ - r₂) * (p₄ - r₃) < 0)
    (f5 : (p₅ - r₁) * (p₅ - r₂) * (p₅ - r₃) < 0) (f6 : 0 < (p₆ - r₁) * (p₆ - r₂) * (p₆ - r₃)) :
    p₁ < r₁ ∧ r₁ < p₂ ∧ p₃ < r₂ ∧ r₂ < p₄ ∧ p₅ < r₃ ∧ r₃ < p₆ := by
  have g1 := loc_neg h12 h23 f1
  obtain ⟨a2, b2⟩ := loc_pos h12 h23 f2
  obtain ⟨a3, b3⟩ := loc_pos h12 h23 f3
  have g4 := loc_neg h12 h23 f4
  have g5 := loc_neg h12 h23 f5
  obtain ⟨a6, b6⟩ := loc_pos h12 h23 f6
  rcases g1 with c1 | ⟨c1, d1⟩ <;> rcases b2 with c2 | c2 <;> rcases b3 with c3 | c3 <;>
    rcases g4 with c4 | ⟨c4, d4⟩ <;> rcases g5 with c5 | ⟨c5, d5⟩ <;>
    rcases b6 with c6 | c6 <;>
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The sorted roots of a continuous family of monic cubics are continuous at a parameter where
the three roots are simple. -/
theorem roots_continuousAt {P : Type*} [TopologicalSpace P] {f : P → ℝ → ℝ}
    (hf : ∀ σ, Continuous fun p => f p σ) {r₁ r₂ r₃ : P → ℝ}
    (hs : ∀ p, r₁ p ≤ r₂ p ∧ r₂ p ≤ r₃ p)
    (hr : ∀ p σ, f p σ = (σ - r₁ p) * (σ - r₂ p) * (σ - r₃ p)) {p₀ : P}
    (h0 : r₁ p₀ < r₂ p₀ ∧ r₂ p₀ < r₃ p₀) :
    ContinuousAt r₁ p₀ ∧ ContinuousAt r₂ p₀ ∧ ContinuousAt r₃ p₀ := by
  obtain ⟨hab, hbc⟩ := h0
  have key : ∀ ε > 0, ∀ᶠ p in 𝓝 p₀,
      |r₁ p - r₁ p₀| < ε ∧ |r₂ p - r₂ p₀| < ε ∧ |r₃ p - r₃ p₀| < ε := by
    intro ε hε
    obtain ⟨η, hη0, hηε, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ 3 * η ≤ r₂ p₀ - r₁ p₀ ∧
        3 * η ≤ r₃ p₀ - r₂ p₀ := by
      refine ⟨min ε (min (r₂ p₀ - r₁ p₀) (r₃ p₀ - r₂ p₀) / 3), ?_, min_le_left _ _, ?_, ?_⟩
      · exact lt_min hε (div_pos (lt_min (by linarith) (by linarith)) (by norm_num))
      · have := min_le_right ε (min (r₂ p₀ - r₁ p₀) (r₃ p₀ - r₂ p₀) / 3)
        have := min_le_left (r₂ p₀ - r₁ p₀) (r₃ p₀ - r₂ p₀)
        linarith
      · have := min_le_right ε (min (r₂ p₀ - r₁ p₀) (r₃ p₀ - r₂ p₀) / 3)
        have := min_le_right (r₂ p₀ - r₁ p₀) (r₃ p₀ - r₂ p₀)
        linarith
    have s1 : f p₀ (r₁ p₀ - η) < 0 := by
      rw [hr]
      exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith))
        (by linarith)
    have s2 : 0 < f p₀ (r₁ p₀ + η) := by
      rw [hr]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by linarith)
    have s3 : 0 < f p₀ (r₂ p₀ - η) := by
      rw [hr]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))
        (by linarith)
    have s4 : f p₀ (r₂ p₀ + η) < 0 := by
      rw [hr]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have s5 : f p₀ (r₃ p₀ - η) < 0 := by
      rw [hr]
      exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
    have s6 : 0 < f p₀ (r₃ p₀ + η) := by
      rw [hr]
      exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have ev : ∀ σ, f p₀ σ < 0 → ∀ᶠ p in 𝓝 p₀, f p σ < 0 := fun σ h =>
      ContinuousAt.eventually_lt (hf σ).continuousAt continuousAt_const h
    have ev' : ∀ σ, 0 < f p₀ σ → ∀ᶠ p in 𝓝 p₀, 0 < f p σ := fun σ h =>
      ContinuousAt.eventually_lt continuousAt_const (hf σ).continuousAt h
    filter_upwards [ev _ s1, ev' _ s2, ev' _ s3, ev _ s4, ev _ s5, ev' _ s6]
      with p q1 q2 q3 q4 q5 q6
    rw [hr] at q1 q2 q3 q4 q5 q6
    obtain ⟨t1, t2, t3, t4, t5, t6⟩ := six_point (hs p).1 (hs p).2 (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) q1 q2 q3 q4 q5 q6
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩,
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  refine ⟨?_, ?_, ?_⟩
  · refine Metric.tendsto_nhds.mpr fun ε hε => (key ε hε).mono fun p hp => ?_
    rw [Real.dist_eq]; exact hp.1
  · refine Metric.tendsto_nhds.mpr fun ε hε => (key ε hε).mono fun p hp => ?_
    rw [Real.dist_eq]; exact hp.2.1
  · refine Metric.tendsto_nhds.mpr fun ε hε => (key ε hε).mono fun p hp => ?_
    rw [Real.dist_eq]; exact hp.2.2

/-- For `0 < ρ ≤ ρ₁` the sorted eigenvalues of `H'` are continuous in `k` (all three are simple,
by the gap `ρ` of `middle_gap`). -/
theorem S_continuous {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    Continuous (fun k : ℝ × ℝ => S1 μ κ ρ k.1 k.2) ∧
      Continuous (fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) ∧
      Continuous (fun k : ℝ × ℝ => S3 μ κ ρ k.1 k.2) := by
  have hf : ∀ σ, Continuous fun k : ℝ × ℝ => Fcub (mfun μ k.1 k.2) (Qfun k.1 k.2) ρ κ σ := by
    intro σ; unfold Fcub mfun Qfun; fun_prop
  have hsep : ∀ k : ℝ × ℝ, S1 μ κ ρ k.1 k.2 < S2 μ κ ρ k.1 k.2 ∧
      S2 μ κ ρ k.1 k.2 < S3 μ κ ρ k.1 k.2 := by
    intro k
    obtain ⟨g1, g2⟩ := E_sorted μ κ ρ k.1 k.2
    obtain ⟨d1, d2, -⟩ := middle_gap hμ hκ hρ hρ1 k.1 k.2 g1 g2 (E_charpoly μ κ ρ k.1 k.2)
    obtain ⟨e1, e2⟩ := flat_same_direct_gaps μ κ ρ k.1 k.2
    constructor <;> linarith
  have hc := fun k : ℝ × ℝ =>
    roots_continuousAt (P := ℝ × ℝ)
      (f := fun (k : ℝ × ℝ) (σ : ℝ) => Fcub (mfun μ k.1 k.2) (Qfun k.1 k.2) ρ κ σ)
      (r₁ := fun k : ℝ × ℝ => S1 μ κ ρ k.1 k.2) (r₂ := fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2)
      (r₃ := fun k : ℝ × ℝ => S3 μ κ ρ k.1 k.2) hf (fun k => S_sorted μ κ ρ k.1 k.2)
      (fun k σ => S_factor μ κ ρ k.1 k.2 σ) (hsep k)
  exact ⟨continuous_iff_continuousAt.2 fun k => (hc k).1,
    continuous_iff_continuousAt.2 fun k => (hc k).2.1,
    continuous_iff_continuousAt.2 fun k => (hc k).2.2⟩

lemma mfun_continuous (μ : ℝ) : Continuous fun k : ℝ × ℝ => mfun μ k.1 k.2 := by
  unfold mfun; fun_prop

/-! ## 9. The total width (Theorem `thm:three`(a)) -/

/-- Values of the top band `E₃` over the torus. -/
noncomputable def topR (μ κ ρ : ℝ) : Set ℝ := range fun k : ℝ × ℝ => E3 μ κ ρ k.1 k.2
/-- Values of the bottom band `E₁` over the torus. -/
noncomputable def botR (μ κ ρ : ℝ) : Set ℝ := range fun k : ℝ × ℝ => E1 μ κ ρ k.1 k.2
/-- Total width `W(ρ) = max_k E₃ - min_k E₁`; `W₀ = Wtot μ κ 0`. -/
noncomputable def Wtot (μ κ ρ : ℝ) : ℝ := sSup (topR μ κ ρ) - sInf (botR μ κ ρ)

/-- At `ρ = 0` the extrema of `E₃` and `E₁` over the torus are attained. -/
theorem attain_zero {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) :
    (∃ k : ℝ × ℝ, IsGreatest (topR μ κ 0) (E3 μ κ 0 k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsLeast (botR μ κ 0) (E1 μ κ 0 k.1 k.2)) := by
  have e3 : (fun k : ℝ × ℝ => E3 μ κ 0 k.1 k.2) =
      fun k => tp (mfun μ k.1 k.2) (Qfun k.1 k.2) κ - mfun μ k.1 k.2 :=
    funext fun k => (E_zero hμ hκ k.1 k.2).2.2
  have e1 : (fun k : ℝ × ℝ => E1 μ κ 0 k.1 k.2) =
      fun k => tm (mfun μ k.1 k.2) (Qfun k.1 k.2) κ - mfun μ k.1 k.2 :=
    funext fun k => (E_zero hμ hκ k.1 k.2).1
  have c3 : Continuous (fun k : ℝ × ℝ => E3 μ κ 0 k.1 k.2) := by
    rw [e3]; unfold tp Sroot mfun Qfun; fun_prop
  have c1 : Continuous (fun k : ℝ × ℝ => E1 μ κ 0 k.1 k.2) := by
    rw [e1]; unfold tm Sroot mfun Qfun; fun_prop
  exact ⟨attain_max c3 (per_H μ κ 0 fun A => (spec3 A).2.2),
    attain_min c1 (per_H μ κ 0 fun A => (spec3 A).1)⟩

/-- For `0 < ρ ≤ ρ₁` the extrema of `E₃`, `E₁` (of `H`) and of `s₂` (of `H'`) are attained. -/
theorem attain_pos {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    (∃ k : ℝ × ℝ, IsGreatest (topR μ κ ρ) (E3 μ κ ρ k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsLeast (botR μ κ ρ) (E1 μ κ ρ k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsGreatest (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2)
        (S2 μ κ ρ k.1 k.2)) := by
  obtain ⟨c1, c2, c3⟩ := S_continuous hμ hκ hρ hρ1
  have hm := mfun_continuous μ
  have e3 : (fun k : ℝ × ℝ => E3 μ κ ρ k.1 k.2) =
      fun k => S3 μ κ ρ k.1 k.2 - mfun μ k.1 k.2 := funext fun k => by rw [S3_eq]; ring
  have e1 : (fun k : ℝ × ℝ => E1 μ κ ρ k.1 k.2) =
      fun k => S1 μ κ ρ k.1 k.2 - mfun μ k.1 k.2 := funext fun k => by rw [S1_eq]; ring
  have d3 : Continuous (fun k : ℝ × ℝ => E3 μ κ ρ k.1 k.2) := by rw [e3]; exact c3.sub hm
  have d1 : Continuous (fun k : ℝ × ℝ => E1 μ κ ρ k.1 k.2) := by rw [e1]; exact c1.sub hm
  exact ⟨attain_max d3 (per_H μ κ ρ fun A => (spec3 A).2.2),
    attain_min d1 (per_H μ κ ρ fun A => (spec3 A).1),
    attain_max c2 (per_Hflat μ κ ρ fun A => (spec3 A).2.1)⟩

lemma sSup_shift {f g : ℝ × ℝ → ℝ} {ρ : ℝ} (hg : BddAbove (range g)) (h1 : ∀ k, g k ≤ f k)
    (h2 : ∀ k, f k ≤ g k + ρ) :
    BddAbove (range f) ∧ sSup (range g) ≤ sSup (range f) ∧
      sSup (range f) ≤ sSup (range g) + ρ := by
  have hf : BddAbove (range f) := by
    obtain ⟨M, hM⟩ := hg
    refine ⟨M + ρ, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := hM (mem_range_self k)
    linarith [h2 k]
  refine ⟨hf, ?_, ?_⟩
  · apply csSup_le (range_nonempty g)
    rintro _ ⟨k, rfl⟩
    exact (h1 k).trans (le_csSup hf (mem_range_self k))
  · apply csSup_le (range_nonempty f)
    rintro _ ⟨k, rfl⟩
    have := le_csSup hg (mem_range_self k)
    linarith [h2 k]

lemma sInf_shift {f g : ℝ × ℝ → ℝ} {ρ : ℝ} (hg : BddBelow (range g)) (h1 : ∀ k, f k ≤ g k)
    (h2 : ∀ k, g k - ρ ≤ f k) :
    BddBelow (range f) ∧ sInf (range f) ≤ sInf (range g) ∧
      sInf (range g) - ρ ≤ sInf (range f) := by
  have hf : BddBelow (range f) := by
    obtain ⟨M, hM⟩ := hg
    refine ⟨M - ρ, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := hM (mem_range_self k)
    linarith [h2 k]
  refine ⟨hf, ?_, ?_⟩
  · apply le_csInf (range_nonempty g)
    rintro _ ⟨k, rfl⟩
    exact (csInf_le hf (mem_range_self k)).trans (h1 k)
  · apply le_csInf (range_nonempty f)
    rintro _ ⟨k, rfl⟩
    have := csInf_le hg (mem_range_self k)
    linarith [h2 k]

/-- **Width shift, strengthened** (main.tex line 363 and line 789): for every `ρ ≥ 0` (no
`ρ ≤ ρ₁` needed), `0 ≤ W(ρ) - W₀ ≤ 2ρ`.  The width can only grow, by at most `2ρ`.  For
`ρ > ρ₁`, `W(ρ)` is the `sSup - sInf` of bounded ranges (attainment not proved there). -/
theorem width_shift {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 ≤ ρ) :
    0 ≤ Wtot μ κ ρ - Wtot μ κ 0 ∧ Wtot μ κ ρ - Wtot μ κ 0 ≤ 2 * ρ := by
  rcases hρ.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨⟨k3, hk3⟩, ⟨k1, hk1⟩⟩ := attain_zero hμ hκ
  obtain ⟨-, s1, s2⟩ := sSup_shift (f := fun k : ℝ × ℝ => E3 μ κ ρ k.1 k.2)
    (g := fun k : ℝ × ℝ => E3 μ κ 0 k.1 k.2) hk3.bddAbove
    (fun k => (top_bot_shift hμ hκ h k.1 k.2).1) (fun k => (top_bot_shift hμ hκ h k.1 k.2).2.1)
  obtain ⟨-, i1, i2⟩ := sInf_shift (f := fun k : ℝ × ℝ => E1 μ κ ρ k.1 k.2)
    (g := fun k : ℝ × ℝ => E1 μ κ 0 k.1 k.2) hk1.bddBelow
    (fun k => (top_bot_shift hμ hκ h k.1 k.2).2.2.2)
    (fun k => (top_bot_shift hμ hκ h k.1 k.2).2.2.1)
  unfold Wtot topR botR
  constructor <;> linarith

/-- `W₀ ≥ 4(κ+1)μ` (main.tex line 363, proof line 789: the point `k = (π, π)`). -/
theorem W0_lower {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : 4 * (κ + 1) * μ ≤ Wtot μ κ 0 := by
  obtain ⟨⟨k3, hk3⟩, ⟨k1, hk1⟩⟩ := attain_zero hμ hκ
  have hm : mfun μ Real.pi Real.pi = 4 * μ := by unfold mfun; rw [Real.cos_pi]; ring
  have hQ : Qfun Real.pi Real.pi = 0 := by unfold Qfun; rw [Real.sin_pi]; ring
  have hS : Sroot (4 * μ) 0 κ = 4 * (κ + 1) * μ := by
    unfold Sroot
    rw [show (κ + 1) ^ 2 * (4 * μ) ^ 2 + 4 * 0 = (4 * (κ + 1) * μ) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hμ.le)
  obtain ⟨e1, -, e3⟩ := E_zero hμ hκ Real.pi Real.pi
  rw [hm, hQ] at e1 e3
  have t3 : E3 μ κ 0 Real.pi Real.pi = 4 * μ := by rw [e3]; unfold tp; rw [hS]; ring
  have t1 : E1 μ κ 0 Real.pi Real.pi = -(4 * κ * μ) := by rw [e1]; unfold tm; rw [hS]; ring
  have u3 : E3 μ κ 0 Real.pi Real.pi ≤ sSup (topR μ κ 0) :=
    le_csSup hk3.bddAbove ⟨(Real.pi, Real.pi), rfl⟩
  have u1 : sInf (botR μ κ 0) ≤ E1 μ κ 0 Real.pi Real.pi :=
    csInf_le hk1.bddBelow ⟨(Real.pi, Real.pi), rfl⟩
  unfold Wtot
  linarith

/-- **Theorem `thm:three`(a), width part** (main.tex line 363: "`|W(ρ) - W₀| ≤ 2ρ` with
`W₀ ≥ 4(κ+1)μ`"; proof line 789).  For `0 < ρ ≤ ρ₁`: the maximum of `E₃` and the minimum of
`E₁` over the torus are attained, both at `ρ` and at `ρ = 0`, and with
`W(ρ) = max E₃ - min E₁` one has `|W(ρ) - W₀| ≤ 2ρ` and `W₀ ≥ 4(κ+1)μ`.
The paper uses Weyl's inequality; here it is replaced by sign tests (`top_bot_shift`).  The
bound holds for all `ρ ≥ 0` in the sharper form `0 ≤ W(ρ) - W₀ ≤ 2ρ` (`width_shift`). -/
theorem thm_three_a_width {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) :
    (∃ k : ℝ × ℝ, IsGreatest (topR μ κ ρ) (E3 μ κ ρ k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsLeast (botR μ κ ρ) (E1 μ κ ρ k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsGreatest (topR μ κ 0) (E3 μ κ 0 k.1 k.2)) ∧
      (∃ k : ℝ × ℝ, IsLeast (botR μ κ 0) (E1 μ κ 0 k.1 k.2)) ∧
      |Wtot μ κ ρ - Wtot μ κ 0| ≤ 2 * ρ ∧ 4 * (κ + 1) * μ ≤ Wtot μ κ 0 := by
  obtain ⟨a1, a2, -⟩ := attain_pos hμ hκ hρ hρ1
  obtain ⟨z1, z2⟩ := attain_zero hμ hκ
  obtain ⟨w1, w2⟩ := width_shift hμ hκ hρ.le
  exact ⟨a1, a2, z1, z2, abs_le.2 ⟨by linarith, w2⟩, W0_lower hμ hκ⟩

/-! ## 10. The flat band: indirect gaps (Theorem `thm:three`(d)) -/

/-- Lower indirect gap `min_k s₂ - max_k s₁` of `H'`. -/
noncomputable def lowerGap (μ κ ρ : ℝ) : ℝ :=
  sInf (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) - sSup (range fun k : ℝ × ℝ => S1 μ κ ρ k.1 k.2)
/-- Upper indirect gap `min_k s₃ - max_k s₂` of `H'`. -/
noncomputable def upperGap (μ κ ρ : ℝ) : ℝ :=
  sInf (range fun k : ℝ × ℝ => S3 μ κ ρ k.1 k.2) - sSup (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2)
/-- Width `w(ρ) = max_k s₂ - min_k s₂` of the middle band of `H'`. -/
noncomputable def wflat (μ κ ρ : ℝ) : ℝ :=
  sSup (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) - sInf (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2)

lemma S_at_zero {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) :
    S1 μ κ ρ 0 0 = -ρ ∧ S2 μ κ ρ 0 0 = 0 ∧ S3 μ κ ρ 0 0 = ρ := by
  obtain ⟨g1, g2⟩ := E_sorted μ κ ρ 0 0
  obtain ⟨e1, e2, e3⟩ := spectrum_at_zero hμ hκ hρ (kx := 0) (ky := 0)
    ⟨Real.cos_zero, Real.cos_zero⟩ g1 g2 (E_charpoly μ κ ρ 0 0)
  have hm : mfun μ 0 0 = 0 := by norm_num [mfun]
  rw [S1_eq, S2_eq, S3_eq, hm, e1, e2, e3]
  simp

/-- **Theorem `thm:three`(d), lower indirect gap** (main.tex line 370; app_three_band.tex line 65,
item 4, proof line 80): for every `ρ > 0` (no `ρ ≤ ρ₁` needed), `min_k s₂ = 0` and
`max_k s₁ = -ρ`, both attained at `k = 0`, so the lower indirect gap of `H'` is exactly `ρ`. -/
theorem lower_indirect {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) :
    IsLeast (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) 0 ∧
      IsGreatest (range fun k : ℝ × ℝ => S1 μ κ ρ k.1 k.2) (-ρ) ∧ lowerGap μ κ ρ = ρ := by
  obtain ⟨z1, z2, -⟩ := S_at_zero hμ hκ hρ
  have hloc : ∀ k : ℝ × ℝ, S1 μ κ ρ k.1 k.2 ≤ -ρ ∧ 0 ≤ S2 μ κ ρ k.1 k.2 := by
    intro k
    obtain ⟨g1, g2⟩ := S_sorted μ κ ρ k.1 k.2
    obtain ⟨l1, l2, -, -⟩ := loc_all hκ hρ (mfun_nonneg hμ k.1 k.2) (Qfun_nonneg k.1 k.2)
      (Qfun_of_mfun_zero hμ) g1 g2 (S_factor μ κ ρ k.1 k.2)
    exact ⟨l1, l2⟩
  have h2 : IsLeast (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) 0 := by
    refine ⟨⟨(0, 0), z2⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hloc k).2
  have h1 : IsGreatest (range fun k : ℝ × ℝ => S1 μ κ ρ k.1 k.2) (-ρ) := by
    refine ⟨⟨(0, 0), z1⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact (hloc k).1
  refine ⟨h2, h1, ?_⟩
  unfold lowerGap
  rw [h2.csInf_eq, h1.csSup_eq]
  ring

/-- Strict version of `D0_bound`: `D₀ > (κ-1) m ρ` when `m > 0`. -/
lemma D0_strict {μ κ ρ m Q : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ * ((κ + 3) * μ ^ 2 + cκ κ) ≤ 2 * μ) (hm : 0 < m) (hQ : 0 ≤ Q)
    (hlat : m * (2 * μ - m) ≤ μ ^ 2 * Q) :
    (κ - 1) * m * ρ < Q + 2 * (κ - 1) * m ^ 2 := by
  have hc := (cκ_facts hκ).1
  have hk1 : 0 < κ - 1 := by linarith
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hρμ : 0 ≤ ρ * μ ^ 2 := by positivity
  have hρ4 : ρ < 4 * μ := by
    have h1 : 0 ≤ ρ * ((κ + 3) * μ ^ 2) := by
      have : 0 < κ + 3 := by linarith
      positivity
    have h2 := mul_lt_mul_of_pos_left hc hρ
    nlinarith
  have hT : (κ - 1) * ρ * μ ^ 2 ≤ 2 * μ := by
    have := mul_nonneg hρ.le (by linarith : (0 : ℝ) ≤ cκ κ)
    nlinarith
  rcases le_or_gt m (2 * μ) with hm2 | hm2
  · have hid : 2 * μ * ((2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m) - (κ - 1) * ρ * μ ^ 2) =
        (2 * μ - m) * (2 * μ - (κ - 1) * ρ * μ ^ 2) +
          m * ((κ - 1) * μ ^ 2 * (4 * μ - ρ)) := by ring
    have h0 : 2 * μ * 0 < 2 * μ * ((2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m) -
        (κ - 1) * ρ * μ ^ 2) := by
      rw [hid, mul_zero]
      have a := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * μ - m)
        (by linarith : (0 : ℝ) ≤ 2 * μ - (κ - 1) * ρ * μ ^ 2)
      have b : 0 < m * ((κ - 1) * μ ^ 2 * (4 * μ - ρ)) :=
        mul_pos hm (mul_pos (mul_pos hk1 hμ2) (by linarith))
      linarith
    have hg0 := lt_of_mul_lt_mul_left h0 (by linarith : (0 : ℝ) ≤ 2 * μ)
    have hg : (κ - 1) * ρ * μ ^ 2 < 2 * μ - m + 2 * (κ - 1) * μ ^ 2 * m := by linarith
    have h3 := mul_lt_mul_of_pos_left hg hm
    have : μ ^ 2 * ((κ - 1) * m * ρ) < μ ^ 2 * (Q + 2 * (κ - 1) * m ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left this hμ2.le
  · have := mul_pos (mul_pos hk1 hm) (by linarith : (0 : ℝ) < 2 * m - ρ)
    nlinarith

/-- For `0 < ρ ≤ ρ₁`: `s₂ < ρ` at every `k`. -/
theorem S2_lt {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (kx ky : ℝ) : S2 μ κ ρ kx ky < ρ := by
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  have hF := S_factor μ κ ρ kx ky
  obtain ⟨l1, -, -, -⟩ := loc_all hκ hρ (mfun_nonneg hμ kx ky) (Qfun_nonneg kx ky)
    (Qfun_of_mfun_zero hμ) g1 g2 hF
  rcases (mfun_nonneg hμ kx ky).lt_or_eq with hm | hm
  · have hD := D0_strict hμ hκ hρ (ρ_bound hμ hκ hρ1) hm (Qfun_nonneg kx ky) (lattice μ kx ky)
    have v : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ < 0 := by
      have e : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ = ρ * ((κ - 1) * mfun μ kx ky * ρ -
          (Qfun kx ky + 2 * (κ - 1) * mfun μ kx ky ^ 2)) := by unfold Fcub; ring
      rw [e]
      exact mul_neg_of_pos_of_neg hρ (by linarith)
    rw [hF] at v
    rcases loc_neg g1 g2 v with h | h
    · exfalso; linarith
    · exact h.1
  · have hk := (mfun_eq_zero_iff hμ kx ky).mp hm.symm
    have := (flat_location hμ hκ hρ hρ1 kx ky g1 g2 (S_charpoly μ κ ρ kx ky)).2.2.2.2 hk
    rw [this.2.1]
    exact hρ

/-- **Theorem `thm:three`(d), upper indirect gap** (main.tex line 370; app_three_band.tex line 65,
item 4, proof line 80): for `0 < ρ ≤ ρ₁`, `min_k s₃ = ρ` (attained at `k = 0`), `max_k s₂` is
attained, `w(ρ) = max_k s₂`, and the upper indirect gap of `H'` is exactly `ρ - w(ρ)`; moreover
`0 ≤ w(ρ) < ρ`, so this gap is strictly positive (sharper than the paper's `≥ ρ(1 - C_w ρ)`). -/
theorem upper_indirect {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ) :
    IsLeast (range fun k : ℝ × ℝ => S3 μ κ ρ k.1 k.2) ρ ∧
      (∃ k : ℝ × ℝ, IsGreatest (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) (S2 μ κ ρ k.1 k.2)) ∧
      wflat μ κ ρ = sSup (range fun k : ℝ × ℝ => S2 μ κ ρ k.1 k.2) ∧
      upperGap μ κ ρ = ρ - wflat μ κ ρ ∧ 0 ≤ wflat μ κ ρ ∧ wflat μ κ ρ < ρ := by
  obtain ⟨-, -, z3⟩ := S_at_zero hμ hκ hρ
  obtain ⟨h2min, -, -⟩ := lower_indirect hμ hκ hρ
  have h3 : IsLeast (range fun k : ℝ × ℝ => S3 μ κ ρ k.1 k.2) ρ := by
    refine ⟨⟨(0, 0), z3⟩, ?_⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨g1, g2⟩ := S_sorted μ κ ρ k.1 k.2
    exact (flat_location hμ hκ hρ hρ1 k.1 k.2 g1 g2 (S_charpoly μ κ ρ k.1 k.2)).2.2.2.1
  obtain ⟨-, -, ⟨k, hk⟩⟩ := attain_pos hμ hκ hρ hρ1
  have hw : wflat μ κ ρ = S2 μ κ ρ k.1 k.2 := by
    unfold wflat
    rw [hk.csSup_eq, h2min.csInf_eq]
    ring
  have hlt : S2 μ κ ρ k.1 k.2 < ρ := S2_lt hμ hκ hρ hρ1 k.1 k.2
  have h0 : 0 ≤ S2 μ κ ρ k.1 k.2 := h2min.2 ⟨k, rfl⟩
  refine ⟨h3, ⟨k, hk⟩, by rw [hw, hk.csSup_eq], ?_, by rw [hw]; exact h0, by rw [hw]; exact hlt⟩
  unfold upperGap
  rw [h3.csInf_eq, hk.csSup_eq, hw]

/-! ## 11. The limit `w(ρ)/ρ² → b*` (Proposition `appT:prop:flat`(3)) -/

/-- `D₀ = |q|² + 2(κ-1)m²` (main.tex line 357). -/
def D0 (m Q κ : ℝ) : ℝ := Q + 2 * (κ - 1) * m ^ 2

/-- The values `2m/D₀` at `k ≠ 0` on the torus (`m(k) > 0` iff `k ≠ 0`). -/
noncomputable def bset (μ κ : ℝ) : Set ℝ :=
  {b | ∃ kx ky : ℝ, 0 < mfun μ kx ky ∧ b = 2 * mfun μ kx ky / D0 (mfun μ kx ky) (Qfun kx ky) κ}

/-- `b* = sup_{k ≠ 0} 2m/D₀` (main.tex line 370). -/
noncomputable def bstar (μ κ : ℝ) : ℝ := sSup (bset μ κ)

/-- The paper's explicit bound `max(3μ/2, 4.2/((κ-1)μ))` (main.tex line 370). -/
noncomputable def Cb (μ κ : ℝ) : ℝ := max (3 * μ / 2) (21 / 5 / ((κ - 1) * μ))

lemma D0_pos {m Q κ : ℝ} (hκ : 1 < κ) (hm : 0 < m) (hQ : 0 ≤ Q) : 0 < D0 m Q κ := by
  unfold D0
  have : 0 < 2 * (κ - 1) * m ^ 2 := mul_pos (mul_pos two_pos (by linarith)) (pow_pos hm 2)
  linarith

lemma two_m_le_box {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) {kx ky : ℝ} (hx : |kx| ≤ Real.pi)
    (hy : |ky| ≤ Real.pi) :
    2 * mfun μ kx ky ≤ Cb μ κ * D0 (mfun μ kx ky) (Qfun kx ky) κ := by
  unfold Cb
  have hk1 : 0 < κ - 1 := by linarith
  have hm0 := mfun_nonneg hμ kx ky
  have hQ0 := Qfun_nonneg kx ky
  have hD : Qfun kx ky ≤ D0 (mfun μ kx ky) (Qfun kx ky) κ := by
    unfold D0
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hk1.le) (sq_nonneg (mfun μ kx ky))
    linarith
  have hD2 : 2 * (κ - 1) * mfun μ kx ky ^ 2 ≤ D0 (mfun μ kx ky) (Qfun kx ky) κ := by
    unfold D0; linarith
  have hD0 : 0 ≤ D0 (mfun μ kx ky) (Qfun kx ky) κ := le_trans hQ0 hD
  rcases le_or_gt (kx ^ 2 + ky ^ 2) 1 with hl | hl
  · obtain ⟨-, hmU⟩ := elem_B1 hμ kx ky
    obtain ⟨-, -, hQl⟩ := elem_B2 kx ky
    have h2m : 2 * mfun μ kx ky ≤ 3 * μ / 2 * Qfun kx ky := by
      have := hQl hl
      nlinarith
    calc 2 * mfun μ kx ky ≤ 3 * μ / 2 * Qfun kx ky := h2m
      _ ≤ 3 * μ / 2 * D0 (mfun μ kx ky) (Qfun kx ky) κ :=
          mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
  · have hmL : 23 / 96 * μ ≤ mfun μ kx ky := by
      rw [mfun_eq]
      have c1 := Real.cos_le_one kx
      have c2 := Real.cos_le_one ky
      rcases le_or_gt (1 / 2) (kx ^ 2) with hx2 | hx2
      · have := one_sub_cos_ge_of_sq hx hx2
        nlinarith
      · have := one_sub_cos_ge_of_sq hy (by linarith)
        nlinarith
    have hkμ : 0 < (κ - 1) * μ := mul_pos hk1 hμ
    have hc : 21 / 5 / ((κ - 1) * μ) * ((κ - 1) * μ) = 21 / 5 := div_mul_cancel₀ _ hkμ.ne'
    have hc0 : 0 < 21 / 5 / ((κ - 1) * μ) := div_pos (by norm_num) hkμ
    have key : μ * (2 * mfun μ kx ky) ≤
        μ * (21 / 5 / ((κ - 1) * μ) * D0 (mfun μ kx ky) (Qfun kx ky) κ) := by
      have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD2 hc0.le) hμ.le
      have h1 : μ * (21 / 5 / ((κ - 1) * μ) * (2 * (κ - 1) * mfun μ kx ky ^ 2)) =
          2 * mfun μ kx ky ^ 2 * (21 / 5 / ((κ - 1) * μ) * ((κ - 1) * μ)) := by ring
      rw [h1, hc] at h2
      have h3 := mul_nonneg hm0 (by linarith : (0 : ℝ) ≤ 42 / 5 * mfun μ kx ky - 2 * μ)
      nlinarith
    calc 2 * mfun μ kx ky ≤ 21 / 5 / ((κ - 1) * μ) * D0 (mfun μ kx ky) (Qfun kx ky) κ :=
          le_of_mul_le_mul_left key hμ
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hD0

lemma two_m_le {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (kx ky : ℝ) :
    2 * mfun μ kx ky ≤ Cb μ κ * D0 (mfun μ kx ky) (Qfun kx ky) κ := by
  obtain ⟨c, hc, c1, s1⟩ := exists_rep kx
  obtain ⟨d, hd, c2, s2⟩ := exists_rep ky
  have hm : mfun μ c d = mfun μ kx ky := by unfold mfun; rw [c1, c2]
  have hQ : Qfun c d = Qfun kx ky := by unfold Qfun; rw [s1, s2]
  have := two_m_le_box hμ hκ (abs_le.2 ⟨hc.1, hc.2⟩) (abs_le.2 ⟨hd.1, hd.2⟩)
  rwa [hm, hQ] at this

lemma bset_bdd {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : BddAbove (bset μ κ) := by
  refine ⟨Cb μ κ, ?_⟩
  rintro _ ⟨kx, ky, hm, rfl⟩
  rw [div_le_iff₀ (D0_pos hκ hm (Qfun_nonneg kx ky))]
  exact two_m_le hμ hκ kx ky

lemma bset_nonempty {μ κ : ℝ} (hμ : 0 < μ) : (bset μ κ).Nonempty := by
  have hm : mfun μ Real.pi 0 = 2 * μ := by
    unfold mfun; rw [Real.cos_pi, Real.cos_zero]; ring
  exact ⟨_, Real.pi, 0, by rw [hm]; linarith, rfl⟩

theorem bstar_le {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : bstar μ κ ≤ Cb μ κ := by
  apply csSup_le (bset_nonempty hμ)
  rintro _ ⟨kx, ky, hm, rfl⟩
  rw [div_le_iff₀ (D0_pos hκ hm (Qfun_nonneg kx ky))]
  exact two_m_le hμ hκ kx ky

/-- Away from `k = 0` either `2m ≤ (3μ/2)|q|²` or `m ≥ (23/96) μ` (the two cases of
app_three_band.tex line 72), for every `k ∈ ℝ²`. -/
lemma dichotomy {μ : ℝ} (hμ : 0 < μ) (kx ky : ℝ) :
    2 * mfun μ kx ky ≤ 3 * μ / 2 * Qfun kx ky ∨ 23 / 96 * μ ≤ mfun μ kx ky := by
  obtain ⟨c, hc, c1, s1⟩ := exists_rep kx
  obtain ⟨d, hd, c2, s2⟩ := exists_rep ky
  have hm : mfun μ c d = mfun μ kx ky := by unfold mfun; rw [c1, c2]
  have hQ : Qfun c d = Qfun kx ky := by unfold Qfun; rw [s1, s2]
  rw [← hm, ← hQ]
  have hx : |c| ≤ Real.pi := abs_le.2 ⟨hc.1, hc.2⟩
  have hy : |d| ≤ Real.pi := abs_le.2 ⟨hd.1, hd.2⟩
  rcases le_or_gt (c ^ 2 + d ^ 2) 1 with hl | hl
  · left
    obtain ⟨-, hmU⟩ := elem_B1 hμ c d
    obtain ⟨-, -, hQl⟩ := elem_B2 c d
    have := hQl hl
    nlinarith
  · right
    rw [mfun_eq]
    have c1' := Real.cos_le_one c
    have c2' := Real.cos_le_one d
    rcases le_or_gt (1 / 2) (c ^ 2) with hx2 | hx2
    · have := one_sub_cos_ge_of_sq hx hx2
      nlinarith
    · have := one_sub_cos_ge_of_sq hy (by linarith)
      nlinarith

/-- `min(2m/|q|², 1/((κ-1)m))` with the paper's convention `2m/0 = +∞` (app_three_band.tex
line 61 to 63). -/
noncomputable def cwval (κ m Q : ℝ) : ℝ :=
  if Q = 0 then 1 / ((κ - 1) * m) else min (2 * m / Q) (1 / ((κ - 1) * m))

/-- The values of `min(2m/|q|², 1/((κ-1)m))` at `k ≠ 0`. -/
noncomputable def cwset (μ κ : ℝ) : Set ℝ :=
  {c | ∃ kx ky : ℝ, 0 < mfun μ kx ky ∧ c = cwval κ (mfun μ kx ky) (Qfun kx ky)}

/-- `C_w = sup_{k ≠ 0} min(2m/|q|², 1/((κ-1)m))` (app_three_band.tex line 61). -/
noncomputable def Cw (μ κ : ℝ) : ℝ := sSup (cwset μ κ)

lemma cwval_le_Cb {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (kx ky : ℝ) (hm : 0 < mfun μ kx ky) :
    cwval κ (mfun μ kx ky) (Qfun kx ky) ≤ Cb μ κ := by
  have hk1 : 0 < κ - 1 := by linarith
  have hkm : 0 < (κ - 1) * mfun μ kx ky := mul_pos hk1 hm
  have hkμ : 0 < (κ - 1) * μ := mul_pos hk1 hμ
  unfold cwval Cb
  rcases dichotomy hμ kx ky with h | h
  · have hQ : 0 < Qfun kx ky := by
      by_contra hQ
      push Not at hQ
      have := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 3 * μ / 2) hQ
      linarith
    rw [if_neg hQ.ne']
    have h1 : 2 * mfun μ kx ky / Qfun kx ky ≤ 3 * μ / 2 := by rw [div_le_iff₀ hQ]; exact h
    exact (min_le_left _ _).trans (h1.trans (le_max_left _ _))
  · have h1 : 1 / ((κ - 1) * mfun μ kx ky) ≤ 21 / 5 / ((κ - 1) * μ) := by
      rw [div_le_div_iff₀ hkm hkμ]
      have := mul_le_mul_of_nonneg_left (show μ ≤ 21 / 5 * mfun μ kx ky by linarith) hk1.le
      linarith
    split_ifs
    · exact h1.trans (le_max_right _ _)
    · exact (min_le_right _ _).trans (h1.trans (le_max_right _ _))

lemma cwset_bdd {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : BddAbove (cwset μ κ) := by
  refine ⟨Cb μ κ, ?_⟩
  rintro _ ⟨kx, ky, hm, rfl⟩
  exact cwval_le_Cb hμ hκ kx ky hm

lemma cwset_nonempty {μ κ : ℝ} (hμ : 0 < μ) : (cwset μ κ).Nonempty := by
  have hm : mfun μ Real.pi 0 = 2 * μ := by
    unfold mfun; rw [Real.cos_pi, Real.cos_zero]; ring
  exact ⟨_, Real.pi, 0, by rw [hm]; linarith, rfl⟩

lemma two_m_D0_le_cwval {κ m Q : ℝ} (hκ : 1 < κ) (hm : 0 < m) (hQ : 0 ≤ Q) :
    2 * m / D0 m Q κ ≤ cwval κ m Q := by
  have hD := D0_pos hκ hm hQ
  have hkm : 0 < (κ - 1) * m := mul_pos (by linarith) hm
  have hk2 := mul_nonneg (by linarith : (0 : ℝ) ≤ κ - 1) (sq_nonneg m)
  have h1 : 2 * m / D0 m Q κ ≤ 1 / ((κ - 1) * m) := by
    rw [div_le_div_iff₀ hD hkm]
    unfold D0
    nlinarith
  unfold cwval
  split_ifs with h0
  · exact h1
  · have hQ' : 0 < Q := lt_of_le_of_ne hQ (Ne.symm h0)
    have h2 : 2 * m / D0 m Q κ ≤ 2 * m / Q :=
      div_le_div_of_nonneg_left (by linarith) hQ' (by unfold D0; linarith)
    exact le_min h2 h1

theorem bstar_le_Cw {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : bstar μ κ ≤ Cw μ κ := by
  apply csSup_le (bset_nonempty hμ)
  rintro _ ⟨kx, ky, hm, rfl⟩
  have hmem : cwval κ (mfun μ kx ky) (Qfun kx ky) ≤ Cw μ κ :=
    le_csSup (cwset_bdd hμ hκ) ⟨kx, ky, hm, rfl⟩
  exact (two_m_D0_le_cwval hκ hm (Qfun_nonneg kx ky)).trans hmem

theorem Cw_le_Cb {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : Cw μ κ ≤ Cb μ κ := by
  apply csSup_le (cwset_nonempty hμ)
  rintro _ ⟨kx, ky, hm, rfl⟩
  exact cwval_le_Cb hμ hκ kx ky hm

/-- `b* ≥ μ` (app_three_band.tex line 78: `liminf_{k→0} 2m/D₀ ≥ μ`), along `k = (t, 0)`,
`t → 0⁺`. -/
theorem mu_le_bstar {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) : μ ≤ bstar μ κ := by
  have h1 : Tendsto (fun t : ℝ => 2 + |2 * (κ - 1) * μ ^ 2 - 1| * t ^ 2 / 2) (𝓝 0) (𝓝 2) := by
    have : Continuous (fun t : ℝ => 2 + |2 * (κ - 1) * μ ^ 2 - 1| * t ^ 2 / 2) := by fun_prop
    simpa using this.tendsto 0
  have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2 * μ) (𝓝 0) (𝓝 (2 * μ))).div h1
    two_ne_zero
  rw [show 2 * μ / 2 = μ by ring] at h2
  refine le_of_tendsto (h2.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0 : ℝ)) _) ?_
  have ev0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  filter_upwards [ev0, ev1] with t ht0 ht1
  show 2 * μ / (2 + |2 * (κ - 1) * μ ^ 2 - 1| * t ^ 2 / 2) ≤ bstar μ κ
  have hv := one_sub_cos_lower t
  have hvU := one_sub_cos_upper t
  have ht2 : 0 < t ^ 2 := by positivity
  have ht21 : t ^ 2 ≤ 1 := by nlinarith
  have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left ht21 ht2.le]
  have hv0 : 0 < 1 - Real.cos t := by nlinarith
  have hm : mfun μ t 0 = μ * (1 - Real.cos t) := by unfold mfun; rw [Real.cos_zero]; ring
  have hQ : Qfun t 0 = (1 - Real.cos t) * (1 + Real.cos t) := by
    unfold Qfun; rw [Real.sin_zero, Real.sin_sq]; ring
  have hmpos : 0 < mfun μ t 0 := by rw [hm]; exact mul_pos hμ hv0
  have hD := D0_pos hκ hmpos (Qfun_nonneg t 0)
  have hden : 0 < 2 + |2 * (κ - 1) * μ ^ 2 - 1| * t ^ 2 / 2 := by positivity
  have hmem : 2 * mfun μ t 0 / D0 (mfun μ t 0) (Qfun t 0) κ ≤ bstar μ κ :=
    le_csSup (bset_bdd hμ hκ) ⟨t, 0, hmpos, rfl⟩
  refine le_trans ?_ hmem
  rw [div_le_div_iff₀ hden hD]
  have hbv : (2 * (κ - 1) * μ ^ 2 - 1) * (1 - Real.cos t) ≤
      |2 * (κ - 1) * μ ^ 2 - 1| * (t ^ 2 / 2) :=
    calc (2 * (κ - 1) * μ ^ 2 - 1) * (1 - Real.cos t)
        ≤ |2 * (κ - 1) * μ ^ 2 - 1| * (1 - Real.cos t) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hv0.le
      _ ≤ |2 * (κ - 1) * μ ^ 2 - 1| * (t ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hvU (abs_nonneg _)
  have hX := mul_le_mul_of_nonneg_left hbv
    (mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * μ) hv0.le)
  rw [hm, hQ]
  unfold D0
  nlinarith

/-- **`b* ∈ [μ, C_w]` and `C_w ≤ max(3μ/2, 4.2/((κ-1)μ))`** (main.tex line 370;
app_three_band.tex lines 61 to 64, 72, 74, 78), with
`C_w = sup_{k≠0} min(2m/|q|², 1/((κ-1)m))` and the convention `2m/0 = +∞` (`cwval`). -/
theorem bstar_bounds {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) :
    μ ≤ bstar μ κ ∧ bstar μ κ ≤ Cw μ κ ∧ Cw μ κ ≤ max (3 * μ / 2) (21 / 5 / ((κ - 1) * μ)) :=
  ⟨mu_le_bstar hμ hκ, bstar_le_Cw hμ hκ, Cw_le_Cb hμ hκ⟩

/-- The root identity `s₂ D₀ = 2mρ² + (κ-3) m s₂² + s₂(s₂² - ρ²)` (app_three_band.tex line 76,
`N - D₀ = s₂((3-κ)m - s₂)`, combined with `s₂ (N + ρ²) = 2mρ²`, line 26). -/
lemma s2_identity {m Q ρ κ s₁ s₂ s₃ : ℝ}
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - s₁) * (σ - s₂) * (σ - s₃)) :
    s₂ * D0 m Q κ = 2 * m * ρ ^ 2 + (κ - 3) * m * s₂ ^ 2 + s₂ * (s₂ ^ 2 - ρ ^ 2) := by
  have h0 : Fcub m Q ρ κ s₂ = 0 := by rw [hF]; ring
  unfold Fcub at h0
  unfold D0
  linear_combination (-1 : ℝ) * h0

lemma upper_core {m Q ρ κ s b : ℝ} (hm : 0 ≤ m) (hs0 : 0 ≤ s) (hsρ : s ≤ ρ)
    (hD : 0 < D0 m Q κ) (h2m : 2 * m ≤ b * D0 m Q κ)
    (e : s * D0 m Q κ = 2 * m * ρ ^ 2 + (κ - 3) * m * s ^ 2 + s * (s ^ 2 - ρ ^ 2)) :
    s * (1 - |κ - 3| * b / 2 * ρ) ≤ b * ρ ^ 2 := by
  have h1 : (κ - 3) * m * s ^ 2 ≤ |κ - 3| * m * s ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hm) (sq_nonneg s)
  have hss : s ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hs0 hsρ 2
  have h2 : s * (s ^ 2 - ρ ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
  have hsr : s ^ 2 ≤ ρ * s := by nlinarith
  have h3 : |κ - 3| * m * s ^ 2 ≤ |κ - 3| * m * (ρ * s) :=
    mul_le_mul_of_nonneg_left hsr (mul_nonneg (abs_nonneg _) hm)
  have hρs : 0 ≤ ρ * s := mul_nonneg (le_trans hs0 hsρ) hs0
  have h4 : |κ - 3| * (ρ * s) / 2 * (2 * m) ≤ |κ - 3| * (ρ * s) / 2 * (b * D0 m Q κ) :=
    mul_le_mul_of_nonneg_left h2m (div_nonneg (mul_nonneg (abs_nonneg _) hρs) (by norm_num))
  have h5 : 2 * m * ρ ^ 2 ≤ b * D0 m Q κ * ρ ^ 2 := mul_le_mul_of_nonneg_right h2m (sq_nonneg ρ)
  have h6 : (s * (1 - |κ - 3| * b / 2 * ρ) - b * ρ ^ 2) * D0 m Q κ ≤ 0 := by nlinarith
  have := nonpos_of_mul_nonpos_left h6 hD
  linarith

lemma lower_core {m Q ρ κ s : ℝ} (hm : 0 ≤ m) (hs0 : 0 ≤ s) (hsρ : s ≤ ρ)
    (e : s * D0 m Q κ = 2 * m * ρ ^ 2 + (κ - 3) * m * s ^ 2 + s * (s ^ 2 - ρ ^ 2)) :
    2 * m * ρ ^ 2 ≤ s * (D0 m Q κ + ρ * (|κ - 3| * m + ρ)) := by
  have h4 : 0 ≤ (κ - 3) * s + ρ * |κ - 3| := by
    have a1 := mul_le_mul_of_nonneg_right (neg_abs_le (κ - 3)) hs0
    have a2 : |κ - 3| * s ≤ |κ - 3| * ρ := mul_le_mul_of_nonneg_left hsρ (abs_nonneg _)
    linarith
  have h5 : 0 ≤ m * s * ((κ - 3) * s + ρ * |κ - 3|) := mul_nonneg (mul_nonneg hm hs0) h4
  have h6 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  nlinarith

/-- Pointwise upper bound behind the limit: `s₂ (1 - |κ-3| b* ρ / 2) ≤ b* ρ²` at every `k`. -/
theorem s2_upper {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (hρ1 : ρ ≤ ρ₁ μ κ)
    (kx ky : ℝ) :
    S2 μ κ ρ kx ky * (1 - |κ - 3| * bstar μ κ / 2 * ρ) ≤ bstar μ κ * ρ ^ 2 := by
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  obtain ⟨-, h20, h2ρ, -, hk0⟩ := flat_location hμ hκ hρ hρ1 kx ky g1 g2 (S_charpoly μ κ ρ kx ky)
  have hb : μ ≤ bstar μ κ := mu_le_bstar hμ hκ
  rcases (mfun_nonneg hμ kx ky).lt_or_eq with hm | hm
  · have hD := D0_pos hκ hm (Qfun_nonneg kx ky)
    have hmem : 2 * mfun μ kx ky / D0 (mfun μ kx ky) (Qfun kx ky) κ ≤ bstar μ κ :=
      le_csSup (bset_bdd hμ hκ) ⟨kx, ky, hm, rfl⟩
    have h2m : 2 * mfun μ kx ky ≤ bstar μ κ * D0 (mfun μ kx ky) (Qfun kx ky) κ :=
      (div_le_iff₀ hD).mp hmem
    exact upper_core hm.le h20 h2ρ hD h2m (s2_identity (S_factor μ κ ρ kx ky))
  · have hk := (mfun_eq_zero_iff hμ kx ky).mp hm.symm
    rw [(hk0 hk).2.1, zero_mul]
    exact mul_nonneg (by linarith) (sq_nonneg ρ)

/-- **Two sided bound behind the limit** (app_three_band.tex line 78).  For `0 < ρ ≤ ρ₁`:
for every `k ≠ 0`, `2mρ² ≤ w(ρ) (D₀ + ρ(|κ-3| m + ρ))`, and
`w(ρ) (1 - |κ-3| b* ρ / 2) ≤ b* ρ²`.  The upper error is `O(ρ)`, uniform in `k`. -/
theorem width_two_sided {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) :
    (∀ kx ky : ℝ, 0 < mfun μ kx ky →
      2 * mfun μ kx ky * ρ ^ 2 ≤
        wflat μ κ ρ * (D0 (mfun μ kx ky) (Qfun kx ky) κ + ρ * (|κ - 3| * mfun μ kx ky + ρ))) ∧
      wflat μ κ ρ * (1 - |κ - 3| * bstar μ κ / 2 * ρ) ≤ bstar μ κ * ρ ^ 2 := by
  obtain ⟨-, ⟨k, hk⟩, hw, -, -, -⟩ := upper_indirect hμ hκ hρ hρ1
  have hwk : wflat μ κ ρ = S2 μ κ ρ k.1 k.2 := by rw [hw, hk.csSup_eq]
  refine ⟨fun kx ky hm => ?_, by rw [hwk]; exact s2_upper hμ hκ hρ hρ1 k.1 k.2⟩
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  obtain ⟨-, h20, h2ρ, -, -⟩ := flat_location hμ hκ hρ hρ1 kx ky g1 g2 (S_charpoly μ κ ρ kx ky)
  have hle : S2 μ κ ρ kx ky ≤ wflat μ κ ρ := by
    rw [hw]; exact le_csSup hk.bddAbove ⟨(kx, ky), rfl⟩
  have hc := lower_core hm.le h20 h2ρ (s2_identity (S_factor μ κ ρ kx ky))
  have hden : 0 ≤ D0 (mfun μ kx ky) (Qfun kx ky) κ + ρ * (|κ - 3| * mfun μ kx ky + ρ) := by
    have := D0_pos hκ hm (Qfun_nonneg kx ky)
    have : 0 ≤ ρ * (|κ - 3| * mfun μ kx ky + ρ) :=
      mul_nonneg hρ.le (add_nonneg (mul_nonneg (abs_nonneg _) hm.le) hρ.le)
    linarith
  exact hc.trans (mul_le_mul_of_nonneg_right hle hden)

/-- **Theorem `thm:three`(d), the limit** (main.tex line 370: "`w(ρ)/ρ² → sup_{k≠0} 2m/D₀`";
app_three_band.tex line 64, item 3, proof lines 74 to 78): `w(ρ)/ρ² → b*` as `ρ → 0⁺`. -/
theorem width_limit {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) :
    Tendsto (fun ρ => wflat μ κ ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 (bstar μ κ)) := by
  have hρ1pos : 0 < ρ₁ μ κ := by
    unfold ρ₁
    have hc := (cκ_facts hκ).1
    have : 0 < (κ + 3) * μ ^ 2 := mul_pos (by linarith) (pow_pos hμ 2)
    exact div_pos (by linarith) (by linarith)
  have ev0 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := self_mem_nhdsWithin
  have ev1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ μ κ := nhdsWithin_le_nhds (Iio_mem_nhds hρ1pos)
  have hAc : Tendsto (fun ρ : ℝ => 1 - |κ - 3| * bstar μ κ / 2 * ρ) (𝓝 0) (𝓝 1) := by
    have : Continuous (fun ρ : ℝ => 1 - |κ - 3| * bstar μ κ / 2 * ρ) := by fun_prop
    simpa using this.tendsto 0
  have ev2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < 1 - |κ - 3| * bstar μ κ / 2 * ρ :=
    nhdsWithin_le_nhds (hAc.eventually_const_lt one_pos)
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨b, ⟨kx, ky, hm, rfl⟩, hcb⟩ := exists_lt_of_lt_csSup (bset_nonempty (κ := κ) hμ) hc
    have hD := D0_pos hκ hm (Qfun_nonneg kx ky)
    have h1 : Tendsto (fun ρ : ℝ => D0 (mfun μ kx ky) (Qfun kx ky) κ +
        ρ * (|κ - 3| * mfun μ kx ky + ρ)) (𝓝 0) (𝓝 (D0 (mfun μ kx ky) (Qfun kx ky) κ)) := by
      have : Continuous (fun ρ : ℝ => D0 (mfun μ kx ky) (Qfun kx ky) κ +
          ρ * (|κ - 3| * mfun μ kx ky + ρ)) := by fun_prop
      simpa using this.tendsto 0
    have h2 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2 * mfun μ kx ky) (𝓝 0)
      (𝓝 (2 * mfun μ kx ky))).div h1 hD.ne'
    have ev3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), c < 2 * mfun μ kx ky / (D0 (mfun μ kx ky) (Qfun kx ky) κ +
        ρ * (|κ - 3| * mfun μ kx ky + ρ)) :=
      nhdsWithin_le_nhds (h2.eventually_const_lt hcb)
    filter_upwards [ev0, ev1, ev2, ev3] with ρ r0 r1 r2 r3
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have hden : 0 < D0 (mfun μ kx ky) (Qfun kx ky) κ + ρ * (|κ - 3| * mfun μ kx ky + ρ) := by
      have : 0 ≤ ρ * (|κ - 3| * mfun μ kx ky + ρ) :=
        mul_nonneg r0.le (add_nonneg (mul_nonneg (abs_nonneg _) hm.le) r0.le)
      linarith
    have key := (width_two_sided hμ hκ r0 r1.le).1 kx ky hm
    refine lt_of_lt_of_le r3 ?_
    show 2 * mfun μ kx ky / (D0 (mfun μ kx ky) (Qfun kx ky) κ +
      ρ * (|κ - 3| * mfun μ kx ky + ρ)) ≤ wflat μ κ ρ / ρ ^ 2
    rw [div_le_div_iff₀ hden hρ2]
    exact key
  · have h1 := (tendsto_const_nhds : Tendsto (fun _ : ℝ => bstar μ κ) (𝓝 0)
      (𝓝 (bstar μ κ))).div hAc one_ne_zero
    rw [div_one] at h1
    have ev3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), bstar μ κ / (1 - |κ - 3| * bstar μ κ / 2 * ρ) < c :=
      nhdsWithin_le_nhds (h1.eventually_lt_const hc)
    filter_upwards [ev0, ev1, ev2, ev3] with ρ r0 r1 r2 r3
    have hρ2 : 0 < ρ ^ 2 := by positivity
    have key := (width_two_sided hμ hκ r0 r1.le).2
    refine lt_of_le_of_lt ?_ r3
    show wflat μ κ ρ / ρ ^ 2 ≤ bstar μ κ / (1 - |κ - 3| * bstar μ κ / 2 * ρ)
    rw [div_le_div_iff₀ hρ2 r2]
    exact key

/-! ## 12. Non-vacuity at `μ = 1`, `κ = 2`, `ρ = 1/4` (`c₂ = 1`, `ρ₁ = 1/3`) -/

lemma cκ_two : cκ 2 = 1 := by
  unfold cκ
  rw [show (1 : ℝ) + 8 / (2 - 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

lemma ρ₁_one_two : ρ₁ 1 2 = 1 / 3 := by
  unfold ρ₁; rw [cκ_two]; norm_num

/-- The hypotheses `0 < μ`, `1 < κ`, `0 < ρ ≤ ρ₁` of every main theorem hold together at
`μ = 1`, `κ = 2`, `ρ = 1/4`. -/
theorem nonvacuous : 0 < (1 : ℝ) ∧ 1 < (2 : ℝ) ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ ρ₁ 1 2 := by
  rw [ρ₁_one_two]; norm_num

/-- The main theorems applied at the explicit instance. -/
theorem instance_check :
    |Wtot 1 2 (1 / 4) - Wtot 1 2 0| ≤ 2 * (1 / 4) ∧ 4 * (2 + 1) * 1 ≤ Wtot 1 2 0 ∧
      lowerGap 1 2 (1 / 4) = 1 / 4 ∧ upperGap 1 2 (1 / 4) = 1 / 4 - wflat 1 2 (1 / 4) ∧
      wflat 1 2 (1 / 4) < 1 / 4 ∧ (1 : ℝ) ≤ bstar 1 2 ∧
      Tendsto (fun ρ => wflat 1 2 ρ / ρ ^ 2) (𝓝[>] 0) (𝓝 (bstar 1 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := nonvacuous
  obtain ⟨-, -, -, -, a1, a2⟩ := thm_three_a_width h1 h2 h3 h4
  obtain ⟨-, -, -, u1, -, u2⟩ := upper_indirect h1 h2 h3 h4
  exact ⟨a1, a2, (lower_indirect h1 h2 h3).2.2, u1, u2, mu_le_bstar h1 h2, width_limit h1 h2⟩

end Qgeo.ThreeBandWidth

#print axioms Qgeo.ThreeBandWidth.sorted_unique
#print axioms Qgeo.ThreeBandWidth.isSortedSpec_unique
#print axioms Qgeo.ThreeBandWidth.flat_same_direct_gaps
#print axioms Qgeo.ThreeBandWidth.width_shift
#print axioms Qgeo.ThreeBandWidth.W0_lower
#print axioms Qgeo.ThreeBandWidth.thm_three_a_width
#print axioms Qgeo.ThreeBandWidth.lower_indirect
#print axioms Qgeo.ThreeBandWidth.upper_indirect
#print axioms Qgeo.ThreeBandWidth.bstar_bounds
#print axioms Qgeo.ThreeBandWidth.width_two_sided
#print axioms Qgeo.ThreeBandWidth.width_limit
#print axioms Qgeo.ThreeBandWidth.instance_check
