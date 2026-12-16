import Qgeo.ThreeBand
import Qgeo.ThreeBandWidth

/-!
# The three band family: Lemmas `lem:3interl`, `lem:3rho0`, `lem:3lattice`, `lem:3sign`, `lem:3vec`

Paper: `qgeo/paper/main.tex`, Appendix `app:three`, lines 716 to 790, and
`qgeo/paper/app_three_band.tex` (display `appT:eq:s2`, line 26; the step `u = V/N`, line 101).

All statements are about the objects of `Qgeo.ThreeBand` and `Qgeo.ThreeBandWidth`: the matrix
`H μ κ ρ kx ky`, `mfun`, `qfun`, `Qfun = |q|²`, the shifted cubic `Fcub` (`F(s) = det((s-m)-H)`),
`cκ`, `ρ₁`, `D0`, the sorted eigenvalues `E1 ≤ E2 ≤ E3` of `H(k)` and `S1 ≤ S2 ≤ S3` of
`H' = H + m·1` (so `S_j = E_j + m` is the paper's `s_j`), and `tp`, `tm`, `Sroot` (the spectrum at
`ρ = 0`).

## What was already in Lean before this file (audit)

* `lem:3interl`(1): only for `ρ > 0` and `κ > 1` (`ThreeBandWidth.loc_all`), and for `ρ = 0`
  (`ThreeBandWidth.E_zero`).  (2): nowhere.  (3): only for `0 < ρ ≤ ρ₁`, inside
  `ThreeBand.flat_s2_pointwise` (as `s₂ (κ-1) m ≤ ρ²`).
* `lem:3rho0`: the eigenvalues at `ρ = 0` (`E_zero`); not the identities for `g₊`, `g₋`.
* `lem:3lattice`: `ThreeBand.lattice` (the statement multiplied by `μ²`).
* `lem:3sign`(1): `loc_all`.  (2): only for `0 < ρ ≤ ρ₁` (`flat_location`), not the conditional
  form.  (3): only inside the proof of `gap_core`, not stated.
* `lem:3vec`: nothing.

## What this file adds

* `lem_3interl`: all three parts, for every real `ρ`; parts (1) and (2) for every real `κ`
  (the paper's standing `κ > 1` is not needed there), part (3) for `κ > 1`, `m > 0`.
* `lem_3rho0`: all of it.  The bound `min(g₊, g₋) ≥ D₀/(2S)` is stated for `k ≠ 0` only:
  at `k = 0`, `S = 0` and the paper's right side is `0/0`.
* `lem_3lattice`: the paper's form, divided by `μ²`.
* `lem_3sign_1`, `lem_3sign_2`, `lem_3sign_3`: the three identities for `F` and the three
  conditional root locations, for every `ρ > 0`.
* `lem_3vec`: for every real root `E` of `det(E - H)` (so for each of `E₁, E₂, E₃`) and every real
  `ρ`, `H V = E V` with `V = (ρ q̄, N_E, ρ(m - E))`; `|V|² = ρ²|q|² + N_E² + ρ²(m - E)²`;
  for `E = E₂`: `N ≥ |q|² ≥ 0`, and `V = 0 ↔ N = 0 ↔ (q = 0 ∧ E₂ = m)` for every real `ρ`.
* `vec_eq_zero_iff_origin`: for `0 < ρ ≤ ρ₁`, `V(k) = 0` exactly at `k = 0` on the torus
  (`cos kx = cos ky = 1`). This is the zero count used in the Chern number argument.
* `s2_formula`: the display `appT:eq:s2`, `s₂ = 2mρ²/(N + ρ²)` for every `ρ ≠ 0`.
* `vec_extra_zero`: outside the paper's range, for `ρ² ≥ 8(κ+1)μ²` the vector `V` also vanishes
  at `k = (π, 0)`; so the restriction on `ρ` in the zero count is necessary (a remark on the
  range, not an error of the paper, which uses `ρ ≤ ρ₁`).
* `instances`: every hypothesis of every theorem above holds together at `μ = 1`, `κ = 2`,
  `ρ = 1/8`, `k = (π/2, 0)` (and `ρ = 5`, `k = (π, 0)` for `vec_extra_zero`).

## What stays on paper

The Chern number itself (analyticity of `E₂` and `V`, the local frame `P e₁/|P e₁|`, the winding
of `q̄`, the zero count formula for `C`); Cauchy interlacing as such (replaced by sign tests).
-/

namespace Qgeo.ThreeBandLemmas

open Qgeo.ThreeBand Qgeo.ThreeBandWidth

/-! ## 1. Real cores: root location by sign tests -/

/-- Sum of the roots of `F`: `s₁ + s₂ + s₃ = (3 - κ) m`. -/
lemma root_sum {m Q ρ κ r₁ r₂ r₃ : ℝ}
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₁ + r₂ + r₃ = (3 - κ) * m := by
  have e1 := hF 1
  have e2 := hF (-1)
  have e0 := hF 0
  unfold Fcub at e1 e2 e0
  linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2 - e0

/-- Lemma `lem:3interl`(1), shifted: `s₁ ≤ 0 ≤ s₂ ≤ 2m ≤ s₃`, for every real `ρ`, `κ`,
whenever `m ≥ 0` and `|q|² ≥ 0`. -/
theorem interl_core {κ ρ m Q r₁ r₂ r₃ : ℝ} (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₁ ≤ 0 ∧ 0 ≤ r₂ ∧ r₂ ≤ 2 * m ∧ 2 * m ≤ r₃ := by
  have hsum := root_sum hF
  have hF0 : 0 ≤ Fcub m Q ρ κ 0 := by
    have e : Fcub m Q ρ κ 0 = 2 * m * ρ ^ 2 := by unfold Fcub; ring
    rw [e]; positivity
  have hF2 : Fcub m Q ρ κ (2 * m) ≤ 0 := by
    have e : Fcub m Q ρ κ (2 * m) = -(2 * m * Q) := by unfold Fcub; ring
    rw [e]; have := mul_nonneg hm hQ; linarith
  rw [hF] at hF0 hF2
  obtain ⟨a1, a2⟩ := loc_nonneg h12 h23 hF0
  rcases loc_nonpos h12 h23 hF2 with b | ⟨b1, b2⟩
  · have hm0 : m = 0 := by linarith
    subst hm0
    simp only [mul_zero] at hsum
    refine ⟨a1, ?_, ?_, ?_⟩ <;> linarith
  · rcases a2 with c | c
    · exact ⟨a1, c, b1, b2⟩
    · have hm0 : m = 0 := by linarith
      subst hm0
      simp only [mul_zero] at hsum
      refine ⟨a1, ?_, b1, b2⟩
      linarith

/-- Lemma `lem:3interl`(2), shifted: `s₁ ≤ -(κ - 1) m` for `κ ≥ 1`, every real `ρ`. -/
theorem interl2_core {κ ρ m Q r₁ r₂ r₃ : ℝ} (hκ : 1 ≤ κ) (hm : 0 ≤ m) (hQ : 0 ≤ Q)
    (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₁ ≤ -((κ - 1) * m) := by
  have e : Fcub m Q ρ κ (-((κ - 1) * m)) = m * ((κ - 1) * Q + (κ + 1) * ρ ^ 2) := by
    unfold Fcub; ring
  have h : 0 ≤ Fcub m Q ρ κ (-((κ - 1) * m)) := by
    rw [e]
    apply mul_nonneg hm
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ κ - 1) hQ
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ κ + 1) (sq_nonneg ρ)
    linarith
  rw [hF] at h
  exact (loc_nonneg h12 h23 h).1

/-- Lemma `lem:3interl`(3), shifted: `s₂ ≤ ρ²/((κ-1)m)` for `κ > 1`, `m > 0`, every real `ρ`. -/
theorem interl3_core {κ ρ m Q r₁ r₂ r₃ : ℝ} (hκ : 1 < κ) (hm : 0 < m) (hQ : 0 ≤ Q)
    (h12 : r₁ ≤ r₂) (h23 : r₂ ≤ r₃)
    (hF : ∀ σ, Fcub m Q ρ κ σ = (σ - r₁) * (σ - r₂) * (σ - r₃)) :
    r₂ ≤ ρ ^ 2 / ((κ - 1) * m) := by
  have hk1 : 0 < κ - 1 := by linarith
  have hkm : 0 < (κ - 1) * m := mul_pos hk1 hm
  have hr1 : r₁ < 0 := by
    have := interl2_core hκ.le hm.le hQ h12 h23 hF
    linarith
  obtain ⟨-, -, h2m, -⟩ := interl_core hm.le hQ h12 h23 hF
  obtain ⟨a, ha_def⟩ : ∃ a, a = ρ ^ 2 / ((κ - 1) * m) := ⟨_, rfl⟩
  rw [← ha_def]
  have ha : a * ((κ - 1) * m) = ρ ^ 2 := by rw [ha_def]; exact div_mul_cancel₀ _ hkm.ne'
  have ha0 : 0 ≤ a := by rw [ha_def]; exact div_nonneg (sq_nonneg ρ) hkm.le
  rcases le_or_gt a (2 * m) with hle | hgt
  · have hFa : Fcub m Q ρ κ a ≤ 0 := by
      have e : Fcub m Q ρ κ a = a ^ 2 * (a - 2 * m) - a * Q := by
        unfold Fcub; linear_combination (a - 2 * m) * ha
      rw [e]
      have := mul_nonneg (sq_nonneg a) (by linarith : 0 ≤ 2 * m - a)
      have := mul_nonneg ha0 hQ
      nlinarith
    rw [hF] at hFa
    rcases loc_nonpos h12 h23 hFa with h | h
    · exfalso; linarith
    · exact h.1
  · linarith

/-! ## 2. Lemma `lem:3interl` -/

/-- **Lemma `lem:3interl`** (main.tex lines 716 to 721), all three parts, for every real `ρ`.
(1) `E₁ ≤ -m ≤ E₂ ≤ m ≤ E₃`; (2) `E₁ ≤ -κm`; both for every real `κ`.
(3) if `κ > 1` and `m > 0` then `E₂ ≤ -m + ρ²/((κ-1)m)`.
The paper's proof uses Cauchy interlacing; here sign tests of `F` replace it. -/
theorem lem_3interl {μ κ : ℝ} (hμ : 0 < μ) (ρ kx ky : ℝ) :
    E1 μ κ ρ kx ky ≤ -mfun μ kx ky ∧ -mfun μ kx ky ≤ E2 μ κ ρ kx ky ∧
      E2 μ κ ρ kx ky ≤ mfun μ kx ky ∧ mfun μ kx ky ≤ E3 μ κ ρ kx ky ∧
      E1 μ κ ρ kx ky ≤ -(κ * mfun μ kx ky) ∧
      (1 < κ → 0 < mfun μ kx ky →
        E2 μ κ ρ kx ky ≤ -mfun μ kx ky + ρ ^ 2 / ((κ - 1) * mfun μ kx ky)) := by
  obtain ⟨g1, g2⟩ := E_sorted μ κ ρ kx ky
  have hF := E_factor μ κ ρ kx ky
  have hm := mfun_nonneg hμ kx ky
  have hQ := Qfun_nonneg kx ky
  obtain ⟨c1, c2, c3, c4⟩ := interl_core hm hQ (by linarith) (by linarith) hF
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, fun hκ hmp => ?_⟩
  · rcases le_or_gt 1 κ with hκ | hκ
    · have := interl2_core hκ hm hQ (by linarith) (by linarith) hF
      linarith
    · have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - κ) hm
      linarith
  · have := interl3_core hκ hmp hQ (by linarith) (by linarith) hF
    linarith

/-! ## 3. Lemma `lem:3rho0` -/

/-- `S = (((κ+1)m/2)² + |q|²)^{1/2}` (main.tex line 712). -/
noncomputable def Shalf (μ κ kx ky : ℝ) : ℝ :=
  Real.sqrt (((κ + 1) * mfun μ kx ky / 2) ^ 2 + Qfun kx ky)
/-- `ε₊ = (1-κ)m/2 + S`. -/
noncomputable def epsP (μ κ kx ky : ℝ) : ℝ := (1 - κ) * mfun μ kx ky / 2 + Shalf μ κ kx ky
/-- `ε₋ = (1-κ)m/2 - S`. -/
noncomputable def epsM (μ κ kx ky : ℝ) : ℝ := (1 - κ) * mfun μ kx ky / 2 - Shalf μ κ kx ky
/-- `g₊ = ε₊ + m`. -/
noncomputable def gP (μ κ kx ky : ℝ) : ℝ := epsP μ κ kx ky + mfun μ kx ky
/-- `g₋ = -m - ε₋`. -/
noncomputable def gM (μ κ kx ky : ℝ) : ℝ := -mfun μ kx ky - epsM μ κ kx ky

lemma Shalf_eq (μ κ kx ky : ℝ) :
    Shalf μ κ kx ky = Sroot (mfun μ kx ky) (Qfun kx ky) κ / 2 := by
  have hQ := Qfun_nonneg kx ky
  have hS0 : 0 ≤ Sroot (mfun μ kx ky) (Qfun kx ky) κ / 2 :=
    div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have e : ((κ + 1) * mfun μ kx ky / 2) ^ 2 + Qfun kx ky =
      (Sroot (mfun μ kx ky) (Qfun kx ky) κ / 2) ^ 2 := by
    have h := Sroot_sq (m := mfun μ kx ky) (κ := κ) hQ
    linear_combination (-1 / 4 : ℝ) * h
  unfold Shalf
  rw [e, Real.sqrt_sq hS0]

lemma Shalf_sq (μ κ kx ky : ℝ) :
    Shalf μ κ kx ky ^ 2 = ((κ + 1) * mfun μ kx ky / 2) ^ 2 + Qfun kx ky :=
  Real.sq_sqrt (by have := Qfun_nonneg kx ky; positivity)

/-- **Lemma `lem:3rho0`** (main.tex lines 739 to 744). At `ρ = 0` the sorted eigenvalues are
`(ε₋, -m, ε₊)` with `ε₋ ≤ -m ≤ ε₊`; `g₊g₋ = D₀`, `g₊ + g₋ = 2S`, `g₋ - g₊ = (κ-3)m`; at every
`k ≠ 0` (on the torus: not `cos kx = cos ky = 1`) `g₊ > 0`, `g₋ > 0` and
`min(g₊, g₋) ≥ D₀/(2S)`; at `k = 0`, `g₊ = g₋ = 0`.
Difference from the paper: the bound `min(g₊, g₋) ≥ D₀/(2S)` is stated for `k ≠ 0` only; at
`k = 0` it reads `0 ≥ 0/0`. -/
theorem lem_3rho0 {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (kx ky : ℝ) :
    E1 μ κ 0 kx ky = epsM μ κ kx ky ∧ E2 μ κ 0 kx ky = -mfun μ kx ky ∧
      E3 μ κ 0 kx ky = epsP μ κ kx ky ∧
      epsM μ κ kx ky ≤ -mfun μ kx ky ∧ -mfun μ kx ky ≤ epsP μ κ kx ky ∧
      gP μ κ kx ky * gM μ κ kx ky = D0 (mfun μ kx ky) (Qfun kx ky) κ ∧
      gP μ κ kx ky + gM μ κ kx ky = 2 * Shalf μ κ kx ky ∧
      gM μ κ kx ky - gP μ κ kx ky = (κ - 3) * mfun μ kx ky ∧
      (¬ (Real.cos kx = 1 ∧ Real.cos ky = 1) →
        0 < gP μ κ kx ky ∧ 0 < gM μ κ kx ky ∧
        D0 (mfun μ kx ky) (Qfun kx ky) κ / (2 * Shalf μ κ kx ky) ≤
          min (gP μ κ kx ky) (gM μ κ kx ky)) ∧
      (Real.cos kx = 1 ∧ Real.cos ky = 1 → gP μ κ kx ky = 0 ∧ gM μ κ kx ky = 0) := by
  obtain ⟨z1, z2, z3⟩ := E_zero hμ hκ kx ky
  obtain ⟨g1, g2⟩ := E_sorted μ κ 0 kx ky
  have hS := Shalf_eq μ κ kx ky
  have hS2 := Shalf_sq μ κ kx ky
  have hS0 : 0 ≤ Shalf μ κ kx ky := Real.sqrt_nonneg _
  have hm := mfun_nonneg hμ kx ky
  have hQ := Qfun_nonneg kx ky
  have e1 : E1 μ κ 0 kx ky = epsM μ κ kx ky := by
    rw [z1]; unfold epsM tm; rw [hS]; ring
  have e3 : E3 μ κ 0 kx ky = epsP μ κ kx ky := by
    rw [z3]; unfold epsP tp; rw [hS]; ring
  have hprod : gP μ κ kx ky * gM μ κ kx ky = D0 (mfun μ kx ky) (Qfun kx ky) κ := by
    unfold gP gM epsP epsM D0
    linear_combination hS2
  have hsum : gP μ κ kx ky + gM μ κ kx ky = 2 * Shalf μ κ kx ky := by
    unfold gP gM epsP epsM; ring
  have hdiff : gM μ κ kx ky - gP μ κ kx ky = (κ - 3) * mfun μ kx ky := by
    unfold gP gM epsP epsM; ring
  refine ⟨e1, z2, e3, by rw [← e1, ← z2]; exact g1, by rw [← e3, ← z2]; exact g2, hprod, hsum,
    hdiff, fun hk => ?_, fun hk => ?_⟩
  · have hmp : 0 < mfun μ kx ky := by
      rcases hm.lt_or_eq with h | h
      · exact h
      · exact absurd ((mfun_eq_zero_iff hμ kx ky).mp h.symm) hk
    have hD := D0_pos hκ hmp hQ
    have hgP : 0 < gP μ κ kx ky := by
      rcases le_or_gt (gP μ κ kx ky) 0 with h | h
      · exfalso
        rcases le_or_gt (gM μ κ kx ky) 0 with h' | h'
        · have hz : gP μ κ kx ky = 0 := by linarith
          rw [hz, zero_mul] at hprod
          linarith
        · nlinarith [mul_nonneg (neg_nonneg.mpr h) h'.le]
      · exact h
    have hgM : 0 < gM μ κ kx ky := by
      rcases le_or_gt (gM μ κ kx ky) 0 with h | h
      · exfalso
        nlinarith [mul_nonneg hgP.le (neg_nonneg.mpr h)]
      · exact h
    have h2S : 0 < 2 * Shalf μ κ kx ky := by linarith
    refine ⟨hgP, hgM, le_min ?_ ?_⟩
    · rw [div_le_iff₀ h2S, ← hsum, ← hprod]
      nlinarith [sq_nonneg (gP μ κ kx ky)]
    · rw [div_le_iff₀ h2S, ← hsum, ← hprod]
      nlinarith [sq_nonneg (gM μ κ kx ky)]
  · have hm0 : mfun μ kx ky = 0 := (mfun_eq_zero_iff hμ kx ky).mpr hk
    have hQ0 : Qfun kx ky = 0 := Qfun_of_mfun_zero hμ hm0
    have hSz : Shalf μ κ kx ky = 0 := by
      unfold Shalf; rw [hm0, hQ0]; simp
    unfold gP gM epsP epsM
    rw [hSz, hm0]
    constructor <;> ring

/-! ## 4. Lemma `lem:3lattice` in the paper's form -/

/-- **Lemma `lem:3lattice`** (main.tex lines 748 to 753): `|q|² ≥ m(2μ - m)/μ²` for `μ > 0`
(`ThreeBand.lattice` is the same statement multiplied by `μ²`). -/
theorem lem_3lattice {μ : ℝ} (hμ : 0 < μ) (kx ky : ℝ) :
    mfun μ kx ky * (2 * μ - mfun μ kx ky) / μ ^ 2 ≤ Qfun kx ky := by
  rw [div_le_iff₀ (by positivity)]
  have := lattice μ kx ky
  linarith

/-! ## 5. Lemma `lem:3sign` -/

/-- **Lemma `lem:3sign`(1)** (main.tex line 757): `F(-ρ) = ρ[D₀ + (κ-1)mρ] ≥ 0` and `s₁ ≤ -ρ`. -/
theorem lem_3sign_1 {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (-ρ) =
        ρ * (D0 (mfun μ kx ky) (Qfun kx ky) κ + (κ - 1) * mfun μ kx ky * ρ) ∧
      0 ≤ Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (-ρ) ∧ S1 μ κ ρ kx ky ≤ -ρ := by
  have hm := mfun_nonneg hμ kx ky
  have hQ := Qfun_nonneg kx ky
  have e : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (-ρ) =
      ρ * (D0 (mfun μ kx ky) (Qfun kx ky) κ + (κ - 1) * mfun μ kx ky * ρ) := by
    unfold Fcub D0; ring
  have h0 : 0 ≤ Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (-ρ) := by
    rw [e]
    apply mul_nonneg hρ.le
    unfold D0
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ κ - 1) (sq_nonneg (mfun μ kx ky))
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ κ - 1) hm) hρ.le
    linarith
  refine ⟨e, h0, ?_⟩
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  have h0' := h0
  rw [S_factor] at h0'
  exact (loc_nonneg g1 g2 h0').1

/-- **Lemma `lem:3sign`(2)** (main.tex line 758): `F(ρ) = ρ[(κ-1)mρ - D₀]`, and if
`D₀ ≥ (κ-1)mρ` then `s₂ ≤ ρ ≤ s₃`. For every `ρ > 0` (no `ρ ≤ ρ₁`). -/
theorem lem_3sign_2 {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ =
        ρ * ((κ - 1) * mfun μ kx ky * ρ - D0 (mfun μ kx ky) (Qfun kx ky) κ) ∧
      ((κ - 1) * mfun μ kx ky * ρ ≤ D0 (mfun μ kx ky) (Qfun kx ky) κ →
        S2 μ κ ρ kx ky ≤ ρ ∧ ρ ≤ S3 μ κ ρ kx ky) := by
  have e : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ =
      ρ * ((κ - 1) * mfun μ kx ky * ρ - D0 (mfun μ kx ky) (Qfun kx ky) κ) := by
    unfold Fcub D0; ring
  refine ⟨e, fun hD => ?_⟩
  obtain ⟨-, -, h1⟩ := lem_3sign_1 hμ hκ hρ kx ky
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  have v : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ ρ ≤ 0 := by
    rw [e]; exact mul_nonpos_of_nonneg_of_nonpos hρ.le (by linarith)
  rw [S_factor] at v
  rcases loc_nonpos g1 g2 v with h | h
  · exfalso; linarith
  · exact h

/-- **Lemma `lem:3sign`(3)** (main.tex line 759): `F(ρ + 2m) = (κ+3)mρ² + 2(κ+1)m²ρ -
(ρ + 2m)|q|²`, and if `|q|² ≥ (κ+3)mρ` then `s₂ ≤ ρ + 2m ≤ s₃`. For every `ρ > 0`. -/
theorem lem_3sign_3 {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ) (kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (ρ + 2 * mfun μ kx ky) =
        (κ + 3) * mfun μ kx ky * ρ ^ 2 + 2 * (κ + 1) * mfun μ kx ky ^ 2 * ρ -
          (ρ + 2 * mfun μ kx ky) * Qfun kx ky ∧
      ((κ + 3) * mfun μ kx ky * ρ ≤ Qfun kx ky →
        S2 μ κ ρ kx ky ≤ ρ + 2 * mfun μ kx ky ∧ ρ + 2 * mfun μ kx ky ≤ S3 μ κ ρ kx ky) := by
  have hm := mfun_nonneg hμ kx ky
  have e : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (ρ + 2 * mfun μ kx ky) =
      (κ + 3) * mfun μ kx ky * ρ ^ 2 + 2 * (κ + 1) * mfun μ kx ky ^ 2 * ρ -
        (ρ + 2 * mfun μ kx ky) * Qfun kx ky := by
    unfold Fcub; ring
  refine ⟨e, fun hQ => ?_⟩
  obtain ⟨-, -, h1⟩ := lem_3sign_1 hμ hκ hρ kx ky
  obtain ⟨g1, g2⟩ := S_sorted μ κ ρ kx ky
  have v : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (ρ + 2 * mfun μ kx ky) ≤ 0 := by
    have e' : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (ρ + 2 * mfun μ kx ky) =
        -(4 * mfun μ kx ky ^ 2 * ρ) -
          (ρ + 2 * mfun μ kx ky) * (Qfun kx ky - (κ + 3) * mfun μ kx ky * ρ) := by
      unfold Fcub; ring
    rw [e']
    have a := mul_nonneg (by linarith : (0 : ℝ) ≤ ρ + 2 * mfun μ kx ky)
      (by linarith : (0 : ℝ) ≤ Qfun kx ky - (κ + 3) * mfun μ kx ky * ρ)
    have b := mul_nonneg (sq_nonneg (mfun μ kx ky)) hρ.le
    linarith
  rw [S_factor] at v
  rcases loc_nonpos g1 g2 v with h | h
  · exfalso; linarith
  · exact h

/-! ## 6. Lemma `lem:3vec`: the eigenvector -/

/-- `N_E = |q|² + (m - E)(E + κ m)` (main.tex line 729). -/
noncomputable def Nfun (μ κ kx ky E : ℝ) : ℝ :=
  Qfun kx ky + (mfun μ kx ky - E) * (E + κ * mfun μ kx ky)

/-- `V = (ρ q̄, N_E, ρ (m - E))` (main.tex line 777). -/
noncomputable def Vvec (μ κ ρ kx ky E : ℝ) : Fin 3 → ℂ :=
  ![(ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky), (Nfun μ κ kx ky E : ℂ),
    (ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ)]

lemma q_mul_conj (kx ky : ℝ) :
    qfun kx ky * (starRingEnd ℂ) (qfun kx ky) = (Qfun kx ky : ℂ) := by
  rw [Complex.mul_conj, qfun, Complex.normSq_add_mul_I]; rfl

lemma normSq_q (kx ky : ℝ) : Complex.normSq (qfun kx ky) = Qfun kx ky := by
  rw [qfun, Complex.normSq_add_mul_I]; rfl

lemma q_eq_zero_iff (kx ky : ℝ) : qfun kx ky = 0 ↔ Qfun kx ky = 0 := by
  rw [← normSq_q, Complex.normSq_eq_zero]

/-- Lemma `lem:3char`, second form (main.tex line 727): `F(E + m) = -(E + m) N_E + ρ²(m - E)`. -/
lemma Fcub_N (μ κ ρ kx ky E : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E + mfun μ kx ky) =
      -(E + mfun μ kx ky) * Nfun μ κ kx ky E + ρ ^ 2 * (mfun μ kx ky - E) := by
  unfold Fcub Nfun; ring

/-- **Lemma `lem:3vec`, eigenvector part** (main.tex lines 776 to 780): for every real root `E`
of `det(E - H)` (equivalently `F(E + m) = 0`) and every real `ρ`, `μ`, `κ`, `k`:
`H V = E V` with `V = (ρ q̄, N_E, ρ(m - E))`. -/
theorem vec_eigen {μ κ ρ kx ky E : ℝ}
    (hE : Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E + mfun μ kx ky) = 0) :
    (H μ κ ρ kx ky).mulVec (Vvec μ κ ρ kx ky E) = (E : ℂ) • Vvec μ κ ρ kx ky E := by
  have hqq := q_mul_conj kx ky
  have h2 : -(E + mfun μ kx ky) * Nfun μ κ kx ky E + ρ ^ 2 * (mfun μ kx ky - E) = 0 := by
    have := Fcub_N μ κ ρ kx ky E; linarith
  have h2c : (-(E + mfun μ kx ky) * Nfun μ κ kx ky E + ρ ^ 2 * (mfun μ kx ky - E) : ℝ) =
      ((0 : ℝ) : ℂ) := congrArg (fun x : ℝ => (x : ℂ)) h2
  push_cast at h2c
  funext i
  fin_cases i
  · show (∑ j : Fin 3, H μ κ ρ kx ky 0 j * Vvec μ κ ρ kx ky E j) =
      (E : ℂ) * Vvec μ κ ρ kx ky E 0
    rw [Fin.sum_univ_three]
    show (mfun μ kx ky : ℂ) * ((ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky)) +
        0 * (Nfun μ κ kx ky E : ℂ) +
        -(starRingEnd ℂ) (qfun kx ky) * ((ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ)) =
      (E : ℂ) * ((ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky))
    push_cast; ring
  · show (∑ j : Fin 3, H μ κ ρ kx ky 1 j * Vvec μ κ ρ kx ky E j) =
      (E : ℂ) * Vvec μ κ ρ kx ky E 1
    rw [Fin.sum_univ_three]
    show (0 : ℂ) * ((ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky)) +
        -(mfun μ kx ky : ℂ) * (Nfun μ κ kx ky E : ℂ) +
        (ρ : ℂ) * ((ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ)) =
      (E : ℂ) * (Nfun μ κ kx ky E : ℂ)
    push_cast
    linear_combination h2c
  · show (∑ j : Fin 3, H μ κ ρ kx ky 2 j * Vvec μ κ ρ kx ky E j) =
      (E : ℂ) * Vvec μ κ ρ kx ky E 2
    rw [Fin.sum_univ_three]
    show -(qfun kx ky) * ((ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky)) +
        (ρ : ℂ) * (Nfun μ κ kx ky E : ℂ) +
        -((κ : ℂ) * (mfun μ kx ky : ℂ)) * ((ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ)) =
      (E : ℂ) * ((ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ))
    unfold Nfun
    push_cast
    linear_combination (-(ρ : ℂ)) * hqq

/-- `E₂(k)` is a root: `F(E₂ + m) = 0` (likewise `E₁`, `E₃`). -/
lemma E2_root (μ κ ρ kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E2 μ κ ρ kx ky + mfun μ kx ky) = 0 := by
  rw [E_factor]; ring

lemma E1_root (μ κ ρ kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E1 μ κ ρ kx ky + mfun μ kx ky) = 0 := by
  rw [E_factor]; ring

lemma E3_root (μ κ ρ kx ky : ℝ) :
    Fcub (mfun μ kx ky) (Qfun kx ky) ρ κ (E3 μ κ ρ kx ky + mfun μ kx ky) = 0 := by
  rw [E_factor]; ring

/-- The squared Euclidean norm `|V|² = Σ |V_i|² = ρ²|q|² + N_E² + ρ²(m - E)²`, for every `E`.
Dividing by `N_E²` gives `|u|² = 1 + ρ²(|A|² + |B|²)` for `u = V/N` (app_three_band.tex
line 103). -/
theorem vec_normSq (μ κ ρ kx ky E : ℝ) :
    ∑ i, Complex.normSq (Vvec μ κ ρ kx ky E i) =
      ρ ^ 2 * Qfun kx ky + Nfun μ κ kx ky E ^ 2 + ρ ^ 2 * (mfun μ kx ky - E) ^ 2 := by
  rw [Fin.sum_univ_three]
  show Complex.normSq ((ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky)) +
      Complex.normSq (Nfun μ κ kx ky E : ℂ) +
      Complex.normSq ((ρ : ℂ) * ((mfun μ kx ky - E : ℝ) : ℂ)) = _
  simp only [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_ofReal, normSq_q]
  ring

/-- **Lemma `lem:3vec`, `N ≥ |q|² ≥ 0`** (main.tex line 777), for `E = E₂`, every real `ρ`,
`κ ≥ 1`. -/
theorem N_ge {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 ≤ κ) (ρ kx ky : ℝ) :
    Qfun kx ky ≤ Nfun μ κ kx ky (E2 μ κ ρ kx ky) ∧ 0 ≤ Qfun kx ky := by
  obtain ⟨-, a2, a3, -⟩ := lem_3interl (κ := κ) hμ ρ kx ky
  have hm := mfun_nonneg hμ kx ky
  have hk := mul_le_mul_of_nonneg_right hκ hm
  have : 0 ≤ (mfun μ kx ky - E2 μ κ ρ kx ky) * (E2 μ κ ρ kx ky + κ * mfun μ kx ky) :=
    mul_nonneg (by linarith) (by linarith)
  unfold Nfun
  exact ⟨by linarith, Qfun_nonneg kx ky⟩

/-- **Lemma `lem:3vec`, the zeros of `N`** (main.tex line 777): for `E = E₂`, `κ > 1`, every real
`ρ`: `N = 0` if and only if `q = 0` and `E₂ = m`. -/
theorem N_eq_zero_iff {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (ρ kx ky : ℝ) :
    Nfun μ κ kx ky (E2 μ κ ρ kx ky) = 0 ↔ qfun kx ky = 0 ∧ E2 μ κ ρ kx ky = mfun μ kx ky := by
  obtain ⟨-, a2, a3, -⟩ := lem_3interl (κ := κ) hμ ρ kx ky
  have hm := mfun_nonneg hμ kx ky
  have hQ := Qfun_nonneg kx ky
  have hk1 : 0 < κ - 1 := by linarith
  have hX : 0 ≤ (mfun μ kx ky - E2 μ κ ρ kx ky) * (E2 μ κ ρ kx ky + κ * mfun μ kx ky) := by
    have := mul_le_mul_of_nonneg_right hκ.le hm
    exact mul_nonneg (by linarith) (by linarith)
  rw [q_eq_zero_iff]
  constructor
  · intro hN
    unfold Nfun at hN
    have hQ0 : Qfun kx ky = 0 := by linarith
    have hX0 : (mfun μ kx ky - E2 μ κ ρ kx ky) * (E2 μ κ ρ kx ky + κ * mfun μ kx ky) = 0 := by
      linarith
    refine ⟨hQ0, ?_⟩
    rcases mul_eq_zero.mp hX0 with h | h
    · linarith
    · have h1 : (κ - 1) * mfun μ kx ky ≤ 0 := by linarith
      have h2 := mul_nonneg hk1.le hm
      have h3 : (κ - 1) * mfun μ kx ky = 0 := le_antisymm h1 h2
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exfalso; linarith
      · rw [h4] at h ⊢
        linarith
  · rintro ⟨hQ0, hE⟩
    unfold Nfun
    rw [hQ0, hE]; ring

/-- **Lemma `lem:3vec`, the zeros of `V`** (main.tex line 777): for `E = E₂`, `κ > 1`, every real
`ρ`: `V = 0` if and only if `N = 0`, if and only if `q = 0` and `E₂ = m`. -/
theorem vec_eq_zero_iff {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (ρ kx ky : ℝ) :
    (Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) = 0 ↔ Nfun μ κ kx ky (E2 μ κ ρ kx ky) = 0) ∧
      (Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) = 0 ↔
        qfun kx ky = 0 ∧ E2 μ κ ρ kx ky = mfun μ kx ky) := by
  have hN := N_eq_zero_iff hμ hκ ρ kx ky
  have key : Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) = 0 ↔ Nfun μ κ kx ky (E2 μ κ ρ kx ky) = 0 := by
    constructor
    · intro hV
      have h1 := congrFun hV 1
      change ((Nfun μ κ kx ky (E2 μ κ ρ kx ky) : ℝ) : ℂ) = 0 at h1
      exact_mod_cast h1
    · intro h0
      obtain ⟨hq, hE⟩ := hN.mp h0
      funext i
      fin_cases i
      · show (ρ : ℂ) * (starRingEnd ℂ) (qfun kx ky) = 0
        rw [hq]; simp
      · show ((Nfun μ κ kx ky (E2 μ κ ρ kx ky) : ℝ) : ℂ) = 0
        rw [h0]; simp
      · show (ρ : ℂ) * ((mfun μ kx ky - E2 μ κ ρ kx ky : ℝ) : ℂ) = 0
        rw [hE]; simp
  exact ⟨key, key.trans hN⟩

/-- **Lemma `lem:3vec`**, the eigenvector of the middle band (main.tex lines 776 to 777), for
`μ > 0`, `κ > 1`, every real `ρ`: `H V = E₂ V`; `N ≥ |q|² ≥ 0`; `V = 0 ↔ (q = 0 ∧ E₂ = m)`; and
`|V|² = ρ²|q|² + N² + ρ²(m - E₂)²`. -/
theorem lem_3vec {μ κ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (ρ kx ky : ℝ) :
    (H μ κ ρ kx ky).mulVec (Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky)) =
        (E2 μ κ ρ kx ky : ℂ) • Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) ∧
      Qfun kx ky ≤ Nfun μ κ kx ky (E2 μ κ ρ kx ky) ∧ 0 ≤ Qfun kx ky ∧
      (Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) = 0 ↔
        qfun kx ky = 0 ∧ E2 μ κ ρ kx ky = mfun μ kx ky) ∧
      ∑ i, Complex.normSq (Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) i) =
        ρ ^ 2 * Qfun kx ky + Nfun μ κ kx ky (E2 μ κ ρ kx ky) ^ 2 +
          ρ ^ 2 * (mfun μ kx ky - E2 μ κ ρ kx ky) ^ 2 :=
  ⟨vec_eigen (E2_root μ κ ρ kx ky), (N_ge hμ hκ.le ρ kx ky).1, (N_ge hμ hκ.le ρ kx ky).2,
    (vec_eq_zero_iff hμ hκ ρ kx ky).2, vec_normSq μ κ ρ kx ky _⟩

/-- **The zero count for the Chern number argument** (main.tex line 788: "`V` has exactly one
zero, at `k = 0`"): for `μ > 0`, `κ > 1`, `0 < ρ ≤ ρ₁`, `V(k) = 0` if and only if
`cos kx = cos ky = 1`, i.e. `k = 0` on the torus. -/
theorem vec_eq_zero_iff_origin {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 0 < ρ)
    (hρ1 : ρ ≤ ρ₁ μ κ) (kx ky : ℝ) :
    Vvec μ κ ρ kx ky (E2 μ κ ρ kx ky) = 0 ↔ (Real.cos kx = 1 ∧ Real.cos ky = 1) := by
  rw [(vec_eq_zero_iff hμ hκ ρ kx ky).2, q_eq_zero_iff]
  have hm := mfun_nonneg hμ kx ky
  constructor
  · rintro ⟨hQ0, hE⟩
    rcases hm.lt_or_eq with hmp | hm0
    · exfalso
      obtain ⟨hc, hcq⟩ := cκ_facts hκ
      have hk1 : 0 < κ - 1 := by linarith
      have hkm : 0 < (κ - 1) * mfun μ kx ky := mul_pos hk1 hmp
      -- `m ≥ 2μ` from the lattice inequality at `q = 0`
      have hlat := lattice μ kx ky
      rw [hQ0, mul_zero] at hlat
      have h2μ : 2 * μ ≤ mfun μ kx ky := by
        by_contra hlt
        push Not at hlt
        have := mul_pos hmp (by linarith : (0 : ℝ) < 2 * μ - mfun μ kx ky)
        linarith
      -- `ρ c_κ < m`
      have hρb := ρ_bound hμ hκ hρ1
      have hpos : 0 < ρ * ((κ + 3) * μ ^ 2) :=
        mul_pos hρ (mul_pos (by linarith) (by positivity))
      have hρc : ρ * cκ κ < mfun μ kx ky := by nlinarith
      have h1 : 0 < ρ * cκ κ := mul_pos hρ (by linarith)
      have h2 : (ρ * cκ κ) * (ρ * cκ κ) < mfun μ kx ky * mfun μ kx ky :=
        mul_self_lt_mul_self h1.le hρc
      have h3 : ρ ^ 2 * (2 * (κ - 1) * cκ κ ^ 2) = ρ ^ 2 + ρ ^ 2 * ((κ - 1) * cκ κ) := by
        linear_combination ρ ^ 2 * hcq
      have h4 := mul_lt_mul_of_pos_left h2 (by linarith : (0 : ℝ) < 2 * (κ - 1))
      have h5 : 0 < ρ ^ 2 * ((κ - 1) * cκ κ) :=
        mul_pos (pow_pos hρ 2) (mul_pos hk1 (by linarith))
      have hρm : ρ ^ 2 < 2 * mfun μ kx ky * ((κ - 1) * mfun μ kx ky) := by nlinarith
      have hdiv : ρ ^ 2 / ((κ - 1) * mfun μ kx ky) < 2 * mfun μ kx ky :=
        (div_lt_iff₀ hkm).mpr hρm
      obtain ⟨-, -, -, -, -, h3i⟩ := lem_3interl (κ := κ) hμ ρ kx ky
      have := h3i hκ hmp
      linarith
    · exact (mfun_eq_zero_iff hμ kx ky).mp hm0.symm
  · intro hk
    have hm0 : mfun μ kx ky = 0 := (mfun_eq_zero_iff hμ kx ky).mpr hk
    refine ⟨Qfun_of_mfun_zero hμ hm0, ?_⟩
    obtain ⟨g1, g2⟩ := E_sorted μ κ ρ kx ky
    obtain ⟨-, e2, -⟩ := spectrum_at_zero hμ hκ hρ hk g1 g2 (E_charpoly μ κ ρ kx ky)
    rw [e2, hm0]

/-- **Display (appT:eq:s2)** (app_three_band.tex lines 24 to 27): `s₂ (N + ρ²) = 2mρ²` for every
real `ρ`, and `s₂ = 2mρ²/(N + ρ²)` for `ρ ≠ 0` (`μ > 0`, `κ ≥ 1`). -/
theorem s2_formula {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 ≤ κ) (kx ky : ℝ) :
    S2 μ κ ρ kx ky * (Nfun μ κ kx ky (E2 μ κ ρ kx ky) + ρ ^ 2) = 2 * mfun μ kx ky * ρ ^ 2 ∧
      (ρ ≠ 0 → S2 μ κ ρ kx ky =
        2 * mfun μ kx ky * ρ ^ 2 / (Nfun μ κ kx ky (E2 μ κ ρ kx ky) + ρ ^ 2)) := by
  have h0 := E2_root μ κ ρ kx ky
  rw [Fcub_N] at h0
  have e : S2 μ κ ρ kx ky * (Nfun μ κ kx ky (E2 μ κ ρ kx ky) + ρ ^ 2) =
      2 * mfun μ kx ky * ρ ^ 2 := by
    rw [S2_eq]; linear_combination (-1 : ℝ) * h0
  refine ⟨e, fun hρ => ?_⟩
  obtain ⟨hN1, hN2⟩ := N_ge hμ hκ ρ kx ky
  have hpos : 0 < Nfun μ κ kx ky (E2 μ κ ρ kx ky) + ρ ^ 2 := by
    have := pow_pos (abs_pos.mpr hρ) 2
    rw [sq_abs] at this
    linarith
  rw [eq_div_iff hpos.ne']
  exact e

/-- **Remark on the range of `ρ` in the zero count** (not a statement of the paper): for
`ρ² ≥ 8(κ+1)μ²` the vector `V` vanishes also at `k = (π, 0)`, where `q = 0`, `m = 2μ` and
`E₂ = m`.  So "V vanishes only at `k = 0`" needs a bound on `ρ`; the paper has `ρ ≤ ρ₁`. -/
theorem vec_extra_zero {μ κ ρ : ℝ} (hμ : 0 < μ) (hκ : 1 < κ) (hρ : 8 * (κ + 1) * μ ^ 2 ≤ ρ ^ 2) :
    E2 μ κ ρ Real.pi 0 = mfun μ Real.pi 0 ∧ Vvec μ κ ρ Real.pi 0 (E2 μ κ ρ Real.pi 0) = 0 := by
  have hm : mfun μ Real.pi 0 = 2 * μ := by
    unfold mfun; rw [Real.cos_pi, Real.cos_zero]; ring
  have hQ : Qfun Real.pi 0 = 0 := by
    unfold Qfun; rw [Real.sin_pi, Real.sin_zero]; ring
  have hE : E2 μ κ ρ Real.pi 0 = mfun μ Real.pi 0 := by
    obtain ⟨g1, g2⟩ := E_sorted μ κ ρ Real.pi 0
    have hF := E_factor μ κ ρ Real.pi 0
    obtain ⟨-, c2, c3, -⟩ := interl_core (mfun_nonneg hμ Real.pi 0) (Qfun_nonneg Real.pi 0)
      (by linarith) (by linarith) hF
    -- `s₂` is a root in `[0, 2m]`; on `[0, 2m)` the cubic has no root
    have h0 := E2_root μ κ ρ Real.pi 0
    rw [hm, hQ] at h0
    rw [hm] at c2 c3
    rw [hm]
    set s := E2 μ κ ρ Real.pi 0 + 2 * μ with hs
    have hfac : Fcub (2 * μ) 0 ρ κ s = (s - 4 * μ) * (s ^ 2 + (κ - 1) * (2 * μ) * s - ρ ^ 2) := by
      unfold Fcub; ring
    rw [hfac] at h0
    by_contra hne
    have hlt : s < 4 * μ := by
      rcases lt_or_eq_of_le c3 with h | h
      · linarith
      · exfalso; apply hne; linarith
    have hg : s ^ 2 + (κ - 1) * (2 * μ) * s - ρ ^ 2 < 0 := by
      have a1 : s ^ 2 < (4 * μ) ^ 2 := by nlinarith
      have a2 : (κ - 1) * (2 * μ) * s ≤ (κ - 1) * (2 * μ) * (4 * μ) :=
        mul_le_mul_of_nonneg_left hlt.le (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have := mul_ne_zero (by linarith : s - 4 * μ ≠ 0) hg.ne
    exact this h0
  refine ⟨hE, ?_⟩
  refine ((vec_eq_zero_iff hμ hκ ρ Real.pi 0).2).mpr ⟨?_, hE⟩
  rw [q_eq_zero_iff]; exact hQ

/-! ## 7. Non-vacuity -/

lemma m_inst : mfun 1 (Real.pi / 2) 0 = 1 := by
  unfold mfun; rw [Real.cos_pi_div_two, Real.cos_zero]; ring

lemma Q_inst : Qfun (Real.pi / 2) 0 = 1 := by
  unfold Qfun; rw [Real.sin_pi_div_two, Real.sin_zero]; ring

/-- Every hypothesis of every theorem of this file holds together at `μ = 1`, `κ = 2`,
`ρ = 1/8`, `k = (π/2, 0)` (where `m = 1`, `|q|² = 1`, `ρ₁ = 1/3`): `0 < μ`, `1 < κ`,
`0 < ρ ≤ ρ₁`, `m > 0`, `k ≠ 0`, `D₀ = 3 ≥ (κ-1)mρ`, `|q|² = 1 ≥ (κ+3)mρ = 5/8`, `ρ ≠ 0`; and
at `μ = 1`, `κ = 2`, `ρ = 5`, `ρ² = 25 ≥ 8(κ+1)μ² = 24`.  The theorems are applied there. -/
theorem instances :
    (0 < (1 : ℝ) ∧ 1 < (2 : ℝ) ∧ 0 < (1 / 8 : ℝ) ∧ (1 / 8 : ℝ) ≤ ρ₁ 1 2 ∧
      0 < mfun 1 (Real.pi / 2) 0 ∧ ¬ (Real.cos (Real.pi / 2) = 1 ∧ Real.cos 0 = 1) ∧
      (2 - 1) * mfun 1 (Real.pi / 2) 0 * (1 / 8) ≤ D0 (mfun 1 (Real.pi / 2) 0) (Qfun (Real.pi / 2) 0) 2 ∧
      (2 + 3) * mfun 1 (Real.pi / 2) 0 * (1 / 8) ≤ Qfun (Real.pi / 2) 0 ∧
      (1 / 8 : ℝ) ≠ 0 ∧ 8 * (2 + 1) * (1 : ℝ) ^ 2 ≤ (5 : ℝ) ^ 2) ∧
    (S2 1 2 (1 / 8) (Real.pi / 2) 0 ≤ 1 / 8 ∧ 1 / 8 ≤ S3 1 2 (1 / 8) (Real.pi / 2) 0) ∧
    (S2 1 2 (1 / 8) (Real.pi / 2) 0 ≤ 1 / 8 + 2 * mfun 1 (Real.pi / 2) 0 ∧
      1 / 8 + 2 * mfun 1 (Real.pi / 2) 0 ≤ S3 1 2 (1 / 8) (Real.pi / 2) 0) ∧
    E2 1 2 (1 / 8) (Real.pi / 2) 0 ≤
      -mfun 1 (Real.pi / 2) 0 + (1 / 8) ^ 2 / ((2 - 1) * mfun 1 (Real.pi / 2) 0) ∧
    0 < gP 1 2 (Real.pi / 2) 0 ∧ 0 < gM 1 2 (Real.pi / 2) 0 ∧
    Vvec 1 2 (1 / 8) (Real.pi / 2) 0 (E2 1 2 (1 / 8) (Real.pi / 2) 0) ≠ 0 ∧
    Vvec 1 2 5 Real.pi 0 (E2 1 2 5 Real.pi 0) = 0 := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have h2 : (1 : ℝ) < 2 := one_lt_two
  have h3 : (0 : ℝ) < 1 / 8 := by norm_num
  have h4 : (1 / 8 : ℝ) ≤ ρ₁ 1 2 := by rw [ρ₁_one_two]; norm_num
  have hm : 0 < mfun 1 (Real.pi / 2) 0 := by rw [m_inst]; norm_num
  have hk : ¬ (Real.cos (Real.pi / 2) = 1 ∧ Real.cos 0 = 1) := by
    rw [Real.cos_pi_div_two]; norm_num
  have hD : (2 - 1) * mfun 1 (Real.pi / 2) 0 * (1 / 8) ≤
      D0 (mfun 1 (Real.pi / 2) 0) (Qfun (Real.pi / 2) 0) 2 := by
    rw [m_inst, Q_inst]; unfold D0; norm_num
  have hQ : (2 + 3) * mfun 1 (Real.pi / 2) 0 * (1 / 8) ≤ Qfun (Real.pi / 2) 0 := by
    rw [m_inst, Q_inst]; norm_num
  have h8 : 8 * (2 + 1) * (1 : ℝ) ^ 2 ≤ (5 : ℝ) ^ 2 := by norm_num
  refine ⟨⟨h1, h2, h3, h4, hm, hk, hD, hQ, by norm_num, h8⟩,
    (lem_3sign_2 h1 h2 h3 _ _).2 hD, (lem_3sign_3 h1 h2 h3 _ _).2 hQ,
    (lem_3interl h1 (1 / 8) _ _).2.2.2.2.2 h2 hm,
    ((lem_3rho0 h1 h2 _ _).2.2.2.2.2.2.2.2.1 hk).1,
    ((lem_3rho0 h1 h2 _ _).2.2.2.2.2.2.2.2.1 hk).2.1, ?_,
    (vec_extra_zero h1 h2 h8).2⟩
  rw [Ne, vec_eq_zero_iff_origin h1 h2 h3 h4]
  exact hk

end Qgeo.ThreeBandLemmas

#print axioms Qgeo.ThreeBandLemmas.interl_core
#print axioms Qgeo.ThreeBandLemmas.lem_3interl
#print axioms Qgeo.ThreeBandLemmas.lem_3rho0
#print axioms Qgeo.ThreeBandLemmas.lem_3lattice
#print axioms Qgeo.ThreeBandLemmas.lem_3sign_1
#print axioms Qgeo.ThreeBandLemmas.lem_3sign_2
#print axioms Qgeo.ThreeBandLemmas.lem_3sign_3
#print axioms Qgeo.ThreeBandLemmas.vec_eigen
#print axioms Qgeo.ThreeBandLemmas.vec_normSq
#print axioms Qgeo.ThreeBandLemmas.N_eq_zero_iff
#print axioms Qgeo.ThreeBandLemmas.vec_eq_zero_iff
#print axioms Qgeo.ThreeBandLemmas.lem_3vec
#print axioms Qgeo.ThreeBandLemmas.vec_eq_zero_iff_origin
#print axioms Qgeo.ThreeBandLemmas.s2_formula
#print axioms Qgeo.ThreeBandLemmas.vec_extra_zero
#print axioms Qgeo.ThreeBandLemmas.instances
