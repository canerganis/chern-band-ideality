import Mathlib
import Qgeo.FprimeConst

/-!
# Theorem `thm:E` and Corollary `cor:E2`: the deduction steps from their parents

Source: `qgeo/paper/main.tex`, Theorem `thm:E` (lines 401 to 410), Corollary `cor:E2`
(lines 464 to 473), Theorem `thm:Fprime` (lines 440 to 446, proof lines 854 and 863 to 871);
proofs of `thm:E` and `cor:E2` in `qgeo/paper/app_extremal.tex` (lines 51 to 116).

Style of `Qgeo.Corollaries`: each theorem takes the parent statements of the paper as hypotheses
(real inequalities, sequences, or a class `Bd` of bands with real functionals) and proves the
paper's statement. "liminf_j u_j ≥ c" is written `∀ δ > 0, ∀ᶠ j in atTop, c - δ ≤ u j`.

What is proved here (all from the parents named in each docstring):
* Step 4 of the proof of `thm:E` (app_extremal 89 to 100): the combination of Lemma G with (i),
  `1 - t ≤ 1/2` and the Step 2 bound into `(τ₂ - τ₁ - ω)D ≤ d²WR²λ²(1 + ιη⁻²)/2`, and the
  passage "for large `j`" to `r_j ≤ β(R,τ) λ_j²`.
* Step 2 (app_extremal 77 to 80) and the Step 1 constant `d/(√2 η)` (line 71), as arithmetic.
* Step 5 with the subsequence principle (line 102): display (40) from Step 4 and Theorem S.
* Step 0 (lines 55 to 67): existence of `c > 0` with `T ≥ c r`, and `liminf T/r ≥ K` along every
  sequence with `r → 0`, including the limit of the right side of (40) as `R₁, R₂ → 1`, `τ → 0`
  (proved, not assumed), and the four constants of `thm:E`.
* `cor:E2` items (1), (2) (both parts) and (3) from the local form of `thm:E` (Remark (3)).
* `thm:Fprime`: the two cases (`3.2λ < π` and `3.2λ ≥ π`) joined into `T ≥ c r` with the printed
  `c`, using `Qgeo.FprimeConst.Fprime_constant` and `Qgeo.FprimeConst.embedded_case`.

What stays on paper: Lemma G (`lem:G`), Lemma `appE:lem:proj`, Proposition 5 and Lemma 3 of the
rigidity file ((E3a), (E3b)), Theorems R and S ((E3c), (E3d)), Steps 1 and 3 of the proof of
`thm:E` (the choice of `e_j`, the convergence `τ₂,ⱼ → R²/(1+R²)`, `τ₁,ⱼ → |κ₀|²/(1+|κ₀|²)`),
the locality Remark (3), and Steps 1 to 3 of `thm:Fprime` and (Q) itself.
-/

open Real Filter Topology Set

namespace Qgeo.E2Deduction

/-! ## 1. The function `β(R,τ)` and the constant `K` (app_extremal 55 to 63) -/

/-- `β(R,τ) = d²R²(1 + ιη⁻²) / (2(R²/(1+R²) − τ − ω))` (app_extremal 57). `ι ∈ {0,1}`,
`ω ∈ {0, 1/8}` in the paper; here real parameters with the sign conditions used. -/
noncomputable def beta (d ι η ω R τ : ℝ) : ℝ :=
  d ^ 2 * R ^ 2 * (1 + ι / η ^ 2) / (2 * (R ^ 2 / (1 + R ^ 2) - τ - ω))

/-- `max_{R ∈ [R₁,R₂]} β(R,τ)` of display (40) (app_extremal 65), as a supremum; it is a maximum
since `β` is continuous, but only `β ≤ betaMax` on `[R₁,R₂]` and the bounds below are used. -/
noncomputable def betaMax (d ι η ω R1 R2 τ : ℝ) : ℝ :=
  sSup ((fun R => beta d ι η ω R τ) '' Icc R1 R2)

/-- An explicit upper bound for `betaMax`: largest numerator over smallest denominator. -/
noncomputable def betaBar (d ι η ω R1 R2 τ : ℝ) : ℝ :=
  d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) / (2 * (R1 ^ 2 / (1 + R1 ^ 2) - τ - ω))

/-- `K = 1/(2πβ(1,0)) = (1/2 − ω)/(πd²(1 + ιη⁻²))` (app_extremal 61). -/
noncomputable def Kconst (d ι η ω : ℝ) : ℝ := (1 / 2 - ω) / (π * d ^ 2 * (1 + ι / η ^ 2))

lemma frac_gt_half {R : ℝ} (hR : 1 < R) : 1 / 2 < R ^ 2 / (1 + R ^ 2) := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

lemma frac_le_one (R : ℝ) : R ^ 2 / (1 + R ^ 2) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

lemma frac_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 2 / (1 + a ^ 2) ≤ b ^ 2 / (1 + b ^ 2) := by
  have h2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma A_ge_one {ι η : ℝ} (hι : 0 ≤ ι) (hη : 0 < η) : 1 ≤ 1 + ι / η ^ 2 := by
  have : 0 ≤ ι / η ^ 2 := div_nonneg hι (sq_nonneg η)
  linarith

/-- app_extremal 67: "the denominator of `β` is at least `2(1/2 − 1/8 − 1/8) = 1/2` for `R > 1`,
`τ < 1/8`" (with `ω ≤ 1/8`); here strictly, `R²/(1+R²) − τ − ω > 1/4`. -/
theorem denom_pos {R τ ω : ℝ} (hR : 1 < R) (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) :
    1 / 4 < R ^ 2 / (1 + R ^ 2) - τ - ω := by
  have := frac_gt_half hR
  linarith

lemma beta_pos {d ι η ω R τ : ℝ} (hd : 0 < d) (hι : 0 ≤ ι) (hη : 0 < η) (hR : 1 < R)
    (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) : 0 < beta d ι η ω R τ := by
  unfold beta
  have hA := A_ge_one hι hη
  have hp := denom_pos hR hτ hω
  have h0 : 0 < d ^ 2 * R ^ 2 := mul_pos (pow_pos hd 2) (pow_pos (by linarith) 2)
  apply div_pos
  · nlinarith
  · linarith

/-- `β ≥ 1/2` when `d ≥ 1`, `τ, ω ≥ 0` (used for the non-vacuity instance). -/
lemma beta_ge_half {d ι η ω R τ : ℝ} (hd : 1 ≤ d) (hι : 0 ≤ ι) (hη : 0 < η) (hR : 1 < R)
    (hτ0 : 0 ≤ τ) (hτ : τ < 1 / 8) (hω0 : 0 ≤ ω) (hω : ω ≤ 1 / 8) :
    1 / 2 ≤ beta d ι η ω R τ := by
  unfold beta
  have hA := A_ge_one hι hη
  have hp := denom_pos hR hτ hω
  have h1 := frac_le_one R
  rw [le_div_iff₀ (by linarith)]
  have hd2 : 1 ≤ d ^ 2 := by nlinarith
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have h3 : 1 ≤ d ^ 2 * R ^ 2 := by nlinarith
  have h4 : 1 ≤ d ^ 2 * R ^ 2 * (1 + ι / η ^ 2) := by nlinarith
  linarith

lemma beta_le_bar {d ι η ω R1 R2 τ R : ℝ} (hι : 0 ≤ ι) (hη : 0 < η) (h1 : 1 < R1)
    (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) (hR : R ∈ Icc R1 R2) :
    beta d ι η ω R τ ≤ betaBar d ι η ω R1 R2 τ := by
  unfold beta betaBar
  have hA := A_ge_one hι hη
  have hp1 := denom_pos h1 hτ hω
  have hmono := frac_mono (by linarith : (0 : ℝ) ≤ R1) hR.1
  have hR2 : R ^ 2 ≤ R2 ^ 2 := pow_le_pow_left₀ (by linarith [hR.1]) hR.2 2
  have hX : 0 ≤ d ^ 2 * (1 + ι / η ^ 2) := mul_nonneg (sq_nonneg d) (by linarith)
  have hnum : d ^ 2 * R ^ 2 * (1 + ι / η ^ 2) ≤ d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) := by
    calc d ^ 2 * R ^ 2 * (1 + ι / η ^ 2) = (d ^ 2 * (1 + ι / η ^ 2)) * R ^ 2 := by ring
      _ ≤ (d ^ 2 * (1 + ι / η ^ 2)) * R2 ^ 2 := mul_le_mul_of_nonneg_left hR2 hX
      _ = d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) := by ring
  have hnn : 0 ≤ d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) := by
    have : d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) = (d ^ 2 * (1 + ι / η ^ 2)) * R2 ^ 2 := by ring
    rw [this]
    exact mul_nonneg hX (sq_nonneg _)
  calc d ^ 2 * R ^ 2 * (1 + ι / η ^ 2) / (2 * (R ^ 2 / (1 + R ^ 2) - τ - ω))
      ≤ d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) / (2 * (R ^ 2 / (1 + R ^ 2) - τ - ω)) :=
        div_le_div_of_nonneg_right hnum (by linarith)
    _ ≤ d ^ 2 * R2 ^ 2 * (1 + ι / η ^ 2) / (2 * (R1 ^ 2 / (1 + R1 ^ 2) - τ - ω)) :=
        div_le_div_of_nonneg_left hnn (by linarith) (by linarith)

lemma betaMax_bdd {d ι η ω R1 R2 τ : ℝ} (hι : 0 ≤ ι) (hη : 0 < η) (h1 : 1 < R1)
    (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) :
    BddAbove ((fun R => beta d ι η ω R τ) '' Icc R1 R2) := by
  refine ⟨betaBar d ι η ω R1 R2 τ, ?_⟩
  rintro _ ⟨R, hR, rfl⟩
  exact beta_le_bar hι hη h1 hτ hω hR

lemma beta_le_betaMax {d ι η ω R1 R2 τ R : ℝ} (hι : 0 ≤ ι) (hη : 0 < η) (h1 : 1 < R1)
    (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) (hR : R ∈ Icc R1 R2) :
    beta d ι η ω R τ ≤ betaMax d ι η ω R1 R2 τ :=
  le_csSup (betaMax_bdd hι hη h1 hτ hω) ⟨R, hR, rfl⟩

lemma betaMax_le_bar {d ι η ω R1 R2 τ : ℝ} (hι : 0 ≤ ι) (hη : 0 < η) (h1 : 1 < R1)
    (h12 : R1 ≤ R2) (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) :
    betaMax d ι η ω R1 R2 τ ≤ betaBar d ι η ω R1 R2 τ := by
  unfold betaMax
  apply csSup_le ((nonempty_Icc.2 h12).image _)
  rintro _ ⟨R, hR, rfl⟩
  exact beta_le_bar hι hη h1 hτ hω hR

lemma betaMax_pos {d ι η ω R1 R2 τ : ℝ} (hd : 0 < d) (hι : 0 ≤ ι) (hη : 0 < η) (h1 : 1 < R1)
    (h12 : R1 ≤ R2) (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) : 0 < betaMax d ι η ω R1 R2 τ :=
  lt_of_lt_of_le (beta_pos hd hι hη h1 hτ hω) (beta_le_betaMax hι hη h1 hτ hω ⟨le_rfl, h12⟩)

/-- `1/(2π·(N/(2p))) = p/(πN)` (an identity in any field, no side conditions). -/
lemma recip_two_pi (N p : ℝ) : 1 / (2 * π * (N / (2 * p))) = p / (π * N) := by
  rcases eq_or_ne p 0 with hp | hp
  · simp [hp]
  rcases eq_or_ne N 0 with hN | hN
  · simp [hN]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp

/-- app_extremal 59 and 61: `K = 1/(2πβ(1,0))`. -/
theorem K_eq (d ι η ω : ℝ) : 1 / (2 * π * beta d ι η ω 1 0) = Kconst d ι η ω := by
  unfold beta Kconst
  rw [recip_two_pi]
  have e : (1 : ℝ) ^ 2 / (1 + 1 ^ 2) - 0 - ω = 1 / 2 - ω := by norm_num
  rw [e]
  ring

/-- The four constants of `thm:E` (main.tex 407), from `K = (1/2 − ω)/(πd²(1 + ιη⁻²))` with
`ι = 1` if `m < N`, `0` if `m = N`, and `ω = 0` if `m = 2`, `1/8` if `m ≥ 3`
(app_extremal 53 and 63). -/
theorem K_values (d η : ℝ) :
    Kconst d 1 η 0 = 1 / (2 * (π * d ^ 2 * (1 + 1 / η ^ 2))) ∧
    Kconst d 1 η (1 / 8) = 3 / (8 * (π * d ^ 2 * (1 + 1 / η ^ 2))) ∧
    Kconst d 0 η (1 / 8) = 3 / (8 * (π * d ^ 2)) ∧
    Kconst d 0 η 0 = 1 / (2 * (π * d ^ 2)) := by
  unfold Kconst
  have h8 : (1 : ℝ) / 2 - 1 / 8 = 3 / 8 := by norm_num
  have h0 : (1 : ℝ) / 2 - 0 = 1 / 2 := by norm_num
  have hz : (1 : ℝ) + 0 / η ^ 2 = 1 := by rw [zero_div, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, div_div]
  · rw [h8, div_div]
  · rw [h8, hz, mul_one, div_div]
  · rw [h0, hz, mul_one, div_div]

/-- main.tex 410 and app_extremal 104 Remark (2): for `N = 2` the constant `1/(2πd²)` is four
times weaker than the `2/(πd²)` of Theorem `thm:U`. -/
theorem four_times (d : ℝ) : 2 / (π * d ^ 2) = 4 * (1 / (2 * π * d ^ 2)) := by
  ring

/-! ## 2. Steps 1, 2, 3 and 4 of the proof of `thm:E`: the arithmetic -/

/-- Step 1 (app_extremal 71): `(dW/√2)/(ηW) = d/(√2η)` for `W > 0`. -/
theorem step1_const (d W η : ℝ) (hW : 0 < W) :
    (d * W / Real.sqrt 2) / (η * W) = d / (Real.sqrt 2 * η) := by
  have hW' : W ≠ 0 := hW.ne'
  rcases eq_or_ne η 0 with hη | hη
  · simp [hη]
  · have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp

/-- Step 2 (app_extremal 79). Parent (spectral decomposition, on paper):
`a_m ≤ (E_N − E_m)|(1 − Π_j(k))e_j|²`, together with `0 ≤ E_N − E_m ≤ W` and (41),
`|(1 − Π_j(k))e_j| ≤ |k − c_j| d/(√2η)`. Conclusion as printed: `a_m ≤ W|k − c_j|²d²/(2η²)`. -/
theorem step2 (a EN Em W x ρ d η : ℝ) (hη : 0 < η) (hx0 : 0 ≤ x) (hE0 : 0 ≤ EN - Em)
    (hEW : EN - Em ≤ W) (ha : a ≤ (EN - Em) * x ^ 2)
    (hx : x ≤ ρ * d / (Real.sqrt 2 * η)) : a ≤ W * (ρ ^ 2 * d ^ 2 / (2 * η ^ 2)) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx2 : x ^ 2 ≤ ρ ^ 2 * d ^ 2 / (2 * η ^ 2) := by
    have h := pow_le_pow_left₀ hx0 hx 2
    have e : (ρ * d / (Real.sqrt 2 * η)) ^ 2 = ρ ^ 2 * d ^ 2 / (2 * η ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, hs]
    rw [e] at h
    exact h
  have hW0 : 0 ≤ W := le_trans hE0 hEW
  have hx2' : 0 ≤ x ^ 2 := sq_nonneg x
  calc a ≤ (EN - Em) * x ^ 2 := ha
    _ ≤ W * x ^ 2 := mul_le_mul_of_nonneg_right hEW hx2'
    _ ≤ W * (ρ ^ 2 * d ^ 2 / (2 * η ^ 2)) := mul_le_mul_of_nonneg_left hx2 hW0

/-- Step 3 (app_extremal 87): `|κ₀|²/(1 + |κ₀|²) < τ < 1/8` gives `|κ₀| < 1` (`x = |κ₀|`). -/
theorem step3_kappa0 (x τ : ℝ) (hx : 0 ≤ x) (hlt : x ^ 2 / (1 + x ^ 2) < τ) (hτ : τ < 1 / 8) :
    x < 1 := by
  by_contra h
  push Not at h
  have h2 : 1 / 2 ≤ x ^ 2 / (1 + x ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- Step 4 (app_extremal 89): `θ = 1/2` is allowed in Lemma G, since `(m − 1)/m ≥ 1/2` for
`m ≥ 2`. -/
theorem theta_half (m : ℕ) (hm : 2 ≤ m) : (1 : ℝ) / 2 ≤ ((m : ℝ) - 1) / m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [div_le_div_iff₀ (by norm_num) (by linarith)]
  linarith

/-- **Step 4, the display** (app_extremal 91 to 95). Parents:
* Lemma G (`lem:G`, main.tex 801 to 806) with `θ = 1/2`, `ρ = Rλ`, in the equivalent form "for
  every upper bound `M` of `(1 − t)w_m + a_m` on the circle,
  `(τ₂ − τ₁)D ≤ (1/2)w_m(c) + M + d²W(Rλ)²/2`" (the paper's `max` is the least such `M`);
* `τ₂ = min_circle t`, so `τ₂ ≤ t` on the circle, and `τ₂ ≥ 1/2` (Step 4, "for large `j`");
* hypothesis (i) at `c` and on the circle, written `0 ≤ w_m ≤ ωD` (for `m = 2`, `w₂ ≡ 0` and
  `ω = 0`; for `m ≥ 3`, `ω = 1/8` and (i) is `w_m ≤ D/8`);
* Step 2 on the circle, `a_m ≤ ι·W(Rλ)²d²/(2η²)` (`ι = 0` for `m = N`, where `a_N ≡ 0`).
Conclusion, app_extremal 95: `(τ₂ − τ₁ − ω)D ≤ (d²WR²λ²/2)(1 + ιη⁻²)`. This checks
"the `w` terms add up to at most `ωD`" (two times `D/16` for `m ≥ 3`). -/
theorem step4_display {K : Type*} (circ : Set K) (t w a : K → ℝ)
    (D W d R l ι η ω τ1 τ2 wc : ℝ) (hD : 0 ≤ D) (hω : 0 ≤ ω) (hτ2 : 1 / 2 ≤ τ2)
    (hG : ∀ M, (∀ k ∈ circ, (1 - t k) * w k + a k ≤ M) →
      (τ2 - τ1) * D ≤ 1 / 2 * wc + M + d ^ 2 * W * (R * l) ^ 2 / 2)
    (hmin : ∀ k ∈ circ, τ2 ≤ t k)
    (hwc : wc ≤ ω * D) (hw0 : ∀ k ∈ circ, 0 ≤ w k) (hw : ∀ k ∈ circ, w k ≤ ω * D)
    (ha : ∀ k ∈ circ, a k ≤ ι * (W * ((R * l) ^ 2 * d ^ 2 / (2 * η ^ 2)))) :
    (τ2 - τ1 - ω) * D ≤ d ^ 2 * W * R ^ 2 * l ^ 2 / 2 * (1 + ι / η ^ 2) := by
  have hM : ∀ k ∈ circ, (1 - t k) * w k + a k ≤
      ω * D / 2 + ι * (W * ((R * l) ^ 2 * d ^ 2 / (2 * η ^ 2))) := by
    intro k hk
    have h1 : 1 - t k ≤ 1 / 2 := by linarith [hmin k hk]
    have h2 : (1 - t k) * w k ≤ 1 / 2 * w k := mul_le_mul_of_nonneg_right h1 (hw0 k hk)
    have h3 := hw k hk
    have h4 := ha k hk
    linarith
  have hmain := hG _ hM
  have e : ι * (W * ((R * l) ^ 2 * d ^ 2 / (2 * η ^ 2))) + d ^ 2 * W * (R * l) ^ 2 / 2 =
      d ^ 2 * W * R ^ 2 * l ^ 2 / 2 * (1 + ι / η ^ 2) := by
    ring
  nlinarith

/-- **Step 4, "for large `j`"** (app_extremal 89 and 97 to 99). Parents: Step 3,
`τ₂,ⱼ → R²/(1+R²)` and `τ₁,ⱼ → ℓ` with `ℓ = |κ₀|²/(1+|κ₀|²) < τ`; the display of
`step4_display` for large `j`; `D_j ≥ 0`, `W_j > 0`, `ι ≥ 0`; `R > 1`, `τ < 1/8`, `ω ≤ 1/8`.
Conclusions as printed: for large `j`, `τ₁,ⱼ ≤ 1/2 ≤ τ₂,ⱼ`, and `r_j = D_j/W_j ≤ β(R,τ)λ_j²`. -/
theorem step4_eventually (D W lam τ1 τ2 : ℕ → ℝ) (d ι η ω R τ ℓ : ℝ) (hι : 0 ≤ ι) (hη : 0 < η)
    (hR : 1 < R) (hτ : τ < 1 / 8) (hω : ω ≤ 1 / 8) (hℓ : ℓ < τ)
    (hD : ∀ j, 0 ≤ D j) (hW : ∀ j, 0 < W j)
    (h2 : Tendsto τ2 atTop (𝓝 (R ^ 2 / (1 + R ^ 2)))) (h1 : Tendsto τ1 atTop (𝓝 ℓ))
    (hdisp : ∀ᶠ j in atTop,
      (τ2 j - τ1 j - ω) * D j ≤ d ^ 2 * W j * R ^ 2 * lam j ^ 2 / 2 * (1 + ι / η ^ 2)) :
    (∀ᶠ j in atTop, τ1 j ≤ 1 / 2 ∧ 1 / 2 ≤ τ2 j) ∧
      ∀ᶠ j in atTop, D j / W j ≤ beta d ι η ω R τ * lam j ^ 2 := by
  have hhalf := frac_gt_half hR
  have hp := denom_pos hR hτ hω
  have hA := A_ge_one hι hη
  constructor
  · filter_upwards [h1.eventually (gt_mem_nhds (show ℓ < 1 / 2 by linarith)),
      h2.eventually (lt_mem_nhds hhalf)] with j hj1 hj2
    exact ⟨hj1.le, hj2.le⟩
  · have hlim : Tendsto (fun j => τ2 j - τ1 j - ω) atTop
        (𝓝 (R ^ 2 / (1 + R ^ 2) - ℓ - ω)) := (h2.sub h1).sub_const ω
    have hgt : R ^ 2 / (1 + R ^ 2) - τ - ω < R ^ 2 / (1 + R ^ 2) - ℓ - ω := by linarith
    filter_upwards [hlim.eventually (lt_mem_nhds hgt), hdisp] with j hj hdj
    set p := R ^ 2 / (1 + R ^ 2) - τ - ω with hpdef
    have hp0 : 0 < p := by linarith
    have hDj := hD j
    have hWj := hW j
    have hpD : p * D j ≤ d ^ 2 * W j * R ^ 2 * lam j ^ 2 / 2 * (1 + ι / η ^ 2) := by
      have := mul_le_mul_of_nonneg_right hj.le hDj
      linarith
    rw [div_le_iff₀ hWj]
    have hpne : p ≠ 0 := hp0.ne'
    have e : beta d ι η ω R τ * lam j ^ 2 * W j =
        (d ^ 2 * W j * R ^ 2 * lam j ^ 2 / 2 * (1 + ι / η ^ 2)) / p := by
      unfold beta
      rw [← hpdef, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero two_ne_zero hpne) hpne]
      ring
    rw [e, le_div_iff₀ hp0]
    linarith

/-! ## 3. Step 5 and display (40) (app_extremal 63 to 66 and 102) -/

/-- **Step 5 with the subsequence principle** (app_extremal 102 and Remark (1), line 104).
`Bd` is the class `𝒞` of `thm:E`, with `T`, `r = D/W` and `λ = λ_π` real functionals.
Parents:
* Theorem S, first statement ((E3d), app_extremal 19) in the form "along every sequence with
  `T_j → 0`, `liminf T_j/λ_j² ≥ σ`", with `σ = 1/(2π)`; Remark (1) takes `σ = c_N` from
  Theorem R instead;
* Steps 1 to 4 (on paper; the printed display app_extremal 99): for every sequence with
  `T_j → 0` and every subsequence there are a further subsequence and `R ∈ (R₁, R₂)` with
  `r_j ≤ β(R,τ)λ_j²` for large `j`.
Conclusion: display (40) with `σ` in place of `1/(2π)`. -/
theorem eq40_gen {Bd : Type*} (T r lam : Bd → ℝ) {d ι η ω σ : ℝ} (hd : 0 < d) (hι : 0 ≤ ι)
    (hη : 0 < η) (hω : ω ≤ 1 / 8) (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b)
    (hlam : ∀ b, 0 < lam b)
    (hS : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, σ - δ ≤ T (s j) / lam (s j) ^ 2)
    (hStep4 : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ R ∈ Ioo R1 R2,
        ∀ᶠ j in atTop, r (s (φ (ψ j))) ≤ beta d ι η ω R τ * lam (s (φ (ψ j))) ^ 2) :
    ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
      ∀ δ > 0, ∀ᶠ j in atTop, σ / betaMax d ι η ω R1 R2 τ - δ ≤ T (s j) / r (s j) := by
  intro s hs R1 R2 τ h1 h12 h23 hτ0 hτ δ hδ
  set M := betaMax d ι η ω R1 R2 τ with hMdef
  have hM : 0 < M := betaMax_pos hd hι hη h1 h12.le hτ hω
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  obtain ⟨ψ, hψ, R, hR, hev⟩ := hStep4 s hs R1 R2 τ h1 h12 h23 hτ0 hτ φ hφ
  have hβM : beta d ι η ω R τ ≤ M := beta_le_betaMax hι hη h1 hτ hω (Ioo_subset_Icc_self hR)
  have hsub : Tendsto (fun j => T (s (φ (ψ j)))) atTop (𝓝 0) :=
    hs.comp ((hφ.comp hψ).tendsto_atTop)
  have hS' := hS (fun j => s (φ (ψ j))) hsub (δ * M) (mul_pos hδ hM)
  obtain ⟨j, hj1, hj2⟩ := (hev.and hS').exists
  have hb := hbad (ψ j)
  set b := s (φ (ψ j)) with hbdef
  have hTb := hT b
  have hrb := hr b
  have hlb := hlam b
  have hl2 : 0 < lam b ^ 2 := by positivity
  have hrM : r b ≤ M * lam b ^ 2 :=
    hj1.trans (mul_le_mul_of_nonneg_right hβM hl2.le)
  have e1 : T b / (M * lam b ^ 2) ≤ T b / r b := div_le_div_of_nonneg_left hTb hrb hrM
  have e2 : T b / (M * lam b ^ 2) = (T b / lam b ^ 2) / M := by
    rw [div_div, mul_comm]
  have e3 : (σ - δ * M) / M ≤ (T b / lam b ^ 2) / M := div_le_div_of_nonneg_right hj2 hM.le
  have hMne : M ≠ 0 := hM.ne'
  have e4 : (σ - δ * M) / M = σ / M - δ := by
    field_simp
  have : σ / M - δ ≤ T b / r b := by linarith
  exact hb this

/-- **Display (40)** (app_extremal 63 to 66): for every sequence in `𝒞` with `T_j → 0`, every
`1 < R₁ < R₂ < 3` and `τ ∈ (0, 1/8)`, `liminf T_j/r_j ≥ 1/(2π max_{[R₁,R₂]} β(·,τ))`.
Parents: Theorem S (`σ = 1/(2π)`) and Steps 1 to 4, as in `eq40_gen`. -/
theorem eq40 {Bd : Type*} (T r lam : Bd → ℝ) {d ι η ω : ℝ} (hd : 0 < d) (hι : 0 ≤ ι)
    (hη : 0 < η) (hω : ω ≤ 1 / 8) (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b)
    (hlam : ∀ b, 0 < lam b)
    (hS : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / (2 * π) - δ ≤ T (s j) / lam (s j) ^ 2)
    (hStep4 : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ R ∈ Ioo R1 R2,
        ∀ᶠ j in atTop, r (s (φ (ψ j))) ≤ beta d ι η ω R τ * lam (s (φ (ψ j))) ^ 2) :
    ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
      ∀ δ > 0, ∀ᶠ j in atTop,
        1 / (2 * π * betaMax d ι η ω R1 R2 τ) - δ ≤ T (s j) / r (s j) := by
  intro s hs R1 R2 τ h1 h12 h23 hτ0 hτ δ hδ
  have h := eq40_gen T r lam hd hι hη hω hT hr hlam hS hStep4 s hs R1 R2 τ h1 h12 h23 hτ0 hτ δ hδ
  have e : 1 / (2 * π) / betaMax d ι η ω R1 R2 τ = 1 / (2 * π * betaMax d ι η ω R1 R2 τ) := by
    rw [div_div]
  rw [e] at h
  exact h

/-! ## 4. Step 0 (app_extremal 63 to 67): from (40) to `thm:E` -/

/-- Step 0, first deduction (app_extremal 67): "if `T ≥ c r` failed on `𝒞` for every `c > 0`,
there would be bands in `𝒞` with `T_j/r_j → 0`, hence `T_j → 0` (since `r_j ≤ 1`),
contradicting (40)". Parent: (40) for one fixed admissible triple, as "for every sequence with
`T_j → 0`, `liminf T_j/r_j ≥ L`" with `L > 0`; and `T ≥ 0`, `0 < r ≤ 1` (main.tex 108). -/
theorem exists_c_of_liminf {Bd : Type*} (T r : Bd → ℝ) {L : ℝ} (hL : 0 < L)
    (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b) (hr1 : ∀ b, r b ≤ 1)
    (h40 : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, L - δ ≤ T (s j) / r (s j)) :
    ∃ c > 0, ∀ b, c * r b ≤ T b := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j : ℕ, ∃ b, T b < 1 / ((j : ℝ) + 1) * r b := fun j => hcon _ (by positivity)
  choose s hs using key
  have hup : ∀ j, T (s j) ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have h1 := hs j
    have h2 : 1 / ((j : ℝ) + 1) * r (s j) ≤ 1 / ((j : ℝ) + 1) :=
      mul_le_of_le_one_right (by positivity) (hr1 _)
    linarith
  have hT0 : Tendsto (fun j => T (s j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun j => hT _) hup
  have hev := h40 s hT0 (L / 2) (half_pos hL)
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hL))
  obtain ⟨j, hj1, hj2⟩ := (hev.and hsmall).exists
  have hrj := hr (s j)
  have h3 : T (s j) / r (s j) < 1 / ((j : ℝ) + 1) := by
    rw [div_lt_iff₀ hrj]
    exact hs j
  linarith

/-- Step 0, second deduction (app_extremal 67): "a sequence in `𝒞` with `r_j → 0` and
`liminf T_j/r_j < K` has a subsequence along which `T_j/r_j` converges to `L < K`; then
`T_j → 0`, and (40) for this subsequence and all admissible `R₁, R₂, τ` gives `L ≥ K`".
Parent: a family of lower bounds `L` for `liminf T/r` along sequences with `T → 0` (display (40)),
coming arbitrarily close to `K` (proved in `K_approx` below, not assumed in `thmE`). -/
theorem liminf_of_family {Bd : Type*} (T r : Bd → ℝ) {K : ℝ} (hT : ∀ b, 0 ≤ T b)
    (hr : ∀ b, 0 < r b)
    (hfam : ∀ ε > 0, ∃ L, K - ε ≤ L ∧ ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, L - δ ≤ T (s j) / r (s j)) :
    ∀ s : ℕ → Bd, Tendsto (fun j => r (s j)) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ j in atTop, K - ε ≤ T (s j) / r (s j) := by
  intro s hs ε hε
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  have hbad' : ∀ j, T (s (φ j)) < (K - ε) * r (s (φ j)) := by
    intro j
    have := hbad j
    push Not at this
    exact (div_lt_iff₀ (hr _)).mp this
  have hup : ∀ j, T (s (φ j)) ≤ |K - ε| * r (s (φ j)) := by
    intro j
    have h1 := hbad' j
    have h2 : (K - ε) * r (s (φ j)) ≤ |K - ε| * r (s (φ j)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (hr _).le
    linarith
  have hr0 : Tendsto (fun j => r (s (φ j))) atTop (𝓝 0) := hs.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun j => |K - ε| * r (s (φ j))) atTop (𝓝 0) := by
    simpa using hr0.const_mul |K - ε|
  have hT0 : Tendsto (fun j => T (s (φ j))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => hT _) hup
  obtain ⟨L, hKL, hL⟩ := hfam (ε / 2) (half_pos hε)
  obtain ⟨j, hj⟩ := (hL (fun j => s (φ j)) hT0 (ε / 4) (by positivity)).exists
  have := hbad j
  push Not at this
  have h2 : K - ε ≤ T (s (φ j)) / r (s (φ j)) := by linarith
  linarith

/-- The right side of (40) tends to `K` as `R₁, R₂ → 1`, `τ → 0` (app_extremal 67). Analytic
core: continuity of `h ↦ ((1+h)²/(1+(1+h)²) − h − ω)/(Y(1+2h)²)` at `0`. -/
lemma limit_aux (Y ω : ℝ) (hY : 0 < Y) :
    ∀ ε > 0, ∃ h : ℝ, 0 < h ∧ h < 1 / 16 ∧
      (1 / 2 - ω) / Y - ε < ((1 + h) ^ 2 / (1 + (1 + h) ^ 2) - h - ω) / (Y * (1 + 2 * h) ^ 2) := by
  intro ε hε
  have hden1 : ∀ h : ℝ, 1 + (1 + h) ^ 2 ≠ 0 := fun h => by positivity
  have hnum : Continuous (fun h : ℝ => (1 + h) ^ 2 / (1 + (1 + h) ^ 2) - h - ω) :=
    ((((continuous_const.add continuous_id).pow 2).div
      (continuous_const.add ((continuous_const.add continuous_id).pow 2)) hden1).sub
      continuous_id).sub continuous_const
  have hden : Continuous (fun h : ℝ => Y * (1 + 2 * h) ^ 2) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow 2)
  have hY0 : Y * (1 + 2 * (0 : ℝ)) ^ 2 ≠ 0 := by
    rw [mul_zero, add_zero, one_pow, mul_one]
    exact hY.ne'
  have hcont : ContinuousAt
      (fun h : ℝ => ((1 + h) ^ 2 / (1 + (1 + h) ^ 2) - h - ω) / (Y * (1 + 2 * h) ^ 2)) 0 :=
    hnum.continuousAt.div hden.continuousAt hY0
  have h0 : ((1 + (0 : ℝ)) ^ 2 / (1 + (1 + 0) ^ 2) - 0 - ω) / (Y * (1 + 2 * 0) ^ 2) =
      (1 / 2 - ω) / Y := by
    have e : (1 + (0 : ℝ)) ^ 2 / (1 + (1 + 0) ^ 2) = 1 / 2 := by norm_num
    rw [e, sub_zero, mul_zero, add_zero, one_pow, mul_one]
  have hlt : (1 / 2 - ω) / Y - ε <
      ((1 + (0 : ℝ)) ^ 2 / (1 + (1 + 0) ^ 2) - 0 - ω) / (Y * (1 + 2 * 0) ^ 2) := by
    rw [h0]
    linarith
  have hev := hcont.eventually (lt_mem_nhds hlt)
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hpos : 0 < min (δ0 / 2) (1 / 32) := by positivity
  have hm1 := min_le_right (δ0 / 2) (1 / 32)
  have hm2 := min_le_left (δ0 / 2) (1 / 32)
  have hsmall : min (δ0 / 2) (1 / 32) < 1 / 16 := by linarith
  have hdist : dist (min (δ0 / 2) (1 / 32)) 0 < δ0 := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    linarith
  exact ⟨min (δ0 / 2) (1 / 32), hpos, hsmall, hball hdist⟩

/-- app_extremal 67: "the right side [of (40)] ... tends to `K` as `R₁, R₂ → 1` and `τ → 0`":
for every `ε > 0` there is an admissible triple with `1/(2π max β) ≥ K − ε`. -/
theorem K_approx {d ι η ω : ℝ} (hd : 0 < d) (hι : 0 ≤ ι) (hη : 0 < η) (hω : ω ≤ 1 / 8) :
    ∀ ε > 0, ∃ R1 R2 τ : ℝ, 1 < R1 ∧ R1 < R2 ∧ R2 < 3 ∧ 0 < τ ∧ τ < 1 / 8 ∧
      Kconst d ι η ω - ε ≤ 1 / (2 * π * betaMax d ι η ω R1 R2 τ) := by
  intro ε hε
  have hA := A_ge_one hι hη
  have hY : 0 < π * d ^ 2 * (1 + ι / η ^ 2) := by
    have : 0 < π * d ^ 2 := mul_pos pi_pos (pow_pos hd 2)
    nlinarith
  obtain ⟨h, hh0, hh1, hlt⟩ := limit_aux _ ω hY ε hε
  have h1 : 1 < 1 + h := by linarith
  have h12 : 1 + h < 1 + 2 * h := by linarith
  have h23 : 1 + 2 * h < 3 := by linarith
  have hτ : h < 1 / 8 := by linarith
  refine ⟨1 + h, 1 + 2 * h, h, h1, h12, h23, hh0, hτ, ?_⟩
  have hM := betaMax_pos (d := d) (ι := ι) (η := η) (ω := ω) (τ := h) hd hι hη h1 h12.le hτ hω
  have hMB := betaMax_le_bar (d := d) (ι := ι) (η := η) (ω := ω) (τ := h) hι hη h1 h12.le hτ hω
  have hstep : 1 / (2 * π * betaBar d ι η ω (1 + h) (1 + 2 * h) h) ≤
      1 / (2 * π * betaMax d ι η ω (1 + h) (1 + 2 * h) h) := by
    apply one_div_le_one_div_of_le (mul_pos (by positivity) hM)
    exact mul_le_mul_of_nonneg_left hMB (by positivity)
  have hval : 1 / (2 * π * betaBar d ι η ω (1 + h) (1 + 2 * h) h) =
      ((1 + h) ^ 2 / (1 + (1 + h) ^ 2) - h - ω) /
        (π * d ^ 2 * (1 + ι / η ^ 2) * (1 + 2 * h) ^ 2) := by
    unfold betaBar
    rw [recip_two_pi]
    ring
  have hK : Kconst d ι η ω = (1 / 2 - ω) / (π * d ^ 2 * (1 + ι / η ^ 2)) := rfl
  rw [hK]
  linarith

/-- **Theorem `thm:E`** (main.tex 401 to 408), the deduction from (40) (Step 0, app_extremal 55
to 67). `Bd` is the class `𝒞` (lowest isolated bands with `|C| = 1` of `N` band models of range
`d` satisfying (i), (ii)); `T ≥ 0`, `0 < r ≤ 1` (main.tex 108), `λ_π > 0`; `ι = 1` if `m < N`,
`0` if `m = N`; `ω = 0` if `m = 2`, `1/8` if `m ≥ 3`.
Parents (on paper): Theorem S ((E3d)) and Steps 1 to 4 (as in `eq40`).
Conclusions: (a) there is `c > 0` with `T ≥ c r` on `𝒞`; (b) along every sequence in `𝒞` with
`r_j → 0`, `liminf T_j/r_j ≥ K = (1/2 − ω)/(πd²(1 + ιη⁻²))` (the four values: `K_values`). -/
theorem thmE {Bd : Type*} (T r lam : Bd → ℝ) {d ι η ω : ℝ} (hd : 0 < d) (hι : 0 ≤ ι)
    (hη : 0 < η) (hω : ω ≤ 1 / 8) (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b ≤ 1) (hlam : ∀ b, 0 < lam b)
    (hS : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ δ > 0, ∀ᶠ j in atTop, 1 / (2 * π) - δ ≤ T (s j) / lam (s j) ^ 2)
    (hStep4 : ∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
      ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ R ∈ Ioo R1 R2,
        ∀ᶠ j in atTop, r (s (φ (ψ j))) ≤ beta d ι η ω R τ * lam (s (φ (ψ j))) ^ 2) :
    (∃ c > 0, ∀ b, c * r b ≤ T b) ∧
      ∀ s : ℕ → Bd, Tendsto (fun j => r (s j)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ j in atTop, Kconst d ι η ω - ε ≤ T (s j) / r (s j) := by
  have h40 := eq40 T r lam hd hι hη hω hT hr hlam hS hStep4
  constructor
  · have hM := betaMax_pos (d := d) (ι := ι) (η := η) (ω := ω) (R1 := 3 / 2) (R2 := 2)
      (τ := 1 / 16) hd hι hη (by norm_num) (by norm_num) (by norm_num) hω
    exact exists_c_of_liminf T r (L := 1 / (2 * π * betaMax d ι η ω (3 / 2) 2 (1 / 16)))
      (one_div_pos.mpr (mul_pos (by positivity) hM)) hT hr hr1
      (fun s hs => h40 s hs (3 / 2) 2 (1 / 16) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
  · apply liminf_of_family T r hT hr
    intro ε hε
    obtain ⟨R1, R2, τ, h1, h12, h23, hτ0, hτ, hK⟩ := K_approx hd hι hη hω ε hε
    exact ⟨_, hK, fun s hs => h40 s hs R1 R2 τ h1 h12 h23 hτ0 hτ⟩

/-- Non-vacuity of `thmE` (and of `eq40`, `eq40_gen`, `exists_c_of_liminf`,
`liminf_of_family`): the class `Bd = {t : ℝ // 0 < t ∧ t ≤ 1}` with `T = r = t`,
`λ = √(2πt)`, and `d = 1`, `ι = 0`, `η = 1`, `ω = 0` (the case `m = N = 2`). Theorem S holds
with equality (`T/λ² = 1/(2π)`), and the Step 4 bound holds for every subsequence with `ψ = id`
and `R = (R₁ + R₂)/2`, since `β ≥ 1/2`. A sequence with `r_j → 0` exists. -/
theorem thmE_nonvacuous :
    let Bd := {t : ℝ // 0 < t ∧ t ≤ 1}
    let T : Bd → ℝ := fun b => b.1
    let lam : Bd → ℝ := fun b => Real.sqrt (2 * π * b.1)
    (∀ b, 0 ≤ T b) ∧ (∀ b, 0 < T b) ∧ (∀ b, T b ≤ 1) ∧ (∀ b, 0 < lam b) ∧
      (∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
        ∀ δ > 0, ∀ᶠ j in atTop, 1 / (2 * π) - δ ≤ T (s j) / lam (s j) ^ 2) ∧
      (∀ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0) →
        ∀ R1 R2 τ : ℝ, 1 < R1 → R1 < R2 → R2 < 3 → 0 < τ → τ < 1 / 8 →
        ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ R ∈ Ioo R1 R2,
          ∀ᶠ j in atTop, T (s (φ (ψ j))) ≤ beta 1 0 1 0 R τ * lam (s (φ (ψ j))) ^ 2) ∧
      (∃ s : ℕ → Bd, Tendsto (fun j => T (s j)) atTop (𝓝 0)) := by
  intro Bd T lam
  have hsq : ∀ b : Bd, lam b ^ 2 = 2 * π * b.1 := fun b =>
    Real.sq_sqrt (mul_nonneg (by positivity) b.2.1.le)
  refine ⟨fun b => b.2.1.le, fun b => b.2.1, fun b => b.2.2, fun b => ?_, ?_, ?_, ?_⟩
  · exact Real.sqrt_pos.2 (mul_pos (by positivity) b.2.1)
  · intro s _ δ hδ
    refine Eventually.of_forall fun j => ?_
    have hb := (s j).2.1
    have hbne : (s j).1 ≠ 0 := hb.ne'
    have e : T (s j) / lam (s j) ^ 2 = 1 / (2 * π) := by
      rw [hsq]
      simp only [T]
      field_simp
    rw [e]
    linarith
  · intro s _ R1 R2 τ h1 h12 h23 hτ0 hτ φ _
    refine ⟨id, strictMono_id, (R1 + R2) / 2, ⟨by linarith, by linarith⟩,
      Eventually.of_forall fun j => ?_⟩
    have hβ := beta_ge_half (d := 1) (ι := 0) (η := 1) (ω := 0) (R := (R1 + R2) / 2) (τ := τ)
      le_rfl le_rfl one_pos (by linarith) hτ0.le hτ le_rfl (by norm_num)
    set b := s (φ (id j))
    have hb := b.2.1
    rw [hsq]
    have hπ := pi_gt_three
    simp only [T]
    nlinarith [mul_le_mul_of_nonneg_right hβ (mul_nonneg (by positivity) hb.le : (0 : ℝ) ≤ 2 * π * b.1)]
  · exact ⟨fun j => ⟨1 / ((j : ℝ) + 1), by positivity,
      by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]⟩,
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-! ## 5. Corollary `cor:E2` (main.tex 466 to 473, proof app_extremal 108 to 114) -/

/-- The local hypotheses (i), (ii) of `thm:E` on the disc `B_j` of a band `b`
(app_extremal 108 and Remark (3), line 104): for every `k ∈ B(b)`,
(i) `m = 2` or `E_m − E_2 ≤ D/8`, and (ii) `m = N` or `E_{m+1} − E_m ≥ ηW`. -/
def LocalHyp {Bd Pt : Type*} (N : ℕ) (Bset : Bd → Set Pt) (E : Bd → ℕ → Pt → ℝ)
    (D W : Bd → ℝ) (m : ℕ) (η : ℝ) (b : Bd) : Prop :=
  ∀ k ∈ Bset b, (m = 2 ∨ E b m k - E b 2 k ≤ D b / 8) ∧
    (m = N ∨ η * W b ≤ E b (m + 1) k - E b m k)

/-- The parent of `cor:E2`: Theorem `thm:E` in its local form (app_extremal 108 with Remark (3)):
for each `m ∈ {2,…,N}` and `η ∈ (0,1]` there is `κ > 0` such that every sequence of the class
with `T_j → 0` that satisfies (i), (ii) on `B_j` for every `j` has `T_j/r_j ≥ κ` for large `j`
(this is (40), whose right side is positive). -/
def LocalThmE {Bd Pt : Type*} (N : ℕ) (Bset : Bd → Set Pt) (E : Bd → ℕ → Pt → ℝ)
    (T r D W : Bd → ℝ) : Prop :=
  ∀ m, 2 ≤ m → m ≤ N → ∀ η, 0 < η → η ≤ 1 → ∃ κ > 0, ∀ s : ℕ → Bd,
    Tendsto (fun j => T (s j)) atTop (𝓝 0) → (∀ j, LocalHyp N Bset E D W m η (s j)) →
    ∀ᶠ j in atTop, κ ≤ T (s j) / r (s j)

/-- Core of the proof of `cor:E2` (app_extremal 108): no subsequence of a sequence with
`T_j/r_j → 0` satisfies the local hypotheses for an admissible `(m, η)` at every index.
"`T_j/r_j → 0`, hence `T_j → 0` since `r_j ≤ 1`" is part of the proof. -/
theorem no_local_subseq {Bd Pt : Type*} (N : ℕ) (Bset : Bd → Set Pt) (E : Bd → ℕ → Pt → ℝ)
    (T r D W : Bd → ℝ) (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b) (hr1 : ∀ b, r b ≤ 1)
    (hE : LocalThmE N Bset E T r D W) (s : ℕ → Bd)
    (hlim : Tendsto (fun j => T (s j) / r (s j)) atTop (𝓝 0))
    (m : ℕ) (hm2 : 2 ≤ m) (hmN : m ≤ N) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hloc : ∀ j, LocalHyp N Bset E D W m η (s (φ j))) :
    False := by
  have hTle : ∀ j, T (s j) ≤ T (s j) / r (s j) := by
    intro j
    rw [le_div_iff₀ (hr _)]
    exact mul_le_of_le_one_right (hT _) (hr1 _)
  have hT0 : Tendsto (fun j => T (s j)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun j => hT _) hTle
  obtain ⟨κ, hκ, hκs⟩ := hE m hm2 hmN η hη hη1
  have h1 := hκs (fun j => s (φ j)) (hT0.comp hφ.tendsto_atTop) hloc
  have h2 := (hlim.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hκ)
  obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
  have hj1' : κ ≤ T (s (φ j)) / r (s (φ j)) := hj1
  have hj2' : T (s (φ j)) / r (s (φ j)) < κ := hj2
  linarith

/-- **Corollary `cor:E2`** (main.tex 466 to 473), from the local form of `thm:E`
(`LocalThmE`, app_extremal 108 and Remark (3)). `Bd` is the class of lowest isolated bands with
`|C| = 1` of `N` band models of range `d`, each with a chosen centre `c` of a disc of radius
`λ_π` carrying energy `π` and `B = ` the closed disc of radius `3λ_π` around it (`Bset b`);
`E b i k` is the `i`-th eigenvalue at `k`; `0 ≤ T`, `0 < r ≤ 1`, `W > 0` (main.tex 106 to 108).
For a sequence `s` with `T_j/r_j → 0`, as printed, with `min_{B_j}` and `max_{B_j}` written
pointwise (`∃ k ∈ B_j`):
(1) for every `ε > 0`, for large `j` some `k ∈ B_j` has `E₃ − E₂ < εW_j`
    (that is `min_{B_j}(E₃ − E₂)/W_j → 0`, the minimum being attained and `≥ 0`);
(2) for `3 ≤ m ≤ N − 1` and every `η > 0`, for large `j`, some `k ∈ B_j` has
    `E_m − E_2 > D_j/8` or some `k ∈ B_j` has `E_{m+1} − E_m < ηW_j`;
    and for large `j` some `k ∈ B_j` has `E_N − E_2 > D_j/8`;
(3) for `N = 3`: for large `j` some `k ∈ B_j` has `E₃ − E₂ > D_j/8`, together with (1).
The proof caps `η` at `1` (`min η 1`) instead of the paper's remark "then necessarily `η ≤ 1`"
(which needs a point of `B_j` and `E_{m+1} − E_m ≤ W`). -/
theorem corE2 {Bd Pt : Type*} (N : ℕ) (hN : 3 ≤ N) (Bset : Bd → Set Pt)
    (E : Bd → ℕ → Pt → ℝ) (T r D W : Bd → ℝ) (hT : ∀ b, 0 ≤ T b) (hr : ∀ b, 0 < r b)
    (hr1 : ∀ b, r b ≤ 1) (hW : ∀ b, 0 < W b) (hE : LocalThmE N Bset E T r D W)
    (s : ℕ → Bd) (hlim : Tendsto (fun j => T (s j) / r (s j)) atTop (𝓝 0)) :
    (∀ ε > 0, ∀ᶠ j in atTop, ∃ k ∈ Bset (s j), E (s j) 3 k - E (s j) 2 k < ε * W (s j)) ∧
    (∀ m, 3 ≤ m → m ≤ N - 1 → ∀ η > 0, ∀ᶠ j in atTop,
      (∃ k ∈ Bset (s j), D (s j) / 8 < E (s j) m k - E (s j) 2 k) ∨
      (∃ k ∈ Bset (s j), E (s j) (m + 1) k - E (s j) m k < η * W (s j))) ∧
    (∀ᶠ j in atTop, ∃ k ∈ Bset (s j), D (s j) / 8 < E (s j) N k - E (s j) 2 k) ∧
    (N = 3 → (∀ᶠ j in atTop, ∃ k ∈ Bset (s j), D (s j) / 8 < E (s j) 3 k - E (s j) 2 k) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∃ k ∈ Bset (s j), E (s j) 3 k - E (s j) 2 k < ε * W (s j)) := by
  have core := no_local_subseq N Bset E T r D W hT hr hr1 hE s hlim
  -- item (1)
  have item1 : ∀ ε > 0, ∀ᶠ j in atTop,
      ∃ k ∈ Bset (s j), E (s j) 3 k - E (s j) 2 k < ε * W (s j) := by
    intro ε hε
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
    refine core 2 le_rfl (by omega) (min ε 1) (lt_min hε one_pos) (min_le_right _ _) φ hφ ?_
    intro j; unfold LocalHyp; intro k hk
    have hb := hbad j
    push Not at hb
    have h1 := hb k hk
    have h2 : min ε 1 * W (s (φ j)) ≤ ε * W (s (φ j)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hW _).le
    refine ⟨Or.inl rfl, Or.inr ?_⟩
    show min ε 1 * W (s (φ j)) ≤ E (s (φ j)) 3 k - E (s (φ j)) 2 k
    linarith
  -- item (2), second part (m = N)
  have item2N : ∀ᶠ j in atTop, ∃ k ∈ Bset (s j), D (s j) / 8 < E (s j) N k - E (s j) 2 k := by
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
    refine core N (by omega) le_rfl 1 one_pos le_rfl φ hφ ?_
    intro j; unfold LocalHyp; intro k hk
    have hb := hbad j
    push Not at hb
    exact ⟨Or.inr (hb k hk), Or.inl rfl⟩
  refine ⟨item1, ?_, item2N, fun h3 => ⟨?_, item1⟩⟩
  · intro m hm3 hmN η hη
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨φ, hφ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
    refine core m (by omega) (by omega) (min η 1) (lt_min hη one_pos) (min_le_right _ _) φ hφ ?_
    intro j; unfold LocalHyp; intro k hk
    have hb := hbad j
    push Not at hb
    have h1 := hb.1 k hk
    have h2 := hb.2 k hk
    have h3 : min η 1 * W (s (φ j)) ≤ η * W (s (φ j)) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (hW _).le
    exact ⟨Or.inr h1, Or.inr (by linarith)⟩
  · subst h3
    exact item2N

/-! ### Non-vacuity of `corE2`

`N = 3`, one point per disc (`Pt = Unit`), bands `b = (x, g)` with `0 < x ≤ 1`, `0 ≤ g`:
`E₁ = 0`, `E₂ = x`, `E₃ = x + g`, `D = x`, `W = 1` (so `r = D/W = x`), and
`T = x·(g + [g ≤ x/8])`. The local form of `thm:E` holds with `κ = η` for both `m = 2`
(where (ii) forces `g ≥ η`) and `m = 3` (where (i) forces `g ≤ x/8`, so `T/r ≥ 1`), and the
premise is met by actual sequences, e.g. `(1/(j+1), 1)` for `m = 2`. The sequence
`x_j = g_j = 1/(j+1)` has `T_j/r_j = g_j → 0`. -/

/-- Bands of the instance. -/
abbrev ExBd : Type := {p : ℝ × ℝ // 0 < p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2}

def exB (x g : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (hg : 0 ≤ g) : ExBd := ⟨(x, g), hx0, hx1, hg⟩

noncomputable def exE (b : ExBd) (i : ℕ) (_ : Unit) : ℝ :=
  if i = 2 then b.1.1 else if i = 3 then b.1.1 + b.1.2 else 0

noncomputable def exT (b : ExBd) : ℝ :=
  b.1.1 * (b.1.2 + if b.1.2 ≤ b.1.1 / 8 then 1 else 0)

def exr (b : ExBd) : ℝ := b.1.1

def exD (b : ExBd) : ℝ := b.1.1

def exW (_ : ExBd) : ℝ := 1

lemma succ_le_one (j : ℕ) : 1 / ((j : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

/-- The sequence with `T_j/r_j → 0`: `x_j = g_j = 1/(j+1)`. -/
noncomputable def exS (j : ℕ) : ExBd :=
  exB (1 / ((j : ℝ) + 1)) (1 / ((j : ℝ) + 1)) (by positivity) (succ_le_one j) (by positivity)

/-- A sequence meeting the premise of the parent for `m = 2`, `η = 1`: `x_j = 1/(j+1)`, `g = 1`. -/
noncomputable def exS' (j : ℕ) : ExBd :=
  exB (1 / ((j : ℝ) + 1)) 1 (by positivity) (succ_le_one j) (by norm_num)

lemma exT_div (b : ExBd) : exT b / exr b = b.1.2 + if b.1.2 ≤ b.1.1 / 8 then 1 else 0 := by
  unfold exT exr
  have := b.2.1
  have hne : b.1.1 ≠ 0 := this.ne'
  field_simp

/-- All hypotheses of `corE2` hold together for the instance (with `N = 3`, `B = univ`), with the
sequence `exS`; and the parent's premise is not empty: `exS'` satisfies (ii) with `m = 2`,
`η = 1` at every `j`, with `T_j → 0`. -/
theorem corE2_nonvacuous :
    (∀ b, 0 ≤ exT b) ∧ (∀ b, 0 < exr b) ∧ (∀ b, exr b ≤ 1) ∧ (∀ b, 0 < exW b) ∧
      LocalThmE 3 (fun _ : ExBd => (univ : Set Unit)) exE exT exr exD exW ∧
      Tendsto (fun j => exT (exS j) / exr (exS j)) atTop (𝓝 0) ∧
      Tendsto (fun j => exT (exS' j)) atTop (𝓝 0) ∧
      ∀ j, LocalHyp 3 (fun _ : ExBd => (univ : Set Unit)) exE exD exW 2 1 (exS' j) := by
  refine ⟨fun b => ?_, fun b => b.2.1, fun b => b.2.2.1, fun _ => one_pos, ?_, ?_, ?_, ?_⟩
  · unfold exT
    have h1 := b.2.1
    have h2 := b.2.2.2
    split_ifs <;> nlinarith
  · unfold LocalThmE
    intro m hm2 hm3 η hη hη1
    refine ⟨η, hη, fun s _ hloc => Eventually.of_forall fun j => ?_⟩
    have hl := hloc j () (mem_univ _)
    rw [exT_div]
    have hg := (s j).2.2.2
    interval_cases m
    · -- m = 2: (ii) gives η ≤ g
      rcases hl.2 with h | h
      · norm_num at h
      · simp only [exE, exW] at h
        norm_num at h
        split_ifs <;> linarith
    · -- m = 3: (i) gives g ≤ x/8, so T/r ≥ 1 ≥ η
      rcases hl.1 with h | h
      · norm_num at h
      · simp only [exE, exD] at h
        norm_num at h
        rw [if_pos (by linarith)]
        linarith
  · have e : ∀ j : ℕ, exT (exS j) / exr (exS j) = 1 / ((j : ℝ) + 1) := by
      intro j
      rw [exT_div]
      have hp : 0 < 1 / ((j : ℝ) + 1) := by positivity
      show 1 / ((j : ℝ) + 1) + (if 1 / ((j : ℝ) + 1) ≤ 1 / ((j : ℝ) + 1) / 8 then 1 else 0) =
        1 / ((j : ℝ) + 1)
      rw [if_neg (by intro h; linarith)]
      ring
    exact (tendsto_congr e).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  · have e : ∀ j : ℕ, exT (exS' j) = 1 / ((j : ℝ) + 1) := by
      intro j
      have h1 := succ_le_one j
      show 1 / ((j : ℝ) + 1) * (1 + if (1 : ℝ) ≤ 1 / ((j : ℝ) + 1) / 8 then 1 else 0) =
        1 / ((j : ℝ) + 1)
      rw [if_neg (by intro h; linarith)]
      ring
    exact (tendsto_congr e).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  · intro j
    unfold LocalHyp
    intro k _
    refine ⟨Or.inl rfl, Or.inr ?_⟩
    simp only [exE, exW, exS', exB]
    norm_num

/-! ## 6. Theorem `thm:Fprime`: joining the two cases (main.tex 440 to 446, 854, 863 to 871) -/

/-- **Theorem `thm:Fprime`, constant** (main.tex 443), with both cases of the proof. Parents:
Theorem R (`c_N λ² ≤ T`), and Steps 1 to 4 in the form of their final inequality (main.tex 871):
if `T ≤ δ' = min(δ_Q, 1/(2·10⁴C_Q))` and `3.2λ < π` (the embedded disc case, main.tex 854)
then `r ≤ (43648 C_Q + 36d²/c_N) T`. With `0 ≤ r ≤ 1`, `λ ≥ 0`, `d ≥ 1` the conclusion is
`T ≥ c r`, `c = min(δ_Q, 1/(2·10⁴C_Q), 1/(43648 C_Q + 36d²/c_N))`. The two halves are
`Qgeo.FprimeConst.Fprime_constant` and `Qgeo.FprimeConst.embedded_case`; this only joins them. -/
theorem Fprime_full (T r l δQ CQ cN d : ℝ) (hδQ : 0 < δQ) (hCQ : 0 < CQ) (hcN : 0 < cN)
    (hd : 1 ≤ d) (hl : 0 ≤ l) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hR : cN * l ^ 2 ≤ T)
    (hsteps : T ≤ min δQ (1 / (2 * 10 ^ 4 * CQ)) → 3.2 * l < π →
      r ≤ (43648 * CQ + 36 * d ^ 2 / cN) * T) :
    min δQ (min (1 / (2 * 10 ^ 4 * CQ)) (1 / (43648 * CQ + 36 * d ^ 2 / cN))) * r ≤ T := by
  by_cases hπ : 3.2 * l < π
  · exact Qgeo.FprimeConst.Fprime_constant T r δQ CQ cN d hδQ hCQ hcN hr0 hr1
      (fun h => hsteps h hπ)
  · exact Qgeo.FprimeConst.embedded_case T l r δQ CQ cN d hδQ hCQ hcN hd hl hR
      (not_lt.mp hπ) hr0 hr1

/-- The constant of `conj:linear` (main.tex 397) with `C_Q = 2.4·10¹⁸` (Theorem `thm:Q`) is
positive for every `δ_Q > 0`, `c_N > 0`. -/
theorem linear_const_pos (δQ cN d : ℝ) (hδQ : 0 < δQ) (hcN : 0 < cN) :
    0 < min δQ (min (1 / (2 * 10 ^ 4 * 2.4e18)) (1 / (43648 * 2.4e18 + 36 * d ^ 2 / cN))) := by
  have h : 0 ≤ 36 * d ^ 2 / cN := div_nonneg (by positivity) hcN.le
  refine lt_min hδQ (lt_min (by norm_num) ?_)
  apply one_div_pos.mpr
  have : (0 : ℝ) < 43648 * 2.4e18 := by norm_num
  linarith

/-- Non-vacuity of `Fprime_full`, with the Steps branch reached (`T ≤ δ'` and `3.2λ < π`):
`T = 1/(2·10⁴)`, `r = 0`, `λ = 0`, `δ_Q = C_Q = c_N = d = 1`. -/
theorem Fprime_full_nonvacuous :
    ∃ T r l δQ CQ cN d : ℝ, 0 < δQ ∧ 0 < CQ ∧ 0 < cN ∧ 1 ≤ d ∧ 0 ≤ l ∧ 0 ≤ r ∧ r ≤ 1 ∧
      cN * l ^ 2 ≤ T ∧ T ≤ min δQ (1 / (2 * 10 ^ 4 * CQ)) ∧ 3.2 * l < π ∧
      (T ≤ min δQ (1 / (2 * 10 ^ 4 * CQ)) → 3.2 * l < π →
        r ≤ (43648 * CQ + 36 * d ^ 2 / cN) * T) := by
  refine ⟨1 / (2 * 10 ^ 4), 0, 0, 1, 1, 1, 1, by norm_num, by norm_num, by norm_num, le_rfl,
    le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, ?_, fun _ _ => by norm_num⟩
  rw [mul_zero]
  exact pi_pos

end Qgeo.E2Deduction

#print axioms Qgeo.E2Deduction.K_eq
#print axioms Qgeo.E2Deduction.K_values
#print axioms Qgeo.E2Deduction.four_times
#print axioms Qgeo.E2Deduction.denom_pos
#print axioms Qgeo.E2Deduction.step1_const
#print axioms Qgeo.E2Deduction.step2
#print axioms Qgeo.E2Deduction.step3_kappa0
#print axioms Qgeo.E2Deduction.theta_half
#print axioms Qgeo.E2Deduction.step4_display
#print axioms Qgeo.E2Deduction.step4_eventually
#print axioms Qgeo.E2Deduction.eq40_gen
#print axioms Qgeo.E2Deduction.eq40
#print axioms Qgeo.E2Deduction.exists_c_of_liminf
#print axioms Qgeo.E2Deduction.liminf_of_family
#print axioms Qgeo.E2Deduction.K_approx
#print axioms Qgeo.E2Deduction.thmE
#print axioms Qgeo.E2Deduction.thmE_nonvacuous
#print axioms Qgeo.E2Deduction.no_local_subseq
#print axioms Qgeo.E2Deduction.corE2
#print axioms Qgeo.E2Deduction.corE2_nonvacuous
#print axioms Qgeo.E2Deduction.Fprime_full
#print axioms Qgeo.E2Deduction.linear_const_pos
#print axioms Qgeo.E2Deduction.Fprime_full_nonvacuous
