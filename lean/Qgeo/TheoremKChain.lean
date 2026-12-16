import Qgeo.NormalForm
import Qgeo.SymEquality
import Qgeo.SymA0Div

/-!
# Theorem K (range one, `liminf T/r ≥ 31/48`) as a conditional statement

Paper: `qgeo/paper/app_kappa1.tex`, Proposition `appK:R` (lines 57 to 91) and display
(appK:31) (lines 109 to 112), combined with `Qgeo.Sym.reduced_bound_original`
(`Qgeo/NormalForm.lean`).

This file is a theorem CONDITIONAL on displays of the paper, in the style of
`Qgeo/RangeFree.lean`. The band maps `h_j`, the deficit `T_j` as an integral, the blow up and
the bubble are not formalised. Every sequence is an abstract real or complex sequence, and
the hypotheses (structure `Hyp`) are the displays the paper derives from Lemma `appK:U2`,
Lemma `appK:LB` and the `C¹` convergence `q_j → q`.

## Part A: Steps 2 to 5 of Proposition `appK:R` (lines 74 to 90), sequence algebra

Dictionary (Lean name, paper object):
* `T j`  : `T_j`;  `r j` : `r_j = min |h_j|` (with `max |h_j| = 1`);
* `M j`  : `M_j = sup_{|κ|≤1} |h_j(c_j + λ_j κ)|`;  `lam j` : `λ_j`;  `rho j` : `ρ_j`;
* `hc j` : `|h_j(c_j)|`;
* `qc j`, `zq j`, `zbq j` : `q_j(c_j)`, `∂_z q_j(c_j)`, `∂_z̄ q_j(c_j)`;
* `q0`, `z0`, `zb0` : `q(k₀)`, `∂_z q(k₀)`, `∂_z̄ q(k₀)`;
* `S0` : `S₀`;  `μ'` : `μ'` of (appK:21), `|μ'| = |μ|`;  `a` : `a` of (R1);
* `J` : `J(q, f) ∈ [0, ∞]`;  `L` : `𝓛 = lim T_j / r_j`;
* `chi rho lam M j` : `χ_j = ρ_j λ_j / M_j` (line 74).

Hypotheses (fields of `Hyp`), each a display of the paper:
* `d22a`, `d22b`, `d22c`: display (appK:22), line 76.
* `C1q`, `C1z`, `C1zb`: `q_j → q` in `C¹` and `c_j → k₀`, line 78.
* `U2M`: `M_j/λ_j² → a/(2 S₀ |μ|²)`, line 78 (Lemma `appK:U2`, line 21).
* `U2h`: `|h_j(c_j)|/M_j → S₀`, Lemma `appK:U2`, line 21 (used at line 85).
* `U2lam`: `λ_j → 0`, Lemma `appK:U2`, line 17.
* `r_le`: `r_j = min |h_j| ≤ |h_j(c_j)|`, lines 83 and 87.
* `LB`: Lemma `appK:LB`, `liminf T_j/ρ_j² ≥ J(q,f)/2π`, line 41; the `liminf` is in `EReal`
  (no junk value), `J` in `[0, ∞]`.
* `J_pos`: `J(q, f) > 0`, the last sentence of Lemma `appK:LB` (line 43), used in Step 3.
* `lim`: `T_j / r_j → 𝓛`, line 58.
* Signs: `r_j, M_j, λ_j, ρ_j > 0`, `S₀ > 0`, `μ' ≠ 0`, `a > 0`.

Results: `reduction` gives (R2) `z0 ≠ 0`, `zb0 = 0`, `q0 = 0` (line 62); (R3) for every
`ε > 0`, eventually `r_j ≤ (ρ_j² ℓ²/(2a))(1 + ε)` with `ℓ = |z0|` (line 63); (R4) `J < ∞` and
`(a/(π ℓ²)) J ≤ 𝓛` (line 64), both as a real inequality on `J.toReal` and in `[0, ∞]`.

Remarks on the hypothesis list (checked against the proof here):
* Every listed hypothesis is used. `U2lam` (`λ_j → 0`) is used only for `q0 = 0`, through
  `M_j/ρ_j = λ_j χ_j⁻¹ → 0 · ℓ/(2 S₀ |μ'|) = 0`; boundedness of `λ_j` would not suffice.
* The proof here differs from the paper's order: `χ_j⁻¹ → ℓ/(2 S₀ |μ'|)` holds whether or not
  `ℓ = 0`, so `zb0 = 0` and `q0 = 0` do not use `ℓ > 0` (the paper derives them in Step 4,
  after Step 3), and `r_j/ρ_j² ≤ g_j → ℓ²/(2a)` covers Step 3 (`ℓ = 0` gives `g_j → 0`) and
  Step 4 at once. The paper's `|h_j(c_j)| ≤ M_j` (line 83) is not needed: `U2h` replaces it.
* Not needed: `T_j ≥ 0`, `hc_j ≥ 0`.

## Part B: range one (`theoremK`)

For `f` real of range one, `f ≥ 0`, `max f = 1`, `f(0) = 0`, `Hess f(0) = a I`, and `q` of
range one, if the Part A hypotheses hold with `q0 = q(0)`, `z0 = ∂_z q(0)`, `zb0 = ∂_z̄ q(0)`,
`J = J(q, f)`, and the degenerate clause of `reduced_bound_original` holds, then `𝓛 ≥ 31/48`.
`∇f(0) = 0` is not a hypothesis: it follows from `f ≥ 0 = f(0)` (`IsLocalMin.deriv_eq_zero`).

`theoremK_dz` is the same with the weaker degenerate clause `f = a p⁽⁰⁾ → ∂_z q(π, π) = 0`
(`Qgeo.Sym.reduced_bound_dz`, `Qgeo/SymA0Div.lean`): there `q(π, π) = 0` and
`∂_z̄ q(π, π) = 0` come from `J < ∞` in Lean (`A0_vanish`), so only the subcase `β₁ = 0`,
`α₁ ≠ 0` of Step 2 of Lemma `appK:A0` (the contour argument) stays a hypothesis.

## What stays on paper

The existence of the subsequence, the frame and the bubble datum (Step 1 of `appK:R`,
Lemma `appK:U2`, i.e. Proposition `appU:precise` and Corollary `appU:U2`); the derivation of
display (appK:22) from (appK:21); the `C¹` convergence `q_j → q`, `c_j → k₀`; Lemma `appK:LB`
including `J > 0` (Lemma `appK:B1`); the translation `k₀ = 0` of Section `appK:sec:normal`
(line 101), which is why `f`, `q` are evaluated at the origin; and Steps 1 and 2 of Lemma
`appK:A0`, whose conclusion `∇q(π, π) = 0` is the clause `h0` for `f = a p⁽⁰⁾`.

## Witnesses

* `witnessA`: explicit sequences satisfying every field of `Hyp` (with `λ_j = 1/(j+1)`,
  `S₀ = 1`, `μ' = 1/2`, `a = 1/2`, `ℓ = 1`, `J = 31π/24`, `𝓛 = 31/48`), and `witnessA_tight`:
  (R3) holds with equality for every `j` (`ε = 0`), Lemma B holds with equality
  (`T_j/ρ_j² = J/2π` for every `j`), and (R4) holds with equality.
* `instanceB`: the pair `f = p_{1/2}/2` (so `max f = 1`, `a = 1/2`), `q = q_{11/32}`, with the
  sequences of `witnessA`, satisfies every hypothesis of `theoremK`, and
  `(a/(π ℓ²)) J(q, f) = 31/48 = 𝓛`. `theoremK_instance` applies `theoremK` to it, so
  `𝓛 = 31/48` is attained. In this instance the degenerate clause holds vacuously
  (`f ≠ a p⁽⁰⁾`, seen at `(π, π)`), and the sequences are abstract sequences attached to
  the pair, not a band sequence `h_j`.
-/

noncomputable section

namespace Qgeo.KChain

open Filter Topology Real
open scoped ENNReal

/-- `χ_j = ρ_j λ_j / M_j` (`app_kappa1.tex` line 74). -/
def chi (rho lam M : ℕ → ℝ) (j : ℕ) : ℝ := rho j * lam j / M j

/-- The hypotheses of Part A. Each field is a display of `app_kappa1.tex`; see the module
docstring for the line of each. -/
structure Hyp (T r M lam rho hc : ℕ → ℝ) (qc zq zbq : ℕ → ℂ) (q0 z0 zb0 : ℂ)
    (S0 : ℝ) (μ' : ℂ) (a : ℝ) (J : ℝ≥0∞) (L : ℝ) : Prop where
  /-- `r_j > 0` (`h_j` has no zero). -/
  r_pos : ∀ j, 0 < r j
  /-- `M_j > 0`. -/
  M_pos : ∀ j, 0 < M j
  /-- `λ_j > 0`. -/
  lam_pos : ∀ j, 0 < lam j
  /-- `ρ_j > 0` (line 26). -/
  rho_pos : ∀ j, 0 < rho j
  /-- `S₀ > 0` (line 17). -/
  S0_pos : 0 < S0
  /-- `μ' ≠ 0` (lines 17 and 70). -/
  mu_ne : μ' ≠ 0
  /-- `a > 0` (line 21, (R1) line 61). -/
  a_pos : 0 < a
  /-- `J(q, f) > 0`, Lemma `appK:LB`, line 43. -/
  J_pos : 0 < J
  /-- (appK:22), first relation, line 76. -/
  d22a : Tendsto (fun j => (rho j / M j) • qc j) atTop (𝓝 0)
  /-- (appK:22), second relation, line 76. -/
  d22b : Tendsto (fun j => chi rho lam M j • zq j) atTop (𝓝 ((2 * S0 : ℝ) • μ'))
  /-- (appK:22), third relation, line 76. -/
  d22c : Tendsto (fun j => chi rho lam M j • zbq j) atTop (𝓝 0)
  /-- `q_j(c_j) → q(k₀)`, line 78. -/
  C1q : Tendsto qc atTop (𝓝 q0)
  /-- `∂_z q_j(c_j) → ∂_z q(k₀)`, line 78. -/
  C1z : Tendsto zq atTop (𝓝 z0)
  /-- `∂_z̄ q_j(c_j) → ∂_z̄ q(k₀)`, line 78. -/
  C1zb : Tendsto zbq atTop (𝓝 zb0)
  /-- Lemma `appK:U2`: `M_j/λ_j² → a/(2 S₀ |μ|²)`, line 78 (line 21). -/
  U2M : Tendsto (fun j => M j / lam j ^ 2) atTop (𝓝 (a / (2 * S0 * ‖μ'‖ ^ 2)))
  /-- Lemma `appK:U2`: `|h_j(c_j)|/M_j → S₀`, line 21. -/
  U2h : Tendsto (fun j => hc j / M j) atTop (𝓝 S0)
  /-- Lemma `appK:U2`: `λ_j → 0`, line 17. -/
  U2lam : Tendsto lam atTop (𝓝 0)
  /-- `r_j ≤ |h_j(c_j)|`, lines 83 and 87. -/
  r_le : ∀ j, r j ≤ hc j
  /-- Lemma `appK:LB`: `liminf T_j/ρ_j² ≥ J(q,f)/2π`, line 41 (liminf in `EReal`). -/
  LB : ((J / ENNReal.ofReal (2 * π) : ℝ≥0∞) : EReal) ≤
    liminf (fun j => ((T j / rho j ^ 2 : ℝ) : EReal)) atTop
  /-- `T_j / r_j → 𝓛`, line 58. -/
  lim : Tendsto (fun j => T j / r j) atTop (𝓝 L)

section PartA

variable {T r M lam rho hc : ℕ → ℝ} {qc zq zbq : ℕ → ℂ} {q0 z0 zb0 : ℂ} {S0 : ℝ} {μ' : ℂ}
  {a : ℝ} {J : ℝ≥0∞} {L : ℝ}

theorem chi_pos (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) (j : ℕ) :
    0 < chi rho lam M j := by
  unfold chi
  have := h.rho_pos j
  have := h.lam_pos j
  have := h.M_pos j
  positivity

/-- `χ_j⁻¹ → ℓ/(2 S₀ |μ'|)`, from the second relation of (appK:22) and `∂_z q_j(c_j) → ∂_z q(k₀)`.
This holds also when `ℓ = 0`. -/
theorem chi_inv_tendsto (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    Tendsto (fun j => (chi rho lam M j)⁻¹) atTop (𝓝 (‖z0‖ / (2 * S0 * ‖μ'‖))) := by
  have hS := h.S0_pos
  have hm := norm_pos_iff.2 h.mu_ne
  have hpos : 0 < 2 * S0 * ‖μ'‖ := by positivity
  have h1 : Tendsto (fun j => ‖chi rho lam M j • zq j‖) atTop (𝓝 (2 * S0 * ‖μ'‖)) := by
    have h2 := h.d22b.norm
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * S0)] at h2
  have h3 := h.C1z.norm.div h1 hpos.ne'
  refine h3.congr' ?_
  filter_upwards [h1.eventually_ne hpos.ne'] with j hj
  have hc := chi_pos h j
  show ‖zq j‖ / ‖chi rho lam M j • zq j‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hj ⊢
  have hz : ‖zq j‖ ≠ 0 := right_ne_zero_of_mul hj
  rw [mul_comm, ← div_div, div_self hz, one_div]

/-- (R2), second part: `∂_z̄ q(k₀) = 0` (line 85). -/
theorem zb0_eq (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) : zb0 = 0 := by
  have h1 := (chi_inv_tendsto h).smul h.d22c
  rw [smul_zero] at h1
  refine tendsto_nhds_unique h.C1zb (h1.congr fun j => ?_)
  rw [smul_smul, inv_mul_cancel₀ (chi_pos h j).ne', one_smul]

/-- (R2), first part: `q(k₀) = 0` (line 85). -/
theorem q0_eq (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) : q0 = 0 := by
  have hl : Tendsto (fun j => lam j * (chi rho lam M j)⁻¹) atTop (𝓝 0) := by
    have h2 := h.U2lam.mul (chi_inv_tendsto h)
    rwa [zero_mul] at h2
  have h1 := hl.smul h.d22a
  rw [smul_zero] at h1
  refine tendsto_nhds_unique h.C1q (h1.congr fun j => ?_)
  rw [smul_smul]
  have e : lam j * (chi rho lam M j)⁻¹ * (rho j / M j) = 1 := by
    unfold chi
    have := (h.rho_pos j).ne'
    have := (h.lam_pos j).ne'
    have := (h.M_pos j).ne'
    field_simp
  rw [e, one_smul]

/-- `M_j/ρ_j² → ℓ²/(2 a S₀)`: display (appK:23), line 80, read as `M_j/ρ_j² = χ_j⁻² (M_j/λ_j²)⁻¹`. -/
theorem M_div_rho_sq (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    Tendsto (fun j => M j / rho j ^ 2) atTop (𝓝 (‖z0‖ ^ 2 / (2 * a * S0))) := by
  have hS := h.S0_pos
  have hm := norm_pos_iff.2 h.mu_ne
  have ha := h.a_pos
  have hb : a / (2 * S0 * ‖μ'‖ ^ 2) ≠ 0 := by positivity
  have h1 := ((chi_inv_tendsto h).pow 2).mul (h.U2M.inv₀ hb)
  have e : (‖z0‖ / (2 * S0 * ‖μ'‖)) ^ 2 * (a / (2 * S0 * ‖μ'‖ ^ 2))⁻¹
      = ‖z0‖ ^ 2 / (2 * a * S0) := by
    have := hS.ne'
    have := hm.ne'
    have := ha.ne'
    field_simp
  rw [e] at h1
  refine h1.congr fun j => ?_
  unfold chi
  have := (h.rho_pos j).ne'
  have := (h.lam_pos j).ne'
  have := (h.M_pos j).ne'
  field_simp

/-- `g_j = (|h_j(c_j)|/M_j)(M_j/ρ_j²) → ℓ²/(2a)` (line 85). -/
theorem g_tendsto (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    Tendsto (fun j => hc j / M j * (M j / rho j ^ 2)) atTop (𝓝 (‖z0‖ ^ 2 / (2 * a))) := by
  have h1 := h.U2h.mul (M_div_rho_sq h)
  have e : S0 * (‖z0‖ ^ 2 / (2 * a * S0)) = ‖z0‖ ^ 2 / (2 * a) := by
    have := h.S0_pos.ne'
    have := h.a_pos.ne'
    field_simp
  rwa [e] at h1

/-- `r_j/ρ_j² ≤ g_j` (line 87). -/
theorem r_div_le_g (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) (j : ℕ) :
    r j / rho j ^ 2 ≤ hc j / M j * (M j / rho j ^ 2) := by
  have e : hc j / M j * (M j / rho j ^ 2) = hc j / rho j ^ 2 := by
    rw [div_mul_div_comm, mul_comm (hc j) (M j), mul_div_mul_left _ _ (h.M_pos j).ne']
  rw [e]
  have := h.rho_pos j
  gcongr
  exact h.r_le j

/-- Lemma `appK:LB` unfolded: below `J/2π`, eventually below `T_j/ρ_j²`. -/
theorem lb_eventually (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ENNReal.ofReal x < J / ENNReal.ofReal (2 * π)) :
    ∀ᶠ j in atTop, x < T j / rho j ^ 2 := by
  have e : ((ENNReal.ofReal x : ℝ≥0∞) : EReal) = (x : EReal) := by
    rw [EReal.coe_ennreal_ofReal]
    exact max_eq_left (EReal.coe_nonneg.2 hx0)
  have h1 : (x : EReal) < liminf (fun j => ((T j / rho j ^ 2 : ℝ) : EReal)) atTop := by
    rw [← e]
    exact lt_of_lt_of_le (EReal.coe_ennreal_lt_coe_ennreal_iff.2 hx) h.LB
  filter_upwards [eventually_lt_of_lt_liminf h1] with j hj
  exact EReal.coe_lt_coe_iff.1 hj

/-- The common core of Steps 3 and 5: every real `x ∈ [0, J/2π)` satisfies
`x ≤ 𝓛 ℓ²/(2a)`. -/
theorem key (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) {x : ℝ}
    (hx0 : 0 ≤ x) (hx : ENNReal.ofReal x < J / ENNReal.ofReal (2 * π)) :
    x ≤ L * (‖z0‖ ^ 2 / (2 * a)) := by
  refine ge_of_tendsto (h.lim.mul (g_tendsto h)) ?_
  filter_upwards [lb_eventually h hx0 hx] with j hj
  have hr := h.r_pos j
  have hρ := h.rho_pos j
  have hρ2 : 0 < rho j ^ 2 := by positivity
  have hT0 : 0 ≤ T j := by
    have h1 := (lt_div_iff₀ hρ2).1 hj
    exact (mul_nonneg hx0 hρ2.le).trans h1.le
  have hT : 0 ≤ T j / r j := div_nonneg hT0 hr.le
  calc x ≤ T j / rho j ^ 2 := hj.le
    _ = T j / r j * (r j / rho j ^ 2) := by
        rw [div_mul_div_comm, mul_comm (T j) (r j), mul_div_mul_left _ _ hr.ne']
    _ ≤ T j / r j * (hc j / M j * (M j / rho j ^ 2)) :=
        mul_le_mul_of_nonneg_left (r_div_le_g h j) hT

/-- Step 3 (line 83): `ℓ = |∂_z q(k₀)| > 0`. -/
theorem z0_ne (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) : z0 ≠ 0 := by
  intro hz
  have hpos : (0 : ℝ≥0∞) < J / ENNReal.ofReal (2 * π) :=
    ENNReal.div_pos_iff.2 ⟨h.J_pos.ne', ENNReal.ofReal_ne_top⟩
  obtain ⟨x, hx0, hx1, hx2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hpos
  have hx : 0 < x := ENNReal.ofReal_pos.1 hx1
  have h1 := key h hx0 hx2
  rw [hz, norm_zero, zero_pow two_ne_zero, zero_div, mul_zero] at h1
  linarith

/-- Step 5 (line 90), first part: `J(q, f) < ∞`. -/
theorem J_ne_top (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) : J ≠ ⊤ := by
  intro hJ
  have hx : ENNReal.ofReal (|L * (‖z0‖ ^ 2 / (2 * a))| + 1) < J / ENNReal.ofReal (2 * π) := by
    rw [hJ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact ENNReal.ofReal_lt_top
  have h1 := key h (by positivity) hx
  linarith [le_abs_self (L * (‖z0‖ ^ 2 / (2 * a)))]

/-- Step 5 (line 90), (R4) as a real inequality: `(a/(π ℓ²)) J(q,f) ≤ 𝓛`. -/
theorem R4_real (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    a / (π * ‖z0‖ ^ 2) * J.toReal ≤ L := by
  have hJ := J_ne_top h
  have hJ' : 0 < J.toReal := ENNReal.toReal_pos h.J_pos.ne' hJ
  have hl : 0 < ‖z0‖ := norm_pos_iff.2 (z0_ne h)
  have ha := h.a_pos
  have hy : J.toReal / (2 * π) ≤ L * (‖z0‖ ^ 2 / (2 * a)) := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    have hy0 : 0 < J.toReal / (2 * π) := by positivity
    have hxlt : max 0 ((L * (‖z0‖ ^ 2 / (2 * a)) + J.toReal / (2 * π)) / 2)
        < J.toReal / (2 * π) := max_lt hy0 (by linarith)
    have hxE : ENNReal.ofReal (max 0 ((L * (‖z0‖ ^ 2 / (2 * a)) + J.toReal / (2 * π)) / 2))
        < J / ENNReal.ofReal (2 * π) := by
      have hJeq : J / ENNReal.ofReal (2 * π) = ENNReal.ofReal (J.toReal / (2 * π)) := by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_toReal hJ]
      rw [hJeq]
      exact (ENNReal.ofReal_lt_ofReal_iff hy0).2 hxlt
    have h1 := key h (le_max_left _ _) hxE
    have h2 : (L * (‖z0‖ ^ 2 / (2 * a)) + J.toReal / (2 * π)) / 2
        ≤ max 0 ((L * (‖z0‖ ^ 2 / (2 * a)) + J.toReal / (2 * π)) / 2) := le_max_right _ _
    linarith
  have e : a / (π * ‖z0‖ ^ 2) * J.toReal = J.toReal / (2 * π) * (2 * a / ‖z0‖ ^ 2) := by
    have := hl.ne'
    have := ha.ne'
    have := Real.pi_pos.ne'
    field_simp
  rw [e]
  calc J.toReal / (2 * π) * (2 * a / ‖z0‖ ^ 2)
      ≤ L * (‖z0‖ ^ 2 / (2 * a)) * (2 * a / ‖z0‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
    _ = L := by
        have := hl.ne'
        have := ha.ne'
        field_simp

/-- (R4) in `[0, ∞]` (line 64): `(a/(π ℓ²)) J(q, f) ≤ 𝓛`. -/
theorem R4 (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    ENNReal.ofReal (a / (π * ‖z0‖ ^ 2)) * J ≤ ENNReal.ofReal L := by
  have hJ := J_ne_top h
  have ha := h.a_pos
  rw [← ENNReal.ofReal_toReal hJ, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (R4_real h)

/-- (R3) (line 63, Step 4 line 87): for every `ε > 0`, eventually
`r_j ≤ (ρ_j² ℓ²/(2a))(1 + ε)`. -/
theorem R3 (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    ∀ ε > 0, ∀ᶠ j in atTop, r j ≤ rho j ^ 2 * ‖z0‖ ^ 2 / (2 * a) * (1 + ε) := by
  intro ε hε
  have hl : 0 < ‖z0‖ := norm_pos_iff.2 (z0_ne h)
  have ha := h.a_pos
  have hs : 0 < ‖z0‖ ^ 2 / (2 * a) := by positivity
  have hlt : ‖z0‖ ^ 2 / (2 * a) < ‖z0‖ ^ 2 / (2 * a) * (1 + ε) :=
    lt_mul_of_one_lt_right hs (by linarith)
  filter_upwards [(g_tendsto h).eventually (Iio_mem_nhds hlt)] with j hj
  have hρ := h.rho_pos j
  have h2 : r j / rho j ^ 2 < ‖z0‖ ^ 2 / (2 * a) * (1 + ε) := lt_of_le_of_lt (r_div_le_g h j) hj
  rw [div_lt_iff₀ (by positivity)] at h2
  have e : rho j ^ 2 * ‖z0‖ ^ 2 / (2 * a) * (1 + ε)
      = ‖z0‖ ^ 2 / (2 * a) * (1 + ε) * rho j ^ 2 := by ring
  rw [e]
  exact h2.le

/-- **Proposition `appK:R`, Steps 2 to 5** (`app_kappa1.tex` lines 57 to 91), conditional on
display (appK:22), the `C¹` convergence, Lemma `appK:U2` and Lemma `appK:LB` (fields of `Hyp`).
Conclusions: (R2) `∂_z q(k₀) ≠ 0`, `∂_z̄ q(k₀) = 0`, `q(k₀) = 0`; (R3); `J < ∞`; (R4) in real
and in `[0, ∞]` form, with `ℓ = |∂_z q(k₀)|`. -/
theorem reduction (h : Hyp T r M lam rho hc qc zq zbq q0 z0 zb0 S0 μ' a J L) :
    z0 ≠ 0 ∧ zb0 = 0 ∧ q0 = 0 ∧
    (∀ ε > 0, ∀ᶠ j in atTop, r j ≤ rho j ^ 2 * ‖z0‖ ^ 2 / (2 * a) * (1 + ε)) ∧
    J ≠ ⊤ ∧ a / (π * ‖z0‖ ^ 2) * J.toReal ≤ L ∧
    ENNReal.ofReal (a / (π * ‖z0‖ ^ 2)) * J ≤ ENNReal.ofReal L :=
  ⟨z0_ne h, zb0_eq h, q0_eq h, R3 h, J_ne_top h, R4_real h, R4 h⟩

end PartA

/-! ## Part B: Theorem K conditional on the displays -/

/-- **Theorem K, range one** (`app_kappa1.tex`, Proposition `appK:R` lines 57 to 91 with
display (appK:31) lines 109 to 112 and `Qgeo.Sym.reduced_bound_original`), conditional.

Let `f` be real of range one with `f ≥ 0`, `max f = 1`, `f(0) = 0`, `Hess f(0) = a I`, and `q`
complex of range one. If the hypotheses `Hyp` of Part A hold with `q0 = q(0)`,
`z0 = ∂_z q(0)`, `zb0 = ∂_z̄ q(0)` and `J = J(q, f)` (the library's `Qgeo.Sym.J`), and the
degenerate clause `h0` of `reduced_bound_original` holds, then `𝓛 ≥ 31/48`.

Hypotheses that are paper results: Lemma `appK:U2` (fields `U2M`, `U2h`, `U2lam`, and the
facts `f(k₀) = 0`, `Hess f(k₀) = a I`, `max f = 1` of the limit), Lemma `appK:LB` (fields `LB`,
`J_pos`), display (appK:22) (fields `d22a`, `d22b`, `d22c`), the `C¹` convergence `q_j → q`,
`c_j → k₀` (fields `C1q`, `C1z`, `C1zb`), the translation `k₀ = 0` (line 101, which is why
`f`, `q` are evaluated at the origin), and Steps 1 and 2 of Lemma `appK:A0` (the clause
`h0`: if `f = a p⁽⁰⁾` then `∇q(π, π) = 0`). `∇f(0) = 0` is derived from `f ≥ 0 = f(0)`. -/
theorem theoremK {f : ℝ → ℝ → ℝ} (hf : Sym.RangeOne (fun x y => (f x y : ℂ)))
    (hfpos : ∀ x y, 0 ≤ f x y) (hmax : Sym.pbar f = 1) (hf00 : f 0 0 = 0) {a : ℝ}
    (hfxx : deriv (fun x => deriv (fun t => f t 0) x) 0 = a)
    (hfyy : deriv (fun y => deriv (fun t => f 0 t) y) 0 = a)
    (hfxy : deriv (fun x => deriv (fun y => f x y) 0) 0 = 0)
    {q : ℝ → ℝ → ℂ} (hq : Sym.RangeOne q)
    (h0 : (∀ x y, f x y = a * Sym.pA 0 x y) →
      deriv (fun s => q s π) π = 0 ∧ deriv (fun s => q π s) π = 0)
    {T r M lam rho hc : ℕ → ℝ} {qc zq zbq : ℕ → ℂ} {S0 : ℝ} {μ' : ℂ} {L : ℝ}
    (h : Hyp T r M lam rho hc qc zq zbq (q 0 0) (Sym.dz q 0 0) (Sym.dzb q 0 0) S0 μ' a
      (Sym.J q f) L) :
    31 / 48 ≤ L := by
  have hfx : deriv (fun x => f x 0) 0 = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
      show f 0 0 ≤ f x 0
      rw [hf00]
      exact hfpos x 0)
  have hfy : deriv (fun y => f 0 y) 0 = 0 :=
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
      show f 0 0 ≤ f 0 y
      rw [hf00]
      exact hfpos 0 y)
  obtain ⟨hz, hzb, hq0, -, -, -, hR4⟩ := reduction h
  have hb := Sym.reduced_bound_original hf hfpos hf00 hfx hfy h.a_pos hfxx hfyy hfxy hq hq0
    hzb hz h0
  rw [hmax, mul_one] at hb
  rcases ENNReal.ofReal_le_ofReal_iff'.1 (hb.trans hR4) with h1 | h1
  · exact h1
  · norm_num at h1

/-- **Theorem K with the weaker degenerate clause** (`Qgeo.Sym.reduced_bound_dz` of
`Qgeo/SymA0Div.lean`). Same as `theoremK`, but the clause is only
`f = a p⁽⁰⁾ → ∂_z q(π, π) = 0`. In the degenerate case `q(π, π) = 0` and `∂_z̄ q(π, π) = 0`
follow in Lean from `J(q, p⁽⁰⁾) < ∞` (`A0_vanish`, Lemma `appK:A0` Step 2, lines 249 to 259),
so of Lemma `appK:A0` only the subcase `β₁ = 0`, `α₁ ≠ 0` of Step 2 (the contour argument,
which gives `∂_z q(π, π) = 0`) stays on paper as a hypothesis. Outside the degenerate case
this is `theoremK`. -/
theorem theoremK_dz {f : ℝ → ℝ → ℝ} (hf : Sym.RangeOne (fun x y => (f x y : ℂ)))
    (hfpos : ∀ x y, 0 ≤ f x y) (hmax : Sym.pbar f = 1) (hf00 : f 0 0 = 0) {a : ℝ}
    (hfxx : deriv (fun x => deriv (fun t => f t 0) x) 0 = a)
    (hfyy : deriv (fun y => deriv (fun t => f 0 t) y) 0 = a)
    (hfxy : deriv (fun x => deriv (fun y => f x y) 0) 0 = 0)
    {q : ℝ → ℝ → ℂ} (hq : Sym.RangeOne q)
    (h0 : (∀ x y, f x y = a * Sym.pA 0 x y) → Sym.dz q π π = 0)
    {T r M lam rho hc : ℕ → ℝ} {qc zq zbq : ℕ → ℂ} {S0 : ℝ} {μ' : ℂ} {L : ℝ}
    (h : Hyp T r M lam rho hc qc zq zbq (q 0 0) (Sym.dz q 0 0) (Sym.dzb q 0 0) S0 μ' a
      (Sym.J q f) L) :
    31 / 48 ≤ L := by
  by_cases hdeg : ∀ x y, f x y = a * Sym.pA 0 x y
  · obtain ⟨hz, hzb, hq0, -, -, -, hR4⟩ := reduction h
    have ha := h.a_pos
    have hdzpi := h0 hdeg
    obtain ⟨c, hc⟩ : ∃ c, Sym.dz q 0 0 = c := ⟨_, rfl⟩
    rw [hc] at hz hR4
    have hqt : (fun x y => c⁻¹ * q x y) ∈ Sym.Q := by
      refine ⟨Sym.rangeOne_const_mul _ hq, by simp only [hq0, mul_zero], ?_, ?_⟩
      · rw [Sym.dz_const_mul, hc, inv_mul_cancel₀ hz]
      · rw [Sym.dzb_const_mul, hzb, mul_zero]
    have hb := Sym.reduced_bound_dz (le_refl 0) hqt
      (fun _ => by rw [Sym.dz_const_mul, hdzpi, mul_zero])
    obtain rfl : f = fun x y => a * Sym.pA 0 x y := funext fun x => funext fun y => hdeg x y
    have hJ : Sym.J q (fun x y => a * Sym.pA 0 x y)
        = ENNReal.ofReal (‖c‖ ^ 2 / a ^ 2) * Sym.J (fun x y => c⁻¹ * q x y) (Sym.pA 0) := by
      rw [← Sym.J_smul ha c]
      congr 1
      funext x y
      rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have hp : Sym.pbar (Sym.pA 0) = 1 / a := by
      rw [Sym.pbar_smul ha.le] at hmax
      exact eq_div_of_mul_eq ha.ne' (by rw [mul_comm]; exact hmax)
    rw [hJ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at hR4
    have hl : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hz
    have heq : a / (π * ‖c‖ ^ 2) * (‖c‖ ^ 2 / a ^ 2) = Sym.pbar (Sym.pA 0) / π := by
      rw [hp]
      have := ha.ne'
      have := Real.pi_pos.ne'
      field_simp
    rw [heq] at hR4
    rcases ENNReal.ofReal_le_ofReal_iff'.1 (hb.trans hR4) with h1 | h1
    · exact h1
    · norm_num at h1
  · exact theoremK hf hfpos hmax hf00 hfxx hfyy hfxy hq (fun hd => absurd hd hdeg) h

/-! ## Witnesses -/

/-- `λ_j = 1/(j+1)`. -/
def lw (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem lw_pos (j : ℕ) : 0 < lw j := by
  unfold lw
  positivity

/-- **Witness for Part A**: every field of `Hyp` holds for `λ_j = ρ_j = 1/(j+1)`,
`M_j = |h_j(c_j)| = r_j = λ_j²`, `T_j = (31/48) λ_j²`, `q_j(c_j) = 0`, `∂_z q_j(c_j) = 1`,
`∂_z̄ q_j(c_j) = 0`, `S₀ = 1`, `μ' = 1/2`, `a = 1/2`, `J = 31π/24`, `𝓛 = 31/48`. -/
theorem witnessA :
    Hyp (fun j => 31 / 48 * lw j ^ 2) (fun j => lw j ^ 2) (fun j => lw j ^ 2) lw lw
      (fun j => lw j ^ 2) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 1 0 1 ((1 / 2 : ℝ) : ℂ)
      (1 / 2) (ENNReal.ofReal (31 * π / 24)) (31 / 48) := by
  have hw := lw_pos
  have hchi : ∀ j, chi lw lw (fun j => lw j ^ 2) j = 1 := fun j => by
    unfold chi
    have := (hw j).ne'
    field_simp
  have hn : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := Complex.norm_of_nonneg (by norm_num)
  refine
    { r_pos := fun j => pow_pos (hw j) 2
      M_pos := fun j => pow_pos (hw j) 2
      lam_pos := hw
      rho_pos := hw
      S0_pos := one_pos
      mu_ne := by
        rw [Ne, Complex.ofReal_eq_zero]
        norm_num
      a_pos := by norm_num
      J_pos := ENNReal.ofReal_pos.2 (by positivity)
      d22a := tendsto_const_nhds.congr fun j => (smul_zero _).symm
      d22b := tendsto_const_nhds.congr fun j => ?_
      d22c := tendsto_const_nhds.congr fun j => (smul_zero _).symm
      C1q := tendsto_const_nhds
      C1z := tendsto_const_nhds
      C1zb := tendsto_const_nhds
      U2M := tendsto_const_nhds.congr fun j => ?_
      U2h := tendsto_const_nhds.congr fun j => ?_
      U2lam := tendsto_one_div_add_atTop_nhds_zero_nat
      r_le := fun j => le_refl _
      LB := ?_
      lim := tendsto_const_nhds.congr fun j => ?_ }
  · rw [hchi j, one_smul, Complex.real_smul]
    push_cast
    norm_num
  · rw [hn, div_self (pow_pos (hw j) 2).ne']
    norm_num
  · rw [div_self (pow_pos (hw j) 2).ne']
  · have e1 : ENNReal.ofReal (31 * π / 24) / ENNReal.ofReal (2 * π) = ENNReal.ofReal (31 / 48) := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      have := Real.pi_pos.ne'
      field_simp
      ring
    have e2 : (fun j => ((31 / 48 * lw j ^ 2 / lw j ^ 2 : ℝ) : EReal))
        = fun _ => ((31 / 48 : ℝ) : EReal) := by
      funext j
      rw [mul_div_assoc, div_self (pow_pos (hw j) 2).ne', mul_one]
    show ((ENNReal.ofReal (31 * π / 24) / ENNReal.ofReal (2 * π) : ℝ≥0∞) : EReal) ≤
      liminf (fun j => ((31 / 48 * lw j ^ 2 / lw j ^ 2 : ℝ) : EReal)) atTop
    rw [e1, e2, (tendsto_const_nhds (x := ((31 / 48 : ℝ) : EReal))).liminf_eq,
      EReal.coe_ennreal_ofReal]
    exact le_of_eq (max_eq_left (EReal.coe_nonneg.2 (by norm_num)))
  · rw [mul_div_assoc, div_self (pow_pos (hw j) 2).ne', mul_one]

/-- The witness is tight: (R3) holds with `ε = 0` and equality for every `j`, Lemma `appK:LB`
holds with equality for every `j` (`T_j/ρ_j² = J/2π`), and (R4) holds with equality. -/
theorem witnessA_tight :
    (∀ j, lw j ^ 2 = lw j ^ 2 * ‖(1 : ℂ)‖ ^ 2 / (2 * (1 / 2 : ℝ))) ∧
    (∀ j, ENNReal.ofReal (31 / 48 * lw j ^ 2 / lw j ^ 2)
      = ENNReal.ofReal (31 * π / 24) / ENNReal.ofReal (2 * π)) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) / (π * ‖(1 : ℂ)‖ ^ 2)) * ENNReal.ofReal (31 * π / 24)
      = ENNReal.ofReal (31 / 48) := by
  have hw := lw_pos
  refine ⟨fun j => ?_, fun j => ?_, ?_⟩
  · rw [norm_one]
    ring
  · rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    have := (hw j).ne'
    have := Real.pi_pos.ne'
    field_simp
    ring
  · rw [norm_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := Real.pi_pos.ne'
    field_simp
    ring

/-- `J(q_{11/32}, p_{1/2}/2) = 4 J(q_{11/32}, p_{1/2}) = 31π/24`. -/
theorem J_inst :
    Sym.J (Sym.qb (11 / 32)) (fun x y => 1 / 2 * Sym.pA (1 / 2) x y)
      = ENNReal.ofReal (31 * π / 24) := by
  have h := Sym.J_smul (a := 1 / 2) (by norm_num) 1 (Sym.qb (11 / 32)) (Sym.pA (1 / 2))
  have e : (fun x y => (1 : ℂ) * Sym.qb (11 / 32) x y) = Sym.qb (11 / 32) := by
    funext x y
    rw [one_mul]
  rw [e, Sym.J_qstar, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [h]
  congr 1
  rw [norm_one]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- In the instance, `f = p_{1/2}/2` is not `a p⁽⁰⁾` with `a = 1/2` (at `(π, π)`: `1` against
`0`), so the degenerate clause holds vacuously. -/
theorem inst_not_deg : ¬ ∀ x y, 1 / 2 * Sym.pA (1 / 2) x y = 1 / 2 * Sym.pA 0 x y := by
  intro hcl
  have h1 := hcl π π
  simp only [Sym.pA, Real.cos_pi] at h1
  norm_num at h1

/-- **Instance for Part B**: `f = p_{1/2}/2`, `a = 1/2`, `q = q_{11/32}`, with the sequences of
`witnessA`, satisfy every hypothesis of `theoremK`, and `(a/(π ℓ²)) J(q, f) = 31/48 = 𝓛`.
The clause premise `f = a p⁽⁰⁾` is false here (at `(π, π)`: `1` against `0`), so the clause
holds vacuously. -/
theorem instanceB :
    Sym.RangeOne (fun x y => ((1 / 2 * Sym.pA (1 / 2) x y : ℝ) : ℂ)) ∧
    (∀ x y, 0 ≤ 1 / 2 * Sym.pA (1 / 2) x y) ∧
    Sym.pbar (fun x y => 1 / 2 * Sym.pA (1 / 2) x y) = 1 ∧
    1 / 2 * Sym.pA (1 / 2) 0 0 = 0 ∧
    deriv (fun x => deriv (fun t => 1 / 2 * Sym.pA (1 / 2) t 0) x) 0 = 1 / 2 ∧
    deriv (fun y => deriv (fun t => 1 / 2 * Sym.pA (1 / 2) 0 t) y) 0 = 1 / 2 ∧
    deriv (fun x => deriv (fun y => 1 / 2 * Sym.pA (1 / 2) x y) 0) 0 = 0 ∧
    Sym.RangeOne (Sym.qb (11 / 32)) ∧
    ((∀ x y, 1 / 2 * Sym.pA (1 / 2) x y = 1 / 2 * Sym.pA 0 x y) →
      deriv (fun s => Sym.qb (11 / 32) s π) π = 0 ∧
        deriv (fun s => Sym.qb (11 / 32) π s) π = 0) ∧
    Hyp (fun j => 31 / 48 * lw j ^ 2) (fun j => lw j ^ 2) (fun j => lw j ^ 2) lw lw
      (fun j => lw j ^ 2) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (Sym.qb (11 / 32) 0 0) (Sym.dz (Sym.qb (11 / 32)) 0 0) (Sym.dzb (Sym.qb (11 / 32)) 0 0)
      1 ((1 / 2 : ℝ) : ℂ) (1 / 2)
      (Sym.J (Sym.qb (11 / 32)) (fun x y => 1 / 2 * Sym.pA (1 / 2) x y)) (31 / 48) ∧
    ENNReal.ofReal ((1 / 2 : ℝ) / (π * ‖Sym.dz (Sym.qb (11 / 32)) 0 0‖ ^ 2))
        * Sym.J (Sym.qb (11 / 32)) (fun x y => 1 / 2 * Sym.pA (1 / 2) x y)
      = ENNReal.ofReal (31 / 48) := by
  obtain ⟨hR, hq0, hdz, hdzb⟩ := Sym.qb_mem_Q (11 / 32)
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := Sym.normal_form_pN (1 / 2) 0 0
  rw [Sym.pN_zero] at n0 n1 n2 n3 n4 n5
  refine ⟨?_, fun x y => mul_nonneg (by norm_num) (Sym.pA_nonneg (by norm_num) x y), ?_, ?_,
    ?_, ?_, ?_, hR, ?_, ?_, ?_⟩
  · have h1 := Sym.rangeOne_const_mul ((1 / 2 : ℝ) : ℂ) (Sym.rangeOne_pN (1 / 2) 0 0)
    rw [Sym.pN_zero] at h1
    simpa only [Complex.ofReal_mul] using h1
  · rw [Sym.pbar_smul (by norm_num), Sym.pbar_half]
    norm_num
  · rw [n0, mul_zero]
  · simp only [deriv_const_mul_field, n3, mul_one]
  · simp only [deriv_const_mul_field, n4, mul_one]
  · simp only [deriv_const_mul_field, n5, mul_zero]
  · exact fun hcl => absurd hcl inst_not_deg
  · rw [hq0, hdz, hdzb, J_inst]
    exact witnessA
  · rw [hdz, J_inst]
    exact witnessA_tight.2.2

/-- `theoremK` applies to `instanceB`; there `𝓛 = 31/48`, so the constant is attained. -/
theorem theoremK_instance : (31 / 48 : ℝ) ≤ 31 / 48 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := instanceB
  exact theoremK h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

/-- `theoremK_dz` applies to the same instance (its clause holds vacuously, `inst_not_deg`). -/
theorem theoremK_dz_instance : (31 / 48 : ℝ) ≤ 31 / 48 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, -⟩ := instanceB
  exact theoremK_dz h1 h2 h3 h4 h5 h6 h7 h8 (fun hd => absurd hd inst_not_deg) h10

/-! ## The degenerate branch of `theoremK_dz`: an instance with `f = a p⁽⁰⁾` -/

/-- Sequences for the degenerate instance: as `witnessA`, with `J = 2π`, `T_j = λ_j²`, `𝓛 = 1`. -/
theorem witnessA0 :
    Hyp (fun j => lw j ^ 2) (fun j => lw j ^ 2) (fun j => lw j ^ 2) lw lw
      (fun j => lw j ^ 2) (fun _ => 0) (fun _ => 1) (fun _ => 0) 0 1 0 1 ((1 / 2 : ℝ) : ℂ)
      (1 / 2) (ENNReal.ofReal (2 * π)) 1 := by
  have hw := lw_pos
  have hchi : ∀ j, chi lw lw (fun j => lw j ^ 2) j = 1 := fun j => by
    unfold chi
    have := (hw j).ne'
    field_simp
  have hn : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := Complex.norm_of_nonneg (by norm_num)
  refine
    { r_pos := fun j => pow_pos (hw j) 2
      M_pos := fun j => pow_pos (hw j) 2
      lam_pos := hw
      rho_pos := hw
      S0_pos := one_pos
      mu_ne := by
        rw [Ne, Complex.ofReal_eq_zero]
        norm_num
      a_pos := by norm_num
      J_pos := ENNReal.ofReal_pos.2 (by positivity)
      d22a := tendsto_const_nhds.congr fun j => (smul_zero _).symm
      d22b := tendsto_const_nhds.congr fun j => ?_
      d22c := tendsto_const_nhds.congr fun j => (smul_zero _).symm
      C1q := tendsto_const_nhds
      C1z := tendsto_const_nhds
      C1zb := tendsto_const_nhds
      U2M := tendsto_const_nhds.congr fun j => ?_
      U2h := tendsto_const_nhds.congr fun j => ?_
      U2lam := tendsto_one_div_add_atTop_nhds_zero_nat
      r_le := fun j => le_refl _
      LB := ?_
      lim := tendsto_const_nhds.congr fun j => ?_ }
  · rw [hchi j, one_smul, Complex.real_smul]
    push_cast
    norm_num
  · rw [hn, div_self (pow_pos (hw j) 2).ne']
    norm_num
  · rw [div_self (pow_pos (hw j) 2).ne']
  · have e1 : ENNReal.ofReal (2 * π) / ENNReal.ofReal (2 * π) = ENNReal.ofReal 1 := by
      rw [← ENNReal.ofReal_div_of_pos (by positivity), div_self (by positivity)]
    have e2 : (fun j => ((lw j ^ 2 / lw j ^ 2 : ℝ) : EReal)) = fun _ => ((1 : ℝ) : EReal) := by
      funext j
      rw [div_self (pow_pos (hw j) 2).ne']
    show ((ENNReal.ofReal (2 * π) / ENNReal.ofReal (2 * π) : ℝ≥0∞) : EReal) ≤
      liminf (fun j => ((lw j ^ 2 / lw j ^ 2 : ℝ) : EReal)) atTop
    rw [e1, e2, (tendsto_const_nhds (x := ((1 : ℝ) : EReal))).liminf_eq,
      EReal.coe_ennreal_ofReal]
    exact le_of_eq (max_eq_left (EReal.coe_nonneg.2 (by norm_num)))
  · rw [div_self (pow_pos (hw j) 2).ne']

/-- `J(q_{1/2}, p⁽⁰⁾/2) = 4 J(q_{1/2}, p⁽⁰⁾) = 4 · π/2 = 2π` (`Qgeo.Sym.J_qb_A0_half`). -/
theorem J_inst0 :
    Sym.J (Sym.qb (1 / 2)) (fun x y => 1 / 2 * Sym.pA 0 x y) = ENNReal.ofReal (2 * π) := by
  have h := Sym.J_smul (a := 1 / 2) (by norm_num) 1 (Sym.qb (1 / 2)) (Sym.pA 0)
  have e : (fun x y => (1 : ℂ) * Sym.qb (1 / 2) x y) = Sym.qb (1 / 2) := by
    funext x y
    rw [one_mul]
  rw [e, Sym.J_qb_A0_half, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [h]
  congr 1
  rw [norm_one]
  ring

/-- **Instance for the degenerate branch of `theoremK_dz`**: `f = p⁽⁰⁾/2 = p⁽⁰⁾/max p⁽⁰⁾`
(so `max f = 1`, `a = 1/2`, and the clause premise `f = a p⁽⁰⁾` is TRUE), `q = q_{1/2}`
(`∂_z q(π, π) = 0`, `Qgeo.Sym.dv_half_dz`), with `witnessA0` (`J(q, f) = 2π`). Every hypothesis
of `theoremK_dz` holds, including the clause premise and conclusion, and
`(a/(π ℓ²)) J(q, f) = 1 = 𝓛`; so this branch gives `𝓛 = 1 > 31/48` (not sharp, as expected:
`(p̄/π) J(q_{1/2}, p⁽⁰⁾) = (2/π)(π/2) = 1`). -/
theorem instanceB0 :
    Sym.RangeOne (fun x y => ((1 / 2 * Sym.pA 0 x y : ℝ) : ℂ)) ∧
    (∀ x y, 0 ≤ 1 / 2 * Sym.pA 0 x y) ∧
    Sym.pbar (fun x y => 1 / 2 * Sym.pA 0 x y) = 1 ∧
    1 / 2 * Sym.pA 0 0 0 = 0 ∧
    deriv (fun x => deriv (fun t => 1 / 2 * Sym.pA 0 t 0) x) 0 = 1 / 2 ∧
    deriv (fun y => deriv (fun t => 1 / 2 * Sym.pA 0 0 t) y) 0 = 1 / 2 ∧
    deriv (fun x => deriv (fun y => 1 / 2 * Sym.pA 0 x y) 0) 0 = 0 ∧
    Sym.RangeOne (Sym.qb (1 / 2)) ∧
    (∀ x y, 1 / 2 * Sym.pA 0 x y = 1 / 2 * Sym.pA 0 x y) ∧
    Sym.dz (Sym.qb (1 / 2)) π π = 0 ∧
    Hyp (fun j => lw j ^ 2) (fun j => lw j ^ 2) (fun j => lw j ^ 2) lw lw
      (fun j => lw j ^ 2) (fun _ => 0) (fun _ => 1) (fun _ => 0)
      (Sym.qb (1 / 2) 0 0) (Sym.dz (Sym.qb (1 / 2)) 0 0) (Sym.dzb (Sym.qb (1 / 2)) 0 0)
      1 ((1 / 2 : ℝ) : ℂ) (1 / 2)
      (Sym.J (Sym.qb (1 / 2)) (fun x y => 1 / 2 * Sym.pA 0 x y)) 1 ∧
    ENNReal.ofReal ((1 / 2 : ℝ) / (π * ‖Sym.dz (Sym.qb (1 / 2)) 0 0‖ ^ 2))
        * Sym.J (Sym.qb (1 / 2)) (fun x y => 1 / 2 * Sym.pA 0 x y)
      = ENNReal.ofReal 1 := by
  obtain ⟨hR, hq0, hdz, hdzb⟩ := Sym.qb_mem_Q (1 / 2)
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := Sym.normal_form_pN 0 0 0
  rw [Sym.pN_zero] at n0 n1 n2 n3 n4 n5
  refine ⟨?_, fun x y => mul_nonneg (by norm_num) (Sym.pA0_nonneg x y), ?_, ?_,
    ?_, ?_, ?_, hR, fun _ _ => rfl, Sym.dv_half_dz, ?_, ?_⟩
  · have h1 := Sym.rangeOne_const_mul ((1 / 2 : ℝ) : ℂ) (Sym.rangeOne_pN 0 0 0)
    rw [Sym.pN_zero] at h1
    simpa only [Complex.ofReal_mul] using h1
  · rw [Sym.pbar_smul (by norm_num), Sym.pbar_pA]
    norm_num
  · rw [n0, mul_zero]
  · simp only [deriv_const_mul_field, n3, mul_one]
  · simp only [deriv_const_mul_field, n4, mul_one]
  · simp only [deriv_const_mul_field, n5, mul_zero]
  · rw [hq0, hdz, hdzb, J_inst0]
    exact witnessA0
  · rw [hdz, J_inst0, norm_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have := Real.pi_pos.ne'
    field_simp

/-- `theoremK_dz` applied in its degenerate branch (clause premise true): `31/48 ≤ 1`. -/
theorem theoremK_dz_instance_deg : (31 / 48 : ℝ) ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11, -⟩ := instanceB0
  exact theoremK_dz h1 h2 h3 h4 h5 h6 h7 h8 (fun _ => h10) h11

end Qgeo.KChain

#print axioms Qgeo.KChain.chi_inv_tendsto
#print axioms Qgeo.KChain.zb0_eq
#print axioms Qgeo.KChain.q0_eq
#print axioms Qgeo.KChain.z0_ne
#print axioms Qgeo.KChain.J_ne_top
#print axioms Qgeo.KChain.R3
#print axioms Qgeo.KChain.R4_real
#print axioms Qgeo.KChain.R4
#print axioms Qgeo.KChain.reduction
#print axioms Qgeo.KChain.theoremK
#print axioms Qgeo.KChain.theoremK_dz
#print axioms Qgeo.KChain.witnessA
#print axioms Qgeo.KChain.witnessA_tight
#print axioms Qgeo.KChain.J_inst
#print axioms Qgeo.KChain.instanceB
#print axioms Qgeo.KChain.theoremK_instance
#print axioms Qgeo.KChain.theoremK_dz_instance
#print axioms Qgeo.KChain.inst_not_deg
#print axioms Qgeo.KChain.witnessA0
#print axioms Qgeo.KChain.J_inst0
#print axioms Qgeo.KChain.instanceB0
#print axioms Qgeo.KChain.theoremK_dz_instance_deg
