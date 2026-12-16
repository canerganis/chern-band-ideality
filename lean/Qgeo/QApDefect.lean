import Mathlib
import Qgeo.ChartFormulas

/-!
# Lemma `lem:QAp` (the defect): pointwise and algebraic content

Machine check of `qgeo/paper/main.tex`, Lemma `lem:QAp`, lines 902 to 909 (statement line 903,
proof line 906), with the numbers used in Propositions `prop:QD` (line 931) and `prop:QE`
(line 950). Conventions and the point model are those of `Qgeo.ChartFormulas` (paper lines 877
and 881): `s = ⟨e,ψ⟩`, `t = |s|²`, `ψ_e = Pe/t^{1/2}`, `a_e(∂_v) = i⟨ψ_e, ∂_vψ_e⟩`,
`P = |ψ⟩⟨ψ|`, `P w = Pe ψ w = ⟨ψ,w⟩ψ`, `(∂_v P) w = dPe ψ w v`. The frame one form is
`a(ψ)(∂_v) = i⟨ψ, ∂_vψ⟩` (the same definition as `a_e` with `ψ` for `ψ_e`). A curve
integral `∮ α` is `∫_a^b α(ċ(r)) dr` along a parametrised closed curve `c : [a,b] → E`.

## What is proved
* (a) `ae_eq_ImPdP`: `a_e = -Im⟨e, P(dP)e⟩/t_e`; `ae_formula_honest`: the same with honest
  derivatives along a unit curve. `psiE_gauge`, `gauge`: `ψ_e = e^{-iϑ}ψ` and
  `a_e = a(ψ) + dϑ` when `e^{iϑ} = s/|s|`. `boundary_gauge`: `∮a_e = ∮a(ψ) + ϑ(b) - ϑ(a)`;
  `defect_winding`: with `∫_D F = ∮ a(ψ)` and `ϑ(b) - ϑ(a) = 2πn`, `δ_D = -2πn`.
* (b) `split_pointwise`, `split_bound`, `ibp_closed`, `boundary_split`, `integral_le_sqrt`
  (Cauchy Schwarz on the parameter interval), `first_term_bound`, `eventually_eq_of_two_pi_int`,
  `defect_eventually_eq` ("both sides lie in 2πℤ").
* (c) model map `Φ = [â + κ̄ b̂]`: `tA_model`, `tB_model`, `psiE_model_a`, `psiE_model_b`,
  the numbers `tA_ge`, `tA_sharp`, `tB_gt`, and on the circle `κ = Re^{iτ}`: `circle_values`
  (`a(ψ) = a_â = R²/(1+R²)`, `a_b̂ = -1/(1+R²)` per unit `τ`) and `circle_loops`.
* (d) `integral_compl_eq`, `ae_neg`, `defect_complement`.

## What stays on paper
`d a(ψ) = F dx∧dy` (inherited) and Stokes, i.e. `∫_D F = ∮ a(ψ)` (a hypothesis of
`defect_winding`); that a continuous phase `ϑ` of a nonvanishing `s` exists along a closed curve
and changes by `2π` times the winding number; the global frame on a disc; the convergence
statements of (b) (`P_j → Φ` uniformly, bounded `∮‖∂_τP_j‖²`, `∫ F(P_j) → ∫ F(Φ)`), which enter
only through the hypotheses of `first_term_bound` and `defect_eventually_eq`. The norm in (b) is
the operator norm here; it is at most the Hilbert Schmidt norm of the paper, so the bound is
stronger.
-/

open Complex MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate

namespace Qgeo.QApDefect

open Qgeo.ChartFormulas

/-! ## (a) -/

section PartA

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `⟨e, P (∂_v P) e⟩` for `P = |ψ⟩⟨ψ|`. -/
noncomputable def ePdPe (e ψ v : E) : ℂ := ⟪e, Pe ψ (dPe ψ e v)⟫_ℂ

lemma ePdPe_eq (e ψ v : E) (hψ : ‖ψ‖ = 1) :
    ePdPe e ψ v = s e ψ * (conj ⟪e, v⟫_ℂ + conj (s e ψ) * ⟪ψ, v⟫_ℂ) := by
  simp only [ePdPe, Pe, dPe, s, inner_smul_right, inner_add_right, inner_self_of_unit hψ,
    inner_conj_symm]
  ring

lemma alg_a (S b w : ℂ) (T : ℝ) (hT : T = normSq S) (hT0 : T ≠ 0) :
    -T * (w / (T : ℂ) - conj S * b / (T : ℂ) ^ 2).im
      = -(S * (conj b + conj S * w)).im / T := by
  rw [sub_im, ← ofReal_pow, div_ofReal_im, div_ofReal_im]
  subst hT
  rw [normSq_apply] at hT0 ⊢
  simp only [mul_im, mul_re, add_im, add_re, conj_re, conj_im]
  field_simp
  ring

/-- Lemma `lem:QAp` (a), main.tex 903: "$a_e=-\operatorname{Im}\langle e,P(dP)e\rangle/t_e$".
At one point, for the derivative `v` of a unit `ψ` (`Re⟨ψ,v⟩ = 0`) with `s ≠ 0`. -/
theorem ae_eq_ImPdP {e ψ : E} (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E)
    (hv : (⟪ψ, v⟫_ℂ).re = 0) :
    ae e ψ v = ((-(ePdPe e ψ v).im / t e ψ : ℝ) : ℂ) := by
  rw [item4 hψ hs v hv, beta_eq' hψ hs, ePdPe_eq e ψ v hψ]
  congr 1
  exact alg_a _ _ _ _ rfl (t_pos hs).ne'

/-- `r ↦ P(r)e` has derivative `(∂P)e = dPe`. -/
theorem hasDerivAt_Pe (e : E) {c : ℝ → E} {v : E} {τ : ℝ} (hc : HasDerivAt c v τ) :
    HasDerivAt (fun r => Pe (c r) e) (dPe (c τ) e v) τ := by
  refine ((hc.inner ℂ (hasDerivAt_const τ e)).fun_smul hc).congr_deriv ?_
  rw [dPe, inner_zero_right, zero_add, add_comm]

/-- Lemma `lem:QAp` (a), main.tex 903, with honest derivatives along a unit curve `c`:
"$a_e=-\operatorname{Im}\langle e,P(dP)e\rangle/t_e$", where `a_e = i⟨ψ_e, ∂ψ_e⟩` and
`dP` is the derivative of `r ↦ P(c r)`. -/
theorem ae_formula_honest (e : E) {c : ℝ → E} {v : E} {τ : ℝ} (hc : HasDerivAt c v τ)
    (hu : ∀ r, ‖c r‖ = 1) (hs : s e (c τ) ≠ 0) :
    I * ⟪psiE e (c τ), deriv (fun r => psiE e (c r)) τ⟫_ℂ
      = ((-(⟪e, Pe (c τ) (deriv (fun r => Pe (c r) e) τ)⟫_ℂ).im / t e (c τ) : ℝ) : ℂ) := by
  rw [(hasDerivAt_psiE e hc hs).deriv, (hasDerivAt_Pe e hc).deriv]
  exact ae_eq_ImPdP (hu τ) hs v (re_inner_deriv_of_unit hc hu)

/-- `ψ_e = (s̄/|s|) ψ` (no hypothesis). -/
lemma psiE_phase (e ψ : E) :
    psiE e ψ = (((‖s e ψ‖⁻¹ : ℝ) : ℂ) * conj (s e ψ)) • ψ := by
  have h1 : Real.sqrt (t e ψ) = ‖s e ψ‖ := by
    rw [t_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [psiE, Pe, inner_psi_e, h1, smul_smul]

lemma conj_exp_mul_I (x : ℝ) : conj (exp ((x : ℂ) * I)) = exp (((-x : ℝ) : ℂ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Proof of `lem:QAp` (a), main.tex 906: "$\psi_e=e^{-i\vartheta}\psi$ with
$e^{i\vartheta}=s/|s|$" (the phase relation in the form `e^{iϑ}|s| = s`). -/
theorem psiE_gauge {e ψ : E} (hs : s e ψ ≠ 0) (θ : ℝ)
    (hph : exp ((θ : ℂ) * I) * (‖s e ψ‖ : ℂ) = s e ψ) :
    psiE e ψ = exp (((-θ : ℝ) : ℂ) * I) • ψ := by
  have hn : ((‖s e ψ‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hs)
  have h2 : conj (s e ψ) = conj (exp ((θ : ℂ) * I)) * (‖s e ψ‖ : ℂ) := by
    conv_lhs => rw [← hph]
    rw [map_mul, Complex.conj_ofReal]
  rw [psiE_phase, h2, conj_exp_mul_I]
  congr 1
  push_cast
  field_simp

/-- Lemma `lem:QAp` (a), main.tex 906: "so $a_e=a(\psi)+d\vartheta$", with
`a(ψ)(∂_v) = i⟨ψ, ∂_vψ⟩`, along a unit curve `c` with phase `ϑ` of `s = ⟨e, c⟩`. -/
theorem gauge (e : E) {c : ℝ → E} {v : E} {τ : ℝ} {ϑ : ℝ → ℝ} {ϑ' : ℝ}
    (hc : HasDerivAt c v τ) (hϑ : HasDerivAt ϑ ϑ' τ) (hu : ∀ r, ‖c r‖ = 1)
    (hs : ∀ r, s e (c r) ≠ 0)
    (hph : ∀ r, exp ((ϑ r : ℂ) * I) * (‖s e (c r)‖ : ℂ) = s e (c r)) :
    ae e (c τ) v = I * ⟪c τ, v⟫_ℂ + (ϑ' : ℂ) := by
  have hfun : (fun r => psiE e (c r)) = fun r => exp (((-ϑ r : ℝ) : ℂ) * I) • c r :=
    funext fun r => psiE_gauge (hs r) (ϑ r) (hph r)
  have hE : HasDerivAt (fun r => exp (((-ϑ r : ℝ) : ℂ) * I))
      (exp (((-ϑ τ : ℝ) : ℂ) * I) * (((-ϑ' : ℝ) : ℂ) * I)) τ :=
    ((hϑ.neg.ofReal_comp).mul_const I).cexp
  have hD : HasDerivAt (fun r => psiE e (c r))
      (exp (((-ϑ τ : ℝ) : ℂ) * I) • v
        + (exp (((-ϑ τ : ℝ) : ℂ) * I) * (((-ϑ' : ℝ) : ℂ) * I)) • c τ) τ := by
    rw [hfun]; exact hE.smul hc
  have hU := (hasDerivAt_psiE e hc (hs τ)).unique hD
  have hcc : ⟪c τ, c τ⟫_ℂ = 1 := inner_self_of_unit (hu τ)
  have hu1 : conj (exp (((-ϑ τ : ℝ) : ℂ) * I)) * exp (((-ϑ τ : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]; simp
  rw [ChartFormulas.ae, hU, psiE_gauge (hs τ) (ϑ τ) (hph τ)]
  simp only [inner_add_right, inner_smul_left, inner_smul_right, hcc]
  set u := exp (((-ϑ τ : ℝ) : ℂ) * I)
  push_cast
  linear_combination (I * ⟪c τ, v⟫_ℂ - (ϑ' : ℂ) * I * I) * hu1 - (ϑ' : ℂ) * Complex.I_mul_I

/-- Lemma `lem:QAp` (a), main.tex 906, integrated along a closed curve: `∮ a_e = ∮ a(ψ) + ∮ dϑ`,
with `∮ dϑ = ϑ(b) - ϑ(a)`. -/
theorem boundary_gauge (e : E) {c c' : ℝ → E} {ϑ ϑ' : ℝ → ℝ} {a b : ℝ}
    (hc : ∀ r ∈ Set.uIcc a b, HasDerivAt c (c' r) r)
    (hϑ : ∀ r ∈ Set.uIcc a b, HasDerivAt ϑ (ϑ' r) r) (hu : ∀ r, ‖c r‖ = 1)
    (hs : ∀ r, s e (c r) ≠ 0)
    (hph : ∀ r, exp ((ϑ r : ℂ) * I) * (‖s e (c r)‖ : ℂ) = s e (c r))
    (hi1 : IntervalIntegrable (fun r => (I * ⟪c r, c' r⟫_ℂ).re) volume a b)
    (hi2 : IntervalIntegrable ϑ' volume a b) :
    ∫ r in a..b, (ae e (c r) (c' r)).re
      = (∫ r in a..b, (I * ⟪c r, c' r⟫_ℂ).re) + (ϑ b - ϑ a) := by
  have hpt : Set.EqOn (fun r => (ae e (c r) (c' r)).re)
      (fun r => (I * ⟪c r, c' r⟫_ℂ).re + ϑ' r) (Set.uIcc a b) := by
    intro r hr
    simp only
    rw [gauge e (hc r hr) (hϑ r hr) hu hs hph, add_re, ofReal_re]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hϑ hi2]

/-- Lemma `lem:QAp` (a), main.tex 903: "$\delta_D(P,e)=-2\pi$ times the winding number of
$\langle e,\psi\rangle$ along $\partial D$". The input `∫_D F = ∮ a(ψ)` (inherited `d a(ψ) = F`
and Stokes) and `ϑ(b) - ϑ(a) = 2πn` (`n` the winding number) stay on paper. -/
theorem defect_winding (e : E) {c c' : ℝ → E} {ϑ ϑ' : ℝ → ℝ} {a b : ℝ}
    (hc : ∀ r ∈ Set.uIcc a b, HasDerivAt c (c' r) r)
    (hϑ : ∀ r ∈ Set.uIcc a b, HasDerivAt ϑ (ϑ' r) r) (hu : ∀ r, ‖c r‖ = 1)
    (hs : ∀ r, s e (c r) ≠ 0)
    (hph : ∀ r, exp ((ϑ r : ℂ) * I) * (‖s e (c r)‖ : ℂ) = s e (c r))
    (hi1 : IntervalIntegrable (fun r => (I * ⟪c r, c' r⟫_ℂ).re) volume a b)
    (hi2 : IntervalIntegrable ϑ' volume a b) (IF : ℝ)
    (hStokes : IF = ∫ r in a..b, (I * ⟪c r, c' r⟫_ℂ).re) (n : ℤ)
    (hwind : ϑ b - ϑ a = 2 * Real.pi * n) :
    IF - ∫ r in a..b, (ae e (c r) (c' r)).re = -2 * Real.pi * n := by
  rw [boundary_gauge e hc hϑ hu hs hph hi1 hi2, hwind, hStokes]
  ring

end PartA

/-! ## (b) -/

section PartB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Proof of `lem:QAp` (b), main.tex 906: "the difference splits into" two terms, pointwise:
`⟨e,A_jB_je⟩ - ⟨e,ABe⟩ = ⟨e,(A_j - A)B_je⟩ + ⟨e,A(B_j - B)e⟩` with `A_j = P_j/t_j`,
`A = Φ/t_Φ`, `B_j = ∂_τP_j`, `B = ∂_τΦ`. -/
theorem split_pointwise (e : E) (Aj A Bj B : E →L[ℝ] E) :
    ⟪e, Aj (Bj e)⟫_ℂ - ⟪e, A (B e)⟫_ℂ = ⟪e, (Aj - A) (Bj e)⟫_ℂ + ⟪e, A ((Bj - B) e)⟫_ℂ := by
  simp only [ContinuousLinearMap.sub_apply, map_sub, inner_sub_right]
  ring

/-- Pointwise bound of the first term, main.tex 906: `|⟨e,(A_j - A)B_je⟩| ≤ ‖A_j - A‖ ‖B_j‖`
(operator norms; the Hilbert Schmidt norm of the paper is larger). -/
theorem split_bound {e : E} (he : ‖e‖ = 1) (X Y : E →L[ℝ] E) :
    ‖⟪e, X (Y e)⟫_ℂ‖ ≤ ‖X‖ * ‖Y‖ := by
  calc ‖⟪e, X (Y e)⟫_ℂ‖ ≤ ‖e‖ * ‖X (Y e)‖ := norm_inner_le_norm _ _
    _ ≤ ‖e‖ * (‖X‖ * (‖Y‖ * ‖e‖)) := by
        gcongr
        exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Y.le_opNorm _) (norm_nonneg _))
    _ = ‖X‖ * ‖Y‖ := by rw [he]; ring

/-- main.tex 906: "after integration by parts on the closed curve" (`A(a) = A(b)`,
`G(a) = G(b)`): `∮⟨e, A (∂G) e⟩ = -∮⟨e, (∂A) G e⟩`. -/
theorem ibp_closed (e : E) {A G A' G' : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : ∀ r ∈ Set.uIcc a b, HasDerivAt A (A' r) r)
    (hG : ∀ r ∈ Set.uIcc a b, HasDerivAt G (G' r) r)
    (h1 : IntervalIntegrable (fun r => ⟪e, A' r (G r e)⟫_ℂ) volume a b)
    (h2 : IntervalIntegrable (fun r => ⟪e, A r (G' r e)⟫_ℂ) volume a b)
    (hAp : A a = A b) (hGp : G a = G b) :
    ∫ r in a..b, ⟪e, A r (G' r e)⟫_ℂ = -∫ r in a..b, ⟪e, A' r (G r e)⟫_ℂ := by
  have hd : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun r => ⟪e, A r (G r e)⟫_ℂ)
      (⟪e, A' r (G r e)⟫_ℂ + ⟪e, A r (G' r e)⟫_ℂ) r := by
    intro r hr
    have hGe : HasDerivAt (fun r => G r e) (G' r e) r := by
      have := (hG r hr).clm_apply (hasDerivAt_const r e)
      simpa using this
    have hAG := (hA r hr).clm_apply hGe
    have := (hasDerivAt_const r e).inner ℂ hAG
    refine this.congr_deriv ?_
    rw [inner_zero_left, add_zero, inner_add_right]
  have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, hAp, hGp, sub_self] at hF
  linear_combination hF

/-- Proof of `lem:QAp` (b), main.tex 906: the difference of the boundary integrands
`⟨e,(P_j/t_j)(∂P_j)e⟩ - ⟨e,(Φ/t_Φ)(∂Φ)e⟩` integrates to the first term plus
`-∮⟨e, ∂(Φ/t_Φ)(P_j - Φ)e⟩`. Here `Aj = P_j/t_j`, `A = Φ/t_Φ` are any operator curves. -/
theorem boundary_split (e : E) {Aj A A' Pj Pj' Φ Φ' : ℝ → E →L[ℝ] E} {a b : ℝ}
    (hA : ∀ r ∈ Set.uIcc a b, HasDerivAt A (A' r) r)
    (hP : ∀ r ∈ Set.uIcc a b, HasDerivAt Pj (Pj' r) r)
    (hΦ : ∀ r ∈ Set.uIcc a b, HasDerivAt Φ (Φ' r) r)
    (i1 : IntervalIntegrable (fun r => ⟪e, (Aj r - A r) (Pj' r e)⟫_ℂ) volume a b)
    (i2 : IntervalIntegrable (fun r => ⟪e, A r ((Pj' r - Φ' r) e)⟫_ℂ) volume a b)
    (i3 : IntervalIntegrable (fun r => ⟪e, A' r ((Pj r - Φ r) e)⟫_ℂ) volume a b)
    (hAp : A a = A b) (hPp : Pj a = Pj b) (hΦp : Φ a = Φ b) :
    ∫ r in a..b, (⟪e, Aj r (Pj' r e)⟫_ℂ - ⟪e, A r (Φ' r e)⟫_ℂ)
      = (∫ r in a..b, ⟪e, (Aj r - A r) (Pj' r e)⟫_ℂ)
        - ∫ r in a..b, ⟪e, A' r ((Pj r - Φ r) e)⟫_ℂ := by
  have hsplit : (fun r => ⟪e, Aj r (Pj' r e)⟫_ℂ - ⟪e, A r (Φ' r e)⟫_ℂ)
      = fun r => ⟪e, (Aj r - A r) (Pj' r e)⟫_ℂ + ⟪e, A r ((Pj' r - Φ' r) e)⟫_ℂ :=
    funext fun r => split_pointwise e _ _ _ _
  have hG : ∀ r ∈ Set.uIcc a b, HasDerivAt (fun r => Pj r - Φ r) (Pj' r - Φ' r) r :=
    fun r hr => (hP r hr).sub (hΦ r hr)
  have hibp := ibp_closed e (G := fun r => Pj r - Φ r) (G' := fun r => Pj' r - Φ' r) hA hG i3 i2
    hAp (by simp only [hPp, hΦp])
  rw [hsplit, intervalIntegral.integral_add i1 i2, hibp, sub_eq_add_neg]

/-- Cauchy Schwarz on the parameter interval, main.tex 906:
`∫_a^b f ≤ ((b - a) ∫_a^b f²)^{1/2}` for `f ≥ 0`. -/
theorem integral_le_sqrt {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ∀ r ∈ Set.Icc a b, 0 ≤ f r)
    (h1 : IntervalIntegrable f volume a b)
    (h2 : IntervalIntegrable (fun r => f r ^ 2) volume a b) :
    ∫ r in a..b, f r ≤ Real.sqrt ((b - a) * ∫ r in a..b, f r ^ 2) := by
  rcases hab.lt_or_eq with hlt | heq
  · have hL : 0 < b - a := sub_pos.2 hlt
    have key : ∀ l : ℝ, 2 * l * (∫ r in a..b, f r)
        ≤ (b - a) * l ^ 2 + ∫ r in a..b, f r ^ 2 := by
      intro l
      have hmono : ∫ r in a..b, 2 * l * f r ≤ ∫ r in a..b, (l ^ 2 + f r ^ 2) :=
        intervalIntegral.integral_mono_on hab (h1.const_mul (2 * l))
          (intervalIntegrable_const.add h2) (fun r _ => by nlinarith [sq_nonneg (f r - l)])
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const h2, intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    set x := ∫ r in a..b, f r
    set m := ∫ r in a..b, f r ^ 2
    have hk := key (x / (b - a))
    have e1 : 2 * (x / (b - a)) * x = 2 * (x ^ 2 / (b - a)) := by ring
    have e2 : (b - a) * (x / (b - a)) ^ 2 = x ^ 2 / (b - a) := by field_simp
    have h3 : x ^ 2 / (b - a) ≤ m := by linarith
    rw [div_le_iff₀ hL] at h3
    exact le_trans (le_abs_self x) (Real.abs_le_sqrt (by linarith))
  · subst heq
    simp

/-- main.tex 906: the first term is "bounded by
$\sup\|P_j/t_j-\Phi/t_\Phi\|\,(|\partial D|\oint\|\partial_\tau P_j\|^2)^{1/2}$"
(`|∂D| = b - a` for the arc length parameter; operator norm). -/
theorem first_term_bound {e : E} (he : ‖e‖ = 1) {Aj A B : ℝ → E →L[ℝ] E} {S a b : ℝ}
    (hab : a ≤ b) (hS0 : 0 ≤ S) (hS : ∀ r ∈ Set.Icc a b, ‖Aj r - A r‖ ≤ S)
    (hi : IntervalIntegrable (fun r => ⟪e, (Aj r - A r) (B r e)⟫_ℂ) volume a b)
    (hB1 : IntervalIntegrable (fun r => ‖B r‖) volume a b)
    (hB2 : IntervalIntegrable (fun r => ‖B r‖ ^ 2) volume a b) :
    ‖∫ r in a..b, ⟪e, (Aj r - A r) (B r e)⟫_ℂ‖
      ≤ S * Real.sqrt ((b - a) * ∫ r in a..b, ‖B r‖ ^ 2) := by
  calc ‖∫ r in a..b, ⟪e, (Aj r - A r) (B r e)⟫_ℂ‖
      ≤ ∫ r in a..b, ‖⟪e, (Aj r - A r) (B r e)⟫_ℂ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ r in a..b, S * ‖B r‖ :=
        intervalIntegral.integral_mono_on hab hi.norm (hB1.const_mul S) (fun r hr =>
          (split_bound he _ _).trans (mul_le_mul_of_nonneg_right (hS r hr) (norm_nonneg _)))
    _ = S * ∫ r in a..b, ‖B r‖ := intervalIntegral.integral_const_mul _ _
    _ ≤ S * Real.sqrt ((b - a) * ∫ r in a..b, ‖B r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (integral_le_sqrt hab (fun r _ => norm_nonneg _) hB1 hB2) hS0

/-- main.tex 906: "Both sides lie in $2\pi\Z$": a convergent sequence in `2πℤ` with limit in
`2πℤ` is eventually equal to its limit. -/
theorem eventually_eq_of_two_pi_int {x : ℕ → ℝ} {y : ℝ} (h : Tendsto x atTop (𝓝 y))
    (hx : ∀ j, ∃ n : ℤ, x j = 2 * Real.pi * n) (hy : ∃ n : ℤ, y = 2 * Real.pi * n) :
    ∀ᶠ j in atTop, x j = y := by
  obtain ⟨m, hm⟩ := hy
  filter_upwards [h.eventually (Metric.ball_mem_nhds y Real.two_pi_pos)] with j hj
  obtain ⟨n, hn⟩ := hx j
  rw [Real.dist_eq, hn, hm] at hj
  have habs : |2 * Real.pi * n - 2 * Real.pi * m| = 2 * Real.pi * |((n - m : ℤ) : ℝ)| := by
    push_cast
    rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  rw [habs] at hj
  have h1 : |((n - m : ℤ) : ℝ)| < 1 := by
    by_contra hc
    push_neg at hc
    nlinarith [Real.two_pi_pos]
  rw [← Int.cast_abs] at h1
  have h2 : |n - m| < 1 := by exact_mod_cast h1
  have h3 := abs_lt.1 h2
  have h4 : n = m := by omega
  rw [hn, hm, h4]

/-- Lemma `lem:QAp` (b), main.tex 903 and 906: if `∫_D F(P_j) → ∫_D F(Φ)` and
`∮ a_e(P_j) → ∮ a_e(Φ)` (the content of the splitting), and all defects lie in `2πℤ` (part (a)),
then `δ_D(P_j,e) = δ_D(Φ,e)` for large `j`. -/
theorem defect_eventually_eq {IF BF : ℕ → ℝ} {IΦ BΦ : ℝ} (hI : Tendsto IF atTop (𝓝 IΦ))
    (hB : Tendsto BF atTop (𝓝 BΦ)) (hj : ∀ j, ∃ n : ℤ, IF j - BF j = 2 * Real.pi * n)
    (hΦ : ∃ n : ℤ, IΦ - BΦ = 2 * Real.pi * n) :
    ∀ᶠ j in atTop, IF j - BF j = IΦ - BΦ :=
  eventually_eq_of_two_pi_int (hI.sub hB) hj hΦ

end PartB

/-! ## (c) The model map `Φ = [â + κ̄ b̂]` -/

section PartC

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `â + z b̂`. -/
noncomputable def W (a b : E) (z : ℂ) : E := a + z • b

/-- The unit frame of `Φ(κ) = [â + κ̄ b̂]`: `(â + κ̄ b̂)/(1 + |κ|²)^{1/2}`. -/
noncomputable def model (a b : E) (κ : ℂ) : E :=
  (((Real.sqrt (1 + normSq κ))⁻¹ : ℝ) : ℂ) • W a b (conj κ)

variable {a b : E}

lemma inner_a_W (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (z : ℂ) : ⟪a, W a b z⟫_ℂ = 1 := by
  simp only [W, inner_add_right, inner_smul_right, inner_self_of_unit ha, hab, mul_zero, add_zero]

lemma inner_b_W (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (z : ℂ) : ⟪b, W a b z⟫_ℂ = z := by
  simp only [W, inner_add_right, inner_smul_right, inner_self_of_unit hb, inner10 hab, mul_one,
    zero_add]

lemma norm_W_sq (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (z : ℂ) :
    ‖W a b z‖ ^ 2 = 1 + normSq z := by
  rw [W, norm_add_sq (𝕜 := ℂ), inner_smul_right, hab, mul_zero, norm_smul, ha, hb, mul_one,
    Complex.sq_norm]
  simp

lemma sqrt_pos' (x : ℝ) : 0 < Real.sqrt (1 + normSq x) := by
  apply Real.sqrt_pos.2; linarith [normSq_nonneg x]

lemma one_add_pos (κ : ℂ) : 0 < 1 + normSq κ := by linarith [normSq_nonneg κ]

lemma normSq_inv_sqrt {X : ℝ} (hX : 0 < X) :
    normSq (((Real.sqrt X)⁻¹ : ℝ) : ℂ) = X⁻¹ := by
  rw [normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hX.le]

lemma norm_model (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    ‖model a b κ‖ = 1 := by
  have hX := one_add_pos κ
  have hr := Real.sqrt_pos.2 hX
  have h1 : ‖W a b (conj κ)‖ = Real.sqrt (1 + normSq κ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_W_sq ha hb hab, Complex.normSq_conj]
  rw [model, norm_smul, h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
    inv_mul_cancel₀ hr.ne']

lemma s_model_a (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    s a (model a b κ) = (((Real.sqrt (1 + normSq κ))⁻¹ : ℝ) : ℂ) := by
  rw [s, model, inner_smul_right, inner_a_W ha hab, mul_one]

lemma s_model_b (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    s b (model a b κ) = (((Real.sqrt (1 + normSq κ))⁻¹ : ℝ) : ℂ) * conj κ := by
  rw [s, model, inner_smul_right, inner_b_W hb hab]

/-- Model map, main.tex 931 (`prop:QD`): `t_â(Φ) = 1/(1+|κ|²)`. -/
theorem tA_model (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    t a (model a b κ) = 1 / (1 + normSq κ) := by
  rw [t, s_model_a ha hab, normSq_inv_sqrt (one_add_pos κ), one_div]

/-- Model map, main.tex 950 (`prop:QE`): `t_b̂(Φ) = |κ|²/(1+|κ|²)`. -/
theorem tB_model (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    t b (model a b κ) = normSq κ / (1 + normSq κ) := by
  rw [t, s_model_b hb hab, normSq_mul, normSq_inv_sqrt (one_add_pos κ), Complex.normSq_conj]
  ring

/-- `lem:QAp` (c), main.tex 906: `ψ_â = ψ_Φ` (so `a_â = a(ψ_Φ)`: no phase, winding `0`). -/
theorem psiE_model_a (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (κ : ℂ) :
    psiE a (model a b κ) = model a b κ := by
  have hr := Real.sqrt_pos.2 (one_add_pos κ)
  rw [psiE_phase, s_model_a ha hab, Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hr), ← ofReal_mul, inv_mul_cancel₀ (inv_pos.2 hr).ne', ofReal_one,
    one_smul]

/-- `lem:QAp` (c), main.tex 906: "for $\hat b$, $\psi_{\hat b}=(\kappa/|\kappa|)\psi_\Phi$". -/
theorem psiE_model_b (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {κ : ℂ} (hκ : κ ≠ 0) :
    psiE b (model a b κ) = (κ / (‖κ‖ : ℂ)) • model a b κ := by
  have hr := Real.sqrt_pos.2 (one_add_pos κ)
  have hk : (‖κ‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hκ)
  have hr' : ((Real.sqrt (1 + normSq κ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  rw [psiE_phase, s_model_b hb hab]
  congr 1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
    Complex.norm_conj, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  push_cast
  field_simp

/-- `prop:QD`, main.tex 931: "On $\bar D=\bar D_{R_2}$, $t_{\hat a}(\Phi)\ge1/50$" for
`|κ| ≤ 7` (`R₂ < 7`), and `1/50 > τ₂ = 1/100`. -/
theorem tA_ge (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {κ : ℂ} (hκ : ‖κ‖ ≤ 7) :
    1 / 50 ≤ t a (model a b κ) ∧ (1 / 100 : ℝ) < 1 / 50 := by
  refine ⟨?_, by norm_num⟩
  rw [tA_model ha hab, Complex.normSq_eq_norm_sq]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [norm_nonneg κ]

/-- Sharpness of `1/50`: equality at `|κ| = 7`. -/
theorem tA_sharp (ha : ‖a‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {κ : ℂ} (hκ : ‖κ‖ = 7) :
    t a (model a b κ) = 1 / 50 := by
  rw [tA_model ha hab, Complex.normSq_eq_norm_sq, hκ]; norm_num

/-- `prop:QE`, main.tex 950: "$t_{\hat b}>0.92>\sigma_2$ on $\partial\Omega$" for the model map,
`|κ| ≥ 3.5` (`R₁ > 3.5`), and `0.92 > σ₂ = 1/2`. -/
theorem tB_gt (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {κ : ℂ} (hκ : 7 / 2 ≤ ‖κ‖) :
    (23 / 25 : ℝ) < t b (model a b κ) ∧ (1 / 2 : ℝ) < 23 / 25 := by
  refine ⟨?_, by norm_num⟩
  rw [tB_model hb hab, Complex.normSq_eq_norm_sq, lt_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg κ]

/-! ### The circle `κ = R e^{iτ}` -/

/-- `ψ_Φ(Re^{ir})`, written with `κ̄ = Re^{-ir}`. -/
noncomputable def circ (a b : E) (R r : ℝ) : E :=
  (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ) • W a b ((R : ℂ) * exp (((-r : ℝ) : ℂ) * I))

/-- Its derivative in `r`. -/
noncomputable def circD (b : E) (R r : ℝ) : E :=
  (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ) •
    (((R : ℂ) * (exp (((-r : ℝ) : ℂ) * I) * (((-1 : ℝ) : ℂ) * I))) • b)

lemma circ_eq_model (R r : ℝ) : circ a b R r = model a b ((R : ℂ) * exp ((r : ℂ) * I)) := by
  have hN : normSq ((R : ℂ) * exp ((r : ℂ) * I)) = R ^ 2 := by
    rw [normSq_mul, normSq_ofReal, Complex.normSq_eq_norm_sq (exp _),
      Complex.norm_exp_ofReal_mul_I]
    ring
  unfold circ model
  rw [hN, map_mul, Complex.conj_ofReal, conj_exp_mul_I]

theorem hasDerivAt_circ (a b : E) (R r : ℝ) :
    HasDerivAt (fun x => circ a b R x) (circD b R r) r := by
  have hk : HasDerivAt (fun x : ℝ => (R : ℂ) * exp (((-x : ℝ) : ℂ) * I))
      ((R : ℂ) * (exp (((-r : ℝ) : ℂ) * I) * (((-1 : ℝ) : ℂ) * I))) r :=
    (((hasDerivAt_neg' (x := r)).ofReal_comp.mul_const I).cexp).const_mul (R : ℂ)
  exact ((hk.smul_const b).const_add a).const_smul _

lemma norm_exp_neg (r : ℝ) : ‖exp (((-r : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- `a(ψ_Φ)(∂_r) = i⟨ψ_Φ, ∂_rψ_Φ⟩ = R²/(1+R²)` on the circle. -/
theorem frame_circ (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) (R r : ℝ) :
    I * ⟪circ a b R r, circD b R r⟫_ℂ = ((R ^ 2 / (1 + R ^ 2) : ℝ) : ℂ) := by
  have hX : conj (exp (((-r : ℝ) : ℂ) * I)) * exp (((-r : ℝ) : ℂ) * I) = 1 := by
    rw [Complex.conj_mul', norm_exp_neg]; simp
  have hpos : (0 : ℝ) < 1 + R ^ 2 := by positivity
  have hinv : (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ)
      = ((1 + R ^ 2 : ℝ) : ℂ)⁻¹ := by
    rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le, ofReal_inv]
  unfold circ circD W
  simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_self_of_unit hb,
    hab, Complex.conj_ofReal, map_mul]
  set X := exp (((-r : ℝ) : ℂ) * I)
  set q := (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ)
  have hR2 : (((R ^ 2 / (1 + R ^ 2)) : ℝ) : ℂ) = (R : ℂ) ^ 2 * (((1 + R ^ 2 : ℝ) : ℂ))⁻¹ := by
    push_cast; ring
  rw [hR2]
  push_cast at hinv ⊢
  linear_combination (-(q * q) * (R : ℂ) ^ 2 * conj X * X) * Complex.I_mul_I
    + (R : ℂ) ^ 2 * (q * q) * hX + (R : ℂ) ^ 2 * hinv

/-- `lem:QAp` (c) on the circle `|κ| = R > 0`: the curve is a unit curve and `a(ψ_Φ) = R²/(1+R²)`,
`a_â = R²/(1+R²)`, `a_b̂ = -1/(1+R²)` per unit parameter, from `gauge` with phases `ϑ = 0`
(`s_â > 0`) and `ϑ(r) = -r` (`s_b̂ = Re^{-ir}/(1+R²)^{1/2}`). -/
theorem circle_values (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {R : ℝ} (hR : 0 < R)
    (τ : ℝ) :
    (∀ r, ‖circ a b R r‖ = 1)
      ∧ (∀ r, s a (circ a b R r) ≠ 0) ∧ (∀ r, s b (circ a b R r) ≠ 0)
      ∧ (∀ r, exp ((((fun _ : ℝ => (0 : ℝ)) r : ℝ) : ℂ) * I) * (‖s a (circ a b R r)‖ : ℂ)
          = s a (circ a b R r))
      ∧ (∀ r, exp ((((fun x : ℝ => -x) r : ℝ) : ℂ) * I) * (‖s b (circ a b R r)‖ : ℂ)
          = s b (circ a b R r))
      ∧ I * ⟪circ a b R τ, circD b R τ⟫_ℂ = ((R ^ 2 / (1 + R ^ 2) : ℝ) : ℂ)
      ∧ ae a (circ a b R τ) (circD b R τ) = ((R ^ 2 / (1 + R ^ 2) : ℝ) : ℂ)
      ∧ ae b (circ a b R τ) (circD b R τ) = ((-1 / (1 + R ^ 2) : ℝ) : ℂ) := by
  have hpos : (0 : ℝ) < 1 + R ^ 2 := by positivity
  have hρ := Real.sqrt_pos.2 hpos
  have hsa : ∀ r, s a (circ a b R r) = (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ) := by
    intro r; rw [s, circ, inner_smul_right, inner_a_W ha hab, mul_one]
  have hsb : ∀ r, s b (circ a b R r)
      = (((Real.sqrt (1 + R ^ 2))⁻¹ : ℝ) : ℂ) * ((R : ℂ) * exp (((-r : ℝ) : ℂ) * I)) := by
    intro r; rw [s, circ, inner_smul_right, inner_b_W hb hab]
  have hu : ∀ r, ‖circ a b R r‖ = 1 := fun r => by rw [circ_eq_model]; exact norm_model ha hb hab _
  have hnz_a : ∀ r, s a (circ a b R r) ≠ 0 := fun r => by
    rw [hsa]; exact ofReal_ne_zero.2 (inv_pos.2 hρ).ne'
  have hnz_b : ∀ r, s b (circ a b R r) ≠ 0 := fun r => by
    rw [hsb]
    exact mul_ne_zero (ofReal_ne_zero.2 (inv_pos.2 hρ).ne')
      (mul_ne_zero (ofReal_ne_zero.2 hR.ne') (Complex.exp_ne_zero _))
  have hph_a : ∀ r, exp ((((fun _ : ℝ => (0 : ℝ)) r : ℝ) : ℂ) * I) * (‖s a (circ a b R r)‖ : ℂ)
      = s a (circ a b R r) := fun r => by
    rw [hsa, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
    simp
  have hph_b : ∀ r, exp ((((fun x : ℝ => -x) r : ℝ) : ℂ) * I) * (‖s b (circ a b R r)‖ : ℂ)
      = s b (circ a b R r) := fun r => by
    rw [hsb, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_exp_neg]
    push_cast
    ring
  have hfr := frame_circ (a := a) hb hab R τ
  have hga := gauge a (hasDerivAt_circ a b R τ) (hasDerivAt_const τ (0 : ℝ)) hu hnz_a hph_a
  have hgb := gauge b (hasDerivAt_circ a b R τ) (hasDerivAt_neg' (x := τ)) hu hnz_b hph_b
  refine ⟨hu, hnz_a, hnz_b, hph_a, hph_b, hfr, ?_, ?_⟩
  · rw [hga, hfr]; simp
  · have hne : ((1 : ℂ) + (R : ℂ) ^ 2) ≠ 0 := by norm_cast; exact hpos.ne'
    rw [hgb, hfr]
    push_cast
    field_simp
    ring

/-- `lem:QAp` (c), main.tex 903: "$\delta_D(\Phi,\hat a)=0$, $\delta_D(\Phi,\hat b)=2\pi$", in the
form `∮a(ψ_Φ) - ∮a_â = 0` and `∮a(ψ_Φ) - ∮a_b̂ = 2π` over `|κ| = R`; with `∫_{D_R}F = ∮a(ψ_Φ)`
(inherited, on paper) these are the two defects. Also `∮a(ψ_Φ) = 2πR²/(1+R²)`. -/
theorem circle_loops (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : ⟪a, b⟫_ℂ = 0) {R : ℝ} (hR : 0 < R) :
    (∫ r in (0 : ℝ)..2 * Real.pi, (I * ⟪circ a b R r, circD b R r⟫_ℂ).re)
        = 2 * Real.pi * (R ^ 2 / (1 + R ^ 2))
      ∧ (∫ r in (0 : ℝ)..2 * Real.pi, (I * ⟪circ a b R r, circD b R r⟫_ℂ).re)
        - (∫ r in (0 : ℝ)..2 * Real.pi, (ae a (circ a b R r) (circD b R r)).re) = 0
      ∧ (∫ r in (0 : ℝ)..2 * Real.pi, (I * ⟪circ a b R r, circD b R r⟫_ℂ).re)
        - (∫ r in (0 : ℝ)..2 * Real.pi, (ae b (circ a b R r) (circD b R r)).re)
        = 2 * Real.pi := by
  have h0 : (fun r => (I * ⟪circ a b R r, circD b R r⟫_ℂ).re) = fun _ => R ^ 2 / (1 + R ^ 2) :=
    funext fun r => by rw [(circle_values ha hb hab hR r).2.2.2.2.2.1, ofReal_re]
  have h1 : (fun r => (ae a (circ a b R r) (circD b R r)).re) = fun _ => R ^ 2 / (1 + R ^ 2) :=
    funext fun r => by rw [(circle_values ha hb hab hR r).2.2.2.2.2.2.1, ofReal_re]
  have h2 : (fun r => (ae b (circ a b R r) (circD b R r)).re) = fun _ => -1 / (1 + R ^ 2) :=
    funext fun r => by rw [(circle_values ha hb hab hR r).2.2.2.2.2.2.2, ofReal_re]
  have hpos : (0 : ℝ) < 1 + R ^ 2 := by positivity
  have hne : (1 + R ^ 2) ≠ 0 := hpos.ne'
  have key : R ^ 2 / (1 + R ^ 2) - (-1 / (1 + R ^ 2)) = 1 := by
    rw [div_sub_div_same, sub_neg_eq_add, add_comm, div_self hne]
  rw [h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  all_goals first | linear_combination (2 * Real.pi) * key | ring1

end PartC

/-! ## (d) -/

section PartD

/-- Proof of `lem:QAp` (d), main.tex 906: "$\int_\Omega F=2\pi-\int_DF$" from `∫_𝕋 F = 2πC`,
`C = 1`, `Ω = 𝕋 ∖ D`, for any measure and integrable `F`. -/
theorem integral_compl_eq {X : Type*} [MeasurableSpace X] (μ : Measure X) {F : X → ℝ} {D : Set X}
    (hD : MeasurableSet D) (hF : Integrable F μ) {C : ℝ} (htot : ∫ x, F x ∂μ = 2 * Real.pi * C) :
    ∫ x in Dᶜ, F x ∂μ = 2 * Real.pi * C - ∫ x in D, F x ∂μ := by
  rw [← htot, ← integral_add_compl hD hF]
  ring

/-- Orientation reversal, main.tex 906: "$\partial\Omega=-\partial D$": `a_e(-v) = -a_e(v)`. -/
theorem ae_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e ψ : E}
    (hψ : ‖ψ‖ = 1) (hs : s e ψ ≠ 0) (v : E) (hv : (⟪ψ, v⟫_ℂ).re = 0) :
    ae e ψ (-v) = -ae e ψ v := by
  have hv' : (⟪ψ, -v⟫_ℂ).re = 0 := by rw [inner_neg_right, neg_re, hv, neg_zero]
  have hb : beta e ψ (-v) = -beta e ψ v := by
    rw [beta, beta, ← inner_neg_right]
    congr 1
    simp only [dY, inner_neg_right, smul_neg, neg_div, neg_smul]
    abel
  rw [item4 hψ hs (-v) hv', item4 hψ hs v hv, hb, neg_im]
  push_cast
  ring

/-- Lemma `lem:QAp` (d), main.tex 903: "$\delta_\Omega(P,e)=2\pi-\delta_D(P,e)$", from
`∫_Ω F = 2πC - ∫_D F`, `C = 1`, and `∮_{∂Ω} a_e = -∮_{∂D} a_e`. -/
theorem defect_complement {IΩ ID BΩ BD C : ℝ} (hI : IΩ = 2 * Real.pi * C - ID) (hB : BΩ = -BD)
    (hC : C = 1) : IΩ - BΩ = 2 * Real.pi - (ID - BD) := by
  rw [hI, hB, hC]; ring

/-- Used in `prop:QE`, main.tex 950: "$\delta_D(P_j,\hat b)=2\pi$ ... so $\delta_\Omega=0$". -/
theorem defect_complement_zero {IΩ ID BΩ BD C : ℝ} (hI : IΩ = 2 * Real.pi * C - ID)
    (hB : BΩ = -BD) (hC : C = 1) (hD : ID - BD = 2 * Real.pi) : IΩ - BΩ = 0 := by
  rw [defect_complement hI hB hC, hD, sub_self]

end PartD

/-! ## Explicit instances (non-vacuity) -/

section Instances

/-- Instance for `ae_eq_ImPdP`: `ψ = (1,0)`, `e = (3/5,4/5)`, `v = (0,i)` in `ℂ²`; all hypotheses
hold, `⟨e,P(dP)e⟩ = -12i/25`, `t = 9/25`, and both sides equal `4/3 ≠ 0`. -/
theorem instance_a :
    ‖u0‖ = 1 ∧ s (eI u0 u1) u0 ≠ 0 ∧ (⟪u0, I • u1⟫_ℂ).re = 0
      ∧ ePdPe (eI u0 u1) u0 (I • u1) = -12 / 25 * I ∧ t (eI u0 u1) u0 = 9 / 25
      ∧ ae (eI u0 u1) u0 (I • u1) = 4 / 3 := by
  have h0 := single_norm 0
  have h1 := single_norm 1
  have h01 := single_inner01
  have hs : s (eI u0 u1) u0 ≠ 0 := by rw [s_I h0 h01]; norm_num
  have hv : (⟪u0, I • u1⟫_ℂ).re = 0 := by rw [inner_smul_right, h01, mul_zero, zero_re]
  have hP : ePdPe (eI u0 u1) u0 (I • u1) = -12 / 25 * I := by
    rw [ePdPe_eq _ _ _ h0, s_I h0 h01, inner_smul_right, inner_smul_right, inner_eI_e1 h1 h01, h01]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_zero, add_zero]
    push_cast
    ring
  refine ⟨h0, hs, hv, hP, t_I h0 h01, ?_⟩
  rw [ae_eq_ImPdP h0 hs _ hv, hP, t_I h0 h01]
  have : (-12 / 25 * I : ℂ).im = -12 / 25 := by simp
  rw [this]
  norm_num

/-- Instance for `gauge`, `boundary_gauge`, `defect_winding`, `ae_formula_honest`, `ae_neg`:
the model circle with `â = (1,0)`, `b̂ = (0,1)`, `R = 1`, `e = b̂`, `ϑ(r) = -r` on `[0, 2π]`
(winding `n = -1`): every hypothesis holds, `a_b̂ = -1/2 ≠ 0`, and the defect is `2π`. -/
theorem instance_circle :
    (∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (circ u0 u1 1) (circD u1 1 r) r)
      ∧ (∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun x : ℝ => -x) (-1) r)
      ∧ (∀ r, ‖circ u0 u1 1 r‖ = 1) ∧ (∀ r, s u1 (circ u0 u1 1 r) ≠ 0)
      ∧ (∀ r, exp ((((fun x : ℝ => -x) r : ℝ) : ℂ) * I) * (‖s u1 (circ u0 u1 1 r)‖ : ℂ)
          = s u1 (circ u0 u1 1 r))
      ∧ IntervalIntegrable (fun r => (I * ⟪circ u0 u1 1 r, circD u1 1 r⟫_ℂ).re) volume
          0 (2 * Real.pi)
      ∧ IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume 0 (2 * Real.pi)
      ∧ (fun x : ℝ => -x) (2 * Real.pi) - (fun x : ℝ => -x) 0 = 2 * Real.pi * ((-1 : ℤ) : ℝ)
      ∧ (⟪circ u0 u1 1 0, circD u1 1 0⟫_ℂ).re = 0
      ∧ ae u1 (circ u0 u1 1 0) (circD u1 1 0) = ((-1 / 2 : ℝ) : ℂ) := by
  have h0 := single_norm 0
  have h1 := single_norm 1
  have h01 := single_inner01
  obtain ⟨hu, -, hnz, -, hph, -, -, hb⟩ := circle_values h0 h1 h01 (R := 1) one_pos 0
  have hconst : (fun r => (I * ⟪circ u0 u1 1 r, circD u1 1 r⟫_ℂ).re)
      = fun _ => (1 : ℝ) ^ 2 / (1 + 1 ^ 2) :=
    funext fun r => by
      rw [(circle_values h0 h1 h01 (R := 1) one_pos r).2.2.2.2.2.1, ofReal_re]
  refine ⟨fun r _ => hasDerivAt_circ u0 u1 1 r, fun r _ => hasDerivAt_neg' (x := r), hu, hnz,
    hph, ?_, intervalIntegrable_const, ?_, ?_, ?_⟩
  · rw [hconst]; exact intervalIntegrable_const
  · push_cast; ring
  · exact re_inner_deriv_of_unit (hasDerivAt_circ u0 u1 1 0) hu
  · rw [hb]; norm_num

/-- `r ↦ f(r)·id` on `ℂ`. -/
noncomputable def scOp (f : ℝ → ℝ) (r : ℝ) : ℂ →L[ℝ] ℂ :=
  f r • ContinuousLinearMap.id ℝ ℂ

lemma scOp_apply (f : ℝ → ℝ) (r : ℝ) (z : ℂ) : scOp f r z = (f r : ℂ) * z := by
  simp [scOp]

lemma hasDerivAt_scOp {f : ℝ → ℝ} {f' : ℝ} {r : ℝ} (hf : HasDerivAt f f' r) :
    HasDerivAt (scOp f) (f' • ContinuousLinearMap.id ℝ ℂ) r :=
  hf.smul_const (ContinuousLinearMap.id ℝ ℂ)

/-- Instance for the operator statements of (b): in `E = ℂ`, `A(r) = cos r·id`,
`P_j(r) = sin r·id`, `Φ = 0`, `A_j = A`, `e = 1` on `[0, 2π]`; all hypotheses of `ibp_closed`
and `boundary_split` hold. -/
theorem instance_b :
    (∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (scOp Real.cos) (scOp (fun x => -Real.sin x) r) r)
      ∧ (∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (scOp Real.sin) (scOp Real.cos r) r)
      ∧ (∀ r ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun _ : ℝ => (0 : ℂ →L[ℝ] ℂ)) 0 r)
      ∧ IntervalIntegrable (fun r => ⟪(1 : ℂ), scOp (fun x => -Real.sin x) r (scOp Real.sin r 1)⟫_ℂ)
          volume 0 (2 * Real.pi)
      ∧ IntervalIntegrable (fun r => ⟪(1 : ℂ), scOp Real.cos r (scOp Real.cos r 1)⟫_ℂ)
          volume 0 (2 * Real.pi)
      ∧ IntervalIntegrable (fun r => ⟪(1 : ℂ), (scOp Real.cos r - scOp Real.cos r)
          (scOp Real.cos r 1)⟫_ℂ) volume 0 (2 * Real.pi)
      ∧ IntervalIntegrable (fun r => ⟪(1 : ℂ), scOp Real.cos r ((scOp Real.cos r - 0) 1)⟫_ℂ)
          volume 0 (2 * Real.pi)
      ∧ IntervalIntegrable (fun r => ⟪(1 : ℂ), scOp (fun x => -Real.sin x) r
          ((scOp Real.sin r - 0) 1)⟫_ℂ) volume 0 (2 * Real.pi)
      ∧ scOp Real.cos 0 = scOp Real.cos (2 * Real.pi)
      ∧ scOp Real.sin 0 = scOp Real.sin (2 * Real.pi)
      ∧ (fun _ : ℝ => (0 : ℂ →L[ℝ] ℂ)) 0 = (fun _ : ℝ => (0 : ℂ →L[ℝ] ℂ)) (2 * Real.pi) := by
  have hcont : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      IntervalIntegrable (fun r => ⟪(1 : ℂ), scOp f r (scOp g r 1)⟫_ℂ) volume 0 (2 * Real.pi) := by
    intro f g hf hg
    apply Continuous.intervalIntegrable
    simp only [scOp_apply, RCLike.inner_apply', map_one, one_mul, mul_one]
    fun_prop
  refine ⟨fun r _ => ?_, fun r _ => ?_, fun r _ => hasDerivAt_const r _, hcont _ _ (by fun_prop)
    (by fun_prop), hcont _ _ (by fun_prop) (by fun_prop), ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact hasDerivAt_scOp (Real.hasDerivAt_cos r)
  · exact hasDerivAt_scOp (Real.hasDerivAt_sin r)
  · simp only [sub_self]
    simpa using (intervalIntegrable_const (c := (0 : ℂ)) (μ := volume) (a := 0) (b := 2 * Real.pi))
  · simp only [sub_zero]; exact hcont _ _ (by fun_prop) (by fun_prop)
  · simp only [sub_zero]; exact hcont _ _ (by fun_prop) (by fun_prop)
  · simp only [scOp, Real.cos_two_pi, Real.cos_zero]
  · simp only [scOp, Real.sin_two_pi, Real.sin_zero]

/-- Instances for `split_bound`, `first_term_bound` (`B = 0`), `integral_le_sqrt` (`f = 1` on
`[0,1]`, equality), `eventually_eq_of_two_pi_int` and `defect_eventually_eq` (constant
sequences `2π`), `integral_compl_eq` (Dirac mass, `F = 2π`), `defect_complement` (numbers). -/
theorem instance_rest :
    ‖(1 : ℂ)‖ = 1
      ∧ (∫ r in (0 : ℝ)..1, (fun _ => (1 : ℝ)) r) = Real.sqrt ((1 - 0) * ∫ r in (0 : ℝ)..1, (1 : ℝ) ^ 2)
      ∧ Tendsto (fun _ : ℕ => 2 * Real.pi) atTop (𝓝 (2 * Real.pi))
      ∧ (∀ j : ℕ, ∃ n : ℤ, (fun _ : ℕ => 2 * Real.pi) j = 2 * Real.pi * n)
      ∧ Integrable (fun _ : Bool => 2 * Real.pi) (Measure.dirac true)
      ∧ MeasurableSet ({true} : Set Bool)
      ∧ ∫ _ : Bool, 2 * Real.pi ∂(Measure.dirac true) = 2 * Real.pi * 1
      ∧ (2 * Real.pi - 0 = 2 * Real.pi * 1 - 0 ∧ (-0 : ℝ) = -0) := by
  refine ⟨by simp, by simp, tendsto_const_nhds, fun _ => ⟨1, by simp⟩, integrable_const _,
    measurableSet_singleton _, by simp, by ring, by ring⟩

end Instances

end Qgeo.QApDefect

#print axioms Qgeo.QApDefect.ae_eq_ImPdP
#print axioms Qgeo.QApDefect.ae_formula_honest
#print axioms Qgeo.QApDefect.psiE_gauge
#print axioms Qgeo.QApDefect.gauge
#print axioms Qgeo.QApDefect.boundary_gauge
#print axioms Qgeo.QApDefect.defect_winding
#print axioms Qgeo.QApDefect.split_pointwise
#print axioms Qgeo.QApDefect.split_bound
#print axioms Qgeo.QApDefect.ibp_closed
#print axioms Qgeo.QApDefect.boundary_split
#print axioms Qgeo.QApDefect.integral_le_sqrt
#print axioms Qgeo.QApDefect.first_term_bound
#print axioms Qgeo.QApDefect.eventually_eq_of_two_pi_int
#print axioms Qgeo.QApDefect.defect_eventually_eq
#print axioms Qgeo.QApDefect.tA_model
#print axioms Qgeo.QApDefect.tB_model
#print axioms Qgeo.QApDefect.psiE_model_a
#print axioms Qgeo.QApDefect.psiE_model_b
#print axioms Qgeo.QApDefect.tA_ge
#print axioms Qgeo.QApDefect.tA_sharp
#print axioms Qgeo.QApDefect.tB_gt
#print axioms Qgeo.QApDefect.circle_values
#print axioms Qgeo.QApDefect.circle_loops
#print axioms Qgeo.QApDefect.integral_compl_eq
#print axioms Qgeo.QApDefect.ae_neg
#print axioms Qgeo.QApDefect.defect_complement
#print axioms Qgeo.QApDefect.defect_complement_zero
#print axioms Qgeo.QApDefect.instance_a
#print axioms Qgeo.QApDefect.instance_circle
#print axioms Qgeo.QApDefect.instance_b
#print axioms Qgeo.QApDefect.instance_rest
