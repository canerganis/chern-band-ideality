import Qgeo.EulerPlane

/-!
# "Degree 4 wraps" (E_proof.md Section 7): the degree bound of Lemma L is needed

`P = -h hᵀ`, `h = (2x, 2y, x² + y² - 1)`, is a real symmetric matrix polynomial of total degree 4.
E_proof Section 7: `|h| = 1 + |z|²`, the eigenvalues are `-(1 + |z|²)², 0, 0`, the bottom eigenvector
is `h/|h| = m` (the bubble), its limit at infinity is `e₃`, and `m(0) = -e₃`.

* `LemmaLHyp M n μ v` bundles exactly the hypotheses of `lemmaL_plane` with an arbitrary matrix field
  `M : ℝ × ℝ → Sym3` in place of `eval P` (`P` of total degree at most three); `LemmaLConc n v` is its
  conclusion. `lemmaL_plane'` is `lemmaL_plane` restated through them (a one line proof).
* `degree4_hyp`: every hypothesis holds for `M = -h hᵀ`, `n = m`, `μ = -(1 + |z|²)²`, `v = e₃`.
* `degree4_fails`: the conclusion fails (`n(0, 0) = -e₃`).
* `wrap_eq_eval4`: `-h hᵀ` is the evaluation of an explicit polynomial of total degree at most 4.
* `lemmaL_false_deg4`: the statement of `lemmaL_plane` with total degree at most 4 is false.
* `wrap_not_cubic`: `-h hᵀ` is not given by any polynomial of total degree at most 3 (this uses
  `lemmaL_plane`).
-/

open Filter Topology

namespace EulerDeg4

open EulerLocal

/-- The hypotheses of `lemmaL_plane`, with an arbitrary matrix field `M` in place of `eval P`. -/
def LemmaLHyp (M : ℝ × ℝ → Sym3) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ) : Prop :=
  Continuous n0 ∧ Continuous n1 ∧ Continuous n2 ∧
  (∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1) ∧
  (∀ p, SimpleBottom (M p) (n0 p) (n1 p) (n2 p) (μ p)) ∧
  Tendsto n0 (cocompact (ℝ × ℝ)) (𝓝 v0) ∧ Tendsto n1 (cocompact (ℝ × ℝ)) (𝓝 v1) ∧
  Tendsto n2 (cocompact (ℝ × ℝ)) (𝓝 v2)

/-- The conclusion of `lemmaL_plane`: `n` never takes the value `-v`. -/
def LemmaLConc (n0 n1 n2 : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ) : Prop :=
  ∀ p, ¬ (n0 p = -v0 ∧ n1 p = -v1 ∧ n2 p = -v2)

/-- `lemmaL_plane` through `LemmaLHyp` and `LemmaLConc`. -/
theorem lemmaL_plane' (P : Poly3) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ)
    (h : LemmaLHyp (fun p => eval P p.1 p.2) n0 n1 n2 μ v0 v1 v2) :
    LemmaLConc n0 n1 n2 v0 v1 v2 := by
  obtain ⟨c0, c1, c2, hu, hb, t0, t1, t2⟩ := h
  exact lemmaL_plane P n0 n1 n2 μ v0 v1 v2 c0 c1 c2 hu hb t0 t1 t2

/-! ### The example -/

/-- `-h hᵀ` with `h = (2x, 2y, x² + y² - 1)`. -/
def wrapM (p : ℝ × ℝ) : Sym3 :=
  ⟨-((2 * p.1) * (2 * p.1)), -((2 * p.1) * (2 * p.2)), -((2 * p.1) * (p.1 ^ 2 + p.2 ^ 2 - 1)),
   -((2 * p.2) * (2 * p.2)), -((2 * p.2) * (p.1 ^ 2 + p.2 ^ 2 - 1)),
   -((p.1 ^ 2 + p.2 ^ 2 - 1) * (p.1 ^ 2 + p.2 ^ 2 - 1))⟩

/-- `m = h/|h|`, first component. -/
noncomputable def m0 (p : ℝ × ℝ) : ℝ := 2 * p.1 / (1 + p.1 ^ 2 + p.2 ^ 2)
/-- Second component. -/
noncomputable def m1 (p : ℝ × ℝ) : ℝ := 2 * p.2 / (1 + p.1 ^ 2 + p.2 ^ 2)
/-- Third component. -/
noncomputable def m2 (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 + p.2 ^ 2 - 1) / (1 + p.1 ^ 2 + p.2 ^ 2)
/-- The bottom eigenvalue `-|h|² = -(1 + |z|²)²`. -/
def muW (p : ℝ × ℝ) : ℝ := -(1 + p.1 ^ 2 + p.2 ^ 2) ^ 2

lemma den_pos (p : ℝ × ℝ) : 0 < 1 + p.1 ^ 2 + p.2 ^ 2 := by positivity

lemma wrap_simple (p : ℝ × ℝ) : SimpleBottom (wrapM p) (m0 p) (m1 p) (m2 p) (muW p) := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + p.1 ^ 2 + p.2 ^ 2) * w = 1 ∧ (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ = w :=
    ⟨_, mul_inv_cancel₀ (den_pos p).ne', rfl⟩
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [wrapM, m0, m1, m2, muW, div_eq_mul_inv, hwd]
    ring
  · simp only [wrapM, m0, m1, m2, muW, div_eq_mul_inv, hwd]
    ring
  · simp only [wrapM, m0, m1, m2, muW, div_eq_mul_inv, hwd]
    ring
  · intro u0 u1 u2 hperp hne
    simp only [m0, m1, m2, div_eq_mul_inv, hwd] at hperp
    -- `u ⊥ m` means `u ⊥ h`
    have hh : u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1) = 0 := by
      have : w * (u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1)) = 0 := by
        linear_combination hperp
      exact (mul_eq_zero.1 this).resolve_left hw0
    have hq : qf (wrapM p) u0 u1 u2
        = -(u0 * (2 * p.1) + u1 * (2 * p.2) + u2 * (p.1 ^ 2 + p.2 ^ 2 - 1)) ^ 2 := by
      simp only [qf, wrapM]
      ring
    have hu : 0 < u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
      by_contra hc
      push Not at hc
      have a0 : u0 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      have a1 : u1 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      have a2 : u2 ^ 2 = 0 := by nlinarith [sq_nonneg u0, sq_nonneg u1, sq_nonneg u2]
      exact hne ⟨(pow_eq_zero_iff two_ne_zero).1 a0, (pow_eq_zero_iff two_ne_zero).1 a1,
        (pow_eq_zero_iff two_ne_zero).1 a2⟩
    rw [hq, hh]
    simp only [muW]
    have hd := den_pos p
    have : 0 < (1 + p.1 ^ 2 + p.2 ^ 2) ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by positivity
    nlinarith

lemma wrap_unit (p : ℝ × ℝ) : m0 p ^ 2 + m1 p ^ 2 + m2 p ^ 2 = 1 := by
  obtain ⟨w, hw, hwd⟩ : ∃ w : ℝ, (1 + p.1 ^ 2 + p.2 ^ 2) * w = 1 ∧ (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ = w :=
    ⟨_, mul_inv_cancel₀ (den_pos p).ne', rfl⟩
  simp only [m0, m1, m2, div_eq_mul_inv, hwd]
  linear_combination ((1 + p.1 ^ 2 + p.2 ^ 2) * w + 1) * hw

lemma cont_den : Continuous (fun p : ℝ × ℝ => 1 + p.1 ^ 2 + p.2 ^ 2) := by fun_prop

lemma wrap_cont : Continuous m0 ∧ Continuous m1 ∧ Continuous m2 := by
  have h0 : Continuous (fun p : ℝ × ℝ => 2 * p.1) := by fun_prop
  have h1 : Continuous (fun p : ℝ × ℝ => 2 * p.2) := by fun_prop
  have h2 : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2 - 1) := by fun_prop
  refine ⟨?_, ?_, ?_⟩
  · exact h0.div cont_den (fun p => (den_pos p).ne')
  · exact h1.div cont_den (fun p => (den_pos p).ne')
  · exact h2.div cont_den (fun p => (den_pos p).ne')

/-- `1/(1 + |z|²) → 0` along the cocompact filter. -/
lemma tendsto_inv_den :
    Tendsto (fun p : ℝ × ℝ => (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹) (cocompact (ℝ × ℝ)) (𝓝 0) := by
  have hA : Tendsto (fun p : ℝ × ℝ => 1 + p.1 ^ 2 + p.2 ^ 2) (cocompact (ℝ × ℝ)) atTop := by
    refine tendsto_atTop_mono (fun p => ?_) tendsto_norm_cocompact_atTop
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · nlinarith [sq_abs p.1, abs_nonneg p.1, sq_nonneg (|p.1| - 1), sq_nonneg p.2]
    · nlinarith [sq_abs p.2, abs_nonneg p.2, sq_nonneg (|p.2| - 1), sq_nonneg p.1]
  exact hA.inv_tendsto_atTop

lemma wrap_lim : Tendsto m0 (cocompact (ℝ × ℝ)) (𝓝 0) ∧ Tendsto m1 (cocompact (ℝ × ℝ)) (𝓝 0) ∧
    Tendsto m2 (cocompact (ℝ × ℝ)) (𝓝 1) := by
  have e2 : m2 = fun p : ℝ × ℝ => 1 - 2 * (1 + p.1 ^ 2 + p.2 ^ 2)⁻¹ := by
    funext p
    simp only [m2, div_eq_mul_inv]
    linear_combination mul_inv_cancel₀ (den_pos p).ne'
  have h2 : Tendsto m2 (cocompact (ℝ × ℝ)) (𝓝 1) := by
    rw [e2]
    have h := (tendsto_inv_den.const_mul 2).const_sub 1
    rw [mul_zero, sub_zero] at h
    exact h
  have hs : Tendsto (fun p => Real.sqrt (1 - m2 p ^ 2)) (cocompact (ℝ × ℝ)) (𝓝 0) := by
    have h := ((h2.pow 2).const_sub 1).sqrt
    rw [one_pow, sub_self, Real.sqrt_zero] at h
    exact h
  refine ⟨?_, ?_, h2⟩
  · refine squeeze_zero_norm (fun p => ?_) hs
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [wrap_unit p, sq_nonneg (m1 p)])
  · refine squeeze_zero_norm (fun p => ?_) hs
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (by nlinarith [wrap_unit p, sq_nonneg (m0 p)])

/-- **Degree 4 wraps, hypotheses.** Every hypothesis of `lemmaL_plane` except the degree bound holds
for `-h hᵀ` with the explicit eigenvector field `m = h/|h|`, eigenvalue `-(1 + |z|²)²` (simple and
bottom at every point), limit `e₃` along the cocompact filter. -/
theorem degree4_hyp : LemmaLHyp wrapM m0 m1 m2 muW 0 0 1 :=
  ⟨wrap_cont.1, wrap_cont.2.1, wrap_cont.2.2, wrap_unit, wrap_simple, wrap_lim.1, wrap_lim.2.1,
    wrap_lim.2.2⟩

/-- **Degree 4 wraps, conclusion fails**: `m(0, 0) = (0, 0, -1) = -e₃`. -/
theorem degree4_fails : ¬ LemmaLConc m0 m1 m2 0 0 1 := by
  intro h
  apply h (0, 0)
  simp only [m0, m1, m2]
  norm_num

/-! ### Degree four -/

/-- A real symmetric `3 × 3` matrix polynomial of total degree at most four: coefficients of
`1, X, Y, X², XY, Y², X³, X²Y, XY², Y³, X⁴, X³Y, X²Y², XY³, Y⁴`. -/
structure Poly4 where
  d0 : Sym3
  d1 : Sym3
  d2 : Sym3
  d3 : Sym3
  d4 : Sym3
  d5 : Sym3
  d6 : Sym3
  d7 : Sym3
  d8 : Sym3
  d9 : Sym3
  d10 : Sym3
  d11 : Sym3
  d12 : Sym3
  d13 : Sym3
  d14 : Sym3

/-- One entry of a `Poly4`. -/
def ev4 (P : Poly4) (f : Sym3 → ℝ) (X Y : ℝ) : ℝ :=
  f P.d0 + f P.d1 * X + f P.d2 * Y + f P.d3 * X ^ 2 + f P.d4 * (X * Y) + f P.d5 * Y ^ 2
    + f P.d6 * X ^ 3 + f P.d7 * (X ^ 2 * Y) + f P.d8 * (X * Y ^ 2) + f P.d9 * Y ^ 3
    + f P.d10 * X ^ 4 + f P.d11 * (X ^ 3 * Y) + f P.d12 * (X ^ 2 * Y ^ 2) + f P.d13 * (X * Y ^ 3)
    + f P.d14 * Y ^ 4

/-- The value `P(X, Y)`. -/
def eval4 (P : Poly4) (X Y : ℝ) : Sym3 :=
  ⟨ev4 P Sym3.a00 X Y, ev4 P Sym3.a01 X Y, ev4 P Sym3.a02 X Y, ev4 P Sym3.a11 X Y,
   ev4 P Sym3.a12 X Y, ev4 P Sym3.a22 X Y⟩

/-- The coefficients of `-h hᵀ`. -/
def P4 : Poly4 :=
  ⟨⟨0, 0, 0, 0, 0, -1⟩, ⟨0, 0, 2, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2, 0⟩, ⟨-4, 0, 0, 0, 0, 2⟩,
   ⟨0, -4, 0, 0, 0, 0⟩, ⟨0, 0, 0, -4, 0, 2⟩, ⟨0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0⟩,
   ⟨0, 0, -2, 0, 0, 0⟩, ⟨0, 0, 0, 0, -2, 0⟩, ⟨0, 0, 0, 0, 0, -1⟩, Z0, ⟨0, 0, 0, 0, 0, -2⟩, Z0,
   ⟨0, 0, 0, 0, 0, -1⟩⟩

/-- `-h hᵀ` is a polynomial of total degree at most four. -/
theorem wrap_eq_eval4 : (fun p : ℝ × ℝ => eval4 P4 p.1 p.2) = wrapM := by
  funext p
  apply Sym3.ext' <;> simp only [eval4, ev4, P4, wrapM, Z0] <;> ring

/-- **The degree bound of `lemmaL_plane` is needed**: the same statement for total degree at most
four is false. -/
theorem lemmaL_false_deg4 :
    ¬ ∀ (P : Poly4) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ),
      LemmaLHyp (fun p => eval4 P p.1 p.2) n0 n1 n2 μ v0 v1 v2 → LemmaLConc n0 n1 n2 v0 v1 v2 := by
  intro h
  apply degree4_fails
  apply h P4 m0 m1 m2 muW 0 0 1
  rw [wrap_eq_eval4]
  exact degree4_hyp

/-- `-h hᵀ` is not a polynomial of total degree at most three (consequence of `lemmaL_plane`). -/
theorem wrap_not_cubic : ¬ ∃ P : Poly3, ∀ p : ℝ × ℝ, eval P p.1 p.2 = wrapM p := by
  rintro ⟨P, hP⟩
  apply degree4_fails
  apply lemmaL_plane' P m0 m1 m2 muW 0 0 1
  have e : (fun p : ℝ × ℝ => eval P p.1 p.2) = wrapM := funext hP
  rw [e]
  exact degree4_hyp

end EulerDeg4

#print axioms EulerDeg4.lemmaL_plane'
#print axioms EulerDeg4.degree4_hyp
#print axioms EulerDeg4.degree4_fails
#print axioms EulerDeg4.wrap_eq_eval4
#print axioms EulerDeg4.lemmaL_false_deg4
#print axioms EulerDeg4.wrap_not_cubic
