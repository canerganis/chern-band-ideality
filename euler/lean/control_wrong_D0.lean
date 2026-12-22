import Mathlib

/-!
# Lemma L on a line (the local lemma behind Corollary 7.2 of `E_proof.md`)

Let `P(t) = P₀ + t P₁ + t² P₂` be a real symmetric `3 × 3` matrix polynomial of degree at most two
in one real variable. Suppose that for every `t` the bottom eigenvalue `μ(t)` of `P(t)` is simple,
with unit eigenvector `n(t) = (x t, y t, z t)`, that `n(t) → e₃` as `t → +∞` and `n₃(t) → 1`
as `t → -∞`, and that `n₃` is continuous. Then `n(t) ≠ -e₃` for every `t`.

This is the one variable form of Lemma L that Corollary 7.2 (range 1 is empty) uses after the
substitution `t = tan(x/2)`, with the limit direction rotated to `e₃`.

Encoding.
* `Sym3` is a real symmetric `3 × 3` matrix given by its six independent entries,
  `qf M u0 u1 u2 = uᵀ M u`.
* `SimpleBottom M x y z μ` says: `(x, y, z)` is an eigenvector of `M` with eigenvalue `μ`, and
  `uᵀ M u > μ |u|²` for every nonzero `u` orthogonal to `(x, y, z)`. For a symmetric matrix and a
  unit vector this says exactly that `μ` is the least eigenvalue, that it is simple, and that
  `(x, y, z)` spans its eigenspace.

Not formalised here: the rotation that moves the limit direction to `e₃`, the substitution
`t = tan(x/2)`, and the degree and homotopy argument that turns the conclusion into `deg n = 0`.
-/

open Filter Topology

namespace EulerLocal

/-- A real symmetric `3 × 3` matrix, by its six independent entries. -/
structure Sym3 where
  a00 : ℝ
  a01 : ℝ
  a02 : ℝ
  a11 : ℝ
  a12 : ℝ
  a22 : ℝ

/-- The quadratic form `uᵀ M u`. -/
def qf (M : Sym3) (u0 u1 u2 : ℝ) : ℝ :=
  M.a00 * (u0 * u0) + M.a11 * (u1 * u1) + M.a22 * (u2 * u2)
    + 2 * M.a01 * (u0 * u1) + 2 * M.a02 * (u0 * u2) + 2 * M.a12 * (u1 * u2)

/-- `P(t) = P₀ + t P₁ + t² P₂`. -/
def quad (P0 P1 P2 : Sym3) (t : ℝ) : Sym3 where
  a00 := P0.a00 + t * P1.a00 + t ^ 2 * P2.a00
  a01 := P0.a01 + t * P1.a01 + t ^ 2 * P2.a01
  a02 := P0.a02 + t * P1.a02 + t ^ 2 * P2.a02
  a11 := P0.a11 + t * P1.a11 + t ^ 2 * P2.a11
  a12 := P0.a12 + t * P1.a12 + t ^ 2 * P2.a12
  a22 := P0.a22 + t * P1.a22 + t ^ 2 * P2.a22

lemma quad_a02 (P0 P1 P2 : Sym3) (t : ℝ) :
    (quad P0 P1 P2 t).a02 = P0.a02 + t * P1.a02 + t ^ 2 * P2.a02 := rfl

lemma quad_a12 (P0 P1 P2 : Sym3) (t : ℝ) :
    (quad P0 P1 P2 t).a12 = P0.a12 + t * P1.a12 + t ^ 2 * P2.a12 := rfl

lemma quad_a22 (P0 P1 P2 : Sym3) (t : ℝ) :
    (quad P0 P1 P2 t).a22 = P0.a22 + t * P1.a22 + t ^ 2 * P2.a22 := rfl

/-- `(x, y, z)` is an eigenvector of `M` with eigenvalue `μ`. -/
def IsEig (M : Sym3) (x y z μ : ℝ) : Prop :=
  M.a00 * x + M.a01 * y + M.a02 * z = μ * x ∧
  M.a01 * x + M.a11 * y + M.a12 * z = μ * y ∧
  M.a02 * x + M.a12 * y + M.a22 * z = μ * z

/-- `μ` is a simple bottom eigenvalue of `M` with eigenvector `(x, y, z)`. -/
def SimpleBottom (M : Sym3) (x y z μ : ℝ) : Prop :=
  IsEig M x y z μ ∧
  ∀ u0 u1 u2 : ℝ, u0 * x + u1 * y + u2 * z = 0 → ¬ (u0 = 0 ∧ u1 = 0 ∧ u2 = 0) →
    μ * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) < qf M u0 u1 u2

lemma qf_quad (P0 P1 P2 : Sym3) (t u0 u1 u2 : ℝ) :
    qf (quad P0 P1 P2 t) u0 u1 u2
      = qf P0 u0 u1 u2 + t * qf P1 u0 u1 u2 + t ^ 2 * qf P2 u0 u1 u2 := by
  simp only [qf, quad]
  ring

/-- For a unit eigenvector, the Rayleigh quotient is the eigenvalue. -/
lemma qf_eig {M : Sym3} {x y z μ : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h : IsEig M x y z μ) : qf M x y z = μ := by
  obtain ⟨e0, e1, e2⟩ := h
  simp only [qf]
  linear_combination x * e0 + y * e1 + z * e2 + μ * hn

/-- The gap on the orthogonal complement gives `uᵀ M u ≥ μ |u|²` for every `u`. -/
lemma bottom_all {M : Sym3} {x y z μ : ℝ} (hn : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (h : SimpleBottom M x y z μ) (u0 u1 u2 : ℝ) :
    μ * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ qf M u0 u1 u2 := by
  obtain ⟨⟨e0, e1, e2⟩, hgap⟩ := h
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = u0 * x + u1 * y + u2 * z := ⟨_, rfl⟩
  have key : qf M u0 u1 u2 - μ * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
      = qf M (u0 - α * x) (u1 - α * y) (u2 - α * z)
        - μ * ((u0 - α * x) ^ 2 + (u1 - α * y) ^ 2 + (u2 - α * z) ^ 2) := by
    simp only [qf]
    linear_combination (2 * α * u0 - α ^ 2 * x) * e0 + (2 * α * u1 - α ^ 2 * y) * e1
      + (2 * α * u2 - α ^ 2 * z) * e2
  have hperp : (u0 - α * x) * x + (u1 - α * y) * y + (u2 - α * z) * z = 0 := by
    linear_combination (-α) * hn - hα
  by_cases hw : (u0 - α * x = 0 ∧ u1 - α * y = 0 ∧ u2 - α * z = 0)
  · obtain ⟨h0, h1, h2⟩ := hw
    have : qf M u0 u1 u2 - μ * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) = 0 := by
      rw [key, h0, h1, h2]
      simp [qf]
    linarith
  · have := hgap _ _ _ hperp hw
    linarith [key]

lemma tendsto_qf {l : Filter ℝ} (M : Sym3) {x y z : ℝ → ℝ} {a b c : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (hz : Tendsto z l (𝓝 c)) :
    Tendsto (fun t => qf M (x t) (y t) (z t)) l (𝓝 (qf M a b c)) := by
  have hA := (hx.mul hx).const_mul M.a00
  have hB := (hy.mul hy).const_mul M.a11
  have hC := (hz.mul hz).const_mul M.a22
  have hD := (hx.mul hy).const_mul (2 * M.a01)
  have hE := (hx.mul hz).const_mul (2 * M.a02)
  have hF := (hy.mul hz).const_mul (2 * M.a12)
  simp only [qf]
  exact ((((hA.add hB).add hC).add hD).add hE).add hF

/-- Step 1 (the leading part): `P₂ - (P₂)₃₃ I` is positive semidefinite. -/
lemma leading (P0 P1 P2 : Sym3) (x y z μ : ℝ → ℝ)
    (hunit : ∀ t, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (quad P0 P1 P2 t) (x t) (y t) (z t) (μ t))
    (hxp : Tendsto x atTop (𝓝 0)) (hyp : Tendsto y atTop (𝓝 0)) (hzp : Tendsto z atTop (𝓝 1))
    (u0 u1 u2 : ℝ) :
    P2.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ qf P2 u0 u1 u2 := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h0 := tendsto_qf P0 hxp hyp hzp
  have h1 := tendsto_qf P1 hxp hyp hzp
  have h2 := tendsto_qf P2 hxp hyp hzp
  have hG : Tendsto (fun t => (t⁻¹ ^ 2 * qf P0 (x t) (y t) (z t) + t⁻¹ * qf P1 (x t) (y t) (z t)
      + qf P2 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) atTop
      (𝓝 (P2.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2))) := by
    have := ((((hinv.pow 2).mul h0).add (hinv.mul h1)).add h2).mul_const
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
    convert this using 2
    simp [qf]
  have hF : Tendsto (fun t : ℝ => t⁻¹ ^ 2 * qf P0 u0 u1 u2 + t⁻¹ * qf P1 u0 u1 u2
      + qf P2 u0 u1 u2) atTop (𝓝 (qf P2 u0 u1 u2)) := by
    have := (((hinv.pow 2).mul_const (qf P0 u0 u1 u2)).add
      (hinv.mul_const (qf P1 u0 u1 u2))).add (tendsto_const_nhds (x := qf P2 u0 u1 u2))
    convert this using 2
    simp
  refine le_of_tendsto_of_tendsto hG hF ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hb := bottom_all (hunit t) (hbot t) u0 u1 u2
  have hμ := qf_eig (hunit t) (hbot t).1
  rw [qf_quad] at hb hμ
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hpos : 0 ≤ t⁻¹ ^ 2 := by positivity
  calc (t⁻¹ ^ 2 * qf P0 (x t) (y t) (z t) + t⁻¹ * qf P1 (x t) (y t) (z t)
          + qf P2 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
        = t⁻¹ ^ 2 * (μ t * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) := by
          rw [← hμ]
          linear_combination (-(u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
            * (qf P1 (x t) (y t) (z t) * t⁻¹ + qf P2 (x t) (y t) (z t) * (t * t⁻¹ + 1))) * htt
      _ ≤ t⁻¹ ^ 2 * (qf P0 u0 u1 u2 + t * qf P1 u0 u1 u2 + t ^ 2 * qf P2 u0 u1 u2) :=
          mul_le_mul_of_nonneg_left hb hpos
      _ = t⁻¹ ^ 2 * qf P0 u0 u1 u2 + t⁻¹ * qf P1 u0 u1 u2 + qf P2 u0 u1 u2 := by
          linear_combination (qf P1 u0 u1 u2 * t⁻¹ + qf P2 u0 u1 u2 * (t * t⁻¹ + 1)) * htt

/-- From positive semidefiniteness of `M - M₃₃ I`: the third column of `M` is off diagonal zero. -/
lemma off_zero (M : Sym3)
    (h : ∀ u0 u1 u2, M.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ qf M u0 u1 u2) :
    M.a02 = 0 ∧ M.a12 = 0 := by
  constructor
  · have hh := h (-M.a02) 0 ((M.a00 - M.a22) ^ 2 + 1)
    simp only [qf] at hh
    have hpos : 0 < 2 * ((M.a00 - M.a22) ^ 2 + 1) - (M.a00 - M.a22) := by
      nlinarith [sq_nonneg (M.a00 - M.a22 - 1 / 4)]
    have h2 : M.a02 ^ 2 * (2 * ((M.a00 - M.a22) ^ 2 + 1) - (M.a00 - M.a22)) ≤ 0 := by
      nlinarith [hh]
    have h3 : M.a02 ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc hpos]
    have h4 : M.a02 ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 h4
  · have hh := h 0 (-M.a12) ((M.a11 - M.a22) ^ 2 + 1)
    simp only [qf] at hh
    have hpos : 0 < 2 * ((M.a11 - M.a22) ^ 2 + 1) - (M.a11 - M.a22) := by
      nlinarith [sq_nonneg (M.a11 - M.a22 - 1 / 4)]
    have h2 : M.a12 ^ 2 * (2 * ((M.a11 - M.a22) ^ 2 + 1) - (M.a11 - M.a22)) ≤ 0 := by
      nlinarith [hh]
    have h3 : M.a12 ^ 2 ≤ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hc hpos]
    have h4 : M.a12 ^ 2 = 0 := le_antisymm h3 (sq_nonneg _)
    exact (pow_eq_zero_iff two_ne_zero).1 h4

/-- A quadratic with nonnegative leading coefficient that is negative at two points is negative
in between. -/
lemma quad_convex {A B C s1 t0 s2 : ℝ} (hA : 0 ≤ A) (h1 : s1 < t0) (h2 : t0 < s2)
    (f1 : A * s1 ^ 2 + B * s1 + C < 0) (f2 : A * s2 ^ 2 + B * s2 + C < 0) :
    A * t0 ^ 2 + B * t0 + C < 0 := by
  have key : (s2 - s1) * (A * t0 ^ 2 + B * t0 + C)
      = (s2 - t0) * (A * s1 ^ 2 + B * s1 + C) + (t0 - s1) * (A * s2 ^ 2 + B * s2 + C)
        - A * (s2 - t0) * (t0 - s1) * (s2 - s1) := by ring
  have hp : 0 ≤ A * (s2 - t0) * (t0 - s1) * (s2 - s1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.2 h2.le)) (sub_nonneg.2 h1.le))
      (sub_nonneg.2 (h1.trans h2).le)
  have a1 : (s2 - t0) * (A * s1 ^ 2 + B * s1 + C) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 h2) f1
  have a2 : (t0 - s1) * (A * s2 ^ 2 + B * s2 + C) < 0 := mul_neg_of_pos_of_neg (sub_pos.2 h1) f2
  have hneg : (s2 - s1) * (A * t0 ^ 2 + B * t0 + C) < 0 := by
    rw [key]
    linarith
  have hs : 0 < s2 - s1 := sub_pos.2 (h1.trans h2)
  by_contra hc
  push Not at hc
  have := mul_nonneg hs.le hc
  linarith

/-- Two unit vectors of the plane orthogonal to the same nonzero vector are equal up to sign. -/
lemma parallel2 {w0 w1 xa ya xb yb : ℝ} (hw : ¬ (w0 = 0 ∧ w1 = 0))
    (ha : w0 * xa + w1 * ya = 0) (hb : w0 * xb + w1 * yb = 0)
    (hna : xa ^ 2 + ya ^ 2 = 1) (hnb : xb ^ 2 + yb ^ 2 = 1) :
    ∃ c : ℝ, xb = c * xa ∧ yb = c * ya ∧ c ^ 2 = 1 := by
  have hc0 : (xa * yb - ya * xb) * w0 = 0 := by linear_combination yb * ha - ya * hb
  have hc1 : (xa * yb - ya * xb) * w1 = 0 := by linear_combination xa * hb - xb * ha
  have hcross : xa * yb - ya * xb = 0 := by
    by_cases h0 : w0 = 0
    · have h1 : w1 ≠ 0 := fun h1 => hw ⟨h0, h1⟩
      exact (mul_eq_zero.1 hc1).resolve_right h1
    · exact (mul_eq_zero.1 hc0).resolve_right h0
  refine ⟨xa * xb + ya * yb, ?_, ?_, ?_⟩
  · linear_combination (-xb) * hna + (-ya) * hcross
  · linear_combination (-yb) * hna + xa * hcross
  · linear_combination (xb ^ 2 + yb ^ 2) * hna + hnb - (xa * yb - ya * xb) * hcross

/-- **Lemma L on a line.** -/
theorem lemmaL_line (P0 P1 P2 : Sym3) (x y z μ : ℝ → ℝ)
    (hz : Continuous z)
    (hunit : ∀ t, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (quad P0 P1 P2 t) (x t) (y t) (z t) (μ t))
    (hxp : Tendsto x atTop (𝓝 0)) (hyp : Tendsto y atTop (𝓝 0))
    (hzp : Tendsto z atTop (𝓝 1)) (hzm : Tendsto z atBot (𝓝 1)) :
    ∀ t, ¬ (x t = 0 ∧ y t = 0 ∧ z t = -1) := by
  rintro t0 ⟨hx0, hy0, hz0⟩
  -- Step 1: the leading part.
  have hlead := leading P0 P1 P2 x y z μ hunit hbot hxp hyp hzp
  obtain ⟨h02, h12⟩ := off_zero P2 hlead
  -- Step 2: the eigen equation at `t0`, where `n = -e₃`.
  obtain ⟨⟨e0, e1, e2⟩, -⟩ := hbot t0
  rw [hx0, hy0, hz0] at e0 e1 e2
  have q02 : (quad P0 P1 P2 t0).a02 = 0 := by linear_combination -e0
  have q12 : (quad P0 P1 P2 t0).a12 = 0 := by linear_combination -e1
  have hμ0 : μ t0 = (quad P0 P1 P2 t0).a22 := by linear_combination e2
  rw [quad_a02, h02] at q02
  rw [quad_a12, h12] at q12
  -- the off diagonal third column is `(t - t0) w` with `w = (P₁₀₂, P₁₁₂)`
  have hp02 : ∀ t, (quad P0 P1 P2 t).a02 = (t - t0) * P1.a02 := by
    intro t
    rw [quad_a02, h02]
    linear_combination q02
  have hp12 : ∀ t, (quad P0 P1 P2 t).a12 = (t - t0) * P1.a12 := by
    intro t
    rw [quad_a12, h12]
    linear_combination q12
  -- `z > 1/2` near both ends
  obtain ⟨Tp, hTp⟩ := eventually_atTop.1
    (hzp.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  obtain ⟨Tm, hTm⟩ := eventually_atBot.1
    (hzm.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)))
  have hT1 : t0 ≤ max Tp (t0 + 1) := le_trans (by linarith) (le_max_right _ _)
  have hzT1 : 1 / 2 < z (max Tp (t0 + 1)) := hTp _ (le_max_left _ _)
  by_cases hw : P1.a02 = 0 ∧ P1.a12 = 0
  · -- Case `w = 0`: `e₃` is an eigenvector of every `P(t)`, so `z t ∈ {-1, 0, 1}`.
    obtain ⟨hw0, hw1⟩ := hw
    have h3 : ∀ t, z t = 0 ∨ z t ^ 2 = 1 := by
      intro t
      by_cases hzt : z t = 0
      · exact Or.inl hzt
      right
      by_contra hne
      obtain ⟨⟨f0, f1, f2⟩, gap⟩ := hbot t
      have r02 : (quad P0 P1 P2 t).a02 = 0 := by rw [hp02, hw0, mul_zero]
      have r12 : (quad P0 P1 P2 t).a12 = 0 := by rw [hp12, hw1, mul_zero]
      have hd : (quad P0 P1 P2 t).a22 = μ t := by
        have hm : ((quad P0 P1 P2 t).a22 - μ t) * z t = 0 := by
          rw [r02, r12] at f2
          linear_combination f2
        exact sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right hzt)
      have hperp : (-z t * x t) * x t + (-z t * y t) * y t + (1 - z t ^ 2) * z t = 0 := by
        linear_combination (-z t) * hunit t
      have hne0 : ¬ (-z t * x t = 0 ∧ -z t * y t = 0 ∧ 1 - z t ^ 2 = 0) := by
        rintro ⟨-, -, h⟩
        exact hne (by linear_combination -h)
      have hg := gap _ _ _ hperp hne0
      have heq : qf (quad P0 P1 P2 t) (-z t * x t) (-z t * y t) (1 - z t ^ 2)
          = μ t * ((-z t * x t) ^ 2 + (-z t * y t) ^ 2 + (1 - z t ^ 2) ^ 2) := by
        simp only [qf]
        linear_combination (z t ^ 2 * x t) * f0 + (z t ^ 2 * y t) * f1
          + (z t ^ 3 - 2 * z t) * f2 + hd
      linarith
    obtain ⟨s, -, hzs⟩ : ∃ s ∈ Set.Icc t0 (max Tp (t0 + 1)), z s = 1 / 2 :=
      intermediate_value_Icc hT1 hz.continuousOn
        (show (1 / 2 : ℝ) ∈ Set.Icc (z t0) (z (max Tp (t0 + 1))) from
          ⟨by rw [hz0]; norm_num, hzT1.le⟩)
    rcases h3 s with h | h <;> rw [hzs] at h <;> norm_num at h
  · -- Case `w ≠ 0`: two zeros of `z` on both sides of `t0` and a convexity contradiction.
    obtain ⟨sp, hsp, hzsp⟩ : ∃ s ∈ Set.Icc t0 (max Tp (t0 + 1)), z s = 0 :=
      intermediate_value_Icc hT1 hz.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (z t0) (z (max Tp (t0 + 1))) from
          ⟨by rw [hz0]; norm_num, by linarith⟩)
    have hT2 : min Tm (t0 - 1) ≤ t0 := le_trans (min_le_right _ _) (by linarith)
    have hzT2 : 1 / 2 < z (min Tm (t0 - 1)) := hTm _ (min_le_left _ _)
    obtain ⟨sm, hsm, hzsm⟩ : ∃ s ∈ Set.Icc (min Tm (t0 - 1)) t0, z s = 0 :=
      intermediate_value_Icc' hT2 hz.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (z t0) (z (min Tm (t0 - 1))) from
          ⟨by rw [hz0]; norm_num, by linarith⟩)
    have hsp0 : t0 < sp := lt_of_le_of_ne hsp.1 (fun h => by
      rw [← h, hz0] at hzsp
      norm_num at hzsp)
    have hsm0 : sm < t0 := lt_of_le_of_ne hsm.2 (fun h => by
      rw [h, hz0] at hzsm
      norm_num at hzsm)
    -- what the eigen equation and the gap say at a zero of `z`
    have point : ∀ s, z s = 0 → s ≠ t0 →
        P1.a02 * x s + P1.a12 * y s = 0 ∧ x s ^ 2 + y s ^ 2 = 1 ∧
        μ s < (quad P0 P1 P2 s).a22 ∧ qf (quad P0 P1 P2 s) (x s) (y s) 0 = μ s := by
      intro s hzs hst
      obtain ⟨⟨f0, f1, f2⟩, gap⟩ := hbot s
      have hn := hunit s
      rw [hzs] at f2 hn
      refine ⟨?_, by linear_combination hn, ?_, ?_⟩
      · rw [hp02, hp12] at f2
        have hm : (s - t0) * (P1.a02 * x s + P1.a12 * y s) = 0 := by linear_combination f2
        exact (mul_eq_zero.1 hm).resolve_left (sub_ne_zero.2 hst)
      · have hg := gap 0 0 1 (by simp [hzs]) (by norm_num)
        simp only [qf] at hg
        linarith
      · have := qf_eig (hunit s) (hbot s).1
        rw [hzs] at this
        exact this
    obtain ⟨wa, hna, hlp, hqa⟩ := point sp hzsp hsp0.ne'
    obtain ⟨wb, hnb, hlm, hqb⟩ := point sm hzsm hsm0.ne
    obtain ⟨c, hxb, hyb, hc2⟩ := parallel2 hw wa wb hna hnb
    -- `f(t) = qf (P t) a - (P t)₃₃` with `a = n(sp)`, a quadratic in `t`
    have hA : 0 ≤ qf P2 (x sp) (y sp) 0 - P2.a22 := by
      have h := hlead (x sp) (y sp) 0
      have h1 : x sp ^ 2 + y sp ^ 2 + 0 ^ 2 = 1 := by linear_combination hna
      rw [h1, mul_one] at h
      linarith
    have hf : ∀ t, (qf P2 (x sp) (y sp) 0 - P2.a22) * t ^ 2
        + (qf P1 (x sp) (y sp) 0 - P1.a22) * t + (qf P0 (x sp) (y sp) 0 - P0.a22)
        = qf (quad P0 P1 P2 t) (x sp) (y sp) 0 - (quad P0 P1 P2 t).a22 := by
      intro t
      rw [qf_quad, quad_a22]
      ring
    have hsame : qf (quad P0 P1 P2 sm) (x sm) (y sm) 0
        = qf (quad P0 P1 P2 sm) (x sp) (y sp) 0 := by
      rw [hxb, hyb]
      simp only [qf]
      linear_combination ((quad P0 P1 P2 sm).a00 * x sp ^ 2 + (quad P0 P1 P2 sm).a11 * y sp ^ 2
        + 2 * (quad P0 P1 P2 sm).a01 * x sp * y sp) * hc2
    have fp : (qf P2 (x sp) (y sp) 0 - P2.a22) * sp ^ 2
        + (qf P1 (x sp) (y sp) 0 - P1.a22) * sp + (qf P0 (x sp) (y sp) 0 - P0.a22) < 0 := by
      rw [hf]
      linarith
    have fm : (qf P2 (x sp) (y sp) 0 - P2.a22) * sm ^ 2
        + (qf P1 (x sp) (y sp) 0 - P1.a22) * sm + (qf P0 (x sp) (y sp) 0 - P0.a22) < 0 := by
      rw [hf]
      linarith
    have f0 : 0 ≤ (qf P2 (x sp) (y sp) 0 - P2.a22) * t0 ^ 2
        + (qf P1 (x sp) (y sp) 0 - P1.a22) * t0 + (qf P0 (x sp) (y sp) 0 - P0.a22) := by
      rw [hf]
      have hb := bottom_all (hunit t0) (hbot t0) (x sp) (y sp) 0
      have h1 : x sp ^ 2 + y sp ^ 2 + 0 ^ 2 = 1 := by linear_combination hna
      rw [h1, mul_one] at hb
      linarith
    have := quad_convex hA hsm0 hsp0 fm fp
    linarith

/-- `diag(1, 2, 0)`, constant in `t`. -/
def D0 : Sym3 := ⟨1, 0, 0, 2, 0, 3⟩

/-- The zero matrix. -/
def Z0 : Sym3 := ⟨0, 0, 0, 0, 0, 0⟩

/-- `e₃` is a simple bottom eigenvector of the constant `P = diag(1, 2, 0)`, eigenvalue `0`. -/
lemma bottom_D0 (t : ℝ) : SimpleBottom (quad D0 Z0 Z0 t) 0 0 1 0 := by
  refine ⟨⟨by simp [quad, D0, Z0], by simp [quad, D0, Z0], by simp [quad, D0, Z0]⟩, ?_⟩
  intro u0 u1 u2 h hne
  have hu2 : u2 = 0 := by linarith
  subst hu2
  have h01 : u0 ≠ 0 ∨ u1 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne ⟨hc.1, hc.2, rfl⟩
  simp only [qf, quad, D0, Z0]
  rcases h01 with h0 | h1
  · nlinarith [mul_self_pos.2 h0, mul_self_nonneg u1]
  · nlinarith [mul_self_pos.2 h1, mul_self_nonneg u0]

/-- Non vacuity: all hypotheses of `lemmaL_line` hold at once for `P = diag(1, 2, 0)`, `n = e₃`. -/
example : ∀ t : ℝ, ¬ ((fun _ : ℝ => (0 : ℝ)) t = 0 ∧ (fun _ : ℝ => (0 : ℝ)) t = 0 ∧
    (fun _ : ℝ => (1 : ℝ)) t = -1) :=
  lemmaL_line D0 Z0 Z0 (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) continuous_const
    (fun _ => by norm_num) bottom_D0 tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds

end EulerLocal

#print axioms EulerLocal.lemmaL_line
