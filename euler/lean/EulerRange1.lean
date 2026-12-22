import Qgeo.EulerLemmaL

/-!
# Range one in `x`: the bottom eigenvector omits the antipode of `n(π)`

This file continues `EulerLemmaL.lean` (built on the Colab VM as module `Qgeo.EulerLemmaL`).

1. `lemmaL_line_gen`: Lemma L on a line with an arbitrary unit limit direction `v` (the rotation step
   of Corollary 7.2 in `E_proof.md`, done with a Householder reflection that sends `v` to `e₃`).
2. `range1_antipode`: if `H(x) = A + cos x · B + sin x · C` is real symmetric `3 × 3` with a simple
   bottom eigenvalue for every `x`, and `n` is a continuous unit bottom eigenvector with
   `n(-π) = n(π)`, then `n(x) ≠ -n(π)` for every `x ∈ (-π, π]` (the substitution `t = tan(x/2)`).
3. `range1_antipode_all`: the same for every real `x` when `n` is `2π` periodic.

This is Corollary 7.2 at fixed `k_y` up to its last step. Not formalised: the homotopy from `n` to
`(x, y) ↦ n(π, y)` and the conclusion `deg n = 0` (Mathlib has no degree of maps `T² → S²`).
-/

open Filter Topology Real

namespace EulerLocal

/-! ### Orthogonal `3 × 3` matrices -/

/-- A real `3 × 3` matrix by its nine entries. -/
structure Mat3 where
  q00 : ℝ
  q01 : ℝ
  q02 : ℝ
  q10 : ℝ
  q11 : ℝ
  q12 : ℝ
  q20 : ℝ
  q21 : ℝ
  q22 : ℝ

/-- `Q a`, component 0. -/
def ap0 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q00 * a + Q.q01 * b + Q.q02 * c
/-- `Q a`, component 1. -/
def ap1 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q10 * a + Q.q11 * b + Q.q12 * c
/-- `Q a`, component 2. -/
def ap2 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q20 * a + Q.q21 * b + Q.q22 * c
/-- `Qᵀ a`, component 0. -/
def tp0 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q00 * a + Q.q10 * b + Q.q20 * c
/-- `Qᵀ a`, component 1. -/
def tp1 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q01 * a + Q.q11 * b + Q.q21 * c
/-- `Qᵀ a`, component 2. -/
def tp2 (Q : Mat3) (a b c : ℝ) : ℝ := Q.q02 * a + Q.q12 * b + Q.q22 * c

/-- `Qᵀ Q = I` and `Q Qᵀ = I`, stated on vectors. -/
def Orth (Q : Mat3) : Prop :=
  (∀ a b c : ℝ, tp0 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c) = a ∧
    tp1 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c) = b ∧
    tp2 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c) = c) ∧
  (∀ a b c : ℝ, ap0 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c) = a ∧
    ap1 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c) = b ∧
    ap2 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c) = c)

lemma norm_ap {Q : Mat3} (hQ : Orth Q) (a b c : ℝ) :
    ap0 Q a b c ^ 2 + ap1 Q a b c ^ 2 + ap2 Q a b c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := hQ.1 a b c
  have key : ap0 Q a b c ^ 2 + ap1 Q a b c ^ 2 + ap2 Q a b c ^ 2
      = a * tp0 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c)
        + b * tp1 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c)
        + c * tp2 Q (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c) := by
    simp only [ap0, ap1, ap2, tp0, tp1, tp2]
    ring
  rw [key, h0, h1, h2]
  ring

lemma norm_tp {Q : Mat3} (hQ : Orth Q) (a b c : ℝ) :
    tp0 Q a b c ^ 2 + tp1 Q a b c ^ 2 + tp2 Q a b c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := hQ.2 a b c
  have key : tp0 Q a b c ^ 2 + tp1 Q a b c ^ 2 + tp2 Q a b c ^ 2
      = a * ap0 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c)
        + b * ap1 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c)
        + c * ap2 Q (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c) := by
    simp only [ap0, ap1, ap2, tp0, tp1, tp2]
    ring
  rw [key, h0, h1, h2]
  ring

/-- A Householder reflection (or the identity) sends a unit vector `v` to `e₃`. -/
lemma exists_orth (v0 v1 v2 : ℝ) (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1) :
    ∃ Q : Mat3, Orth Q ∧ ap0 Q v0 v1 v2 = 0 ∧ ap1 Q v0 v1 v2 = 0 ∧ ap2 Q v0 v1 v2 = 1 := by
  by_cases h1 : v2 = 1
  · rw [h1] at hv
    have s0 : v0 ^ 2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    have s1 : v1 ^ 2 = 0 := by nlinarith [sq_nonneg v0, sq_nonneg v1]
    have e0 : v0 = 0 := (pow_eq_zero_iff two_ne_zero).1 s0
    have e1 : v1 = 0 := (pow_eq_zero_iff two_ne_zero).1 s1
    refine ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, ⟨fun a b c => ?_, fun a b c => ?_⟩, ?_, ?_, ?_⟩ <;>
      simp [ap0, ap1, ap2, tp0, tp1, tp2, e0, e1, h1]
  · have hne : 1 - v2 ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    obtain ⟨k, hk⟩ : ∃ k : ℝ, k * (1 - v2) = 1 := ⟨(1 - v2)⁻¹, inv_mul_cancel₀ hne⟩
    refine ⟨⟨1 - k * v0 * v0, -(k * v0 * v1), -(k * v0 * (v2 - 1)),
             -(k * v1 * v0), 1 - k * v1 * v1, -(k * v1 * (v2 - 1)),
             -(k * (v2 - 1) * v0), -(k * (v2 - 1) * v1), 1 - k * (v2 - 1) * (v2 - 1)⟩,
      ⟨fun a b c => ⟨?_, ?_, ?_⟩, fun a b c => ⟨?_, ?_, ?_⟩⟩, ?_, ?_, ?_⟩
    all_goals simp only [ap0, ap1, ap2, tp0, tp1, tp2]
    · linear_combination (k * k * v0 * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * v0 * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (k * k * v1 * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * v1 * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (k * k * (v2 - 1) * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * (v2 - 1) * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (k * k * v0 * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * v0 * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (k * k * v1 * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * v1 * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (k * k * (v2 - 1) * (v0 * a + v1 * b + (v2 - 1) * c)) * hv
        + (2 * k * (v2 - 1) * (v0 * a + v1 * b + (v2 - 1) * c)) * hk
    · linear_combination (-v0) * hk + (-k * v0) * hv
    · linear_combination (-v1) * hk + (-k * v1) * hv
    · linear_combination (-(v2 - 1)) * hk + (-k * (v2 - 1)) * hv

/-! ### Conjugation `Q M Qᵀ` -/

/-- `M a`, component 0. -/
def Mv0 (M : Sym3) (a b c : ℝ) : ℝ := M.a00 * a + M.a01 * b + M.a02 * c
/-- `M a`, component 1. -/
def Mv1 (M : Sym3) (a b c : ℝ) : ℝ := M.a01 * a + M.a11 * b + M.a12 * c
/-- `M a`, component 2. -/
def Mv2 (M : Sym3) (a b c : ℝ) : ℝ := M.a02 * a + M.a12 * b + M.a22 * c

/-- The bilinear form `aᵀ M d`. -/
def bil (M : Sym3) (a b c d e f : ℝ) : ℝ := a * Mv0 M d e f + b * Mv1 M d e f + c * Mv2 M d e f

/-- `Q M Qᵀ`: entry `(i, j)` is `(row i of Q)ᵀ M (row j of Q)`. -/
def conjQ (Q : Mat3) (M : Sym3) : Sym3 :=
  ⟨bil M Q.q00 Q.q01 Q.q02 Q.q00 Q.q01 Q.q02, bil M Q.q00 Q.q01 Q.q02 Q.q10 Q.q11 Q.q12,
   bil M Q.q00 Q.q01 Q.q02 Q.q20 Q.q21 Q.q22, bil M Q.q10 Q.q11 Q.q12 Q.q10 Q.q11 Q.q12,
   bil M Q.q10 Q.q11 Q.q12 Q.q20 Q.q21 Q.q22, bil M Q.q20 Q.q21 Q.q22 Q.q20 Q.q21 Q.q22⟩

lemma Sym3.ext' {M N : Sym3} (h00 : M.a00 = N.a00) (h01 : M.a01 = N.a01) (h02 : M.a02 = N.a02)
    (h11 : M.a11 = N.a11) (h12 : M.a12 = N.a12) (h22 : M.a22 = N.a22) : M = N := by
  cases M
  cases N
  simp only [Sym3.mk.injEq]
  exact ⟨h00, h01, h02, h11, h12, h22⟩

lemma quad_conj (Q : Mat3) (P0 P1 P2 : Sym3) (t : ℝ) :
    conjQ Q (quad P0 P1 P2 t) = quad (conjQ Q P0) (conjQ Q P1) (conjQ Q P2) t := by
  apply Sym3.ext' <;> simp only [conjQ, quad, bil, Mv0, Mv1, Mv2] <;> ring

lemma qf_conj (Q : Mat3) (M : Sym3) (a b c : ℝ) :
    qf (conjQ Q M) a b c = qf M (tp0 Q a b c) (tp1 Q a b c) (tp2 Q a b c) := by
  simp only [qf, conjQ, bil, Mv0, Mv1, Mv2, tp0, tp1, tp2]
  ring

lemma conj_mul (Q : Mat3) (M : Sym3) (w0 w1 w2 : ℝ) :
    (conjQ Q M).a00 * w0 + (conjQ Q M).a01 * w1 + (conjQ Q M).a02 * w2
      = ap0 Q (Mv0 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv1 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv2 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2)) ∧
    (conjQ Q M).a01 * w0 + (conjQ Q M).a11 * w1 + (conjQ Q M).a12 * w2
      = ap1 Q (Mv0 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv1 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv2 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2)) ∧
    (conjQ Q M).a02 * w0 + (conjQ Q M).a12 * w1 + (conjQ Q M).a22 * w2
      = ap2 Q (Mv0 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv1 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2))
          (Mv2 M (tp0 Q w0 w1 w2) (tp1 Q w0 w1 w2) (tp2 Q w0 w1 w2)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [conjQ, bil, Mv0, Mv1, Mv2, ap0, ap1, ap2, tp0, tp1, tp2] <;> ring

/-- Conjugating by an orthogonal matrix keeps a simple bottom eigenpair. -/
lemma simpleBottom_conj {Q : Mat3} (hQ : Orth Q) {M : Sym3} {a b c μ : ℝ}
    (h : SimpleBottom M a b c μ) :
    SimpleBottom (conjQ Q M) (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c) μ := by
  obtain ⟨⟨e0, e1, e2⟩, gap⟩ := h
  obtain ⟨t0, t1, t2⟩ := hQ.1 a b c
  obtain ⟨k0, k1, k2⟩ := conj_mul Q M (ap0 Q a b c) (ap1 Q a b c) (ap2 Q a b c)
  rw [t0, t1, t2] at k0 k1 k2
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [k0]
    simp only [ap0, Mv0, Mv1, Mv2]
    linear_combination Q.q00 * e0 + Q.q01 * e1 + Q.q02 * e2
  · rw [k1]
    simp only [ap1, Mv0, Mv1, Mv2]
    linear_combination Q.q10 * e0 + Q.q11 * e1 + Q.q12 * e2
  · rw [k2]
    simp only [ap2, Mv0, Mv1, Mv2]
    linear_combination Q.q20 * e0 + Q.q21 * e1 + Q.q22 * e2
  · intro u0 u1 u2 hperp hne
    have hperp' : tp0 Q u0 u1 u2 * a + tp1 Q u0 u1 u2 * b + tp2 Q u0 u1 u2 * c = 0 := by
      have hid : tp0 Q u0 u1 u2 * a + tp1 Q u0 u1 u2 * b + tp2 Q u0 u1 u2 * c
          = u0 * ap0 Q a b c + u1 * ap1 Q a b c + u2 * ap2 Q a b c := by
        simp only [tp0, tp1, tp2, ap0, ap1, ap2]
        ring
      rw [hid]
      exact hperp
    have hne' : ¬ (tp0 Q u0 u1 u2 = 0 ∧ tp1 Q u0 u1 u2 = 0 ∧ tp2 Q u0 u1 u2 = 0) := by
      rintro ⟨h0, h1, h2⟩
      obtain ⟨s0, s1, s2⟩ := hQ.2 u0 u1 u2
      rw [h0, h1, h2] at s0 s1 s2
      simp only [ap0, ap1, ap2] at s0 s1 s2
      exact hne ⟨by linarith, by linarith, by linarith⟩
    have hg := gap _ _ _ hperp' hne'
    rw [qf_conj, ← norm_tp hQ u0 u1 u2]
    exact hg

lemma tendsto_ap {l : Filter ℝ} (Q : Mat3) {f g h : ℝ → ℝ} {a b c : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hh : Tendsto h l (𝓝 c)) :
    Tendsto (fun t => ap0 Q (f t) (g t) (h t)) l (𝓝 (ap0 Q a b c)) ∧
    Tendsto (fun t => ap1 Q (f t) (g t) (h t)) l (𝓝 (ap1 Q a b c)) ∧
    Tendsto (fun t => ap2 Q (f t) (g t) (h t)) l (𝓝 (ap2 Q a b c)) := by
  simp only [ap0, ap1, ap2]
  exact ⟨((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _),
    ((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _),
    ((hf.const_mul _).add (hg.const_mul _)).add (hh.const_mul _)⟩

/-! ### Lemma L on a line, any limit direction -/

/-- **Lemma L on a line**, limit direction an arbitrary unit vector `v`. -/
theorem lemmaL_line_gen (P0 P1 P2 : Sym3) (n0 n1 n2 μ : ℝ → ℝ) (v0 v1 v2 : ℝ)
    (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hunit : ∀ t, n0 t ^ 2 + n1 t ^ 2 + n2 t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (quad P0 P1 P2 t) (n0 t) (n1 t) (n2 t) (μ t))
    (h0p : Tendsto n0 atTop (𝓝 v0)) (h1p : Tendsto n1 atTop (𝓝 v1))
    (h2p : Tendsto n2 atTop (𝓝 v2))
    (h0m : Tendsto n0 atBot (𝓝 v0)) (h1m : Tendsto n1 atBot (𝓝 v1))
    (h2m : Tendsto n2 atBot (𝓝 v2)) :
    ∀ t, ¬ (n0 t = -v0 ∧ n1 t = -v1 ∧ n2 t = -v2) := by
  obtain ⟨Q, hQ, hq0, hq1, hq2⟩ := exists_orth v0 v1 v2 hv
  have hz : Continuous (fun t => ap2 Q (n0 t) (n1 t) (n2 t)) := by
    simp only [ap2]
    exact ((continuous_const.mul hc0).add (continuous_const.mul hc1)).add
      (continuous_const.mul hc2)
  have hun : ∀ t, ap0 Q (n0 t) (n1 t) (n2 t) ^ 2 + ap1 Q (n0 t) (n1 t) (n2 t) ^ 2
      + ap2 Q (n0 t) (n1 t) (n2 t) ^ 2 = 1 := by
    intro t
    rw [norm_ap hQ]
    exact hunit t
  have hb : ∀ t, SimpleBottom (quad (conjQ Q P0) (conjQ Q P1) (conjQ Q P2) t)
      (ap0 Q (n0 t) (n1 t) (n2 t)) (ap1 Q (n0 t) (n1 t) (n2 t)) (ap2 Q (n0 t) (n1 t) (n2 t))
      (μ t) := by
    intro t
    rw [← quad_conj]
    exact simpleBottom_conj hQ (hbot t)
  obtain ⟨p0, p1, p2⟩ := tendsto_ap Q h0p h1p h2p
  obtain ⟨-, -, m2⟩ := tendsto_ap Q h0m h1m h2m
  rw [hq0] at p0
  rw [hq1] at p1
  rw [hq2] at p2 m2
  have key := lemmaL_line (conjQ Q P0) (conjQ Q P1) (conjQ Q P2)
    (fun t => ap0 Q (n0 t) (n1 t) (n2 t)) (fun t => ap1 Q (n0 t) (n1 t) (n2 t))
    (fun t => ap2 Q (n0 t) (n1 t) (n2 t)) μ hz hun hb p0 p1 p2 m2
  rintro t ⟨e0, e1, e2⟩
  apply key t
  simp only [ap0, ap1, ap2] at hq0 hq1 hq2 ⊢
  rw [e0, e1, e2]
  exact ⟨by linear_combination -hq0, by linear_combination -hq1, by linear_combination -hq2⟩

/-! ### Range one in `x`: the substitution `t = tan(x/2)` -/

/-- `H(x) = A + cos x · B + sin x · C`. -/
noncomputable def trig (A B C : Sym3) (x : ℝ) : Sym3 where
  a00 := A.a00 + Real.cos x * B.a00 + Real.sin x * C.a00
  a01 := A.a01 + Real.cos x * B.a01 + Real.sin x * C.a01
  a02 := A.a02 + Real.cos x * B.a02 + Real.sin x * C.a02
  a11 := A.a11 + Real.cos x * B.a11 + Real.sin x * C.a11
  a12 := A.a12 + Real.cos x * B.a12 + Real.sin x * C.a12
  a22 := A.a22 + Real.cos x * B.a22 + Real.sin x * C.a22

/-- `A + B`. -/
def sP0 (A B : Sym3) : Sym3 :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02, A.a11 + B.a11, A.a12 + B.a12, A.a22 + B.a22⟩
/-- `2 C`. -/
def sP1 (C : Sym3) : Sym3 :=
  ⟨2 * C.a00, 2 * C.a01, 2 * C.a02, 2 * C.a11, 2 * C.a12, 2 * C.a22⟩
/-- `A - B`. -/
def sP2 (A B : Sym3) : Sym3 :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a02 - B.a02, A.a11 - B.a11, A.a12 - B.a12, A.a22 - B.a22⟩

lemma arctan_ids (t : ℝ) :
    (1 + t ^ 2) * Real.cos (2 * Real.arctan t) = 1 - t ^ 2 ∧
    (1 + t ^ 2) * Real.sin (2 * Real.arctan t) = 2 * t := by
  have hc : Real.cos (Real.arctan t) ≠ 0 := (Real.cos_arctan_pos t).ne'
  have hs : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have h := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc] at h
    exact h
  have hp := Real.sin_sq_add_cos_sq (Real.arctan t)
  rw [hs] at hp
  have h1 : (1 + t ^ 2) * Real.cos (Real.arctan t) ^ 2 = 1 := by linear_combination hp
  rw [Real.cos_two_mul, Real.sin_two_mul]
  constructor
  · linear_combination 2 * h1
  · linear_combination 2 * t * h1 + 2 * (1 + t ^ 2) * Real.cos (Real.arctan t) * hs

/-- Multiplying a matrix by `s > 0` keeps the eigenvector and scales the eigenvalue. -/
lemma simpleBottom_scale {M N : Sym3} {x y z μ s : ℝ} (h : SimpleBottom M x y z μ) (hs : 0 < s)
    (h00 : N.a00 = s * M.a00) (h01 : N.a01 = s * M.a01) (h02 : N.a02 = s * M.a02)
    (h11 : N.a11 = s * M.a11) (h12 : N.a12 = s * M.a12) (h22 : N.a22 = s * M.a22) :
    SimpleBottom N x y z (s * μ) := by
  obtain ⟨⟨e0, e1, e2⟩, gap⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h00, h01, h02]
    linear_combination s * e0
  · rw [h01, h11, h12]
    linear_combination s * e1
  · rw [h02, h12, h22]
    linear_combination s * e2
  · intro u0 u1 u2 hp hne
    have hg := gap u0 u1 u2 hp hne
    have hq : qf N u0 u1 u2 = s * qf M u0 u1 u2 := by
      simp only [qf]
      rw [h00, h01, h02, h11, h12, h22]
      ring
    rw [hq]
    have := mul_lt_mul_of_pos_left hg hs
    linarith

lemma bottom_quad_of_trig (A B C : Sym3) (t : ℝ) {x y z μ : ℝ}
    (h : SimpleBottom (trig A B C (2 * Real.arctan t)) x y z μ) :
    SimpleBottom (quad (sP0 A B) (sP1 C) (sP2 A B) t) x y z ((1 + t ^ 2) * μ) := by
  obtain ⟨hcs, hsn⟩ := arctan_ids t
  refine simpleBottom_scale h (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [quad, trig, sP0, sP1, sP2]
  · linear_combination (-B.a00) * hcs + (-C.a00) * hsn
  · linear_combination (-B.a01) * hcs + (-C.a01) * hsn
  · linear_combination (-B.a02) * hcs + (-C.a02) * hsn
  · linear_combination (-B.a11) * hcs + (-C.a11) * hsn
  · linear_combination (-B.a12) * hcs + (-C.a12) * hsn
  · linear_combination (-B.a22) * hcs + (-C.a22) * hsn

lemma tendsto_two_arctan_atTop : Tendsto (fun t => 2 * Real.arctan t) atTop (𝓝 π) := by
  have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul 2
  convert h using 2
  ring

lemma tendsto_two_arctan_atBot : Tendsto (fun t => 2 * Real.arctan t) atBot (𝓝 (-π)) := by
  have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul 2
  convert h using 2
  ring

/-- **Range one in `x`.** The bottom eigenvector of `A + cos x · B + sin x · C` never reaches
`-n(π)` on `(-π, π]`. -/
theorem range1_antipode (A B C : Sym3) (n0 n1 n2 μ : ℝ → ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hper0 : n0 (-π) = n0 π) (hper1 : n1 (-π) = n1 π) (hper2 : n2 (-π) = n2 π)
    (hunit : ∀ x, n0 x ^ 2 + n1 x ^ 2 + n2 x ^ 2 = 1)
    (hbot : ∀ x, SimpleBottom (trig A B C x) (n0 x) (n1 x) (n2 x) (μ x)) :
    ∀ x ∈ Set.Ioc (-π) π, ¬ (n0 x = -n0 π ∧ n1 x = -n1 π ∧ n2 x = -n2 π) := by
  have hat := tendsto_two_arctan_atTop
  have hab := tendsto_two_arctan_atBot
  have hcont : Continuous (fun t : ℝ => 2 * Real.arctan t) :=
    continuous_const.mul Real.continuous_arctan
  have m0 := (hc0.tendsto (-π)).comp hab
  have m1 := (hc1.tendsto (-π)).comp hab
  have m2 := (hc2.tendsto (-π)).comp hab
  rw [hper0] at m0
  rw [hper1] at m1
  rw [hper2] at m2
  have key := lemmaL_line_gen (sP0 A B) (sP1 C) (sP2 A B)
    (fun t => n0 (2 * Real.arctan t)) (fun t => n1 (2 * Real.arctan t))
    (fun t => n2 (2 * Real.arctan t)) (fun t => (1 + t ^ 2) * μ (2 * Real.arctan t))
    (n0 π) (n1 π) (n2 π) (hunit π)
    (hc0.comp hcont) (hc1.comp hcont) (hc2.comp hcont)
    (fun t => hunit _) (fun t => bottom_quad_of_trig A B C t (hbot _))
    ((hc0.tendsto π).comp hat) ((hc1.tendsto π).comp hat) ((hc2.tendsto π).comp hat)
    m0 m1 m2
  rintro x ⟨hx1, hx2⟩ ⟨e0, e1, e2⟩
  rcases eq_or_lt_of_le hx2 with h | h
  · subst h
    have := hunit π
    have a0 : n0 π = 0 := by linarith
    have a1 : n1 π = 0 := by linarith
    have a2 : n2 π = 0 := by linarith
    rw [a0, a1, a2] at this
    norm_num at this
  · have h2 : 2 * Real.arctan (Real.tan (x / 2)) = x := by
      rw [Real.arctan_tan (by linarith) (by linarith)]
      ring
    apply key (Real.tan (x / 2))
    simp only [h2]
    exact ⟨e0, e1, e2⟩

/-- **Range one in `x`, all `x`**, for a `2π` periodic eigenvector field. -/
theorem range1_antipode_all (A B C : Sym3) (n0 n1 n2 μ : ℝ → ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hp0 : Function.Periodic n0 (2 * π)) (hp1 : Function.Periodic n1 (2 * π))
    (hp2 : Function.Periodic n2 (2 * π))
    (hunit : ∀ x, n0 x ^ 2 + n1 x ^ 2 + n2 x ^ 2 = 1)
    (hbot : ∀ x, SimpleBottom (trig A B C x) (n0 x) (n1 x) (n2 x) (μ x)) :
    ∀ x, ¬ (n0 x = -n0 π ∧ n1 x = -n1 π ∧ n2 x = -n2 π) := by
  have per : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → f (-π) = f π := by
    intro f hf
    have h := hf (-π)
    rw [show -π + 2 * π = π by ring] at h
    exact h.symm
  have base := range1_antipode A B C n0 n1 n2 μ hc0 hc1 hc2 (per n0 hp0) (per n1 hp1)
    (per n2 hp2) hunit hbot
  intro x
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos (-π) x
  have hred : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) →
      f (toIocMod Real.two_pi_pos (-π) x) = f x := by
    intro f hf
    rw [toIocMod]
    exact hf.sub_zsmul_eq _
  rw [← hred n0 hp0, ← hred n1 hp1, ← hred n2 hp2]
  refine base _ ⟨hmem.1, ?_⟩
  have := hmem.2
  linarith

end EulerLocal

#print axioms EulerLocal.lemmaL_line_gen
#print axioms EulerLocal.range1_antipode
#print axioms EulerLocal.range1_antipode_all
