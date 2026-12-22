import Qgeo.EulerRange1

/-!
# Lemma L in the plane, degree at most three (Lemma L and Corollary 7.1 of `E_proof.md`)

`lemmaL_plane`: let `P(X, Y)` be a real symmetric `3 × 3` matrix polynomial of total degree at most
three whose smallest eigenvalue is simple at every point, and let `n` be a continuous unit bottom
eigenvector field with `n → v` at infinity (along the cocompact filter of `ℝ²`). Then `n` never takes
the value `-v`. Degree at most two is the special case `c6 = c7 = c8 = c9 = 0` (Lemma L); degree three
is Corollary 7.1.

Route: restrict to the horizontal line through the point. On a line, a cubic `P(t)` with the
eigenvector tending to `v` at both ends has a cubic part that is a multiple of the identity (the
leading terms at `+∞` and at `-∞` give `P₃ - (P₃)₃₃ I ⪰ 0` and `⪯ 0` after rotating `v` to `e₃`);
subtracting `t³ (P₃)₃₃ I` leaves a quadratic with the same eigenvectors, and `lemmaL_line` applies.

Not formalised: that `-v ∉ n(ℝ²)` makes the extension of `n` to `S²` have degree 0.
-/

open Filter Topology Real

namespace EulerLocal

/-! ### Cubic matrix polynomials on a line -/

/-- `P(t) = P₀ + t P₁ + t² P₂ + t³ P₃`. -/
def cub (P0 P1 P2 P3 : Sym3) (t : ℝ) : Sym3 where
  a00 := P0.a00 + t * P1.a00 + t ^ 2 * P2.a00 + t ^ 3 * P3.a00
  a01 := P0.a01 + t * P1.a01 + t ^ 2 * P2.a01 + t ^ 3 * P3.a01
  a02 := P0.a02 + t * P1.a02 + t ^ 2 * P2.a02 + t ^ 3 * P3.a02
  a11 := P0.a11 + t * P1.a11 + t ^ 2 * P2.a11 + t ^ 3 * P3.a11
  a12 := P0.a12 + t * P1.a12 + t ^ 2 * P2.a12 + t ^ 3 * P3.a12
  a22 := P0.a22 + t * P1.a22 + t ^ 2 * P2.a22 + t ^ 3 * P3.a22

lemma qf_cub (P0 P1 P2 P3 : Sym3) (t u0 u1 u2 : ℝ) :
    qf (cub P0 P1 P2 P3 t) u0 u1 u2 = qf P0 u0 u1 u2 + t * qf P1 u0 u1 u2
      + t ^ 2 * qf P2 u0 u1 u2 + t ^ 3 * qf P3 u0 u1 u2 := by
  simp only [qf, cub]
  ring

/-- Leading term at `+∞`: `P₃ - (P₃)₃₃ I ⪰ 0`. -/
lemma leading3_top (P0 P1 P2 P3 : Sym3) (x y z μ : ℝ → ℝ)
    (hunit : ∀ t, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (cub P0 P1 P2 P3 t) (x t) (y t) (z t) (μ t))
    (hx : Tendsto x atTop (𝓝 0)) (hy : Tendsto y atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 1))
    (u0 u1 u2 : ℝ) :
    P3.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) ≤ qf P3 u0 u1 u2 := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h0 := tendsto_qf P0 hx hy hz
  have h1 := tendsto_qf P1 hx hy hz
  have h2 := tendsto_qf P2 hx hy hz
  have h3 := tendsto_qf P3 hx hy hz
  have hG : Tendsto (fun t => (t⁻¹ ^ 3 * qf P0 (x t) (y t) (z t) + t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
      + t⁻¹ * qf P2 (x t) (y t) (z t) + qf P3 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) atTop
      (𝓝 (P3.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2))) := by
    have := (((((hinv.pow 3).mul h0).add ((hinv.pow 2).mul h1)).add (hinv.mul h2)).add h3).mul_const
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
    convert this using 2
    simp [qf]
  have hF : Tendsto (fun t : ℝ => t⁻¹ ^ 3 * qf P0 u0 u1 u2 + t⁻¹ ^ 2 * qf P1 u0 u1 u2
      + t⁻¹ * qf P2 u0 u1 u2 + qf P3 u0 u1 u2) atTop (𝓝 (qf P3 u0 u1 u2)) := by
    have := ((((hinv.pow 3).mul_const (qf P0 u0 u1 u2)).add
      ((hinv.pow 2).mul_const (qf P1 u0 u1 u2))).add (hinv.mul_const (qf P2 u0 u1 u2))).add
      (tendsto_const_nhds (x := qf P3 u0 u1 u2))
    convert this using 2
    simp
  refine le_of_tendsto_of_tendsto hG hF ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hb := bottom_all (hunit t) (hbot t) u0 u1 u2
  have hμ := qf_eig (hunit t) (hbot t).1
  rw [qf_cub] at hb hμ
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have hpos : 0 ≤ t⁻¹ ^ 3 := by positivity
  calc (t⁻¹ ^ 3 * qf P0 (x t) (y t) (z t) + t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
          + t⁻¹ * qf P2 (x t) (y t) (z t) + qf P3 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
        = t⁻¹ ^ 3 * (μ t * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) := by
          rw [← hμ]
          linear_combination (-(u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
            + t⁻¹ * qf P2 (x t) (y t) (z t) * (t * t⁻¹ + 1)
            + qf P3 (x t) (y t) (z t) * (t ^ 2 * t⁻¹ ^ 2 + t * t⁻¹ + 1))) * htt
      _ ≤ t⁻¹ ^ 3 * (qf P0 u0 u1 u2 + t * qf P1 u0 u1 u2 + t ^ 2 * qf P2 u0 u1 u2
            + t ^ 3 * qf P3 u0 u1 u2) := mul_le_mul_of_nonneg_left hb hpos
      _ = t⁻¹ ^ 3 * qf P0 u0 u1 u2 + t⁻¹ ^ 2 * qf P1 u0 u1 u2 + t⁻¹ * qf P2 u0 u1 u2
            + qf P3 u0 u1 u2 := by
          linear_combination (qf P1 u0 u1 u2 * t⁻¹ ^ 2 + qf P2 u0 u1 u2 * t⁻¹ * (t * t⁻¹ + 1)
            + qf P3 u0 u1 u2 * (t ^ 2 * t⁻¹ ^ 2 + t * t⁻¹ + 1)) * htt

/-- Leading term at `-∞`: `P₃ - (P₃)₃₃ I ⪯ 0` (the cube of `t` is negative there). -/
lemma leading3_bot (P0 P1 P2 P3 : Sym3) (x y z μ : ℝ → ℝ)
    (hunit : ∀ t, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (cub P0 P1 P2 P3 t) (x t) (y t) (z t) (μ t))
    (hx : Tendsto x atBot (𝓝 0)) (hy : Tendsto y atBot (𝓝 0)) (hz : Tendsto z atBot (𝓝 1))
    (u0 u1 u2 : ℝ) :
    qf P3 u0 u1 u2 ≤ P3.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have h0 := tendsto_qf P0 hx hy hz
  have h1 := tendsto_qf P1 hx hy hz
  have h2 := tendsto_qf P2 hx hy hz
  have h3 := tendsto_qf P3 hx hy hz
  have hG : Tendsto (fun t => (t⁻¹ ^ 3 * qf P0 (x t) (y t) (z t) + t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
      + t⁻¹ * qf P2 (x t) (y t) (z t) + qf P3 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) atBot
      (𝓝 (P3.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2))) := by
    have := (((((hinv.pow 3).mul h0).add ((hinv.pow 2).mul h1)).add (hinv.mul h2)).add h3).mul_const
      (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)
    convert this using 2
    simp [qf]
  have hF : Tendsto (fun t : ℝ => t⁻¹ ^ 3 * qf P0 u0 u1 u2 + t⁻¹ ^ 2 * qf P1 u0 u1 u2
      + t⁻¹ * qf P2 u0 u1 u2 + qf P3 u0 u1 u2) atBot (𝓝 (qf P3 u0 u1 u2)) := by
    have := ((((hinv.pow 3).mul_const (qf P0 u0 u1 u2)).add
      ((hinv.pow 2).mul_const (qf P1 u0 u1 u2))).add (hinv.mul_const (qf P2 u0 u1 u2))).add
      (tendsto_const_nhds (x := qf P3 u0 u1 u2))
    convert this using 2
    simp
  refine le_of_tendsto_of_tendsto hF hG ?_
  filter_upwards [eventually_lt_atBot 0] with t ht
  have hb := bottom_all (hunit t) (hbot t) u0 u1 u2
  have hμ := qf_eig (hunit t) (hbot t).1
  rw [qf_cub] at hb hμ
  have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne
  have hi : t⁻¹ < 0 := by nlinarith
  have hneg : t⁻¹ ^ 3 ≤ 0 := by
    have e : t⁻¹ ^ 3 = t⁻¹ * t⁻¹ ^ 2 := by ring
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg hi.le (sq_nonneg _)
  calc t⁻¹ ^ 3 * qf P0 u0 u1 u2 + t⁻¹ ^ 2 * qf P1 u0 u1 u2 + t⁻¹ * qf P2 u0 u1 u2
          + qf P3 u0 u1 u2
        = t⁻¹ ^ 3 * (qf P0 u0 u1 u2 + t * qf P1 u0 u1 u2 + t ^ 2 * qf P2 u0 u1 u2
            + t ^ 3 * qf P3 u0 u1 u2) := by
          linear_combination (-(qf P1 u0 u1 u2 * t⁻¹ ^ 2 + qf P2 u0 u1 u2 * t⁻¹ * (t * t⁻¹ + 1)
            + qf P3 u0 u1 u2 * (t ^ 2 * t⁻¹ ^ 2 + t * t⁻¹ + 1))) * htt
      _ ≤ t⁻¹ ^ 3 * (μ t * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) := mul_le_mul_of_nonpos_left hb hneg
      _ = (t⁻¹ ^ 3 * qf P0 (x t) (y t) (z t) + t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
          + t⁻¹ * qf P2 (x t) (y t) (z t) + qf P3 (x t) (y t) (z t)) * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
          rw [← hμ]
          linear_combination ((u0 ^ 2 + u1 ^ 2 + u2 ^ 2) * (t⁻¹ ^ 2 * qf P1 (x t) (y t) (z t)
            + t⁻¹ * qf P2 (x t) (y t) (z t) * (t * t⁻¹ + 1)
            + qf P3 (x t) (y t) (z t) * (t ^ 2 * t⁻¹ ^ 2 + t * t⁻¹ + 1))) * htt

/-- A quadratic form equal to `c |u|²` for every `u` is `c I`. -/
lemma scalar_of_forall (M : Sym3)
    (h : ∀ u0 u1 u2, qf M u0 u1 u2 = M.a22 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2)) :
    M.a00 = M.a22 ∧ M.a11 = M.a22 ∧ M.a01 = 0 ∧ M.a02 = 0 ∧ M.a12 = 0 := by
  have h1 := h 1 0 0
  have h2 := h 0 1 0
  have h3 := h 1 1 0
  have h4 := h 1 0 1
  have h5 := h 0 1 1
  simp only [qf] at h1 h2 h3 h4 h5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Subtracting `s I` keeps the eigenvector and shifts the eigenvalue. -/
lemma simpleBottom_shift {M N : Sym3} {x y z μ s : ℝ} (h : SimpleBottom M x y z μ)
    (h00 : N.a00 = M.a00 - s) (h01 : N.a01 = M.a01) (h02 : N.a02 = M.a02)
    (h11 : N.a11 = M.a11 - s) (h12 : N.a12 = M.a12) (h22 : N.a22 = M.a22 - s) :
    SimpleBottom N x y z (μ - s) := by
  obtain ⟨⟨e0, e1, e2⟩, gap⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h00, h01, h02]
    linear_combination e0
  · rw [h01, h11, h12]
    linear_combination e1
  · rw [h02, h12, h22]
    linear_combination e2
  · intro u0 u1 u2 hp hne
    have hg := gap u0 u1 u2 hp hne
    have hq : qf N u0 u1 u2 = qf M u0 u1 u2 - s * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) := by
      simp only [qf]
      rw [h00, h01, h02, h11, h12, h22]
      ring
    rw [hq]
    linarith

/-- **Corollary 7.1 on a line**, limit `e₃` at both ends. -/
theorem lemmaL_line_cubic_e3 (P0 P1 P2 P3 : Sym3) (x y z μ : ℝ → ℝ)
    (hz : Continuous z)
    (hunit : ∀ t, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (cub P0 P1 P2 P3 t) (x t) (y t) (z t) (μ t))
    (hxp : Tendsto x atTop (𝓝 0)) (hyp : Tendsto y atTop (𝓝 0)) (hzp : Tendsto z atTop (𝓝 1))
    (hxm : Tendsto x atBot (𝓝 0)) (hym : Tendsto y atBot (𝓝 0)) (hzm : Tendsto z atBot (𝓝 1)) :
    ∀ t, ¬ (x t = 0 ∧ y t = 0 ∧ z t = -1) := by
  have hA := leading3_top P0 P1 P2 P3 x y z μ hunit hbot hxp hyp hzp
  have hB := leading3_bot P0 P1 P2 P3 x y z μ hunit hbot hxm hym hzm
  obtain ⟨d0, d1, f01, f02, f12⟩ :=
    scalar_of_forall P3 (fun u0 u1 u2 => le_antisymm (hB u0 u1 u2) (hA u0 u1 u2))
  have hb : ∀ t, SimpleBottom (quad P0 P1 P2 t) (x t) (y t) (z t) (μ t - t ^ 3 * P3.a22) := by
    intro t
    refine simpleBottom_shift (hbot t) ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [quad, cub]
    · linear_combination (-t ^ 3) * d0
    · linear_combination (-t ^ 3) * f01
    · linear_combination (-t ^ 3) * f02
    · linear_combination (-t ^ 3) * d1
    · linear_combination (-t ^ 3) * f12
    · ring
  exact lemmaL_line P0 P1 P2 x y z (fun t => μ t - t ^ 3 * P3.a22) hz hunit hb hxp hyp hzp hzm

lemma cub_conj (Q : Mat3) (P0 P1 P2 P3 : Sym3) (t : ℝ) :
    conjQ Q (cub P0 P1 P2 P3 t) = cub (conjQ Q P0) (conjQ Q P1) (conjQ Q P2) (conjQ Q P3) t := by
  apply Sym3.ext' <;> simp only [conjQ, cub, bil, Mv0, Mv1, Mv2] <;> ring

/-- **Corollary 7.1 on a line**, any unit limit direction `v`. -/
theorem lemmaL_line_cubic (P0 P1 P2 P3 : Sym3) (n0 n1 n2 μ : ℝ → ℝ) (v0 v1 v2 : ℝ)
    (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hunit : ∀ t, n0 t ^ 2 + n1 t ^ 2 + n2 t ^ 2 = 1)
    (hbot : ∀ t, SimpleBottom (cub P0 P1 P2 P3 t) (n0 t) (n1 t) (n2 t) (μ t))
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
  have hb : ∀ t, SimpleBottom (cub (conjQ Q P0) (conjQ Q P1) (conjQ Q P2) (conjQ Q P3) t)
      (ap0 Q (n0 t) (n1 t) (n2 t)) (ap1 Q (n0 t) (n1 t) (n2 t)) (ap2 Q (n0 t) (n1 t) (n2 t))
      (μ t) := by
    intro t
    rw [← cub_conj]
    exact simpleBottom_conj hQ (hbot t)
  obtain ⟨p0, p1, p2⟩ := tendsto_ap Q h0p h1p h2p
  obtain ⟨m0, m1, m2⟩ := tendsto_ap Q h0m h1m h2m
  rw [hq0] at p0 m0
  rw [hq1] at p1 m1
  rw [hq2] at p2 m2
  have key := lemmaL_line_cubic_e3 (conjQ Q P0) (conjQ Q P1) (conjQ Q P2) (conjQ Q P3)
    (fun t => ap0 Q (n0 t) (n1 t) (n2 t)) (fun t => ap1 Q (n0 t) (n1 t) (n2 t))
    (fun t => ap2 Q (n0 t) (n1 t) (n2 t)) μ hz hun hb p0 p1 p2 m0 m1 m2
  rintro t ⟨e0, e1, e2⟩
  apply key t
  simp only [ap0, ap1, ap2] at hq0 hq1 hq2 ⊢
  rw [e0, e1, e2]
  exact ⟨by linear_combination -hq0, by linear_combination -hq1, by linear_combination -hq2⟩

/-! ### Polynomials of degree at most three in the plane -/

/-- A real symmetric `3 × 3` matrix polynomial of total degree at most three in `(X, Y)`:
`c0 + c1 X + c2 Y + c3 X² + c4 XY + c5 Y² + c6 X³ + c7 X²Y + c8 XY² + c9 Y³`. -/
structure Poly3 where
  c0 : Sym3
  c1 : Sym3
  c2 : Sym3
  c3 : Sym3
  c4 : Sym3
  c5 : Sym3
  c6 : Sym3
  c7 : Sym3
  c8 : Sym3
  c9 : Sym3

/-- One entry of the polynomial, the entry being read by `f`. -/
def ev (P : Poly3) (f : Sym3 → ℝ) (X Y : ℝ) : ℝ :=
  f P.c0 + f P.c1 * X + f P.c2 * Y + f P.c3 * X ^ 2 + f P.c4 * (X * Y) + f P.c5 * Y ^ 2
    + f P.c6 * X ^ 3 + f P.c7 * (X ^ 2 * Y) + f P.c8 * (X * Y ^ 2) + f P.c9 * Y ^ 3

/-- The value `P(X, Y)`. -/
def eval (P : Poly3) (X Y : ℝ) : Sym3 :=
  ⟨ev P Sym3.a00 X Y, ev P Sym3.a01 X Y, ev P Sym3.a02 X Y, ev P Sym3.a11 X Y,
   ev P Sym3.a12 X Y, ev P Sym3.a22 X Y⟩

/-- Coefficients of `t ↦ P(a + t, b)`. -/
def lk0 (P : Poly3) (f : Sym3 → ℝ) (a b : ℝ) : ℝ := ev P f a b
/-- Coefficient of `t`. -/
def lk1 (P : Poly3) (f : Sym3 → ℝ) (a b : ℝ) : ℝ :=
  f P.c1 + 2 * f P.c3 * a + f P.c4 * b + 3 * f P.c6 * a ^ 2 + 2 * f P.c7 * (a * b) + f P.c8 * b ^ 2
/-- Coefficient of `t²`. -/
def lk2 (P : Poly3) (f : Sym3 → ℝ) (a b : ℝ) : ℝ := f P.c3 + 3 * f P.c6 * a + f P.c7 * b
/-- Coefficient of `t³`. -/
def lk3 (P : Poly3) (f : Sym3 → ℝ) : ℝ := f P.c6

/-- A symmetric matrix from an entrywise rule. -/
def lineS (g : (Sym3 → ℝ) → ℝ) : Sym3 :=
  ⟨g Sym3.a00, g Sym3.a01, g Sym3.a02, g Sym3.a11, g Sym3.a12, g Sym3.a22⟩

lemma ev_line (P : Poly3) (f : Sym3 → ℝ) (a b t : ℝ) :
    ev P f (a + t) b = lk0 P f a b + t * lk1 P f a b + t ^ 2 * lk2 P f a b + t ^ 3 * lk3 P f := by
  simp only [ev, lk0, lk1, lk2, lk3]
  ring

lemma eval_line (P : Poly3) (a b t : ℝ) :
    eval P (a + t) b = cub (lineS (fun f => lk0 P f a b)) (lineS (fun f => lk1 P f a b))
      (lineS (fun f => lk2 P f a b)) (lineS (fun f => lk3 P f)) t := by
  apply Sym3.ext' <;> simp only [eval, cub, lineS] <;> exact ev_line _ _ _ _ _

lemma tendsto_hline_atTop (a b : ℝ) :
    Tendsto (fun t : ℝ => ((a + t, b) : ℝ × ℝ)) atTop (cocompact (ℝ × ℝ)) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop (a, b)
  refine tendsto_atTop_mono (fun t => ?_) tendsto_abs_atTop_atTop
  simp only [Prod.dist_eq, Real.dist_eq]
  have h : |t| = |a + t - a| := by
    congr 1
    ring
  exact le_trans (le_of_eq h) (le_max_left _ _)

lemma tendsto_hline_atBot (a b : ℝ) :
    Tendsto (fun t : ℝ => ((a + t, b) : ℝ × ℝ)) atBot (cocompact (ℝ × ℝ)) := by
  apply tendsto_cocompact_of_tendsto_dist_comp_atTop (a, b)
  refine tendsto_atTop_mono (fun t => ?_) tendsto_abs_atBot_atTop
  simp only [Prod.dist_eq, Real.dist_eq]
  have h : |t| = |a + t - a| := by
    congr 1
    ring
  exact le_trans (le_of_eq h) (le_max_left _ _)

/-- **Lemma L in the plane, degree at most three.** -/
theorem lemmaL_plane (P : Poly3) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hunit : ∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1)
    (hbot : ∀ p, SimpleBottom (eval P p.1 p.2) (n0 p) (n1 p) (n2 p) (μ p))
    (h0 : Tendsto n0 (cocompact (ℝ × ℝ)) (𝓝 v0)) (h1 : Tendsto n1 (cocompact (ℝ × ℝ)) (𝓝 v1))
    (h2 : Tendsto n2 (cocompact (ℝ × ℝ)) (𝓝 v2)) :
    ∀ p, ¬ (n0 p = -v0 ∧ n1 p = -v1 ∧ n2 p = -v2) := by
  rintro ⟨a, b⟩ ⟨e0, e1, e2⟩
  have hLc : Continuous (fun t : ℝ => ((a + t, b) : ℝ × ℝ)) := by fun_prop
  have p0 : Tendsto (fun t : ℝ => n0 (a + t, b)) atTop (𝓝 v0) := h0.comp (tendsto_hline_atTop a b)
  have p1 : Tendsto (fun t : ℝ => n1 (a + t, b)) atTop (𝓝 v1) := h1.comp (tendsto_hline_atTop a b)
  have p2 : Tendsto (fun t : ℝ => n2 (a + t, b)) atTop (𝓝 v2) := h2.comp (tendsto_hline_atTop a b)
  have m0 : Tendsto (fun t : ℝ => n0 (a + t, b)) atBot (𝓝 v0) := h0.comp (tendsto_hline_atBot a b)
  have m1 : Tendsto (fun t : ℝ => n1 (a + t, b)) atBot (𝓝 v1) := h1.comp (tendsto_hline_atBot a b)
  have m2 : Tendsto (fun t : ℝ => n2 (a + t, b)) atBot (𝓝 v2) := h2.comp (tendsto_hline_atBot a b)
  have hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1 := by
    have hlim := ((p0.pow 2).add (p1.pow 2)).add (p2.pow 2)
    have hfun : (fun t : ℝ => n0 (a + t, b) ^ 2 + n1 (a + t, b) ^ 2 + n2 (a + t, b) ^ 2)
        = fun _ => 1 := funext fun t => hunit _
    rw [hfun] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have key := lemmaL_line_cubic (lineS (fun f => lk0 P f a b)) (lineS (fun f => lk1 P f a b))
    (lineS (fun f => lk2 P f a b)) (lineS (fun f => lk3 P f))
    (fun t => n0 (a + t, b)) (fun t => n1 (a + t, b)) (fun t => n2 (a + t, b))
    (fun t => μ (a + t, b)) v0 v1 v2 hv (hc0.comp hLc) (hc1.comp hLc) (hc2.comp hLc)
    (fun t => hunit _) (fun t => by rw [← eval_line]; exact hbot (a + t, b))
    p0 p1 p2 m0 m1 m2
  apply key 0
  simp only [add_zero]
  exact ⟨e0, e1, e2⟩

end EulerLocal

#print axioms EulerLocal.lemmaL_line_cubic
#print axioms EulerLocal.lemmaL_plane
