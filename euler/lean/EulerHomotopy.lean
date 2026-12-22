import Qgeo.EulerPlane

/-!
# The homotopies behind Corollary 7.2 and the degree zero clause of Lemma L (E_proof.md Section 7)

Coordinate encoding as in the other files: a map to `S²` is three real functions with
`n₀² + n₁² + n₂² = 1`. A homotopy is three continuous real functions on `[0, 1] × ℝ²`
(`unitInterval × (ℝ × ℝ)`). No degree is defined here.

* `straight_homotopy`: if `a, b : X → S²` are continuous and `a(p) ≠ -b(p)` everywhere, then
  `H(s, p) = ((1-s) a(p) + s b(p)) / |(1-s) a(p) + s b(p)|` is a continuous homotopy through unit
  vectors from `a` to `b`.
* `cor72_homotopy` (Corollary 7.2, last step): for `H(x, y) = A(y) + cos x B(y) + sin x C(y)` with a
  simple bottom eigenvalue everywhere and a continuous unit bottom eigenvector field `n`, `2π`
  periodic in `x` and in `y`, the map `(s, x, y) ↦ H(s, (x, y))` with `a = n`,
  `b(x, y) = n(π, y)` is a homotopy through unit vectors from `n` to `(x, y) ↦ n(π, y)`, every stage is
  `2π` periodic in `x` and `y`, and the end map does not depend on `x` (it factors through the
  circle). The input `n(x, y) ≠ -n(π, y)` is `range1_antipode_all` at each fixed `y`.
* `lemmaL_null_homotopy` (degree zero clause of Lemma L): under the hypotheses of `lemmaL_plane`,
  with `b` the constant limit `v`, the homotopy goes from `n` to the constant `v`, and
  `H(s, p) → v` as `p → ∞` uniformly in `s` (along `⊤ ×ˢ cocompact`), so it extends continuously to
  `[0, 1] × (ℝ² ∪ {∞})` with value `v` at infinity. The input `n ≠ -v` is `lemmaL_plane`.

Not formalised: the degree, and the facts that a map factoring through the circle, or homotopic to a
constant, has degree zero.
-/

open Filter Topology Real

namespace EulerHomotopy

open EulerLocal

/-- `|(1-s) a + s b|²`. -/
def nrm2 (s a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  ((1 - s) * a0 + s * b0) ^ 2 + ((1 - s) * a1 + s * b1) ^ 2 + ((1 - s) * a2 + s * b2) ^ 2

/-- For unit `a ≠ -b` and `s ∈ [0, 1]`, `(1-s) a + s b ≠ 0`. -/
lemma nrm2_pos (s a0 a1 a2 b0 b1 b2 : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ha : a0 ^ 2 + a1 ^ 2 + a2 ^ 2 = 1) (hb : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 = 1)
    (hne : ¬ (a0 = -b0 ∧ a1 = -b1 ∧ a2 = -b2)) : 0 < nrm2 s a0 a1 a2 b0 b1 b2 := by
  have h0 : 0 ≤ nrm2 s a0 a1 a2 b0 b1 b2 := by
    simp only [nrm2]
    positivity
  rcases h0.eq_or_lt with h | h
  · exfalso
    simp only [nrm2] at h
    have q0 : ((1 - s) * a0 + s * b0) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have q1 : ((1 - s) * a1 + s * b1) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have q2 : ((1 - s) * a2 + s * b2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((1 - s) * a0 + s * b0), sq_nonneg ((1 - s) * a1 + s * b1),
        sq_nonneg ((1 - s) * a2 + s * b2)]
    have c0 := (pow_eq_zero_iff two_ne_zero).1 q0
    have c1 := (pow_eq_zero_iff two_ne_zero).1 q1
    have c2 := (pow_eq_zero_iff two_ne_zero).1 q2
    have key : (1 - s) ^ 2 = s ^ 2 := by
      have e : (1 - s) ^ 2 * (a0 ^ 2 + a1 ^ 2 + a2 ^ 2) = s ^ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) := by
        linear_combination ((1 - s) * a0 - s * b0) * c0 + ((1 - s) * a1 - s * b1) * c1
          + ((1 - s) * a2 - s * b2) * c2
      rw [ha, hb] at e
      linarith
    have hs : s = 1 / 2 := by nlinarith
    subst hs
    exact hne ⟨by linarith, by linarith, by linarith⟩
  · exact h

variable {X : Type*} [TopologicalSpace X]

/-- One component of the normalised straight line homotopy from `a` to `b`. -/
noncomputable def homC (ai bi a0 a1 a2 b0 b1 b2 : X → ℝ) (q : unitInterval × X) : ℝ :=
  ((1 - (q.1 : ℝ)) * ai q.2 + (q.1 : ℝ) * bi q.2) /
    Real.sqrt (nrm2 q.1 (a0 q.2) (a1 q.2) (a2 q.2) (b0 q.2) (b1 q.2) (b2 q.2))

/-- **The normalised straight line homotopy.** `a, b : X → S²` continuous with `a(p) ≠ -b(p)` for
every `p`. Then `H = (H₀, H₁, H₂)` is continuous on `[0,1] × X`, takes unit values, `H(0, ·) = a` and
`H(1, ·) = b`. -/
theorem straight_homotopy (a0 a1 a2 b0 b1 b2 : X → ℝ)
    (ca0 : Continuous a0) (ca1 : Continuous a1) (ca2 : Continuous a2)
    (cb0 : Continuous b0) (cb1 : Continuous b1) (cb2 : Continuous b2)
    (ha : ∀ p, a0 p ^ 2 + a1 p ^ 2 + a2 p ^ 2 = 1) (hb : ∀ p, b0 p ^ 2 + b1 p ^ 2 + b2 p ^ 2 = 1)
    (hne : ∀ p, ¬ (a0 p = -b0 p ∧ a1 p = -b1 p ∧ a2 p = -b2 p)) :
    Continuous (homC a0 b0 a0 a1 a2 b0 b1 b2) ∧ Continuous (homC a1 b1 a0 a1 a2 b0 b1 b2) ∧
    Continuous (homC a2 b2 a0 a1 a2 b0 b1 b2) ∧
    (∀ q, homC a0 b0 a0 a1 a2 b0 b1 b2 q ^ 2 + homC a1 b1 a0 a1 a2 b0 b1 b2 q ^ 2
      + homC a2 b2 a0 a1 a2 b0 b1 b2 q ^ 2 = 1) ∧
    (∀ p, homC a0 b0 a0 a1 a2 b0 b1 b2 (0, p) = a0 p ∧ homC a1 b1 a0 a1 a2 b0 b1 b2 (0, p) = a1 p ∧
      homC a2 b2 a0 a1 a2 b0 b1 b2 (0, p) = a2 p) ∧
    (∀ p, homC a0 b0 a0 a1 a2 b0 b1 b2 (1, p) = b0 p ∧ homC a1 b1 a0 a1 a2 b0 b1 b2 (1, p) = b1 p ∧
      homC a2 b2 a0 a1 a2 b0 b1 b2 (1, p) = b2 p) := by
  have hN : ∀ q : unitInterval × X,
      0 < nrm2 q.1 (a0 q.2) (a1 q.2) (a2 q.2) (b0 q.2) (b1 q.2) (b2 q.2) := fun q =>
    nrm2_pos _ _ _ _ _ _ _ q.1.2.1 q.1.2.2 (ha q.2) (hb q.2) (hne q.2)
  have hD : Continuous (fun q : unitInterval × X =>
      Real.sqrt (nrm2 q.1 (a0 q.2) (a1 q.2) (a2 q.2) (b0 q.2) (b1 q.2) (b2 q.2))) := by
    simp only [nrm2]
    fun_prop
  have hDne : ∀ q : unitInterval × X,
      Real.sqrt (nrm2 q.1 (a0 q.2) (a1 q.2) (a2 q.2) (b0 q.2) (b1 q.2) (b2 q.2)) ≠ 0 :=
    fun q => (Real.sqrt_pos.2 (hN q)).ne'
  have n0 : Continuous (fun q : unitInterval × X => (1 - (q.1 : ℝ)) * a0 q.2 + (q.1 : ℝ) * b0 q.2) := by
    fun_prop
  have n1 : Continuous (fun q : unitInterval × X => (1 - (q.1 : ℝ)) * a1 q.2 + (q.1 : ℝ) * b1 q.2) := by
    fun_prop
  have n2 : Continuous (fun q : unitInterval × X => (1 - (q.1 : ℝ)) * a2 q.2 + (q.1 : ℝ) * b2 q.2) := by
    fun_prop
  refine ⟨n0.div hD hDne, n1.div hD hDne, n2.div hD hDne, fun q => ?_, fun p => ?_, fun p => ?_⟩
  · have hs := Real.sq_sqrt (hN q).le
    simp only [homC, div_pow, hs]
    rw [← add_div, ← add_div, div_eq_one_iff_eq (hN q).ne']
    simp only [nrm2]
  · have h1 := ha p
    refine ⟨?_, ?_, ?_⟩ <;> simp [homC, nrm2, h1]
  · have h1 := hb p
    refine ⟨?_, ?_, ?_⟩ <;> simp [homC, nrm2, h1]

/-! ### Corollary 7.2 -/

/-- `(x, y) ↦ n(π, y)`. -/
noncomputable def atPi (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (π, p.2)

/-- **Corollary 7.2, the homotopy.** `H(x, y) = A(y) + cos x B(y) + sin x C(y)` real symmetric with a
simple bottom eigenvalue at every point, `n` a continuous unit bottom eigenvector field, `2π`
periodic in `x` and in `y`. Then the normalised straight line homotopy from `n` to
`(x, y) ↦ n(π, y)` is continuous, takes unit values, has the right ends, is `2π` periodic in `x` and
`y` at every stage, and its end does not depend on `x`. -/
theorem cor72_homotopy (A B C : ℝ → Sym3) (n0 n1 n2 μ : ℝ × ℝ → ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hx0 : ∀ x y, n0 (x + 2 * π, y) = n0 (x, y)) (hx1 : ∀ x y, n1 (x + 2 * π, y) = n1 (x, y))
    (hx2 : ∀ x y, n2 (x + 2 * π, y) = n2 (x, y))
    (hy0 : ∀ x y, n0 (x, y + 2 * π) = n0 (x, y)) (hy1 : ∀ x y, n1 (x, y + 2 * π) = n1 (x, y))
    (hy2 : ∀ x y, n2 (x, y + 2 * π) = n2 (x, y))
    (hunit : ∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1)
    (hbot : ∀ x y, SimpleBottom (trig (A y) (B y) (C y) x) (n0 (x, y)) (n1 (x, y)) (n2 (x, y))
      (μ (x, y))) :
    let H0 := homC n0 (atPi n0) n0 n1 n2 (atPi n0) (atPi n1) (atPi n2)
    let H1 := homC n1 (atPi n1) n0 n1 n2 (atPi n0) (atPi n1) (atPi n2)
    let H2 := homC n2 (atPi n2) n0 n1 n2 (atPi n0) (atPi n1) (atPi n2)
    Continuous H0 ∧ Continuous H1 ∧ Continuous H2 ∧
    (∀ q, H0 q ^ 2 + H1 q ^ 2 + H2 q ^ 2 = 1) ∧
    (∀ p, H0 (0, p) = n0 p ∧ H1 (0, p) = n1 p ∧ H2 (0, p) = n2 p) ∧
    (∀ p, H0 (1, p) = n0 (π, p.2) ∧ H1 (1, p) = n1 (π, p.2) ∧ H2 (1, p) = n2 (π, p.2)) ∧
    (∀ s x y, H0 (s, (x + 2 * π, y)) = H0 (s, (x, y)) ∧ H1 (s, (x + 2 * π, y)) = H1 (s, (x, y)) ∧
      H2 (s, (x + 2 * π, y)) = H2 (s, (x, y))) ∧
    (∀ s x y, H0 (s, (x, y + 2 * π)) = H0 (s, (x, y)) ∧ H1 (s, (x, y + 2 * π)) = H1 (s, (x, y)) ∧
      H2 (s, (x, y + 2 * π)) = H2 (s, (x, y))) ∧
    (∀ x x' y, H0 (1, (x, y)) = H0 (1, (x', y)) ∧ H1 (1, (x, y)) = H1 (1, (x', y)) ∧
      H2 (1, (x, y)) = H2 (1, (x', y))) := by
  intro H0 H1 H2
  -- the input of Corollary 7.2: `n(x, y) ≠ -n(π, y)`, from `range1_antipode_all` at fixed `y`
  have hne : ∀ p : ℝ × ℝ, ¬ (n0 p = -atPi n0 p ∧ n1 p = -atPi n1 p ∧ n2 p = -atPi n2 p) := by
    rintro ⟨x, y⟩
    have hL : Continuous (fun x : ℝ => ((x, y) : ℝ × ℝ)) := by fun_prop
    have per : ∀ f : ℝ × ℝ → ℝ, (∀ x y, f (x + 2 * π, y) = f (x, y)) →
        Function.Periodic (fun x => f (x, y)) (2 * π) := fun f hf x => hf x y
    exact range1_antipode_all (A y) (B y) (C y) (fun x => n0 (x, y)) (fun x => n1 (x, y))
      (fun x => n2 (x, y)) (fun x => μ (x, y)) (hc0.comp hL) (hc1.comp hL) (hc2.comp hL)
      (per n0 hx0) (per n1 hx1) (per n2 hx2) (fun x => hunit _) (fun x => hbot x y) x
  have hP : ∀ f : ℝ × ℝ → ℝ, Continuous f → Continuous (atPi f) := by
    intro f hf
    show Continuous (fun p : ℝ × ℝ => f (π, p.2))
    fun_prop
  obtain ⟨c0, c1, c2, hu, e0, -⟩ := straight_homotopy n0 n1 n2 (atPi n0) (atPi n1) (atPi n2)
    hc0 hc1 hc2 (hP n0 hc0) (hP n1 hc1) (hP n2 hc2) hunit (fun p => hunit _) hne
  refine ⟨c0, c1, c2, hu, e0, fun p => ?_, fun s x y => ?_, fun s x y => ?_, fun x x' y => ?_⟩
  · have h1 : n0 (π, p.2) ^ 2 + n1 (π, p.2) ^ 2 + n2 (π, p.2) ^ 2 = 1 := hunit _
    refine ⟨?_, ?_, ?_⟩ <;> simp [H0, H1, H2, homC, nrm2, atPi, h1]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [H0, H1, H2, homC, atPi, hx0, hx1, hx2]
  · refine ⟨?_, ?_, ?_⟩ <;> simp only [H0, H1, H2, homC, atPi, hy0, hy1, hy2]
  · have h1 : n0 (π, y) ^ 2 + n1 (π, y) ^ 2 + n2 (π, y) ^ 2 = 1 := hunit _
    refine ⟨?_, ?_, ?_⟩ <;> simp [H0, H1, H2, homC, nrm2, atPi, h1]

/-! ### The degree zero clause of Lemma L -/

/-- **Lemma L, the null homotopy.** Under the hypotheses of `lemmaL_plane` (total degree at most
three), the normalised straight line homotopy from `n` to the constant limit `v` is continuous, takes
unit values, goes from `n` to `v`, and tends to `v` at infinity uniformly in `s` (along the filter
`⊤ ×ˢ cocompact` on `[0, 1] × ℝ²`); so it extends continuously to `[0, 1] × S²`, `S² = ℝ² ∪ {∞}`,
with the value `v` at `∞`. -/
theorem lemmaL_null_homotopy (P : Poly3) (n0 n1 n2 μ : ℝ × ℝ → ℝ) (v0 v1 v2 : ℝ)
    (hc0 : Continuous n0) (hc1 : Continuous n1) (hc2 : Continuous n2)
    (hunit : ∀ p, n0 p ^ 2 + n1 p ^ 2 + n2 p ^ 2 = 1)
    (hbot : ∀ p, SimpleBottom (eval P p.1 p.2) (n0 p) (n1 p) (n2 p) (μ p))
    (h0 : Tendsto n0 (cocompact (ℝ × ℝ)) (𝓝 v0)) (h1 : Tendsto n1 (cocompact (ℝ × ℝ)) (𝓝 v1))
    (h2 : Tendsto n2 (cocompact (ℝ × ℝ)) (𝓝 v2)) :
    let H0 := homC n0 (fun _ => v0) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2)
    let H1 := homC n1 (fun _ => v1) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2)
    let H2 := homC n2 (fun _ => v2) n0 n1 n2 (fun _ => v0) (fun _ => v1) (fun _ => v2)
    Continuous H0 ∧ Continuous H1 ∧ Continuous H2 ∧
    (∀ q, H0 q ^ 2 + H1 q ^ 2 + H2 q ^ 2 = 1) ∧
    (∀ p, H0 (0, p) = n0 p ∧ H1 (0, p) = n1 p ∧ H2 (0, p) = n2 p) ∧
    (∀ p, H0 (1, p) = v0 ∧ H1 (1, p) = v1 ∧ H2 (1, p) = v2) ∧
    Tendsto H0 ((⊤ : Filter unitInterval) ×ˢ cocompact (ℝ × ℝ)) (𝓝 v0) ∧
    Tendsto H1 ((⊤ : Filter unitInterval) ×ˢ cocompact (ℝ × ℝ)) (𝓝 v1) ∧
    Tendsto H2 ((⊤ : Filter unitInterval) ×ˢ cocompact (ℝ × ℝ)) (𝓝 v2) := by
  intro H0 H1 H2
  have hne := lemmaL_plane P n0 n1 n2 μ v0 v1 v2 hc0 hc1 hc2 hunit hbot h0 h1 h2
  -- `v` is a unit vector (limit of unit vectors, along a horizontal line)
  have hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1 := by
    have p0 : Tendsto (fun t : ℝ => n0 (0 + t, 0)) atTop (𝓝 v0) := h0.comp (tendsto_hline_atTop 0 0)
    have p1 : Tendsto (fun t : ℝ => n1 (0 + t, 0)) atTop (𝓝 v1) := h1.comp (tendsto_hline_atTop 0 0)
    have p2 : Tendsto (fun t : ℝ => n2 (0 + t, 0)) atTop (𝓝 v2) := h2.comp (tendsto_hline_atTop 0 0)
    have hlim := ((p0.pow 2).add (p1.pow 2)).add (p2.pow 2)
    have hfun : (fun t : ℝ => n0 (0 + t, 0) ^ 2 + n1 (0 + t, 0) ^ 2 + n2 (0 + t, 0) ^ 2)
        = fun _ => 1 := funext fun t => hunit _
    rw [hfun] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨c0, c1, c2, hu, e0, e1⟩ := straight_homotopy n0 n1 n2 (fun _ => v0) (fun _ => v1)
    (fun _ => v2) hc0 hc1 hc2 continuous_const continuous_const continuous_const hunit
    (fun _ => hv) hne
  refine ⟨c0, c1, c2, hu, e0, e1, ?_⟩
  -- uniform limit at infinity
  set F : Filter (unitInterval × (ℝ × ℝ)) := (⊤ : Filter unitInterval) ×ˢ cocompact (ℝ × ℝ)
  have num : ∀ (f : ℝ × ℝ → ℝ) (c : ℝ), Tendsto f (cocompact (ℝ × ℝ)) (𝓝 c) →
      Tendsto (fun q : unitInterval × (ℝ × ℝ) => (1 - (q.1 : ℝ)) * f q.2 + (q.1 : ℝ) * c) F
        (𝓝 c) := by
    intro f c hf
    have hs : Tendsto (fun q : unitInterval × (ℝ × ℝ) => f q.2) F (𝓝 c) := hf.comp tendsto_snd
    have hb : ∀ q : unitInterval × (ℝ × ℝ), ‖(1 - (q.1 : ℝ)) * (f q.2 - c)‖ ≤ |f q.2 - c| := by
      intro q
      rw [Real.norm_eq_abs, abs_mul]
      have hq1 : |1 - (q.1 : ℝ)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [q.1.2.1, q.1.2.2]
      exact mul_le_of_le_one_left (abs_nonneg _) hq1
    have ht : Tendsto (fun q : unitInterval × (ℝ × ℝ) => |f q.2 - c|) F (𝓝 0) := by
      have h := (hs.sub_const c).abs
      rw [sub_self, abs_zero] at h
      exact h
    have hd : Tendsto (fun q : unitInterval × (ℝ × ℝ) => (1 - (q.1 : ℝ)) * (f q.2 - c)) F
        (𝓝 0) := squeeze_zero_norm hb ht
    have h := hd.const_add c
    rw [add_zero] at h
    exact h.congr (fun q => by ring)
  have m0 := num n0 v0 h0
  have m1 := num n1 v1 h1
  have m2 := num n2 v2 h2
  have hN : Tendsto (fun q : unitInterval × (ℝ × ℝ) =>
      Real.sqrt (nrm2 q.1 (n0 q.2) (n1 q.2) (n2 q.2) v0 v1 v2)) F (𝓝 1) := by
    have h := (((m0.pow 2).add (m1.pow 2)).add (m2.pow 2)).sqrt
    rw [hv, Real.sqrt_one] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · have h := m0.div hN one_ne_zero
    rw [div_one] at h
    exact h
  · have h := m1.div hN one_ne_zero
    rw [div_one] at h
    exact h
  · have h := m2.div hN one_ne_zero
    rw [div_one] at h
    exact h

end EulerHomotopy

#print axioms EulerHomotopy.nrm2_pos
#print axioms EulerHomotopy.straight_homotopy
#print axioms EulerHomotopy.cor72_homotopy
#print axioms EulerHomotopy.lemmaL_null_homotopy
