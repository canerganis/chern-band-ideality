import Mathlib

/-!
# Polynomial rigidity of the Belavin Polyakov direction (Lemma `appU:C2`)

Paper: `qgeo/paper/app_unconditional.tex`.

* (S5), line 31: "For `μ ∈ ℂ \ {0}`, `B_μ(κ) = (2μκ, |μκ|² - 1)`, `N_μ = B_μ/|B_μ|`,
  `|B_μ| = 1 + |μκ|²`."
* Lemma `appU:C2`, lines 77 to 83: "Let `G : ℝ² → ℝ³` be a real polynomial map, `G ≢ 0`, and
  `μ ≠ 0`, such that `G/|G| = N_μ` on the dense open set `{G ≠ 0}`. Then `G = S B_μ` with a real
  polynomial `S ≥ 0`, `S ≢ 0`."

## Formalisation

* A real polynomial map `ℝ² → ℝ³` is `G : Fin 3 → MvPolynomial (Fin 2) ℝ`, evaluated at
  `p : Fin 2 → ℝ` by `MvPolynomial.eval p`; the point `p` is `κ = p 0 + i p 1` (`kappa`).
* `ℝ³` is `Fin 3 → ℝ` with the Euclidean length `nrm` (shown equal to the `EuclideanSpace` norm
  in `nrm_eq_norm`). `ℂ ≅ ℝ²` by real and imaginary part, so `2μκ` is the pair
  `(2 Re(μκ), 2 Im(μκ))` (`B`).
* `G ≢ 0` is `G ≠ 0` as a triple of polynomials. Over `ℝ` (an infinite field) this is the same as
  "the map `ℝ² → ℝ³` is not identically zero" (`MvPolynomial.funext`); see `poly_eq_iff_eval`.
* The conclusion is an identity of polynomials `G i = S * BPoly μ i` for `i = 0, 1, 2`, where
  `BPoly μ` is the polynomial triple whose evaluation is `B_μ` (`eval_BPoly`). By
  `poly_eq_iff_eval` this is equivalent to the identity of functions `G(p) = S(p) B_μ(p)` on all
  of `ℝ²`; both are proved (`appU_C2`, `appU_C2_pointwise`).
* The phrase "the dense open set" in the paper is a description, not a hypothesis; it is not used.

## Proof (differs from the paper's)

The paper divides by the prime `x` after the linear change `x + iy = μκ`. Here no factorisation
is needed: pointwise `G(p) = t(p) B_μ(p)` with `t ≥ 0`, and since
`(B₁² + B₂²)/4 - B₃ = |μκ|² - (|μκ|² - 1) = 1`, the scalar is the polynomial
`S = (G₁B₁ + G₂B₂)/4 - G₃`. This argument does not use `μ ≠ 0`.

## Remark on `μ ≠ 0`

The hypothesis `μ ≠ 0` is not needed: `appU_C2_general` proves the lemma for every `μ ∈ ℂ`,
and `muZero_instance` shows the hypotheses are satisfiable at `μ = 0` (where `N_0 = -ẑ` is
constant and the conclusion reads `G = (0, 0, -S)`). In the paper `μ ≠ 0` is part of the
standing convention (S5) (needed there for `N_μ` to be a diffeomorphism onto `S² \ {ẑ}`) and is
used in the paper's proof only to make `x + iy = μκ` a change of variables.

What stays on paper: nothing of Lemma `appU:C2`. Its use in Lemma `appU:structure` stays on paper.
-/

namespace Qgeo.PolyRigidity

open MvPolynomial

noncomputable section

/-- The blow-up variable `κ = x + i y` of the point `p = (x, y)`. -/
def kappa (p : Fin 2 → ℝ) : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I

/-- Euclidean length on `ℝ³ = Fin 3 → ℝ`. -/
def nrm (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)

/-- `nrm` is the norm of `EuclideanSpace ℝ (Fin 3)`. -/
lemma nrm_eq_norm (v : Fin 3 → ℝ) : nrm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [nrm, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

/-- `B_μ(κ) = (2μκ, |μκ|² - 1)`, paper (S5), line 31. -/
def B (μ : ℂ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![2 * (μ * kappa p).re, 2 * (μ * kappa p).im, Complex.normSq (μ * kappa p) - 1]

/-- `N_μ = B_μ / |B_μ|`, paper (S5), line 31. -/
def N (μ : ℂ) (p : Fin 2 → ℝ) : Fin 3 → ℝ := (nrm (B μ p))⁻¹ • B μ p

/-- The map `ℝ² → ℝ³` of a polynomial triple. -/
def evalMap (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  fun i => eval p (G i)

/-- `B_μ` as a triple of real polynomials in `x = X 0`, `y = X 1`. -/
def BPoly (μ : ℂ) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![2 * (C μ.re * X 0 - C μ.im * X 1), 2 * (C μ.im * X 0 + C μ.re * X 1),
    (C μ.re * X 0 - C μ.im * X 1) ^ 2 + (C μ.im * X 0 + C μ.re * X 1) ^ 2 - 1]

/-- The hypothesis of Lemma `appU:C2`: `G/|G| = N_μ` on `{G ≠ 0}`. -/
def DirHyp (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (μ : ℂ) : Prop :=
  ∀ p : Fin 2 → ℝ, evalMap G p ≠ 0 → (nrm (evalMap G p))⁻¹ • evalMap G p = N μ p

/-- Over `ℝ`, polynomial identities and identities of polynomial functions on `ℝ²` agree. -/
lemma poly_eq_iff_eval (P Q : MvPolynomial (Fin 2) ℝ) :
    P = Q ↔ ∀ p : Fin 2 → ℝ, eval p P = eval p Q :=
  MvPolynomial.funext_iff

lemma eval_BPoly (μ : ℂ) (p : Fin 2 → ℝ) : evalMap (BPoly μ) p = B μ p := by
  funext i
  fin_cases i <;>
    simp [evalMap, BPoly, B, kappa, Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;> ring

lemma B_key (μ : ℂ) (p : Fin 2 → ℝ) :
    (B μ p 0) ^ 2 + (B μ p 1) ^ 2 = 4 * (B μ p 2 + 1) := by
  show (2 * (μ * kappa p).re) ^ 2 + (2 * (μ * kappa p).im) ^ 2
      = 4 * (Complex.normSq (μ * kappa p) - 1 + 1)
  rw [Complex.normSq_apply]; ring

lemma nrm_B (μ : ℂ) (p : Fin 2 → ℝ) : nrm (B μ p) = 1 + Complex.normSq (μ * kappa p) := by
  have h : (B μ p 0) ^ 2 + (B μ p 1) ^ 2 + (B μ p 2) ^ 2
      = (1 + Complex.normSq (μ * kappa p)) ^ 2 := by
    show (2 * (μ * kappa p).re) ^ 2 + (2 * (μ * kappa p).im) ^ 2
        + (Complex.normSq (μ * kappa p) - 1) ^ 2 = _
    rw [Complex.normSq_apply]; ring
  rw [nrm, h, Real.sqrt_sq (by linarith [Complex.normSq_nonneg (μ * kappa p)])]

lemma nrm_B_pos (μ : ℂ) (p : Fin 2 → ℝ) : 0 < nrm (B μ p) := by
  rw [nrm_B]; linarith [Complex.normSq_nonneg (μ * kappa p)]

lemma nrm_nonneg (v : Fin 3 → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

lemma nrm_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) : nrm v ≠ 0 := by
  intro h
  apply hv
  have hs : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := Real.sqrt_eq_zero'.mp h
  have h0 : v 0 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  have h1 : v 1 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  have h2 : v 2 = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)])
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma nrm_smul {s : ℝ} (hs : 0 ≤ s) (v : Fin 3 → ℝ) : nrm (s • v) = s * nrm v := by
  unfold nrm
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (s * v 0) ^ 2 + (s * v 1) ^ 2 + (s * v 2) ^ 2
      = s ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]

/-- Pointwise: the direction hypothesis gives `G(p) = t B_μ(p)` with `t ≥ 0`. -/
lemma exists_scalar {G : Fin 3 → MvPolynomial (Fin 2) ℝ} {μ : ℂ} (hdir : DirHyp G μ)
    (p : Fin 2 → ℝ) : ∃ t : ℝ, 0 ≤ t ∧ evalMap G p = t • B μ p := by
  by_cases h0 : evalMap G p = 0
  · exact ⟨0, le_rfl, by rw [h0, zero_smul]⟩
  · have hn : nrm (evalMap G p) ≠ 0 := nrm_ne_zero h0
    refine ⟨nrm (evalMap G p) * (nrm (B μ p))⁻¹,
      mul_nonneg (nrm_nonneg _) (inv_nonneg.mpr (nrm_nonneg _)), ?_⟩
    have h := hdir p h0
    rw [N] at h
    calc evalMap G p = nrm (evalMap G p) • ((nrm (evalMap G p))⁻¹ • evalMap G p) := by
          rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
      _ = _ := by rw [h, smul_smul]

/-- Lemma `appU:C2` (`app_unconditional.tex`, lines 77 to 83) without the hypothesis `μ ≠ 0`,
with the explicit polynomial `S = (G₁B₁ + G₂B₂)/4 - G₃`. -/
theorem appU_C2_general (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) (μ : ℂ)
    (hdir : DirHyp G μ) :
    ∃ S : MvPolynomial (Fin 2) ℝ,
      (∀ i, G i = S * BPoly μ i) ∧ (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 := by
  obtain ⟨S, hSdef⟩ : ∃ S : MvPolynomial (Fin 2) ℝ,
      S = C (1 / 4 : ℝ) * (G 0 * BPoly μ 0 + G 1 * BPoly μ 1) - G 2 := ⟨_, rfl⟩
  have eb : ∀ p i, eval p (BPoly μ i) = B μ p i := fun p i => congrFun (eval_BPoly μ p) i
  have hS : ∀ p t, evalMap G p = t • B μ p → eval p S = t := by
    intro p t ht
    have e : ∀ i, eval p (G i) = t * B μ p i := fun i => by
      simpa [evalMap] using congrFun ht i
    rw [hSdef]
    simp only [map_sub, map_mul, map_add, eval_C, e, eb]
    linear_combination (t / 4) * B_key μ p
  have hid : ∀ i, G i = S * BPoly μ i := by
    intro i
    refine MvPolynomial.funext fun p => ?_
    obtain ⟨t, -, ht⟩ := exists_scalar hdir p
    rw [map_mul, hS p t ht, eb]
    simpa [evalMap] using congrFun ht i
  refine ⟨S, hid, fun p => ?_, ?_⟩
  · obtain ⟨t, ht0, ht⟩ := exists_scalar hdir p
    rw [hS p t ht]; exact ht0
  · intro h0
    apply hG
    funext i
    rw [hid i, h0, zero_mul, Pi.zero_apply]

/-- **Lemma `appU:C2`** (`app_unconditional.tex`, lines 77 to 83), as briefed: hypotheses
`G ≢ 0`, `μ ≠ 0`, `G/|G| = N_μ` on `{G ≠ 0}`; conclusion `G = S B_μ` as polynomials, with
`S ≥ 0` on `ℝ²` and `S ≢ 0`. -/
theorem appU_C2 (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) (μ : ℂ) (_hμ : μ ≠ 0)
    (hdir : DirHyp G μ) :
    ∃ S : MvPolynomial (Fin 2) ℝ,
      (∀ i, G i = S * BPoly μ i) ∧ (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 :=
  appU_C2_general G hG μ hdir

/-- The same conclusion as an identity of functions on all of `ℝ²`: `G(p) = S(p) B_μ(p)`. -/
theorem appU_C2_pointwise (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (hG : G ≠ 0) (μ : ℂ)
    (hμ : μ ≠ 0) (hdir : DirHyp G μ) :
    ∃ S : MvPolynomial (Fin 2) ℝ,
      (∀ p : Fin 2 → ℝ, evalMap G p = eval p S • B μ p) ∧
      (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 := by
  obtain ⟨S, hid, hpos, hne⟩ := appU_C2 G hG μ hμ hdir
  refine ⟨S, fun p => ?_, hpos, hne⟩
  funext i
  have := congrFun (eval_BPoly μ p) i
  simp only [evalMap] at this
  simp only [evalMap, Pi.smul_apply, smul_eq_mul]
  rw [hid i, map_mul, this]

/-! ## Instances: the hypotheses are satisfiable -/

/-- Converse: every `G = S B_μ` with `S ≥ 0` satisfies the direction hypothesis. -/
theorem dirHyp_of_mul (μ : ℂ) (S : MvPolynomial (Fin 2) ℝ) (hS : ∀ p : Fin 2 → ℝ, 0 ≤ eval p S)
    (G : Fin 3 → MvPolynomial (Fin 2) ℝ) (hG : ∀ i, G i = S * BPoly μ i) : DirHyp G μ := by
  intro p hp
  have hev : evalMap G p = eval p S • B μ p := by
    funext i
    have := congrFun (eval_BPoly μ p) i
    simp only [evalMap] at this
    simp only [evalMap, Pi.smul_apply, smul_eq_mul]
    rw [hG i, map_mul, this]
  have hs0 : eval p S ≠ 0 := by
    intro h; apply hp; rw [hev, h, zero_smul]
  rw [hev, nrm_smul (hS p), N, smul_smul, mul_inv]
  congr 1
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]

lemma BPoly_two_ne_zero (μ : ℂ) : BPoly μ 2 ≠ 0 := by
  intro h
  have := congrArg (eval (0 : Fin 2 → ℝ)) h
  simp [BPoly] at this

lemma BPoly_ne_zero (μ : ℂ) : BPoly μ ≠ 0 := by
  intro h
  exact BPoly_two_ne_zero μ (congrFun h 2)

/-- Instance 1: `G = B_μ` itself (`S = 1`), for every `μ ≠ 0`; all hypotheses hold together. -/
theorem instance_B (μ : ℂ) (hμ : μ ≠ 0) : BPoly μ ≠ 0 ∧ μ ≠ 0 ∧ DirHyp (BPoly μ) μ :=
  ⟨BPoly_ne_zero μ, hμ, dirHyp_of_mul μ 1 (fun p => by simp) _ (fun i => (one_mul _).symm)⟩

/-- The nonconstant factor `S = x²` used in instance 2. -/
lemma Xsq_nonconst : ∀ c : ℝ, (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ C c := by
  intro c h
  have h0 := congrArg (eval (0 : Fin 2 → ℝ)) h
  have h1 := congrArg (eval (1 : Fin 2 → ℝ)) h
  simp at h0 h1
  linarith

/-- Instance 2: `G = x² B_μ` (nonconstant `S = x²`, which vanishes on the line `x = 0`), for
every `μ ≠ 0`; all hypotheses hold together, and the lemma returns this `S`. -/
theorem instance_xsq (μ : ℂ) (hμ : μ ≠ 0) :
    (fun i => X 0 ^ 2 * BPoly μ i) ≠ 0 ∧ μ ≠ 0 ∧ DirHyp (fun i => X 0 ^ 2 * BPoly μ i) μ := by
  refine ⟨fun h => ?_, hμ, dirHyp_of_mul μ (X 0 ^ 2)
    (fun p => by rw [map_pow, eval_X]; exact sq_nonneg _) _ (fun _ => rfl)⟩
  have h2 := congrFun h 2
  exact mul_ne_zero (pow_ne_zero 2 (X_ne_zero 0)) (BPoly_two_ne_zero μ) h2

/-- Instance 2 fed through `appU_C2`: the `S` it returns is `x²`, which is not constant. -/
theorem instance_xsq_S (μ : ℂ) (hμ : μ ≠ 0) :
    ∃ S : MvPolynomial (Fin 2) ℝ,
      (∀ i, X 0 ^ 2 * BPoly μ i = S * BPoly μ i) ∧ (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 ∧
      S = X 0 ^ 2 ∧ ∀ c : ℝ, S ≠ C c := by
  have h := instance_xsq μ hμ
  obtain ⟨S, hid, hpos, hne⟩ := appU_C2 _ h.1 μ h.2.1 h.2.2
  have h2 : X 0 ^ 2 * BPoly μ 2 = S * BPoly μ 2 := hid 2
  have hS : S = X 0 ^ 2 := (mul_right_cancel₀ (BPoly_two_ne_zero μ) h2).symm
  exact ⟨S, hid, hpos, hne, hS, by rw [hS]; exact Xsq_nonconst⟩

/-! ## Remark: `μ ≠ 0` is not needed -/

/-- At `μ = 0`, `B_0 = (0, 0, -1)` is constant. -/
lemma B_zero (p : Fin 2 → ℝ) : B 0 p = ![0, 0, -1] := by
  funext i
  fin_cases i <;> simp [B]

/-- The hypotheses of Lemma `appU:C2` with `μ = 0` are satisfiable (`G = B_0 = (0, 0, -1)`), and
the conclusion still holds there (`appU_C2_general` has no hypothesis on `μ`). So `μ ≠ 0` can be
dropped from the lemma. -/
theorem muZero_instance :
    BPoly 0 ≠ 0 ∧ DirHyp (BPoly 0) 0 ∧
      ∃ S : MvPolynomial (Fin 2) ℝ,
        (∀ i, BPoly 0 i = S * BPoly 0 i) ∧ (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 := by
  have hd : DirHyp (BPoly 0) 0 :=
    dirHyp_of_mul 0 1 (fun p => by simp) _ (fun i => (one_mul _).symm)
  exact ⟨BPoly_ne_zero 0, hd, appU_C2_general _ (BPoly_ne_zero 0) 0 hd⟩

/-- The remark, stated: for every `μ ∈ ℂ` (including `0`), the conclusion of `appU:C2` follows
from the other hypotheses. -/
theorem muNeZero_not_needed : ∀ μ : ℂ, ∀ G : Fin 3 → MvPolynomial (Fin 2) ℝ, G ≠ 0 →
    DirHyp G μ → ∃ S : MvPolynomial (Fin 2) ℝ,
      (∀ i, G i = S * BPoly μ i) ∧ (∀ p : Fin 2 → ℝ, 0 ≤ eval p S) ∧ S ≠ 0 :=
  fun μ G hG hdir => appU_C2_general G hG μ hdir

end

end Qgeo.PolyRigidity

#print axioms Qgeo.PolyRigidity.appU_C2
#print axioms Qgeo.PolyRigidity.appU_C2_general
#print axioms Qgeo.PolyRigidity.appU_C2_pointwise
#print axioms Qgeo.PolyRigidity.instance_B
#print axioms Qgeo.PolyRigidity.instance_xsq
#print axioms Qgeo.PolyRigidity.instance_xsq_S
#print axioms Qgeo.PolyRigidity.muZero_instance
#print axioms Qgeo.PolyRigidity.muNeZero_not_needed
#print axioms Qgeo.PolyRigidity.nrm_eq_norm
