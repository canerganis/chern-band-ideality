import Qgeo.EulerGram

/-!
# The integrals behind (U) and (T) of `E_proof.md`, Section 4.2

Everything here is about integrals of explicit functions; nothing depends on Route A.

* `moment`, `moment_gram` (Section 4.2, definition of `G_n`): `∫_{-1}^{1} t^k |t| dt = 2/(k+2)` for even
  `k` and `0` for odd `k`; this is the closed form `EulerGram.gramEntry` used in `EulerGram.lean`.
* `integral_sq_poly` (Section 4.2, (U)): `∫_{-1}^{1} q(t)² |t| dt = qᵀ G_n q = EulerGram.gramForm n q`
  for `q(t) = Σ_{i ≤ n} q_i tⁱ`. With `EulerGram.gramU{4,6,7}` this is (U) as stated in E_proof.
* `TP q f` (Section 4.2, (T)): `f` is a real trigonometric polynomial of degree at most `q`, encoded
  as `f(θ) e^{iqθ} = p(e^{iθ})` for a complex polynomial `p` of degree at most `2q`. Closure lemmas
  (`TP.add`, `TP.mul`, `TP.cos`, ...), and `trigPoly_TP`: every `a₀ + Σ_{k=1}^{q} (a_k cos kθ +
  b_k sin kθ)` is `TP q`, so the encoding contains the classical trigonometric polynomials.
* `parseval`: `(1/2π) ∫_0^{2π} f² dθ = Σ_j |p_j|²`.
* `TP.sq_le` (E_proof (T)): `f(θ₀)² ≤ (2q+1) · (1/2π) ∫_0^{2π} f² dθ` for every `θ₀`, every `q`.
  `T_classical` is the same statement for `a₀ + Σ_{k=1}^{q} (a_k cos kθ + b_k sin kθ)`.
* `T_sharp`, `T_2q_false`: the Dirichlet kernel `D_q(θ) = Σ_{j=0}^{2q} cos((j-q)θ)` gives equality,
  so (T) with `2q` in place of `2q+1` is false, for every `q`.
* `rayMean F = (1/2π) ∫_0^{2π} ∫_{-1}^{1} F(θ, t) |t| dt dθ` (Section 2.4, ray coordinates) with
  monotonicity and continuity lemmas under explicit joint continuity hypotheses, so that no
  integral below is the junk value `0` of a non integrable function.
-/

open scoped Real ComplexConjugate
open Polynomial

namespace EulerMomentTrig

/-! ## Moments of `|t| dt` on `[-1, 1]` -/

/-- **E_proof 4.2, entries of `G_n`.** `∫_{-1}^{1} t^k |t| dt = 2/(k+2)` if `k` is even, `0` if odd. -/
theorem moment (k : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ k * |t| = if k % 2 = 0 then 2 / ((k : ℝ) + 2) else 0 := by
  have hc : Continuous (fun t : ℝ => t ^ k * |t|) := by fun_prop
  have h1 : ∫ t in (-1 : ℝ)..0, t ^ k * |t| = ∫ t in (-1 : ℝ)..0, -(t ^ (k + 1)) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonpos ht.2, pow_succ]
    ring
  have h2 : ∫ t in (0 : ℝ)..1, t ^ k * |t| = ∫ t in (0 : ℝ)..1, t ^ (k + 1) := by
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num)] at ht
    simp only [abs_of_nonneg ht.1, pow_succ]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-1) 0)
    (hc.intervalIntegrable 0 1), h1, h2, intervalIntegral.integral_neg, integral_pow, integral_pow]
  have hz : (0 : ℝ) ^ (k + 1 + 1) = 0 := zero_pow (by omega)
  have hm : (-1 : ℝ) ^ (k + 1 + 1) = (-1) ^ k := by rw [pow_succ, pow_succ]; ring
  rw [hz, hm, one_pow]
  push_cast
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_left h, (Nat.even_iff.2 h).neg_one_pow]
    ring
  · rw [ite_eq_right (by omega), (Nat.odd_iff.2 h).neg_one_pow]
    ring

/-- The moments are the closed form entries `EulerGram.gramEntry i j` of `G_n`. -/
theorem moment_gram (i j : ℕ) :
    ∫ t in (-1 : ℝ)..1, t ^ (i + j) * |t| = EulerGram.gramEntry i j := by
  rw [moment]
  simp [EulerGram.gramEntry]

/-- **E_proof 4.2, (U), the integral identity.** For `q(t) = Σ_{i ≤ n} q_i tⁱ`:
`∫_{-1}^{1} q(t)² |t| dt = qᵀ G_n q`, with `G_n` the Gram matrix of `EulerGram.lean`. -/
theorem integral_sq_poly (n : ℕ) (q : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (∑ i ∈ Finset.range (n + 1), q i * t ^ i) ^ 2 * |t|
      = EulerGram.gramForm n q := by
  have expand : ∀ t : ℝ, (∑ i ∈ Finset.range (n + 1), q i * t ^ i) ^ 2 * |t|
      = ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
          (q i * q j) * (t ^ (i + j) * |t|) := by
    intro t
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_add]
    ring
  simp_rw [expand]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => by fun_prop)).intervalIntegrable _ _)]
  unfold EulerGram.gramForm
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (by fun_prop : Continuous fun t : ℝ => q i * q j * (t ^ (i + j) * |t|)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [intervalIntegral.integral_const_mul, moment_gram]
  ring

/-! ## Trigonometric polynomials -/

/-- `TP q f`: `f` is a real trigonometric polynomial of degree at most `q`. Encoding:
`f(θ) e^{iqθ} = p(e^{iθ})` for a complex polynomial `p` of degree at most `2q`, i.e.
`f(θ) = Σ_{j=0}^{2q} p_j e^{i(j-q)θ}`. `trigPoly_TP` shows that `a₀ + Σ_{k ≤ q} (a_k cos kθ +
b_k sin kθ)` satisfies it. -/
def TP (q : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ 2 * q ∧
    ∀ θ : ℝ, (f θ : ℂ) * Complex.exp (θ * Complex.I) ^ q = p.eval (Complex.exp (θ * Complex.I))

namespace TP

lemma congr {q : ℕ} {f g : ℝ → ℝ} (h : TP q f) (hfg : ∀ θ, f θ = g θ) : TP q g := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, hp, fun θ => by rw [← hfg θ]; exact hf θ⟩

lemma mono {p q : ℕ} {f : ℝ → ℝ} (h : TP p f) (hpq : p ≤ q) : TP q f := by
  obtain ⟨P, hP, hf⟩ := h
  refine ⟨P * X ^ (q - p), ?_, fun θ => ?_⟩
  · calc (P * X ^ (q - p)).natDegree ≤ P.natDegree + (X ^ (q - p) : ℂ[X]).natDegree :=
          natDegree_mul_le
      _ ≤ 2 * p + (q - p) := by rw [natDegree_X_pow]; omega
      _ ≤ 2 * q := by omega
  · rw [eval_mul, eval_pow, eval_X, ← hf θ, mul_assoc, ← pow_add, Nat.add_sub_of_le hpq]

lemma const (a : ℝ) : TP 0 (fun _ => a) :=
  ⟨Polynomial.C (a : ℂ), by simp, fun θ => by simp⟩

lemma add {q : ℕ} {f g : ℝ → ℝ} (hf : TP q f) (hg : TP q g) : TP q (fun θ => f θ + g θ) := by
  obtain ⟨P, hP, hP'⟩ := hf
  obtain ⟨Q, hQ, hQ'⟩ := hg
  refine ⟨P + Q, (natDegree_add_le P Q).trans (max_le hP hQ), fun θ => ?_⟩
  rw [eval_add, ← hP' θ, ← hQ' θ]
  push_cast
  ring

lemma neg {q : ℕ} {f : ℝ → ℝ} (hf : TP q f) : TP q (fun θ => -f θ) := by
  obtain ⟨P, hP, hP'⟩ := hf
  refine ⟨-P, by rwa [natDegree_neg], fun θ => ?_⟩
  rw [eval_neg, ← hP' θ]
  push_cast
  ring

lemma sub {q : ℕ} {f g : ℝ → ℝ} (hf : TP q f) (hg : TP q g) : TP q (fun θ => f θ - g θ) :=
  (hf.add hg.neg).congr (fun θ => by ring)

lemma smul (c : ℝ) {q : ℕ} {f : ℝ → ℝ} (hf : TP q f) : TP q (fun θ => c * f θ) := by
  obtain ⟨P, hP, hP'⟩ := hf
  refine ⟨Polynomial.C (c : ℂ) * P, (natDegree_C_mul_le _ _).trans hP, fun θ => ?_⟩
  rw [eval_mul, eval_C, ← hP' θ]
  push_cast
  ring

lemma mul {p q : ℕ} {f g : ℝ → ℝ} (hf : TP p f) (hg : TP q g) :
    TP (p + q) (fun θ => f θ * g θ) := by
  obtain ⟨P, hP, hP'⟩ := hf
  obtain ⟨Q, hQ, hQ'⟩ := hg
  refine ⟨P * Q, natDegree_mul_le.trans (by omega), fun θ => ?_⟩
  rw [eval_mul, ← hP' θ, ← hQ' θ]
  push_cast
  ring

lemma pow {p : ℕ} {f : ℝ → ℝ} (hf : TP p f) (n : ℕ) : TP (p * n) (fun θ => f θ ^ n) := by
  induction n with
  | zero => exact ((const 1).congr (fun θ => by simp)).mono (by simp)
  | succ n ih => exact ((ih.mul hf).congr (fun θ => by ring)).mono (le_of_eq (by ring))

lemma sum {q : ℕ} {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (h : ∀ i ∈ s, TP q (g i)) :
    TP q (fun θ => ∑ i ∈ s, g i θ) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => ?_) (fun i s hi ih h => ?_)
  · exact ((const 0).mono (Nat.zero_le q)).congr (fun θ => by simp)
  · refine ((h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).congr (fun θ => ?_)
    rw [Finset.sum_insert hi]

lemma cos_mul_exp (x : ℝ) : (Real.cos x : ℂ) * Complex.exp (x * Complex.I)
    = (1 / 2) * Complex.exp (x * Complex.I) ^ 2 + 1 / 2 := by
  have h1 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp (x * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(x : ℂ) * Complex.I + x * Complex.I = 0 by ring, Complex.exp_zero]
  have h2 := Complex.two_cos (x : ℂ)
  rw [Complex.ofReal_cos]
  linear_combination (Complex.exp (x * Complex.I) / 2) * h2 + (1 / 2 : ℂ) * h1

lemma sin_mul_exp (x : ℝ) : (Real.sin x : ℂ) * Complex.exp (x * Complex.I)
    = (-Complex.I / 2) * Complex.exp (x * Complex.I) ^ 2 + Complex.I / 2 := by
  have h1 : Complex.exp (-(x : ℂ) * Complex.I) * Complex.exp (x * Complex.I) = 1 := by
    rw [← Complex.exp_add, show -(x : ℂ) * Complex.I + x * Complex.I = 0 by ring, Complex.exp_zero]
  have h2 := Complex.two_sin (x : ℂ)
  rw [Complex.ofReal_sin]
  linear_combination (Complex.exp (x * Complex.I) / 2) * h2 + (Complex.I / 2) * h1

lemma exp_pow_nat (θ : ℝ) (k : ℕ) :
    Complex.exp (θ * Complex.I) ^ k = Complex.exp (((k * θ : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- `cos kθ` is a trigonometric polynomial of degree `k`. -/
lemma cos_nat (k : ℕ) : TP k (fun θ => Real.cos (k * θ)) := by
  refine ⟨Polynomial.C (1 / 2 : ℂ) * X ^ (2 * k) + Polynomial.C (1 / 2), ?_, fun θ => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_X_pow _).le) (by simp))
  · rw [exp_pow_nat, cos_mul_exp]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← exp_pow_nat]
    ring

/-- `sin kθ` is a trigonometric polynomial of degree `k`. -/
lemma sin_nat (k : ℕ) : TP k (fun θ => Real.sin (k * θ)) := by
  refine ⟨Polynomial.C (-Complex.I / 2) * X ^ (2 * k) + Polynomial.C (Complex.I / 2), ?_,
    fun θ => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_X_pow _).le) (by simp))
  · rw [exp_pow_nat, sin_mul_exp]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [← exp_pow_nat]
    ring

lemma cos : TP 1 (fun θ => Real.cos θ) := (cos_nat 1).congr (fun θ => by simp)

lemma sin : TP 1 (fun θ => Real.sin θ) := (sin_nat 1).congr (fun θ => by simp)

/-- A trigonometric polynomial is continuous. -/
lemma continuous {q : ℕ} {f : ℝ → ℝ} (h : TP q f) : Continuous f := by
  obtain ⟨P, -, hP⟩ := h
  have he : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) := by fun_prop
  have hne : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ^ q ≠ 0 :=
    fun θ => pow_ne_zero _ (Complex.exp_ne_zero _)
  have hfe : f = fun θ : ℝ => (P.eval (Complex.exp (θ * Complex.I))
      / Complex.exp (θ * Complex.I) ^ q).re := by
    funext θ
    rw [← hP θ, mul_div_assoc, div_self (hne θ), mul_one, Complex.ofReal_re]
  rw [hfe]
  exact Complex.continuous_re.comp ((P.continuous.comp he).div₀ (he.pow q) hne)

end TP

/-! ## Parseval and (T) -/

lemma exp_pow_conj (θ : ℝ) (j k : ℕ) :
    Complex.exp (θ * Complex.I) ^ j * conj (Complex.exp (θ * Complex.I)) ^ k
      = Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ) := by
  rw [← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma integral_exp_int (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((m : ℂ) * Complex.I * θ)
      = if m = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = m * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2]
    simp

/-- **Parseval for `TP`.** If `f(θ) e^{iqθ} = p(e^{iθ})` with `deg p ≤ 2q`, then
`(1/2π) ∫_0^{2π} f² dθ = Σ_{j ≤ 2q} |p_j|²`. -/
theorem parseval {q : ℕ} {f : ℝ → ℝ} (P : ℂ[X]) (hP : P.natDegree ≤ 2 * q)
    (hf : ∀ θ : ℝ, (f θ : ℂ) * Complex.exp (θ * Complex.I) ^ q = P.eval (Complex.exp (θ * Complex.I))) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2
      = ∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖ ^ 2 := by
  have hN : P.natDegree < 2 * q + 1 := by omega
  have key : ∀ θ : ℝ, ((f θ ^ 2 : ℝ) : ℂ) = ∑ j ∈ Finset.range (2 * q + 1),
      ∑ k ∈ Finset.range (2 * q + 1),
        (P.coeff j * conj (P.coeff k)) * Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ) := by
    intro θ
    have he : Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I)) = 1 := by
      rw [Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]
      norm_num
    have h1 := hf θ
    have h2 : (f θ : ℂ) * conj (Complex.exp (θ * Complex.I)) ^ q
        = conj (P.eval (Complex.exp (θ * Complex.I))) := by
      rw [← h1, map_mul, map_pow, Complex.conj_ofReal]
    have h3 : ((f θ ^ 2 : ℝ) : ℂ) = P.eval (Complex.exp (θ * Complex.I))
        * conj (P.eval (Complex.exp (θ * Complex.I))) := by
      rw [← h2, ← h1]
      push_cast
      calc (f θ : ℂ) ^ 2
          = (f θ : ℂ) ^ 2 * (Complex.exp (θ * Complex.I) * conj (Complex.exp (θ * Complex.I))) ^ q := by
            rw [he, one_pow, mul_one]
        _ = _ := by ring
    rw [h3, eval_eq_sum_range' hN, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [map_mul, map_pow, ← exp_pow_conj]
    ring
  have hint : ∀ j k : ℕ, IntervalIntegrable (fun θ : ℝ => (P.coeff j * conj (P.coeff k)) *
      Complex.exp ((((j : ℤ) - k : ℤ) : ℂ) * Complex.I * θ)) MeasureTheory.volume 0 (2 * π) :=
    fun j k => (by fun_prop : Continuous _).intervalIntegrable _ _
  have hI : ∫ θ in (0 : ℝ)..2 * π, ((f θ ^ 2 : ℝ) : ℂ)
      = ((2 * π : ℝ) : ℂ) * ∑ j ∈ Finset.range (2 * q + 1), ((‖P.coeff j‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [key]
    rw [intervalIntegral.integral_finsetSum (fun j _ =>
      (continuous_finsetSum _ (fun k _ => by fun_prop)).intervalIntegrable _ _)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [intervalIntegral.integral_finsetSum (fun k _ => hint j k)]
    simp_rw [intervalIntegral.integral_const_mul, integral_exp_int]
    rw [Finset.sum_eq_single j]
    · rw [ite_eq_left (sub_self _), Complex.mul_conj']
      push_cast
      ring
    · intro k _ hkj
      have hne : ((j : ℤ) - k) ≠ 0 := by omega
      rw [ite_eq_right hne, mul_zero]
    · intro hj'
      exact absurd hj hj'
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hR : ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2 = 2 * π * ∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖ ^ 2 := by
    rw [intervalIntegral.integral_ofReal] at hI
    apply Complex.ofReal_injective
    rw [hI]
    push_cast
    ring
  rw [hR, ← mul_assoc, one_div, inv_mul_cancel₀ h2pi.ne', one_mul]

/-- **E_proof 4.2, (T).** A real trigonometric polynomial `f` of degree at most `q` satisfies
`f(θ₀)² ≤ (2q+1) · (1/2π) ∫_0^{2π} f² dθ` for every `θ₀` (Cauchy-Schwarz on its `2q+1`
coefficients). -/
theorem TP.sq_le {q : ℕ} {f : ℝ → ℝ} (h : TP q f) (θ₀ : ℝ) :
    f θ₀ ^ 2 ≤ (2 * (q : ℝ) + 1) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) := by
  obtain ⟨P, hP, hf⟩ := h
  rw [parseval P hP hf]
  have hN : P.natDegree < 2 * q + 1 := by omega
  have h1 : |f θ₀| ≤ ∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖ := by
    have e1 : ‖(f θ₀ : ℂ) * Complex.exp (θ₀ * Complex.I) ^ q‖ = |f θ₀| := by
      rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [← e1, hf θ₀, eval_eq_sum_range' hN]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
    rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range (2 * q + 1)) (f := fun j => ‖P.coeff j‖)
  rw [Finset.card_range] at h2
  push_cast at h2
  calc f θ₀ ^ 2 = |f θ₀| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ j ∈ Finset.range (2 * q + 1), ‖P.coeff j‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- The classical trigonometric polynomial `a₀ + Σ_{k=1}^{q} (a_k cos kθ + b_k sin kθ)`. -/
noncomputable def trigPoly (q : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + ∑ k ∈ Finset.Icc 1 q, (a k * Real.cos (k * θ) + b k * Real.sin (k * θ))

theorem trigPoly_TP (q : ℕ) (a b : ℕ → ℝ) : TP q (trigPoly q a b) := by
  refine (((TP.const (a 0)).mono (Nat.zero_le q)).add (TP.sum _ _ (fun k hk => ?_))).congr
    (fun θ => rfl)
  have hk' : k ≤ q := (Finset.mem_Icc.1 hk).2
  exact (((TP.cos_nat k).smul (a k)).add ((TP.sin_nat k).smul (b k))).mono hk'

/-- **(T) in the classical form of E_proof 4.2.** -/
theorem T_classical (q : ℕ) (a b : ℕ → ℝ) (θ₀ : ℝ) :
    trigPoly q a b θ₀ ^ 2
      ≤ (2 * (q : ℝ) + 1) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, trigPoly q a b θ ^ 2) :=
  (trigPoly_TP q a b).sq_le θ₀

/-! ## Sharpness of (T): the Dirichlet kernel -/

/-- `D_q(θ) = Σ_{j=0}^{2q} cos((j-q)θ) = 1 + 2 Σ_{k=1}^{q} cos kθ`. -/
noncomputable def dirichlet (q : ℕ) (θ : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (2 * q + 1), Real.cos (((j : ℝ) - q) * θ)

lemma dirichlet_eq (q : ℕ) (θ : ℝ) :
    (dirichlet q θ : ℂ) * Complex.exp (θ * Complex.I) ^ q
      = (∑ j ∈ Finset.range (2 * q + 1), (X : ℂ[X]) ^ j).eval (Complex.exp (θ * Complex.I)) := by
  have hcos : ∀ y : ℝ, (Real.cos y : ℂ)
      = (Complex.exp (y * Complex.I) + Complex.exp (((-y : ℝ) : ℂ) * Complex.I)) / 2 := by
    intro y
    rw [Complex.ofReal_cos, Complex.ofReal_neg, ← Complex.two_cos]
    ring
  have hrefl : ∑ j ∈ Finset.range (2 * q + 1),
        Complex.exp (((-(((j : ℝ) - q) * θ) : ℝ) : ℂ) * Complex.I)
      = ∑ j ∈ Finset.range (2 * q + 1), Complex.exp (((((j : ℝ) - q) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hj' : j ≤ 2 * q := by rw [Finset.mem_range] at hj; omega
    have hc : ((2 * q + 1 - 1 - j : ℕ) : ℝ) = 2 * (q : ℝ) - j := by
      rw [show 2 * q + 1 - 1 - j = 2 * q - j by omega, Nat.cast_sub hj']
      push_cast
      ring
    simp only [hc]
    congr 1
    push_cast
    ring
  have hsum : (dirichlet q θ : ℂ)
      = ∑ j ∈ Finset.range (2 * q + 1), Complex.exp (((((j : ℝ) - q) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [dirichlet, Complex.ofReal_sum]
    simp_rw [hcos]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hrefl]
    ring
  rw [hsum, Finset.sum_mul, eval_finsetSum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [eval_pow, eval_X, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma dirichlet_TP (q : ℕ) : TP q (dirichlet q) :=
  ⟨∑ j ∈ Finset.range (2 * q + 1), (X : ℂ[X]) ^ j,
    natDegree_sum_le_of_forall_le _ _ (fun j hj => by
      rw [natDegree_X_pow]
      rw [Finset.mem_range] at hj
      omega),
    dirichlet_eq q⟩

lemma dirichlet_mean (q : ℕ) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, dirichlet q θ ^ 2 = 2 * (q : ℝ) + 1 := by
  have hdeg : (∑ j ∈ Finset.range (2 * q + 1), (X : ℂ[X]) ^ j).natDegree ≤ 2 * q :=
    natDegree_sum_le_of_forall_le _ _ (fun j hj => by
      rw [natDegree_X_pow]
      rw [Finset.mem_range] at hj
      omega)
  rw [parseval _ hdeg (dirichlet_eq q)]
  have hc : ∀ j ∈ Finset.range (2 * q + 1),
      ‖(∑ i ∈ Finset.range (2 * q + 1), (X : ℂ[X]) ^ i).coeff j‖ ^ 2 = 1 := by
    intro j hj
    rw [finsetSum_coeff]
    simp only [coeff_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left hj]
    simp
  rw [Finset.sum_congr rfl hc]
  simp

lemma dirichlet_zero (q : ℕ) : dirichlet q 0 = 2 * (q : ℝ) + 1 := by
  simp [dirichlet]

/-- **(T) is sharp.** For every `q`, the Dirichlet kernel is a trigonometric polynomial of degree `q`
with `D_q(0)² = (2q+1) · (1/2π) ∫ D_q²` and a positive mean square. -/
theorem T_sharp (q : ℕ) : TP q (dirichlet q) ∧
    dirichlet q 0 ^ 2 = (2 * (q : ℝ) + 1) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, dirichlet q θ ^ 2) ∧
    0 < (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, dirichlet q θ ^ 2 := by
  refine ⟨dirichlet_TP q, ?_, ?_⟩
  · rw [dirichlet_mean, dirichlet_zero]
    ring
  · rw [dirichlet_mean]
    positivity

/-- **(T) with `2q` in place of `2q+1` is false**, for every `q` (Dirichlet kernel at `θ₀ = 0`). -/
theorem T_2q_false (q : ℕ) : ¬ ∀ f : ℝ → ℝ, TP q f → ∀ θ₀ : ℝ,
    f θ₀ ^ 2 ≤ (2 * (q : ℝ)) * ((1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, f θ ^ 2) := by
  intro h
  have h0 := h (dirichlet q) (dirichlet_TP q) 0
  rw [dirichlet_mean, dirichlet_zero] at h0
  nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-! ## Ray coordinates -/

/-- `(1/2π) ∫_0^{2π} ∫_{-1}^{1} F(θ, t) |t| dt dθ`: the mean over the unit disc written in the ray
coordinates `z = t (cos θ, sin θ)` of E_proof 2.4 (`|t| dt dθ/2π`). -/
noncomputable def rayMean (F : ℝ → ℝ → ℝ) : ℝ :=
  (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, ∫ t in (-1 : ℝ)..1, F θ t * |t|

/-- The inner integral is continuous in `θ` when `F` is jointly continuous. -/
lemma inner_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun θ => ∫ t in (-1 : ℝ)..1, F θ t * |t|) := by
  have h2 : Continuous (fun p : ℝ × ℝ => |p.2|) := by fun_prop
  have h : Continuous (Function.uncurry (fun θ t => F θ t * |t|)) := hF.mul h2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _

lemma rayMean_nonneg {F : ℝ → ℝ → ℝ} (h : ∀ θ t, |t| ≤ 1 → 0 ≤ F θ t) : 0 ≤ rayMean F := by
  unfold rayMean
  have hpi : 0 ≤ 1 / (2 * π) := by positivity
  refine mul_nonneg hpi (intervalIntegral.integral_nonneg (by positivity) (fun θ _ => ?_))
  refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
  exact mul_nonneg (h θ t (abs_le.2 ⟨ht.1, ht.2⟩)) (abs_nonneg t)

/-- Monotonicity of the inner integral (both integrands continuous, so both integrals are genuine). -/
lemma inner_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, |t| ≤ 1 → f t ≤ g t) :
    ∫ t in (-1 : ℝ)..1, f t * |t| ≤ ∫ t in (-1 : ℝ)..1, g t * |t| := by
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((hf.mul continuous_abs).intervalIntegrable _ _)
    ((hg.mul continuous_abs).intervalIntegrable _ _) (fun t ht => ?_)
  exact mul_le_mul_of_nonneg_right (h t (abs_le.2 ⟨ht.1, ht.2⟩)) (abs_nonneg t)

/-- A pointwise bound by inner integrals passes to the means (both sides continuous in `θ`). -/
lemma mean_le_rayMean {g : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (hg : Continuous g)
    (hF : Continuous (Function.uncurry F)) (h : ∀ θ, g θ ≤ ∫ t in (-1 : ℝ)..1, F θ t * |t|) :
    (1 / (2 * π)) * ∫ θ in (0 : ℝ)..2 * π, g θ ≤ rayMean F := by
  unfold rayMean
  have hpi : 0 ≤ 1 / (2 * π) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hpi
  exact intervalIntegral.integral_mono_on (by positivity) (hg.intervalIntegrable _ _)
    ((inner_continuous hF).intervalIntegrable _ _) (fun θ _ => h θ)

/-- Monotonicity of `rayMean` for jointly continuous integrands. -/
lemma rayMean_mono {F G : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (h : ∀ θ t, |t| ≤ 1 → F θ t ≤ G θ t) :
    rayMean F ≤ rayMean G :=
  mean_le_rayMean (inner_continuous hF) hG (fun θ => inner_mono (f := fun t => F θ t)
    (g := fun t => G θ t) (hF.comp (Continuous.prodMk_right θ))
    (hG.comp (Continuous.prodMk_right θ)) (h θ))

lemma rayMean_const_mul (c : ℝ) (F : ℝ → ℝ → ℝ) :
    rayMean (fun θ t => c * F θ t) = c * rayMean F := by
  unfold rayMean
  have h : ∀ θ, ∫ t in (-1 : ℝ)..1, c * F θ t * |t| = c * ∫ t in (-1 : ℝ)..1, F θ t * |t| := by
    intro θ
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul c _
  simp_rw [h, intervalIntegral.integral_const_mul]
  ring

end EulerMomentTrig

#print axioms EulerMomentTrig.moment
#print axioms EulerMomentTrig.moment_gram
#print axioms EulerMomentTrig.integral_sq_poly
#print axioms EulerMomentTrig.parseval
#print axioms EulerMomentTrig.TP.sq_le
#print axioms EulerMomentTrig.trigPoly_TP
#print axioms EulerMomentTrig.T_classical
#print axioms EulerMomentTrig.T_sharp
#print axioms EulerMomentTrig.T_2q_false
#print axioms EulerMomentTrig.rayMean_mono
#print axioms EulerMomentTrig.mean_le_rayMean
