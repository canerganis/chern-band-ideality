import Qgeo.Bernstein

/-!
# The box extremal function is admissible: `a*(box_d) = d² / 2`

`Qgeo.Bernstein` proves the upper bound `a ≤ d² / 2` (`box_isotropic_le`) and the values, zero
and Hessian of `boxExtremal d` (`boxExtremal_spec`). This file adds the missing piece: that
`boxExtremal d` has Fourier support in the box `[-d, d]²`, in the form used by `Qgeo.Bernstein`.
Together they give `IsGreatest (boxCurvatures d) (d² / 2)`.

Method: a complex valued function is a *box polynomial of bidegree `(k, l)`* if it is a finite
sum `∑ i ∈ s, a i * e^{i (p i x + q i y)}` with `|p i| ≤ k`, `|q i| ≤ l`, over any finite index
set. This class is closed under sums and products (bidegrees add), contains `cos x` in bidegree
`(1, 0)` and `cos y` in bidegree `(0, 1)`, hence `boxCore` in bidegree `(1, 1)` and any real
polynomial of degree `≤ d` in `boxCore` in bidegree `(d, d)`. The coefficients on the box are
then recovered by summing over the fibres of `i ↦ (p i, q i)`.
-/

namespace Qgeo.BoxSharp

open Qgeo.Bernstein

/-- The Fourier mode `e^{i (m x + n y)}`, written exactly as in `Qgeo.Bernstein`. -/
noncomputable def E (m n : ℤ) (x y : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))

theorem E_add (m n m' n' : ℤ) (x y : ℝ) :
    E (m + m') (n + n') x y = E m n x y * E m' n' x y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_zero (x y : ℝ) : E 0 0 x y = 1 := by
  unfold E
  simp

/-- Box polynomials of bidegree `(k, l)`, over an arbitrary finite index set. -/
abbrev TP (k l : ℕ) (f : ℝ → ℝ → ℂ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (a : ι → ℂ) (p q : ι → ℤ),
    (∀ i ∈ s, -(k : ℤ) ≤ p i ∧ p i ≤ k ∧ -(l : ℤ) ≤ q i ∧ q i ≤ l) ∧
    ∀ x y : ℝ, f x y = ∑ i ∈ s, a i * E (p i) (q i) x y

theorem TP.congr {k l : ℕ} {f g : ℝ → ℝ → ℂ} (hf : TP k l f) (h : ∀ x y, f x y = g x y) :
    TP k l g := by
  obtain ⟨ι, s, a, p, q, hb, hf⟩ := hf
  exact ⟨ι, s, a, p, q, hb, fun x y => (h x y).symm.trans (hf x y)⟩

theorem TP.mono {k l k' l' : ℕ} {f : ℝ → ℝ → ℂ} (hf : TP k l f) (hk : k ≤ k') (hl : l ≤ l') :
    TP k' l' f := by
  obtain ⟨ι, s, a, p, q, hb, hf⟩ := hf
  refine ⟨ι, s, a, p, q, fun i hi => ?_, hf⟩
  have h := hb i hi
  have hk' : (k : ℤ) ≤ k' := by exact_mod_cast hk
  have hl' : (l : ℤ) ≤ l' := by exact_mod_cast hl
  omega

theorem TP.mode (m n : ℤ) (k l : ℕ) (hm : -(k : ℤ) ≤ m ∧ m ≤ k) (hn : -(l : ℤ) ≤ n ∧ n ≤ l) :
    TP k l (fun x y => E m n x y) := by
  refine ⟨Unit, Finset.univ, fun _ => 1, fun _ => m, fun _ => n,
    fun _ _ => ⟨hm.1, hm.2, hn.1, hn.2⟩, fun x y => ?_⟩
  simp

theorem TP.const (k l : ℕ) (z : ℂ) : TP k l (fun _ _ => z) := by
  refine ⟨Unit, Finset.univ, fun _ => z, fun _ => 0, fun _ => 0,
    fun _ _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp, fun x y => ?_⟩
  simp [E_zero]

theorem TP.add {k l : ℕ} {f g : ℝ → ℝ → ℂ} (hf : TP k l f) (hg : TP k l g) :
    TP k l (fun x y => f x y + g x y) := by
  obtain ⟨ι, s, a, p, q, hb, hf⟩ := hf
  obtain ⟨κ, t, b, p', q', hb', hg⟩ := hg
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim a b, Sum.elim p p', Sum.elim q q', ?_, ?_⟩
  · intro i hi
    cases i with
    | inl i => exact hb i (by simpa using hi)
    | inr i => exact hb' i (by simpa using hi)
  · intro x y
    show f x y + g x y = _
    rw [Finset.sum_disjSum, hf, hg]
    rfl

theorem TP.mul {k l k' l' : ℕ} {f g : ℝ → ℝ → ℂ} (hf : TP k l f) (hg : TP k' l' g) :
    TP (k + k') (l + l') (fun x y => f x y * g x y) := by
  obtain ⟨ι, s, a, p, q, hb, hf⟩ := hf
  obtain ⟨κ, t, b, p', q', hb', hg⟩ := hg
  refine ⟨ι × κ, s ×ˢ t, fun i => a i.1 * b i.2, fun i => p i.1 + p' i.2,
    fun i => q i.1 + q' i.2, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_product] at hi
    have h1 := hb _ hi.1
    have h2 := hb' _ hi.2
    push_cast
    omega
  · intro x y
    show f x y * g x y = _
    rw [hf, hg, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [E_add]
    ring

theorem TP.smul {k l : ℕ} {f : ℝ → ℝ → ℂ} (z : ℂ) (hf : TP k l f) :
    TP k l (fun x y => z * f x y) := by
  have h := TP.mul (TP.const 0 0 z) hf
  rw [zero_add, zero_add] at h
  exact h

theorem TP.sum_range {k l : ℕ} (N : ℕ) (g : ℕ → ℝ → ℝ → ℂ)
    (hg : ∀ i < N, TP k l (g i)) :
    TP k l (fun x y => ∑ i ∈ Finset.range N, g i x y) := by
  induction N with
  | zero => exact (TP.const k l 0).congr (fun x y => by simp)
  | succ N ih =>
    have h1 := ih (fun i hi => hg i (by omega))
    have h2 := hg N (by omega)
    exact (TP.add h1 h2).congr (fun x y => by rw [Finset.sum_range_succ])

theorem TP.cos_fst : TP 1 0 (fun x _ => Complex.cos (x : ℂ)) := by
  have h := TP.add (TP.smul (1 / 2 : ℂ) (TP.mode 1 0 1 0 (by omega) (by omega)))
    (TP.smul (1 / 2 : ℂ) (TP.mode (-1) 0 1 0 (by omega) (by omega)))
  refine h.congr (fun x y => ?_)
  have h1 : E 1 0 x y = Complex.exp ((x : ℂ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  have h2 : E (-1) 0 x y = Complex.exp (-(x : ℂ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  have h3 := Complex.two_cos (x : ℂ)
  show (1 / 2 : ℂ) * E 1 0 x y + (1 / 2 : ℂ) * E (-1) 0 x y = Complex.cos (x : ℂ)
  rw [h1, h2]
  linear_combination (-1 / 2 : ℂ) * h3

theorem TP.cos_snd : TP 0 1 (fun _ y => Complex.cos (y : ℂ)) := by
  have h := TP.add (TP.smul (1 / 2 : ℂ) (TP.mode 0 1 0 1 (by omega) (by omega)))
    (TP.smul (1 / 2 : ℂ) (TP.mode 0 (-1) 0 1 (by omega) (by omega)))
  refine h.congr (fun x y => ?_)
  have h1 : E 0 1 x y = Complex.exp ((y : ℂ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  have h2 : E 0 (-1) x y = Complex.exp (-(y : ℂ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  have h3 := Complex.two_cos (y : ℂ)
  show (1 / 2 : ℂ) * E 0 1 x y + (1 / 2 : ℂ) * E 0 (-1) x y = Complex.cos (y : ℂ)
  rw [h1, h2]
  linear_combination (-1 / 2 : ℂ) * h3

theorem TP.core : TP 1 1 (fun x y => ((Qgeo.Bernstein.boxCore x y : ℝ) : ℂ)) := by
  have hx : TP 1 0 (fun x y => 1 + Complex.cos (x : ℂ)) := TP.add (TP.const 1 0 1) TP.cos_fst
  have hy : TP 0 1 (fun x y => 1 + Complex.cos (y : ℂ)) := TP.add (TP.const 0 1 1) TP.cos_snd
  have h := TP.add (TP.smul (1 / 2 : ℂ) ((TP.mul hx hy).mono (le_refl _) (le_refl _)))
    (TP.const (1 + 0) (0 + 1) (-1))
  have h' : TP 1 1 _ := h.mono (by norm_num) (by norm_num)
  refine h'.congr (fun x y => ?_)
  unfold Qgeo.Bernstein.boxCore
  push_cast
  ring

theorem TP.pow {g : ℝ → ℝ → ℝ} (hg : TP 1 1 (fun x y => ((g x y : ℝ) : ℂ))) (j : ℕ) :
    TP j j (fun x y => ((g x y : ℝ) : ℂ) ^ j) := by
  induction j with
  | zero => exact (TP.const 0 0 1).congr (fun x y => by simp)
  | succ j ih => exact (TP.mul ih hg).congr (fun x y => by ring)

theorem TP.poly_eval (d : ℕ) (P : Polynomial ℝ) (hP : P.natDegree ≤ d) {g : ℝ → ℝ → ℝ}
    (hg : TP 1 1 (fun x y => ((g x y : ℝ) : ℂ))) :
    TP d d (fun x y => ((P.eval (g x y) : ℝ) : ℂ)) := by
  have h := TP.sum_range (k := d) (l := d) (P.natDegree + 1)
    (fun i x y => (P.coeff i : ℂ) * ((g x y : ℝ) : ℂ) ^ i)
    (fun i hi => TP.smul _ ((TP.pow hg i).mono (by omega) (by omega)))
  refine h.congr (fun x y => ?_)
  rw [Polynomial.eval_eq_sum_range]
  push_cast
  rfl

theorem TP.extremal (d : ℕ) :
    TP d d (fun x y => ((Qgeo.Bernstein.boxExtremal d x y : ℝ) : ℂ)) := by
  have hT : (Polynomial.Chebyshev.T ℝ (d : ℤ)).natDegree ≤ d := by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  have h := TP.add (TP.const d d (1 / 2 : ℂ))
    (TP.smul (-1 / 2 : ℂ) (TP.poly_eval d _ hT TP.core))
  refine h.congr (fun x y => ?_)
  unfold Qgeo.Bernstein.boxExtremal
  push_cast
  ring

/-- Recovering box coefficients: a real function that is a box polynomial of bidegree `(d, d)`
has the form used by `Qgeo.Bernstein`. -/
theorem TP.to_box {d : ℕ} {F : ℝ → ℝ → ℝ} (h : TP d d (fun x y => ((F x y : ℝ) : ℂ))) :
    ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, F x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re := by
  obtain ⟨ι, s, a, p, q, hb, hf0⟩ := h
  have hf : ∀ x y : ℝ, ((F x y : ℝ) : ℂ) = ∑ i ∈ s, a i * E (p i) (q i) x y := hf0
  have hmaps : ∀ i ∈ s, (fun i => (p i, q i)) i
      ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) ×ˢ Finset.Icc (-(d : ℤ)) (d : ℤ) := by
    intro i hi
    have h := hb i hi
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  refine ⟨fun m n => ∑ i ∈ s with (p i, q i) = (m, n), a i, fun x y => ?_⟩
  have key : ((F x y : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (∑ i ∈ s with (p i, q i) = (m, n), a i) * E m n x y := by
    rw [hf x y, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun n _ => ?_))
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    have h2 := hi.2
    simp only [Prod.mk.injEq] at h2
    rw [h2.1, h2.2]
  have hre : F x y = ((F x y : ℝ) : ℂ).re := (Complex.ofReal_re _).symm
  rw [hre, key]
  simp only [Complex.re_sum]
  rfl

/-- `boxExtremal d` has Fourier support in the box `[-d, d]²`, in the form used by
`Qgeo.Bernstein`. -/
theorem boxExtremal_box_support (d : ℕ) :
    ∃ c : ℤ → ℤ → ℂ, ∀ x y : ℝ, Qgeo.Bernstein.boxExtremal d x y
      = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re :=
  TP.to_box (TP.extremal d)

/-- The set of isotropic Hessian values at a zero of an admissible function of range `d`. -/
def boxCurvatures (d : ℕ) : Set ℝ :=
  {a | ∃ (c : ℤ → ℤ → ℂ) (f : ℝ → ℝ → ℝ) (x₀ y₀ : ℝ),
      (∀ x y : ℝ, f x y
        = ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), ∑ n ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (c m n * Complex.exp (Complex.I * ((m : ℂ) * (x : ℂ) + (n : ℂ) * (y : ℂ)))).re) ∧
      (∀ x y : ℝ, 0 ≤ f x y) ∧ (∀ x y : ℝ, f x y ≤ 1) ∧ f x₀ y₀ = 0 ∧
      deriv (deriv (fun x : ℝ => f x y₀)) x₀ = a ∧
      deriv (deriv (fun y : ℝ => f x₀ y)) y₀ = a ∧
      deriv (fun y : ℝ => deriv (fun x : ℝ => f x y) x₀) y₀ = 0 ∧
      deriv (fun x : ℝ => deriv (fun y : ℝ => f x y) y₀) x₀ = 0}

/-- `a*(box_d) = d² / 2`: the value is an upper bound for every admissible function and it is
attained. -/
theorem boxCurvatures_isGreatest (d : ℕ) : IsGreatest (boxCurvatures d) ((d : ℝ) ^ 2 / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := boxExtremal_box_support d
    obtain ⟨h0, h1, hz, hxx, hyy, hxy, hyx⟩ := Qgeo.Bernstein.boxExtremal_spec d
    unfold boxCurvatures
    rw [Set.mem_ofPred_eq]
    exact ⟨c, Qgeo.Bernstein.boxExtremal d, 0, 0, hc, h0, h1, hz, hxx, hyy, hxy, hyx⟩
  · rw [mem_upperBounds]
    intro a ha
    unfold boxCurvatures at ha
    rw [Set.mem_ofPred_eq] at ha
    obtain ⟨c, f, x₀, y₀, hf, h0, h1, hz, hxx, hyy, -, -⟩ := ha
    exact Qgeo.Bernstein.box_isotropic_le d c f hf h0 h1 x₀ y₀ hz a hxx hyy

end Qgeo.BoxSharp

#print axioms Qgeo.BoxSharp.boxExtremal_box_support
#print axioms Qgeo.BoxSharp.boxCurvatures_isGreatest
