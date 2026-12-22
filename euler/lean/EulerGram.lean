import Mathlib

/-!
# Inequality (U) of `E_proof.md` Section 4.2 in Gram matrix form

For a real polynomial `q(t) = Σ_{i ≤ n} q_i tⁱ` E_proof puts `‖q‖² = ∫_{-1}^{1} q(t)² |t| dt` and
`G_n = (∫_{-1}^{1} t^{i+j} |t| dt)_{i,j ≤ n}`, so that `‖q‖² = qᵀ G_n q`, and states (U):
`|q_i| ≤ γ_n ‖q‖` with `γ_n² = max_i (G_n⁻¹)_{ii}`, and the exact values `γ₄² = 192`, `γ₆² = 6480`,
`γ₇² = 29400`.

Proved here, for `n = 4, 6, 7`, with `G_n` given by its closed form (entry `2/(i+j+2)` when `i + j`
is even, `0` when odd):
* `gramU{n}`: `q_i² ≤ γ_n² · qᵀ G_n q` for every `q` and every `i ≤ n` (Gram form of (U));
* `gramInv{n}_cols`: explicit vectors `ginv{n}c i` with `G_n · ginv{n}c i = e_i`, i.e. the columns of
  `G_n⁻¹`; `gramInv{n}_diag`: their diagonal entries are at most `γ_n²`, with equality at one index;
* `gramU{n}_sharp`: equality in `gramU{n}` for a nonzero `q`, so `γ_n²` is the best constant;
* `gamma_lt`: `γ₄ < 14`, `γ₆ < 81`, `γ₇ < 172`.

Not proved in Lean (unchecked): the closed form of the entries as the integrals
`∫_{-1}^{1} t^{i+j} |t| dt`, and the identity `∫_{-1}^{1} q² |t| dt = qᵀ G_n q`.
-/

namespace EulerGram

/-- Entry `(i, j)` of `G_n` in closed form: `2/(i+j+2)` if `i + j` is even, `0` if odd. -/
noncomputable def gramEntry (i j : ℕ) : ℝ := if (i + j) % 2 = 0 then 2 / ((i : ℝ) + j + 2) else 0

/-- `qᵀ G_n q` for `q = (q 0, ..., q n)`. -/
noncomputable def gramForm (n : ℕ) (q : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), gramEntry i j * q i * q j

/-- Entry `k` of `G_n w`. -/
noncomputable def gramCol (n : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), gramEntry k j * w j

/-- `xᵀ G_4 x` written out: the entry `(i, j)` of `G_4` is `2 / (i + j + 2)` if `i + j` is even and `0` otherwise. -/
noncomputable def gramPoly4 (x0 x1 x2 x3 x4 : ℝ) : ℝ :=
  1 * x0 * x0
    + (1/2) * x0 * x2
    + (1/3) * x0 * x4
    + (1/2) * x1 * x1
    + (1/3) * x1 * x3
    + (1/2) * x2 * x0
    + (1/3) * x2 * x2
    + (1/4) * x2 * x4
    + (1/3) * x3 * x1
    + (1/4) * x3 * x3
    + (1/3) * x4 * x0
    + (1/4) * x4 * x2
    + (1/5) * x4 * x4

lemma gramForm4_eq (q : ℕ → ℝ) : gramForm 4 q = gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) := by
  simp only [gramForm, Finset.sum_range_succ, Finset.sum_range_zero, gramEntry, gramPoly4]
  norm_num
  ring

/-- `G_4` is positive semidefinite (an `L D Lᵀ` sum of squares with pivots ['1', '1/2', '1/12', '1/36', '1/180']). -/
lemma gramPoly4_nonneg (x0 x1 x2 x3 x4 : ℝ) : 0 ≤ gramPoly4 x0 x1 x2 x3 x4 := by
  have key : gramPoly4 x0 x1 x2 x3 x4 =
      1 * (1 * x0 + (1/2) * x2 + (1/3) * x4) ^ 2
      + (1/2) * (1 * x1 + (2/3) * x3) ^ 2
      + (1/12) * (1 * x2 + 1 * x4) ^ 2
      + (1/36) * (1 * x3) ^ 2
      + (1/180) * (1 * x4) ^ 2 := by
    simp only [gramPoly4]
    ring
  rw [key]
  positivity

/-- Column 0 of `G_4⁻¹`. -/
noncomputable def ginv4c0 : ℕ → ℝ
  | 0 => 9
  | 1 => 0
  | 2 => (-36)
  | 3 => 0
  | 4 => 30
  | _ => 0

/-- Column 1 of `G_4⁻¹`. -/
noncomputable def ginv4c1 : ℕ → ℝ
  | 0 => 0
  | 1 => 18
  | 2 => 0
  | 3 => (-24)
  | 4 => 0
  | _ => 0

/-- Column 2 of `G_4⁻¹`. -/
noncomputable def ginv4c2 : ℕ → ℝ
  | 0 => (-36)
  | 1 => 0
  | 2 => 192
  | 3 => 0
  | 4 => (-180)
  | _ => 0

/-- Column 3 of `G_4⁻¹`. -/
noncomputable def ginv4c3 : ℕ → ℝ
  | 0 => 0
  | 1 => (-24)
  | 2 => 0
  | 3 => 36
  | 4 => 0
  | _ => 0

/-- Column 4 of `G_4⁻¹`. -/
noncomputable def ginv4c4 : ℕ → ℝ
  | 0 => 30
  | 1 => 0
  | 2 => (-180)
  | 3 => 0
  | 4 => 180
  | _ => 0

/-- **(U) in Gram form, `n = 4`**: `q_i² ≤ 192 · qᵀ G_4 q` for every `q` and every `i ≤ 4`. -/
theorem gramU4 (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 4) : q i ^ 2 ≤ 192 * gramForm 4 q := by
  rw [gramForm4_eq]
  have h1 := gramPoly4_nonneg (q 0) (q 1) (q 2) (q 3) (q 4)
  interval_cases i
  · have h2 := gramPoly4_nonneg (q 0 - q 0 / 9 * 9) (q 1 - q 0 / 9 * 0) (q 2 - q 0 / 9 * (-36)) (q 3 - q 0 / 9 * 0) (q 4 - q 0 / 9 * 30)
    have key : 192 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 0 ^ 2
        = (192 - 9) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 9 * gramPoly4 (q 0 - q 0 / 9 * 9) (q 1 - q 0 / 9 * 0) (q 2 - q 0 / 9 * (-36)) (q 3 - q 0 / 9 * 0) (q 4 - q 0 / 9 * 30) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 1 / 18 * 0) (q 1 - q 1 / 18 * 18) (q 2 - q 1 / 18 * 0) (q 3 - q 1 / 18 * (-24)) (q 4 - q 1 / 18 * 0)
    have key : 192 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 1 ^ 2
        = (192 - 18) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 18 * gramPoly4 (q 0 - q 1 / 18 * 0) (q 1 - q 1 / 18 * 18) (q 2 - q 1 / 18 * 0) (q 3 - q 1 / 18 * (-24)) (q 4 - q 1 / 18 * 0) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 2 / 192 * (-36)) (q 1 - q 2 / 192 * 0) (q 2 - q 2 / 192 * 192) (q 3 - q 2 / 192 * 0) (q 4 - q 2 / 192 * (-180))
    have key : 192 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 2 ^ 2
        = (192 - 192) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 192 * gramPoly4 (q 0 - q 2 / 192 * (-36)) (q 1 - q 2 / 192 * 0) (q 2 - q 2 / 192 * 192) (q 3 - q 2 / 192 * 0) (q 4 - q 2 / 192 * (-180)) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 3 / 36 * 0) (q 1 - q 3 / 36 * (-24)) (q 2 - q 3 / 36 * 0) (q 3 - q 3 / 36 * 36) (q 4 - q 3 / 36 * 0)
    have key : 192 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 3 ^ 2
        = (192 - 36) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 36 * gramPoly4 (q 0 - q 3 / 36 * 0) (q 1 - q 3 / 36 * (-24)) (q 2 - q 3 / 36 * 0) (q 3 - q 3 / 36 * 36) (q 4 - q 3 / 36 * 0) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 4 / 180 * 30) (q 1 - q 4 / 180 * 0) (q 2 - q 4 / 180 * (-180)) (q 3 - q 4 / 180 * 0) (q 4 - q 4 / 180 * 180)
    have key : 192 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 4 ^ 2
        = (192 - 180) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 180 * gramPoly4 (q 0 - q 4 / 180 * 30) (q 1 - q 4 / 180 * 0) (q 2 - q 4 / 180 * (-180)) (q 3 - q 4 / 180 * 0) (q 4 - q 4 / 180 * 180) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]

/-- The vectors `ginv4c i` solve `G_4 w = e_i`, so they are the columns of `G_4⁻¹`; their `i`-th entries
(the diagonal of `G_4⁻¹`) are [9, 18, 192, 36, 180], with maximum 192 at `i = 2`. -/
theorem gramInv4_cols : (∀ k ≤ 4, gramCol 4 (ginv4c0) k = if k = 0 then 1 else 0) ∧ (∀ k ≤ 4, gramCol 4 (ginv4c1) k = if k = 1 then 1 else 0) ∧ (∀ k ≤ 4, gramCol 4 (ginv4c2) k = if k = 2 then 1 else 0) ∧ (∀ k ≤ 4, gramCol 4 (ginv4c3) k = if k = 3 then 1 else 0) ∧ (∀ k ≤ 4, gramCol 4 (ginv4c4) k = if k = 4 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv4c0, ginv4c1, ginv4c2, ginv4c3, ginv4c4] <;> norm_num

theorem gramInv4_diag : (ginv4c0 0 ≤ 192 ∧ ginv4c1 1 ≤ 192 ∧ ginv4c2 2 ≤ 192 ∧ ginv4c3 3 ≤ 192 ∧ ginv4c4 4 ≤ 192) ∧ ginv4c2 2 = 192 := by
  simp only [ginv4c0, ginv4c1, ginv4c2, ginv4c3, ginv4c4]
  norm_num

/-- Equality in `gramU4` at `i = 2` for `q = ginv4c2`: the constant 192 cannot be lowered. -/
theorem gramU4_sharp : ginv4c2 2 ^ 2 = 192 * gramForm 4 (ginv4c2) ∧ gramForm 4 (ginv4c2) ≠ 0 := by
  rw [gramForm4_eq]
  simp only [gramPoly4, ginv4c2]
  norm_num

/-- `xᵀ G_6 x` written out: the entry `(i, j)` of `G_6` is `2 / (i + j + 2)` if `i + j` is even and `0` otherwise. -/
noncomputable def gramPoly6 (x0 x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  1 * x0 * x0
    + (1/2) * x0 * x2
    + (1/3) * x0 * x4
    + (1/4) * x0 * x6
    + (1/2) * x1 * x1
    + (1/3) * x1 * x3
    + (1/4) * x1 * x5
    + (1/2) * x2 * x0
    + (1/3) * x2 * x2
    + (1/4) * x2 * x4
    + (1/5) * x2 * x6
    + (1/3) * x3 * x1
    + (1/4) * x3 * x3
    + (1/5) * x3 * x5
    + (1/3) * x4 * x0
    + (1/4) * x4 * x2
    + (1/5) * x4 * x4
    + (1/6) * x4 * x6
    + (1/4) * x5 * x1
    + (1/5) * x5 * x3
    + (1/6) * x5 * x5
    + (1/4) * x6 * x0
    + (1/5) * x6 * x2
    + (1/6) * x6 * x4
    + (1/7) * x6 * x6

lemma gramForm6_eq (q : ℕ → ℝ) : gramForm 6 q = gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) := by
  simp only [gramForm, Finset.sum_range_succ, Finset.sum_range_zero, gramEntry, gramPoly6]
  norm_num
  ring

/-- `G_6` is positive semidefinite (an `L D Lᵀ` sum of squares with pivots ['1', '1/2', '1/12', '1/36', '1/180', '1/600', '1/2800']). -/
lemma gramPoly6_nonneg (x0 x1 x2 x3 x4 x5 x6 : ℝ) : 0 ≤ gramPoly6 x0 x1 x2 x3 x4 x5 x6 := by
  have key : gramPoly6 x0 x1 x2 x3 x4 x5 x6 =
      1 * (1 * x0 + (1/2) * x2 + (1/3) * x4 + (1/4) * x6) ^ 2
      + (1/2) * (1 * x1 + (2/3) * x3 + (1/2) * x5) ^ 2
      + (1/12) * (1 * x2 + 1 * x4 + (9/10) * x6) ^ 2
      + (1/36) * (1 * x3 + (6/5) * x5) ^ 2
      + (1/180) * (1 * x4 + (3/2) * x6) ^ 2
      + (1/600) * (1 * x5) ^ 2
      + (1/2800) * (1 * x6) ^ 2 := by
    simp only [gramPoly6]
    ring
  rw [key]
  positivity

/-- Column 0 of `G_6⁻¹`. -/
noncomputable def ginv6c0 : ℕ → ℝ
  | 0 => 16
  | 1 => 0
  | 2 => (-120)
  | 3 => 0
  | 4 => 240
  | 5 => 0
  | 6 => (-140)
  | _ => 0

/-- Column 1 of `G_6⁻¹`. -/
noncomputable def ginv6c1 : ℕ → ℝ
  | 0 => 0
  | 1 => 72
  | 2 => 0
  | 3 => (-240)
  | 4 => 0
  | 5 => 180
  | 6 => 0
  | _ => 0

/-- Column 2 of `G_6⁻¹`. -/
noncomputable def ginv6c2 : ℕ → ℝ
  | 0 => (-120)
  | 1 => 0
  | 2 => 1200
  | 3 => 0
  | 4 => (-2700)
  | 5 => 0
  | 6 => 1680
  | _ => 0

/-- Column 3 of `G_6⁻¹`. -/
noncomputable def ginv6c3 : ℕ → ℝ
  | 0 => 0
  | 1 => (-240)
  | 2 => 0
  | 3 => 900
  | 4 => 0
  | 5 => (-720)
  | 6 => 0
  | _ => 0

/-- Column 4 of `G_6⁻¹`. -/
noncomputable def ginv6c4 : ℕ → ℝ
  | 0 => 240
  | 1 => 0
  | 2 => (-2700)
  | 3 => 0
  | 4 => 6480
  | 5 => 0
  | 6 => (-4200)
  | _ => 0

/-- Column 5 of `G_6⁻¹`. -/
noncomputable def ginv6c5 : ℕ → ℝ
  | 0 => 0
  | 1 => 180
  | 2 => 0
  | 3 => (-720)
  | 4 => 0
  | 5 => 600
  | 6 => 0
  | _ => 0

/-- Column 6 of `G_6⁻¹`. -/
noncomputable def ginv6c6 : ℕ → ℝ
  | 0 => (-140)
  | 1 => 0
  | 2 => 1680
  | 3 => 0
  | 4 => (-4200)
  | 5 => 0
  | 6 => 2800
  | _ => 0

/-- **(U) in Gram form, `n = 6`**: `q_i² ≤ 6480 · qᵀ G_6 q` for every `q` and every `i ≤ 6`. -/
theorem gramU6 (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 6) : q i ^ 2 ≤ 6480 * gramForm 6 q := by
  rw [gramForm6_eq]
  have h1 := gramPoly6_nonneg (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)
  interval_cases i
  · have h2 := gramPoly6_nonneg (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140))
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 0 ^ 2
        = (6480 - 16) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 16 * gramPoly6 (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 1 / 72 * 0) (q 1 - q 1 / 72 * 72) (q 2 - q 1 / 72 * 0) (q 3 - q 1 / 72 * (-240)) (q 4 - q 1 / 72 * 0) (q 5 - q 1 / 72 * 180) (q 6 - q 1 / 72 * 0)
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 1 ^ 2
        = (6480 - 72) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 72 * gramPoly6 (q 0 - q 1 / 72 * 0) (q 1 - q 1 / 72 * 72) (q 2 - q 1 / 72 * 0) (q 3 - q 1 / 72 * (-240)) (q 4 - q 1 / 72 * 0) (q 5 - q 1 / 72 * 180) (q 6 - q 1 / 72 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680)
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 2 ^ 2
        = (6480 - 1200) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 1200 * gramPoly6 (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 3 / 900 * 0) (q 1 - q 3 / 900 * (-240)) (q 2 - q 3 / 900 * 0) (q 3 - q 3 / 900 * 900) (q 4 - q 3 / 900 * 0) (q 5 - q 3 / 900 * (-720)) (q 6 - q 3 / 900 * 0)
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 3 ^ 2
        = (6480 - 900) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 900 * gramPoly6 (q 0 - q 3 / 900 * 0) (q 1 - q 3 / 900 * (-240)) (q 2 - q 3 / 900 * 0) (q 3 - q 3 / 900 * 900) (q 4 - q 3 / 900 * 0) (q 5 - q 3 / 900 * (-720)) (q 6 - q 3 / 900 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200))
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 4 ^ 2
        = (6480 - 6480) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 6480 * gramPoly6 (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 5 / 600 * 0) (q 1 - q 5 / 600 * 180) (q 2 - q 5 / 600 * 0) (q 3 - q 5 / 600 * (-720)) (q 4 - q 5 / 600 * 0) (q 5 - q 5 / 600 * 600) (q 6 - q 5 / 600 * 0)
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 5 ^ 2
        = (6480 - 600) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 600 * gramPoly6 (q 0 - q 5 / 600 * 0) (q 1 - q 5 / 600 * 180) (q 2 - q 5 / 600 * 0) (q 3 - q 5 / 600 * (-720)) (q 4 - q 5 / 600 * 0) (q 5 - q 5 / 600 * 600) (q 6 - q 5 / 600 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800)
    have key : 6480 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 6 ^ 2
        = (6480 - 2800) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 2800 * gramPoly6 (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]

/-- The vectors `ginv6c i` solve `G_6 w = e_i`, so they are the columns of `G_6⁻¹`; their `i`-th entries
(the diagonal of `G_6⁻¹`) are [16, 72, 1200, 900, 6480, 600, 2800], with maximum 6480 at `i = 4`. -/
theorem gramInv6_cols : (∀ k ≤ 6, gramCol 6 (ginv6c0) k = if k = 0 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c1) k = if k = 1 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c2) k = if k = 2 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c3) k = if k = 3 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c4) k = if k = 4 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c5) k = if k = 5 then 1 else 0) ∧ (∀ k ≤ 6, gramCol 6 (ginv6c6) k = if k = 6 then 1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k hk <;> interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv6c0, ginv6c1, ginv6c2, ginv6c3, ginv6c4, ginv6c5, ginv6c6] <;> norm_num

theorem gramInv6_diag : (ginv6c0 0 ≤ 6480 ∧ ginv6c1 1 ≤ 6480 ∧ ginv6c2 2 ≤ 6480 ∧ ginv6c3 3 ≤ 6480 ∧ ginv6c4 4 ≤ 6480 ∧ ginv6c5 5 ≤ 6480 ∧ ginv6c6 6 ≤ 6480) ∧ ginv6c4 4 = 6480 := by
  simp only [ginv6c0, ginv6c1, ginv6c2, ginv6c3, ginv6c4, ginv6c5, ginv6c6]
  norm_num

/-- Equality in `gramU6` at `i = 4` for `q = ginv6c4`: the constant 6480 cannot be lowered. -/
theorem gramU6_sharp : ginv6c4 4 ^ 2 = 6480 * gramForm 6 (ginv6c4) ∧ gramForm 6 (ginv6c4) ≠ 0 := by
  rw [gramForm6_eq]
  simp only [gramPoly6, ginv6c4]
  norm_num

/-- `xᵀ G_7 x` written out: the entry `(i, j)` of `G_7` is `2 / (i + j + 2)` if `i + j` is even and `0` otherwise. -/
noncomputable def gramPoly7 (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : ℝ :=
  1 * x0 * x0
    + (1/2) * x0 * x2
    + (1/3) * x0 * x4
    + (1/4) * x0 * x6
    + (1/2) * x1 * x1
    + (1/3) * x1 * x3
    + (1/4) * x1 * x5
    + (1/5) * x1 * x7
    + (1/2) * x2 * x0
    + (1/3) * x2 * x2
    + (1/4) * x2 * x4
    + (1/5) * x2 * x6
    + (1/3) * x3 * x1
    + (1/4) * x3 * x3
    + (1/5) * x3 * x5
    + (1/6) * x3 * x7
    + (1/3) * x4 * x0
    + (1/4) * x4 * x2
    + (1/5) * x4 * x4
    + (1/6) * x4 * x6
    + (1/4) * x5 * x1
    + (1/5) * x5 * x3
    + (1/6) * x5 * x5
    + (1/7) * x5 * x7
    + (1/4) * x6 * x0
    + (1/5) * x6 * x2
    + (1/6) * x6 * x4
    + (1/7) * x6 * x6
    + (1/5) * x7 * x1
    + (1/6) * x7 * x3
    + (1/7) * x7 * x5
    + (1/8) * x7 * x7

lemma gramForm7_eq (q : ℕ → ℝ) : gramForm 7 q = gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) := by
  simp only [gramForm, Finset.sum_range_succ, Finset.sum_range_zero, gramEntry, gramPoly7]
  norm_num
  ring

/-- `G_7` is positive semidefinite (an `L D Lᵀ` sum of squares with pivots ['1', '1/2', '1/12', '1/36', '1/180', '1/600', '1/2800', '1/9800']). -/
lemma gramPoly7_nonneg (x0 x1 x2 x3 x4 x5 x6 x7 : ℝ) : 0 ≤ gramPoly7 x0 x1 x2 x3 x4 x5 x6 x7 := by
  have key : gramPoly7 x0 x1 x2 x3 x4 x5 x6 x7 =
      1 * (1 * x0 + (1/2) * x2 + (1/3) * x4 + (1/4) * x6) ^ 2
      + (1/2) * (1 * x1 + (2/3) * x3 + (1/2) * x5 + (2/5) * x7) ^ 2
      + (1/12) * (1 * x2 + 1 * x4 + (9/10) * x6) ^ 2
      + (1/36) * (1 * x3 + (6/5) * x5 + (6/5) * x7) ^ 2
      + (1/180) * (1 * x4 + (3/2) * x6) ^ 2
      + (1/600) * (1 * x5 + (12/7) * x7) ^ 2
      + (1/2800) * (1 * x6) ^ 2
      + (1/9800) * (1 * x7) ^ 2 := by
    simp only [gramPoly7]
    ring
  rw [key]
  positivity

/-- Column 0 of `G_7⁻¹`. -/
noncomputable def ginv7c0 : ℕ → ℝ
  | 0 => 16
  | 1 => 0
  | 2 => (-120)
  | 3 => 0
  | 4 => 240
  | 5 => 0
  | 6 => (-140)
  | 7 => 0
  | _ => 0

/-- Column 1 of `G_7⁻¹`. -/
noncomputable def ginv7c1 : ℕ → ℝ
  | 0 => 0
  | 1 => 200
  | 2 => 0
  | 3 => (-1200)
  | 4 => 0
  | 5 => 2100
  | 6 => 0
  | 7 => (-1120)
  | _ => 0

/-- Column 2 of `G_7⁻¹`. -/
noncomputable def ginv7c2 : ℕ → ℝ
  | 0 => (-120)
  | 1 => 0
  | 2 => 1200
  | 3 => 0
  | 4 => (-2700)
  | 5 => 0
  | 6 => 1680
  | 7 => 0
  | _ => 0

/-- Column 3 of `G_7⁻¹`. -/
noncomputable def ginv7c3 : ℕ → ℝ
  | 0 => 0
  | 1 => (-1200)
  | 2 => 0
  | 3 => 8100
  | 4 => 0
  | 5 => (-15120)
  | 6 => 0
  | 7 => 8400
  | _ => 0

/-- Column 4 of `G_7⁻¹`. -/
noncomputable def ginv7c4 : ℕ → ℝ
  | 0 => 240
  | 1 => 0
  | 2 => (-2700)
  | 3 => 0
  | 4 => 6480
  | 5 => 0
  | 6 => (-4200)
  | 7 => 0
  | _ => 0

/-- Column 5 of `G_7⁻¹`. -/
noncomputable def ginv7c5 : ℕ → ℝ
  | 0 => 0
  | 1 => 2100
  | 2 => 0
  | 3 => (-15120)
  | 4 => 0
  | 5 => 29400
  | 6 => 0
  | 7 => (-16800)
  | _ => 0

/-- Column 6 of `G_7⁻¹`. -/
noncomputable def ginv7c6 : ℕ → ℝ
  | 0 => (-140)
  | 1 => 0
  | 2 => 1680
  | 3 => 0
  | 4 => (-4200)
  | 5 => 0
  | 6 => 2800
  | 7 => 0
  | _ => 0

/-- Column 7 of `G_7⁻¹`. -/
noncomputable def ginv7c7 : ℕ → ℝ
  | 0 => 0
  | 1 => (-1120)
  | 2 => 0
  | 3 => 8400
  | 4 => 0
  | 5 => (-16800)
  | 6 => 0
  | 7 => 9800
  | _ => 0

/-- **(U) in Gram form, `n = 7`**: `q_i² ≤ 29400 · qᵀ G_7 q` for every `q` and every `i ≤ 7`. -/
theorem gramU7 (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 7) : q i ^ 2 ≤ 29400 * gramForm 7 q := by
  rw [gramForm7_eq]
  have h1 := gramPoly7_nonneg (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7)
  interval_cases i
  · have h2 := gramPoly7_nonneg (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) (q 7 - q 0 / 16 * 0)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 0 ^ 2
        = (29400 - 16) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 16 * gramPoly7 (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) (q 7 - q 0 / 16 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 1 / 200 * 0) (q 1 - q 1 / 200 * 200) (q 2 - q 1 / 200 * 0) (q 3 - q 1 / 200 * (-1200)) (q 4 - q 1 / 200 * 0) (q 5 - q 1 / 200 * 2100) (q 6 - q 1 / 200 * 0) (q 7 - q 1 / 200 * (-1120))
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 1 ^ 2
        = (29400 - 200) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 200 * gramPoly7 (q 0 - q 1 / 200 * 0) (q 1 - q 1 / 200 * 200) (q 2 - q 1 / 200 * 0) (q 3 - q 1 / 200 * (-1200)) (q 4 - q 1 / 200 * 0) (q 5 - q 1 / 200 * 2100) (q 6 - q 1 / 200 * 0) (q 7 - q 1 / 200 * (-1120)) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) (q 7 - q 2 / 1200 * 0)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 2 ^ 2
        = (29400 - 1200) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 1200 * gramPoly7 (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) (q 7 - q 2 / 1200 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 3 / 8100 * 0) (q 1 - q 3 / 8100 * (-1200)) (q 2 - q 3 / 8100 * 0) (q 3 - q 3 / 8100 * 8100) (q 4 - q 3 / 8100 * 0) (q 5 - q 3 / 8100 * (-15120)) (q 6 - q 3 / 8100 * 0) (q 7 - q 3 / 8100 * 8400)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 3 ^ 2
        = (29400 - 8100) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 8100 * gramPoly7 (q 0 - q 3 / 8100 * 0) (q 1 - q 3 / 8100 * (-1200)) (q 2 - q 3 / 8100 * 0) (q 3 - q 3 / 8100 * 8100) (q 4 - q 3 / 8100 * 0) (q 5 - q 3 / 8100 * (-15120)) (q 6 - q 3 / 8100 * 0) (q 7 - q 3 / 8100 * 8400) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) (q 7 - q 4 / 6480 * 0)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 4 ^ 2
        = (29400 - 6480) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 6480 * gramPoly7 (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) (q 7 - q 4 / 6480 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 5 / 29400 * 0) (q 1 - q 5 / 29400 * 2100) (q 2 - q 5 / 29400 * 0) (q 3 - q 5 / 29400 * (-15120)) (q 4 - q 5 / 29400 * 0) (q 5 - q 5 / 29400 * 29400) (q 6 - q 5 / 29400 * 0) (q 7 - q 5 / 29400 * (-16800))
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 5 ^ 2
        = (29400 - 29400) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 29400 * gramPoly7 (q 0 - q 5 / 29400 * 0) (q 1 - q 5 / 29400 * 2100) (q 2 - q 5 / 29400 * 0) (q 3 - q 5 / 29400 * (-15120)) (q 4 - q 5 / 29400 * 0) (q 5 - q 5 / 29400 * 29400) (q 6 - q 5 / 29400 * 0) (q 7 - q 5 / 29400 * (-16800)) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) (q 7 - q 6 / 2800 * 0)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 6 ^ 2
        = (29400 - 2800) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 2800 * gramPoly7 (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) (q 7 - q 6 / 2800 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 7 / 9800 * 0) (q 1 - q 7 / 9800 * (-1120)) (q 2 - q 7 / 9800 * 0) (q 3 - q 7 / 9800 * 8400) (q 4 - q 7 / 9800 * 0) (q 5 - q 7 / 9800 * (-16800)) (q 6 - q 7 / 9800 * 0) (q 7 - q 7 / 9800 * 9800)
    have key : 29400 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 7 ^ 2
        = (29400 - 9800) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 9800 * gramPoly7 (q 0 - q 7 / 9800 * 0) (q 1 - q 7 / 9800 * (-1120)) (q 2 - q 7 / 9800 * 0) (q 3 - q 7 / 9800 * 8400) (q 4 - q 7 / 9800 * 0) (q 5 - q 7 / 9800 * (-16800)) (q 6 - q 7 / 9800 * 0) (q 7 - q 7 / 9800 * 9800) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]

/-- The vectors `ginv7c i` solve `G_7 w = e_i`, so they are the columns of `G_7⁻¹`; their `i`-th entries
(the diagonal of `G_7⁻¹`) are [16, 200, 1200, 8100, 6480, 29400, 2800, 9800], with maximum 29400 at `i = 5`. -/
lemma gramInv7_col0 : ∀ k ≤ 7, gramCol 7 (ginv7c0) k = if k = 0 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c0] <;> norm_num

lemma gramInv7_col1 : ∀ k ≤ 7, gramCol 7 (ginv7c1) k = if k = 1 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c1] <;> norm_num

lemma gramInv7_col2 : ∀ k ≤ 7, gramCol 7 (ginv7c2) k = if k = 2 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c2] <;> norm_num

lemma gramInv7_col3 : ∀ k ≤ 7, gramCol 7 (ginv7c3) k = if k = 3 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c3] <;> norm_num

lemma gramInv7_col4 : ∀ k ≤ 7, gramCol 7 (ginv7c4) k = if k = 4 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c4] <;> norm_num

lemma gramInv7_col5 : ∀ k ≤ 7, gramCol 7 (ginv7c5) k = if k = 5 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c5] <;> norm_num

lemma gramInv7_col6 : ∀ k ≤ 7, gramCol 7 (ginv7c6) k = if k = 6 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c6] <;> norm_num

lemma gramInv7_col7 : ∀ k ≤ 7, gramCol 7 (ginv7c7) k = if k = 7 then 1 else 0 := by
  intro k hk
  interval_cases k <;>
    simp [gramCol, Finset.sum_range_succ, gramEntry, ginv7c7] <;> norm_num

theorem gramInv7_cols : (∀ k ≤ 7, gramCol 7 (ginv7c0) k = if k = 0 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c1) k = if k = 1 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c2) k = if k = 2 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c3) k = if k = 3 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c4) k = if k = 4 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c5) k = if k = 5 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c6) k = if k = 6 then 1 else 0) ∧ (∀ k ≤ 7, gramCol 7 (ginv7c7) k = if k = 7 then 1 else 0) :=
  ⟨gramInv7_col0, gramInv7_col1, gramInv7_col2, gramInv7_col3, gramInv7_col4, gramInv7_col5, gramInv7_col6, gramInv7_col7⟩

theorem gramInv7_diag : (ginv7c0 0 ≤ 29400 ∧ ginv7c1 1 ≤ 29400 ∧ ginv7c2 2 ≤ 29400 ∧ ginv7c3 3 ≤ 29400 ∧ ginv7c4 4 ≤ 29400 ∧ ginv7c5 5 ≤ 29400 ∧ ginv7c6 6 ≤ 29400 ∧ ginv7c7 7 ≤ 29400) ∧ ginv7c5 5 = 29400 := by
  simp only [ginv7c0, ginv7c1, ginv7c2, ginv7c3, ginv7c4, ginv7c5, ginv7c6, ginv7c7]
  norm_num

/-- Equality in `gramU7` at `i = 5` for `q = ginv7c5`: the constant 29400 cannot be lowered. -/
theorem gramU7_sharp : ginv7c5 5 ^ 2 = 29400 * gramForm 7 (ginv7c5) ∧ gramForm 7 (ginv7c5) ≠ 0 := by
  rw [gramForm7_eq]
  simp only [gramPoly7, ginv7c5]
  norm_num

/-- `γ₄ < 14`, `γ₆ < 81`, `γ₇ < 172` (E_proof 4.2). -/
theorem gamma_lt : Real.sqrt 192 < 14 ∧ Real.sqrt 6480 < 81 ∧ Real.sqrt 29400 < 172 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Real.sqrt_lt' (by norm_num)] <;> norm_num

end EulerGram

#print axioms EulerGram.gramU4
#print axioms EulerGram.gramU6
#print axioms EulerGram.gramU7
#print axioms EulerGram.gramInv4_cols
#print axioms EulerGram.gramInv6_cols
#print axioms EulerGram.gramInv7_cols
#print axioms EulerGram.gramInv4_diag
#print axioms EulerGram.gramInv6_diag
#print axioms EulerGram.gramInv7_diag
#print axioms EulerGram.gramU4_sharp
#print axioms EulerGram.gramU6_sharp
#print axioms EulerGram.gramU7_sharp
#print axioms EulerGram.gamma_lt
