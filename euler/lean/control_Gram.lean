import Qgeo.EulerGram

/-!
Wrong-statement controls for `EulerGram.lean`: `gramU4`, `gramU6`, `gramU7` with `γ_n²` lowered by one
(`191`, `6479`, `29399`), same proof. Each must fail, at the extremal index only (`i = 2`, `4`, `5`):
by `gramU{n}_sharp` the lowered statements are false.
-/

namespace EulerGram

/-- CONTROL: `gramU4` with `192` replaced by `191`. -/
theorem gramU4_low (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 4) : q i ^ 2 ≤ 191 * gramForm 4 q := by
  rw [gramForm4_eq]
  have h1 := gramPoly4_nonneg (q 0) (q 1) (q 2) (q 3) (q 4)
  interval_cases i
  · have h2 := gramPoly4_nonneg (q 0 - q 0 / 9 * 9) (q 1 - q 0 / 9 * 0) (q 2 - q 0 / 9 * (-36)) (q 3 - q 0 / 9 * 0) (q 4 - q 0 / 9 * 30)
    have key : 191 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 0 ^ 2
        = (191 - 9) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 9 * gramPoly4 (q 0 - q 0 / 9 * 9) (q 1 - q 0 / 9 * 0) (q 2 - q 0 / 9 * (-36)) (q 3 - q 0 / 9 * 0) (q 4 - q 0 / 9 * 30) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 1 / 18 * 0) (q 1 - q 1 / 18 * 18) (q 2 - q 1 / 18 * 0) (q 3 - q 1 / 18 * (-24)) (q 4 - q 1 / 18 * 0)
    have key : 191 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 1 ^ 2
        = (191 - 18) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 18 * gramPoly4 (q 0 - q 1 / 18 * 0) (q 1 - q 1 / 18 * 18) (q 2 - q 1 / 18 * 0) (q 3 - q 1 / 18 * (-24)) (q 4 - q 1 / 18 * 0) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 2 / 192 * (-36)) (q 1 - q 2 / 192 * 0) (q 2 - q 2 / 192 * 192) (q 3 - q 2 / 192 * 0) (q 4 - q 2 / 192 * (-180))
    have key : 191 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 2 ^ 2
        = (191 - 192) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 192 * gramPoly4 (q 0 - q 2 / 192 * (-36)) (q 1 - q 2 / 192 * 0) (q 2 - q 2 / 192 * 192) (q 3 - q 2 / 192 * 0) (q 4 - q 2 / 192 * (-180)) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 3 / 36 * 0) (q 1 - q 3 / 36 * (-24)) (q 2 - q 3 / 36 * 0) (q 3 - q 3 / 36 * 36) (q 4 - q 3 / 36 * 0)
    have key : 191 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 3 ^ 2
        = (191 - 36) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 36 * gramPoly4 (q 0 - q 3 / 36 * 0) (q 1 - q 3 / 36 * (-24)) (q 2 - q 3 / 36 * 0) (q 3 - q 3 / 36 * 36) (q 4 - q 3 / 36 * 0) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly4_nonneg (q 0 - q 4 / 180 * 30) (q 1 - q 4 / 180 * 0) (q 2 - q 4 / 180 * (-180)) (q 3 - q 4 / 180 * 0) (q 4 - q 4 / 180 * 180)
    have key : 191 * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) - q 4 ^ 2
        = (191 - 180) * gramPoly4 (q 0) (q 1) (q 2) (q 3) (q 4) + 180 * gramPoly4 (q 0 - q 4 / 180 * 30) (q 1 - q 4 / 180 * 0) (q 2 - q 4 / 180 * (-180)) (q 3 - q 4 / 180 * 0) (q 4 - q 4 / 180 * 180) := by
      simp only [gramPoly4]
      ring
    linarith [key, h1, h2]

/-- CONTROL: `gramU6` with `6480` replaced by `6479`. -/
theorem gramU6_low (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 6) : q i ^ 2 ≤ 6479 * gramForm 6 q := by
  rw [gramForm6_eq]
  have h1 := gramPoly6_nonneg (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6)
  interval_cases i
  · have h2 := gramPoly6_nonneg (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140))
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 0 ^ 2
        = (6479 - 16) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 16 * gramPoly6 (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 1 / 72 * 0) (q 1 - q 1 / 72 * 72) (q 2 - q 1 / 72 * 0) (q 3 - q 1 / 72 * (-240)) (q 4 - q 1 / 72 * 0) (q 5 - q 1 / 72 * 180) (q 6 - q 1 / 72 * 0)
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 1 ^ 2
        = (6479 - 72) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 72 * gramPoly6 (q 0 - q 1 / 72 * 0) (q 1 - q 1 / 72 * 72) (q 2 - q 1 / 72 * 0) (q 3 - q 1 / 72 * (-240)) (q 4 - q 1 / 72 * 0) (q 5 - q 1 / 72 * 180) (q 6 - q 1 / 72 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680)
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 2 ^ 2
        = (6479 - 1200) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 1200 * gramPoly6 (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 3 / 900 * 0) (q 1 - q 3 / 900 * (-240)) (q 2 - q 3 / 900 * 0) (q 3 - q 3 / 900 * 900) (q 4 - q 3 / 900 * 0) (q 5 - q 3 / 900 * (-720)) (q 6 - q 3 / 900 * 0)
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 3 ^ 2
        = (6479 - 900) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 900 * gramPoly6 (q 0 - q 3 / 900 * 0) (q 1 - q 3 / 900 * (-240)) (q 2 - q 3 / 900 * 0) (q 3 - q 3 / 900 * 900) (q 4 - q 3 / 900 * 0) (q 5 - q 3 / 900 * (-720)) (q 6 - q 3 / 900 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200))
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 4 ^ 2
        = (6479 - 6480) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 6480 * gramPoly6 (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 5 / 600 * 0) (q 1 - q 5 / 600 * 180) (q 2 - q 5 / 600 * 0) (q 3 - q 5 / 600 * (-720)) (q 4 - q 5 / 600 * 0) (q 5 - q 5 / 600 * 600) (q 6 - q 5 / 600 * 0)
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 5 ^ 2
        = (6479 - 600) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 600 * gramPoly6 (q 0 - q 5 / 600 * 0) (q 1 - q 5 / 600 * 180) (q 2 - q 5 / 600 * 0) (q 3 - q 5 / 600 * (-720)) (q 4 - q 5 / 600 * 0) (q 5 - q 5 / 600 * 600) (q 6 - q 5 / 600 * 0) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly6_nonneg (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800)
    have key : 6479 * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) - q 6 ^ 2
        = (6479 - 2800) * gramPoly6 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) + 2800 * gramPoly6 (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) := by
      simp only [gramPoly6]
      ring
    linarith [key, h1, h2]

/-- CONTROL: `gramU7` with `29400` replaced by `29399`. -/
theorem gramU7_low (q : ℕ → ℝ) (i : ℕ) (hi : i ≤ 7) : q i ^ 2 ≤ 29399 * gramForm 7 q := by
  rw [gramForm7_eq]
  have h1 := gramPoly7_nonneg (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7)
  interval_cases i
  · have h2 := gramPoly7_nonneg (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) (q 7 - q 0 / 16 * 0)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 0 ^ 2
        = (29399 - 16) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 16 * gramPoly7 (q 0 - q 0 / 16 * 16) (q 1 - q 0 / 16 * 0) (q 2 - q 0 / 16 * (-120)) (q 3 - q 0 / 16 * 0) (q 4 - q 0 / 16 * 240) (q 5 - q 0 / 16 * 0) (q 6 - q 0 / 16 * (-140)) (q 7 - q 0 / 16 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 1 / 200 * 0) (q 1 - q 1 / 200 * 200) (q 2 - q 1 / 200 * 0) (q 3 - q 1 / 200 * (-1200)) (q 4 - q 1 / 200 * 0) (q 5 - q 1 / 200 * 2100) (q 6 - q 1 / 200 * 0) (q 7 - q 1 / 200 * (-1120))
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 1 ^ 2
        = (29399 - 200) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 200 * gramPoly7 (q 0 - q 1 / 200 * 0) (q 1 - q 1 / 200 * 200) (q 2 - q 1 / 200 * 0) (q 3 - q 1 / 200 * (-1200)) (q 4 - q 1 / 200 * 0) (q 5 - q 1 / 200 * 2100) (q 6 - q 1 / 200 * 0) (q 7 - q 1 / 200 * (-1120)) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) (q 7 - q 2 / 1200 * 0)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 2 ^ 2
        = (29399 - 1200) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 1200 * gramPoly7 (q 0 - q 2 / 1200 * (-120)) (q 1 - q 2 / 1200 * 0) (q 2 - q 2 / 1200 * 1200) (q 3 - q 2 / 1200 * 0) (q 4 - q 2 / 1200 * (-2700)) (q 5 - q 2 / 1200 * 0) (q 6 - q 2 / 1200 * 1680) (q 7 - q 2 / 1200 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 3 / 8100 * 0) (q 1 - q 3 / 8100 * (-1200)) (q 2 - q 3 / 8100 * 0) (q 3 - q 3 / 8100 * 8100) (q 4 - q 3 / 8100 * 0) (q 5 - q 3 / 8100 * (-15120)) (q 6 - q 3 / 8100 * 0) (q 7 - q 3 / 8100 * 8400)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 3 ^ 2
        = (29399 - 8100) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 8100 * gramPoly7 (q 0 - q 3 / 8100 * 0) (q 1 - q 3 / 8100 * (-1200)) (q 2 - q 3 / 8100 * 0) (q 3 - q 3 / 8100 * 8100) (q 4 - q 3 / 8100 * 0) (q 5 - q 3 / 8100 * (-15120)) (q 6 - q 3 / 8100 * 0) (q 7 - q 3 / 8100 * 8400) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) (q 7 - q 4 / 6480 * 0)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 4 ^ 2
        = (29399 - 6480) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 6480 * gramPoly7 (q 0 - q 4 / 6480 * 240) (q 1 - q 4 / 6480 * 0) (q 2 - q 4 / 6480 * (-2700)) (q 3 - q 4 / 6480 * 0) (q 4 - q 4 / 6480 * 6480) (q 5 - q 4 / 6480 * 0) (q 6 - q 4 / 6480 * (-4200)) (q 7 - q 4 / 6480 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 5 / 29400 * 0) (q 1 - q 5 / 29400 * 2100) (q 2 - q 5 / 29400 * 0) (q 3 - q 5 / 29400 * (-15120)) (q 4 - q 5 / 29400 * 0) (q 5 - q 5 / 29400 * 29400) (q 6 - q 5 / 29400 * 0) (q 7 - q 5 / 29400 * (-16800))
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 5 ^ 2
        = (29399 - 29400) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 29400 * gramPoly7 (q 0 - q 5 / 29400 * 0) (q 1 - q 5 / 29400 * 2100) (q 2 - q 5 / 29400 * 0) (q 3 - q 5 / 29400 * (-15120)) (q 4 - q 5 / 29400 * 0) (q 5 - q 5 / 29400 * 29400) (q 6 - q 5 / 29400 * 0) (q 7 - q 5 / 29400 * (-16800)) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) (q 7 - q 6 / 2800 * 0)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 6 ^ 2
        = (29399 - 2800) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 2800 * gramPoly7 (q 0 - q 6 / 2800 * (-140)) (q 1 - q 6 / 2800 * 0) (q 2 - q 6 / 2800 * 1680) (q 3 - q 6 / 2800 * 0) (q 4 - q 6 / 2800 * (-4200)) (q 5 - q 6 / 2800 * 0) (q 6 - q 6 / 2800 * 2800) (q 7 - q 6 / 2800 * 0) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]
  · have h2 := gramPoly7_nonneg (q 0 - q 7 / 9800 * 0) (q 1 - q 7 / 9800 * (-1120)) (q 2 - q 7 / 9800 * 0) (q 3 - q 7 / 9800 * 8400) (q 4 - q 7 / 9800 * 0) (q 5 - q 7 / 9800 * (-16800)) (q 6 - q 7 / 9800 * 0) (q 7 - q 7 / 9800 * 9800)
    have key : 29399 * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) - q 7 ^ 2
        = (29399 - 9800) * gramPoly7 (q 0) (q 1) (q 2) (q 3) (q 4) (q 5) (q 6) (q 7) + 9800 * gramPoly7 (q 0 - q 7 / 9800 * 0) (q 1 - q 7 / 9800 * (-1120)) (q 2 - q 7 / 9800 * 0) (q 3 - q 7 / 9800 * 8400) (q 4 - q 7 / 9800 * 0) (q 5 - q 7 / 9800 * (-16800)) (q 6 - q 7 / 9800 * 0) (q 7 - q 7 / 9800 * 9800) := by
      simp only [gramPoly7]
      ring
    linarith [key, h1, h2]

end EulerGram
