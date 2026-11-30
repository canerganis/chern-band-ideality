import Qgeo.BoxBound

/-!
# Computable rational enclosures and the bisection checker

Everything here is computable over `ℚ` and is evaluated by the kernel (`decide +kernel`).
The real-number meaning of each function is proved in `Qgeo/Enclosure.lean`.

* `ser t m N = ∑_{n<N} (-t)ⁿ / (2n + 2m + 1)` in Horner form; it is the partial sum of
  `I m t = ∫₀¹ s^(2m) / (1 + t s²) ds`.
* `encNeg τ k N`: enclosure of `I k (-τ)` for `0 ≤ τ < 1`.
* `encPos t k N`: enclosure of `I k t` for `0 ≤ t`, `N` even.
* `bisect ok n a b`: `ok a b`, or bisect `[a, b]` and recurse (depth `n`).
-/

namespace Qgeo

/-- `∑_{n<N} (-t)ⁿ / (2n + 2m + 1)`, Horner form. -/
def ser (t : ℚ) : ℕ → ℕ → ℚ
  | _, 0 => 0
  | m, N + 1 => 1 / (2 * (m : ℚ) + 1) - t * ser t (m + 1) N

/-- Enclosure of `I k (-τ)`, `0 ≤ τ < 1`: the remainder `τᴺ I (k+N) (-τ)` lies in
`[τᴺ/(2N+2k+1), τᴺ/((1-τ)(2N+2k+1))]`. -/
def encNeg (τ : ℚ) (k N : ℕ) : ℚ × ℚ :=
  let S := ser (-τ) k N
  let p := τ ^ N
  (S + p / (2 * ((N : ℚ) + k) + 1), S + p / ((1 - τ) * (2 * ((N : ℚ) + k) + 1)))

/-- Enclosure of `I k t`, `t ≥ 0`, `N` even: the remainder `tᴺ I (k+N) t` lies in
`[0, tᴺ/(2N+2k+1)]`. -/
def encPos (t : ℚ) (k N : ℕ) : ℚ × ℚ :=
  let S := ser t k N
  (S, S + t ^ N / (2 * ((N : ℚ) + k) + 1))

/-- Bisection driver. -/
def bisect (ok : ℚ → ℚ → Bool) : ℕ → ℚ → ℚ → Bool
  | 0, a, b => ok a b
  | n + 1, a, b => ok a b || (bisect ok n a ((a + b) / 2) && bisect ok n ((a + b) / 2) b)

/-! ## B1 -/

/-- `z = 2ⁿ w`, dividing by 2 while `z ≥ 2` (at most `f` times). -/
def red : ℕ → ℚ → ℕ × ℚ
  | 0, z => (0, z)
  | f + 1, z => if 2 ≤ z then ((red f (z / 2)).1 + 1, (red f (z / 2)).2) else (0, z)

def NL : ℕ := 12
def N3 : ℕ := 20

/-- Enclosure of `log y` for `y ≥ 1`: `log y = n log 2 + log w`, `log w = 2u L(-u²)`,
`u = (w-1)/(w+1)`, `log 2 = (2/3) L(-1/9)`. -/
def logEnc (y : ℚ) : ℚ × ℚ :=
  let r := red 30 y
  let u := (r.2 - 1) / (r.2 + 1)
  let e2 := encNeg (1 / 9) 0 NL
  let eu := encNeg (u * u) 0 NL
  (r.1 * (2 / 3 * e2.1) + 2 * u * eu.1, r.1 * (2 / 3 * e2.2) + 2 * u * eu.2)

/-- `L₃` from `L` at `t = -τ`: `L = 1 + τ/3 + τ²/5 + τ³ L₃`. -/
def l3OfL (τ ℓ : ℚ) : ℚ := (ℓ - 1 - τ / 3 - τ ^ 2 / 5) / τ ^ 3

/-- Enclosure of `L₃(-g²)` for `0 ≤ g < 1`. -/
def Menc (g : ℚ) : ℚ × ℚ :=
  if g < 1 / 2 then encNeg (g * g) 3 N3
  else
    let e := logEnc ((1 + g) / (1 - g))
    (l3OfL (g * g) (e.1 / (2 * g)), l3OfL (g * g) (e.2 / (2 * g)))

/-- `E_I(-τ, M)` as a polynomial in `(τ, M)`. -/
def EImlist : List (ℕ × ℕ × ℚ) :=
  [(0, 0, (-497/7200)), (0, 1, (5/96)), (1, 0, -(761/7200)), (1, 1, -(-101/240)),
   (2, 0, (93/800)), (2, 1, (-11/20)), (2, 2, (-1/4)), (3, 0, -(-73/800)), (3, 1, -(37/80)),
   (3, 2, -(-1/2)), (4, 0, (-17/1800)), (4, 1, (223/480)), (4, 2, (1/4)), (5, 0, -(1/75)),
   (5, 1, -(-17/120)), (5, 2, -1), (6, 0, (-1/100)), (6, 1, (1/30)), (6, 2, (1/4)),
   (7, 1, -(1/10)), (7, 2, -(-1/2)), (8, 2, (-1/4))]

/-- B1 cell test on `g ∈ [a, b]`. -/
def okB1 (a b : ℚ) : Bool :=
  decide (0 ≤ a) && decide (a ≤ b) && decide (b < 1) && decide (0 ≤ (Menc a).1) &&
    decide (hiP EImlist (a * a) (b * b) (Menc a).1 (Menc b).2 < 0)

/-! ## B2' -/

def NA : ℕ := 20

/-- `π` from Mathlib's `pi_gt_d20`, `pi_lt_d20`. -/
def piLo : ℚ := 314159265358979323846 / 10 ^ 20
def piHi : ℚ := 314159265358979323847 / 10 ^ 20

/-- Enclosure of `arctan x = x L(x²)` for `0 ≤ x`. -/
def atanSmall (x : ℚ) : ℚ × ℚ :=
  let e := encPos (x * x) 0 NA
  (x * e.1, x * e.2)

/-- Enclosure of `arctan h` for `h ≥ 1`. -/
def atanEnc (h : ℚ) : ℚ × ℚ :=
  if h < 2 then
    let e := atanSmall ((h - 1) / (h + 1))
    (piLo / 4 + e.1, piHi / 4 + e.2)
  else
    let e := atanSmall (1 / h)
    (piLo / 2 - e.2, piHi / 2 - e.1)

/-- Enclosure of `L(h²) = arctan h / h` for `h ≥ 1`. -/
def Lenc (h : ℚ) : ℚ × ℚ := ((atanEnc h).1 / h, (atanEnc h).2 / h)

/-- `W(ω, L) = L U(ω, L) + ω V(ω)` as a polynomial in `(ω, L)`. -/
def Wlist : List (ℕ × ℕ × ℚ) :=
  [(0, 1, (80/3)), (0, 2, (-32)), (1, 0, (56/9)), (1, 1, (-160/3)), (1, 2, 80),
   (2, 1, (53/3)), (2, 2, (-64)), (3, 0, (-33/2)), (3, 1, (50/3)), (3, 2, 16),
   (4, 0, (121/6)), (4, 1, (-91/12)), (5, 0, (-299/24)), (5, 1, (-1/12)), (6, 0, (47/12)),
   (7, 0, (-31/72))]

/-- B2' cell test on `h ∈ [a, b]`, `ω = 2/(1+h²)`. -/
def okB2p (a b : ℚ) : Bool :=
  decide (1 ≤ a) && decide (a ≤ b) && decide (0 ≤ (Lenc b).1) &&
    decide (0 < loP Wlist (2 / (1 + b * b)) (2 / (1 + a * a)) (Lenc b).1 (Lenc a).2)

end Qgeo
