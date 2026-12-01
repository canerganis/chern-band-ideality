# qgeo Lean: status (2026-12-01, main theorem proved)

Goal: Lean 4 + Mathlib proof of Proposition `appK:prop5` of `qgeo/paper/app_kappa1.tex`:
`κ(A) > 31/48` for `A > 0`, `A ≠ 1/2`, with `L` defined as the integral and `j0, j1, j2` the
closed forms of Lemma `appK:closed`.

**Done.** `Qgeo.kappa_gt` is proved with no `sorry`, no new axiom, no `native_decide`:

```
'Qgeo.kappa_B2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_region_I' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_region_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappat_min' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappa_tendsto_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Toolchain: Lean 4.36.0, Mathlib tag `v4.36.0`. Build (PowerShell). Measured 2026-12-01: 5 minutes
for a full rebuild of the project after a change to `Qgeo/Defs.lean` (Mathlib from the cache):

```
$env:PATH = "<home>\.elan\bin;" + $env:PATH
cd "<home>\Projects\New materials formula\lean"
lake exe cache get   # only once, fetches the Mathlib build cache
lake build
```

## What is proved, what is only stated

Proved: the inequality for the definitions in `Qgeo/Defs.lean` (about 40 lines, the only thing a
reader has to trust besides Lean and Mathlib), and (later link, end of this file) the same
inequality with `Φ` taken from the torus integral `J(A,b)` (`Qgeo/Torus.lean` definitions,
`kappaInt_gt`). Lemma `appK:sym`, Lemma `appK:cubic` and the `A = 0` value are proved in
`Qgeo/Sym*.lean` (see `SYM_STATUS.md`). Not formalized, and not claimed: the reduction from the
band problem (Proposition `appK:R`, the bubble steps of Lemma `appK:A0`).

The equality case is in `Equality.lean` (optional variant): `κt` uses the forms of eq. `appK:33`
(`A j_k = ρ̂_k - A² σ̂_k t L₃`), which are defined at `A = 1/2`. Proved: `κt = κ` for `A ≠ 1/2`,
`κt(1/2) = 31/48`, `kappat_min` (`31/48 ≤ κt A` for `A > 0`, equality iff `A = 1/2`, the full
Proposition `appK:prop5`), and `kappa_tendsto_half` (the closed-form `κ` tends to `31/48` as
`A → 1/2`), via `|L₃(t) - 1/7| ≤ (2/9)|t|`.

## Files

| File | Content |
|---|---|
| `Defs.lean` | `L`, `j0`, `j1`, `j2`, `Φ`, `κ` |
| `PartA.lean` | eq. `appK:32`, `appK:33`, `E_I`, `E_II`, `W = LU + ωV`, `Y₁` (all identities of Part A) |
| `BoxBound.lean` | corner bounds of a polynomial on a box, soundness |
| `RegionB2.lean` | B2, `1/2 < A ≤ 1` (one box, no transcendental enclosure) |
| `Checker.lean` | computable `ℚ` enclosures and the bisection checker |
| `Integrals.lean` | `I m t = ∫₀¹ s^(2m)/(1+ts²)`: step identity, partial sums, bounds, monotonicity |
| `Enclosure.lean` | `2g L(-g²) = log((1+g)/(1-g))`, `h L(h²) = arctan h` (FTC), soundness of every enclosure and of the bisection |
| `Cert.lean` | `certB1`, `certB2p`: the checkers run by `decide +kernel` |
| `Regions.lean` | B1, B3, B2', B4, `j₂ > 0` on `(0,1/2)` and `(1,∞)`, assembly of the two regions |
| `Main.lean` | `Qgeo.kappa_gt` and `#print axioms` |
| `Equality.lean` | the `A = 1/2` variant: `kappat_min`, `kappa_tendsto_half` |

## How the pieces are done (deviations from `cert_kappa1.py`)

| Piece | Lean | Certificate |
|---|---|---|
| B3 `0 < A ≤ 199/20000` | one box, `Λ = A L ≤ (199/20000)·2.134 + 1/42` from the finite geometric expansion | `Λ₀` from `ln 200` |
| B1 `[199/20000, 1/2)` | bisection in `g ∈ [0, 99/100]`; `L₃(-g²)` by its series for `g < 1/2`, through `log` (argument reduction by powers of 2, `log 2 = (2/3) L(-1/9)`) for `g ≥ 1/2`; 519 cells, simulated: same cells as the certificate | `artanh` series |
| B2 `(1/2, 1]` | one box `[0,1] × [0,1/7]` | `M ∈ [L₃(1), 1/7]` |
| B2' `(1, 65/2]` | bisection in `h ∈ [1, 8]`, `arctan` reduced as in the appendix, `π` from Mathlib `pi_gt_d20`, `pi_lt_d20`; 103 cells (simulated) | `π` from Machin |
| B4 `A ≥ 65/2` | one box, `L ≤ L(64) = arctan 8 / 8 < π/16 < 1/5` | `L₁ = arctan(8)/8` enclosed |
| `j₂ > 0` | from the closed forms (`A j₂ = ρ̂₂ - A²σ̂₂ t L₃`, `ρ̂₂ ≥ 2/3`, the `L₃` term `≤ 1/7`) on `(0,1/2)`; from `L ≥ 0` on `(1,∞)` | taken from the integral representation |

Every side condition the soundness proofs need (`0 ≤ a ≤ b < 1`, lower ends of boxes `≥ 0`) is
tested inside the `Bool` checker, so nothing about the cell list is assumed.

## Findings

No error found. What that covers: the Part A identities and the five sign conditions B1 to B4 of
Step 3 are proved independently in Lean, and `Defs.lean` was compared line by line with Lemma
`appK:closed`, Definition `appK:defkappa` and the definition of `L_n` in the appendix. What it
does not cover: the code of `cert_kappa1.py` was not audited (its enclosures are replaced, not
re-run); the appendix's hand bound for `Λ₀` (the `x ln(2/x)` argument) was replaced by the
log-free bound, not verified. Two inputs the appendix takes from outside the closed forms are
proved here from the definitions: `j₂ > 0` (the certificate does not check it) and the
monotonicity and a priori bounds of `L`, `L₃`.

Cell counts: Lean only proves that each bisection returns `true`. The counts come from Python
mirrors of the same algorithm with the same parameters: B1 519 cells, smallest margin about
`1.49e-5` near `g ≈ 0.984` (`sim/simB1log.py 12 20 30`), B2' 103 cells, smallest margin about
`0.0216` (`sim/simB2p.py`, `N = 20`), the same counts as the certificate.

Simulation scripts used to choose the method: `sim/simB1log.py` (the B1 checker as implemented),
`sim/simB2p.py`, `sim/simB34.py`; `sim/simB1.py`, `sim/simB1b.py` are the rejected pure-series
variant for B1 (it needs 400 to 700 terms per point).

# Next link: `J(A,b)` from the torus integral (done, 2026-12-01)

The assumption that `j0, j1, j2` equal the torus integrals is removed. New theorems, all with
only the three standard axioms:

```
'Qgeo.J_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.J_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappaInt_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Qgeo.kappaInt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
```

* `J_closed`: Lemma `appK:closed`, `J(A,b)/π = j₀ + j₁ b + j₂ b²` for `A > 0`, `A ≠ 1/2`, where
  `J(A,b) = ∫_{[-π,π]²} |∂_z(q_b/p_A)|² d²k` with `∂_z = (∂_x - i∂_y)/2` via `deriv`.
* `J_integrable`: the density is integrable, so `J` is a genuine Lebesgue integral.
* `Jint_eq_jt`: the same for every real `A > 0` in the form of eq. `appK:33` (valid at `A = 1/2`).
* `J_half`, `J_half_min`, `J_half_ge`: Proposition 3.2 (`prop:J`), `J(b)/π = 23/40 - 22/15 b +
  32/15 b²` at `A = 1/2`, minimum `31π/96` at `b = 11/32`. No residue calculus: it comes out of the
  analytic continuation.
* `kappaInt_gt`: `max(2,4A) · inf_b J(A,b)/π > 31/48` for `A > 0`, `A ≠ 1/2`; `kappaInt_half`:
  `= 31/48` at `A = 1/2`. The existing `kappa_gt` is unchanged.

Out of scope here, not claimed: the band reduction. Lemma `appK:sym` (that the minimum over all
admissible profiles is attained on the family `q_b`) was proved later, see `SYM_STATUS.md`.

How (files, about 2200 lines):

| File | Content |
|---|---|
| `Torus.lean` | definitions only |
| `Dz.lean` | `|∂_z(q/p)|² = G(cos x, cos y)/p⁴` where `p ≠ 0` (complex `HasDerivAt`) |
| `Bound.lean` | `Re N = -(b/2)(a-c)² + A ac(b(a+c)/2 - 1)` (`a = 1-X`, `c = 1-Y`), `p ≥ min(A,1)(a+c)`, so `G/p⁴` is bounded; integrability; `Jdens = G/p⁴` a.e. |
| `TrigInt.lean` | `∫(α - β cos y)^{-m}`, `m = 1..4`, by antiderivatives smooth on all of `ℝ` (no `tan(y/2)` singularity) |
| `TorusData.lean` | generated polynomial data (`sim/gen_torus.py`, `sim/emit_lean.py`); trusted for nothing |
| `TorusAlg.lean` | the algebraic identities, all by `ring`/`field_simp` |
| `Stage1.lean` | `J(A,b) = π(j₀ + j₁ b + j₂ b²)` for `1/2 < A < 1`: Fubini, evenness, inner integral, substitution `u = cos(x/2)/√(cos²(x/2) + 2A sin²(x/2))`, partial fractions, `arctan` |
| `Holo.lean` | `A ↦ J(A,b)` holomorphic on `Re A > 0` (dominated differentiation with explicit bounds), the right side of eq. `appK:33` holomorphic (complex `L₃`) |
| `TorusMain.lean` | identity theorem on the half-plane, `J_closed`, `J_half`, `kappaInt_gt` |

Deviations from the appendix's computer-assisted part (`exact_J_A.py`): the outer variable is
`u` (rational integrand on `[0,1]`, denominators `(t+u²)⁴(1+tu²)`) instead of `v ∈ (1, ∞)`, so there
is no exceptional value at `A = 1` and no improper integral; the `c₄` part is integrated with the
same `∫(α - β cos)^{-m}` lemma instead of `tan(x/2)` over `ℝ`; the computation is done only on
`1/2 < A < 1`, and the identity theorem gives all `Re A > 0`, including `A = 1/2`. The appendix's
holomorphy argument (item 3) is formalized with explicit bounds instead of Morera.

Findings: no gap found. What that covers: the closed form of Lemma `appK:closed` and the values
`23/40, -22/15, 32/15` of Proposition 3.2 are reproduced independently in Lean from the integral.
What it does not cover: the code of `exact_J_A.py` and `exact_J.py` was not run or audited, and the
appendix's description of what they certify was not checked line by line (the Lean route replaces
them). The normalisation (`∂_z`, Lebesgue measure on `[-π,π]²`) was checked numerically before
formalizing (`sim/check_norm.py`).

`TorusData.lean` is regenerated by `python sim/gen_torus.py` then `python sim/emit_lean.py`.

Build: `lake build` (5 minutes for the whole project, measured, see the top; `TorusData` alone
takes about 1.5 minutes to elaborate). `set_option maxHeartbeats 0` is used in `TorusData.lean` and
`TorusAlg.lean` (large polynomial literals and `ring` identities); it changes no axiom.
`kappaInt_min` gives the full Proposition `appK:prop5` with `Φ` from the integral:
`31/48 ≤ κ(A)` for `A > 0`, with equality iff `A = 1/2`.
