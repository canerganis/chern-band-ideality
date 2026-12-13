# Bernstein step: status (2026-12-12)

File: `Qgeo/Bernstein.lean` (883 lines, `import Mathlib` only, nothing from `Qgeo.*`, not in the root
import `Qgeo.lean`, not committed). sha256 `d2d85744280d8631868e4f1273aac14d6a19d11239d43f0bc72e674e304c7c3c`.

## What it certifies

The step of Theorem U (paper Theorem 3.1) and Theorem U′ (3.7) that turns the curvature `a` of the limit
profile into the range: `a ≤ d²/2` for the square box of range `d`, that is `a*(box_d) ≤ d²/2`.

| Lean name | Statement |
|---|---|
| `second_deriv_le_of_trig` | `φ t = Σ_i (A_i cos(ω_i t) + B_i sin(ω_i t))`, integer `|ω_i| ≤ d`, `0 ≤ φ ≤ 1` everywhere. Then `deriv (deriv φ) t₀ ≤ d²/2` at every `t₀`. Not only even polynomials. |
| `bernstein_second_deriv_le` | the same in the form `Σ_{k ≤ d} (a_k cos kt + b_k sin kt)` at `t₀ = 0` |
| `bernstein_sharp` | `(1 − cos dt)/2` has this form, values in `[0,1]`, vanishes at 0, second derivative `d²/2` at 0: the constant is attained in one variable |
| `box_bernstein`, `box_second_partials_le` | `f(x,y) = Σ_{|m|,|n| ≤ d} Re(c_{mn} e^{i(mx+ny)})`, `0 ≤ f ≤ 1`: both pure second partials are `≤ d²/2` at every point |
| `box_isotropic_le` | if moreover a pure second partial equals `a` (as when the Hessian is `a·I`), then `a ≤ d²/2` |
| `boxExtremal_spec` | `(1 − T_d(c))/2`, `c = (1+cos x)(1+cos y)/2 − 1`: values in `[0,1]`, zero at 0, Hessian `(d²/2)·I` at 0 |
| `second_deriv_le_of_trig_range`, `bernstein_second_deriv_le_range` | range form: `m ≤ ψ ≤ M` everywhere gives `deriv (deriv ψ) t₀ ≤ (d²/2)(M − m)` at every `t₀`. `m < M` is not assumed. |
| `box_second_partial_fst_le_range`, `box_second_partial_snd_le_range` | the same for one pure second partial of a box polynomial, with the bounds only along the line that is used |
| `box_second_partials_le_range` | both pure second partials, bounds `lo ≤ f ≤ hi` everywhere |

Second derivatives are Mathlib's `deriv` applied twice, not formulas taken as definitions.

Note (classical, not a result of this project): the hypothesis that the profile vanishes at the point is not
needed. `0 ≤ φ ≤ 1` alone gives `φ'' ≤ d²/2` everywhere, which is Bernstein's inequality applied twice to
`φ − 1/2`. The hypotheses `_hzero`, `_hyy` are kept in the statements, unused, so that they read like the
paper.

## Match with the paper's wording

The paper uses the bound in two forms, and both are now in the file.

* Limit form: `f` with `0 ≤ f ≤ 1`, `Hess f(k₀) = a·I`, hence `a ≤ d²/2` ("The Bernstein step above is the
  statement a ≤ d²/2", `proof_unconditional.md` Step 4; Theorem U′ item 3). This is `box_isotropic_le`.
* Finite `j` form (Step 3): "Bernstein applied twice to `t ↦ φ_j(c_j + t·e_x)` minus the midpoint of its
  range gives `∂_x²φ_j ≤ (d²/2)(max φ_j − min φ_j)`". This is `box_second_partial_fst_le_range`. The theorem
  takes any lower and upper bound as hypotheses; that the maximum and minimum exist is not in the file.

## What it does not certify

* Not the band statement (Theorem U, Theorem U′, Corollary 3.8). The bubble analysis is not formalised.
* Not `a*(box_d) ≥ d²/2` in two variables: `boxExtremal_spec` does not prove that the extremal function has
  Fourier support in the box, so it is not shown to be admissible in the definition of `a*`. The upper
  bound `a*(box_d) ≤ d²/2` and one variable sharpness are formal.
* Not the existence of the maximum in the definition of `a*(S)`, and nothing about other hopping sets.

## How it was checked

Compiled on Google Colab, not on this computer (owner's choice, 2026-12-12): CPU runtime, 2 cores,
Lean 4.36.0, Mathlib `v4.36.0` with the pin files of this project copied verbatim, through
`colab/colab_bridge.py` and `colab/colab_check.py` (the bridge talks to Google's `colab-mcp` server).

The writing agent checked the file standalone with `lean`. The main session then ran, independently,
`lake build Qgeo.Bernstein` on Colab, which applies the project's `leanOptions` (`autoImplicit = false`):

```
LAKE_BEGIN Qgeo.Bernstein sha256 d2d85744280d8631868e4f1273aac14d6a19d11239d43f0bc72e674e304c7c3c
⚠ [18250/18251] Built Qgeo.Bernstein (14s)
warning: Qgeo/Bernstein.lean: imports `Mathlib` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
info: Qgeo/Bernstein.lean:872:0: 'Qgeo.Bernstein.second_deriv_le_of_trig' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:873:0: 'Qgeo.Bernstein.bernstein_second_deriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:874:0: 'Qgeo.Bernstein.bernstein_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:875:0: 'Qgeo.Bernstein.box_second_partials_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:876:0: 'Qgeo.Bernstein.box_bernstein' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:877:0: 'Qgeo.Bernstein.box_isotropic_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:878:0: 'Qgeo.Bernstein.boxExtremal_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:879:0: 'Qgeo.Bernstein.second_deriv_le_of_trig_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:880:0: 'Qgeo.Bernstein.bernstein_second_deriv_le_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:881:0: 'Qgeo.Bernstein.box_second_partial_fst_le_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:882:0: 'Qgeo.Bernstein.box_second_partial_snd_le_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Qgeo/Bernstein.lean:883:0: 'Qgeo.Bernstein.box_second_partials_le_range' depends on axioms: [propext, Classical.choice, Quot.sound]
LAKE_END exit=0 time=53s olean=True errors=0
LOCAL_SHA256 d2d85744280d8631868e4f1273aac14d6a19d11239d43f0bc72e674e304c7c3c MATCH
```

The only warning is lake's advice about the module system; it is not about the proofs.

What this build is and is not: one module built with lake on Colab against the cached Mathlib. The other
`Qgeo` modules were not built there (the file imports none of them), and nothing was built locally.

Other checks: no `sorry`, `axiom`, `native_decide`, `set_option` or `unsafe` in the file (text scan, 0 hits).
Negative controls: a copy with the bound of `second_deriv_le_of_trig` changed to `d²/3` is rejected (exit 1,
4 errors); a copy with the bound of `second_deriv_le_of_trig_range` changed to `(d²/3)(M − m)` is rejected
(exit 1, 4 errors). `bernstein_sharp` shows the hypotheses are satisfiable with equality, so the bound is
not vacuous.

Proof route: at `t₀` the even part `(φ(t₀+θ)+φ(t₀−θ))/2` is `Q(cos θ)` with `Q` a real polynomial of degree
at most `d`; `P = 1 − 2Q` has `|P| ≤ 1` on `[−1,1]`, and
`Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one` (Mathlib) at `k = 1`, `x = 1` gives
`P'(1) ≤ T_d'(1) = d²`, with `P'(1) = 2φ''(t₀)`. The range form uses the same theorem after the affine
change `ψ ↦ (ψ − m)/(M − m)`, with the case `m = M` split off.

Reproduce (needs the Colab bridge running and a prepared VM, see `colab/colab_check.py`), from `lean/colab`:
`python colab_lake_build.py ../Qgeo/Bernstein.lean Qgeo.Bernstein` (the build quoted above), or
`python colab_check.py check ../Qgeo/Bernstein.lean` (standalone `lean` with the same options).
