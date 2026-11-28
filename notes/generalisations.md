# Beyond the constraints: lattice, number of orbitals, orbital position

Status (2026-11-27): everything is numerical or a derivation sketch. No proof. Where a value is optimizer output, it is an upper bound for T*.

## 1. Other lattices (orbitals at the same position)

The reduced problem is the same on every lattice: κ = (a·P/(π ℓ²)) · min ∫|∂_z(q/p)|², lower bound 4πP/(a·A_BZ). Only with nearest neighbour hopping does isotropy fix p uniquely, and the minimum over q is a linear least squares problem, so in this class the global minimum is found numerically exactly.

| lattice, hopping | p | best q | κ (slope) | lower bound |
|---|---|---|---|---|
| square, nearest only | 2 − cos kx − cos ky | sin kx + i sin ky | 5/3 (5 digits) | 4/π = 1.2732 |
| square, nearest and diagonal | the one in `notes/project_log.md` | the one in `notes/project_log.md` | 31/48 (exact integral) | 2/π = 0.6366 |
| triangular, nearest | Σ (1 − cos k·a_i) | (2/3) Σ a_i sin k·a_i | 5/6 (10 digits) | 3√3/(2π) = 0.8270 |

The first row is the Qi Wu Zhang model: h = (ρ sin kx, ρ sin ky, 2 − ρ²/2 − cos kx − cos ky). On the triangular lattice the direct curve (`tri.py`): T/r rises from 0.663 at r = 0.26 to 0.806 at r = 0.011. 5/3 and 5/6 are numerical recognitions; the exact integral was not taken.

## 2. A third orbital (same position)

`nband.py`, hopping range 1, square lattice. The best two band model, while the third orbital sits detached at the top of the band, is embedded. Four perturbed trials started from there returned to the two band value to 7 digits at four values of r (0.05, 0.17, 0.34, 0.59). The third orbital does not improve things locally. No global claim; four orbitals were not measured.

## 3. Orbital position

If the second orbital is displaced by δ from the first, the Bloch vector that accounts for position becomes ñ(k) = R_z(k·δ) n(k). The spectrum and the Chern number do not change, T does. δ and the 27 hopping parameters are free together (`offset.py`, `offset_check.py`, `offset_cont.py`):

| r | T, same position | T, displaced | T/r, displaced | size of δ / √r |
|---|---|---|---|---|
| 0.0028 | 0.0018 (approx.) | 2.6e-6 | 9.28e-4 | 0.7278 |
| 0.0104 | 0.0066 (approx.) | 8.9e-6 | 8.58e-4 | 0.7265 |
| 0.050 | 0.0298 | 3.3e-5 | 6.7e-4 | 0.72 |
| 0.126 | 0.0707 | 6.8e-5 | 5.4e-4 | 0.72 |
| 0.258 | 0.1329 | 1.43e-4 | 5.5e-4 | 0.71 |
| 0.529 | 0.2451 | 6.8e-4 | 1.3e-3 | 0.72 |
| 0.819 | 0.3512 | 0.0144 | 1.8e-2 | 0.70 |

The same position values in the first two rows were computed from T*/r ≈ 0.64 in the `notes/project_log.md` table and not measured separately in that run. Check: T was computed independently from finite difference derivatives of ñ, identical to 10 digits on 2L and 4L grids, |C| = 1.

**Mechanism.** The derivation and proof status are in [disp_theory.md](disp_theory.md) (in English, not read by an outside expert). At the same position, what gave the lower bound was that the BZ average of ∂_z(q/p) is pinned to −1/(2π) by the pole residue: J = 1 + variance. When the orbitals are displaced, the tilted far field precesses with k·δ, which adds to the excess density a constant term proportional to δ sin θ and cancels the average exactly. Only the variance remains:

κ_displaced = (P/π) · min (J − 1), |δ| sin θ = √(2P r/a) / π (θ is the tilt of the far field from ẑ).

Status:

1. The upper bound is proved (Theorem D): for every tilt an explicit family gives T/r → (P/π)(J − 1). With explicit numbers: for A = 53/81, b = 5/16, limsup T*/r ≤ 0.000978505.
2. Correction: the first draft said the far field must lie in the equator. At the order of the constant it is not forced; every tilt gives the same limit. The equator is selected at the next order: in parity symmetric models the cost of the tilt is exactly (|δ|² cos²θ/8π)∫(n₁²+n₂²), that is of order r² cot²θ log(1/r).
3. The lower bound is conditional (Proposition L): for δ → 0 and under assumption (H), liminf T/r ≥ (P/π)(J − 1). Sequences where δ does not go to zero are open.
4. The reduced integral is in closed form: J(A, b)/π, in terms of rational functions of A and arctan(√(2A−1))/√(2A−1). For s ≠ 0, J is infinite (logarithmic divergence, Lemma 2), so the three parameter problem is one-variable. The minimum is A* = 0.654693270624, b* = 0.311312049378, κ = 0.000972704997, |δ| sin θ/√r → 0.728474. A* is the root of a transcendental equation; no algebraic relation was found.
5. Numerically remaining: that the global minimum of the one-variable function κ(A) is A* (the only local minimum in the scan).
6. T*/r approaches the limit from below: at r = 0.0028, 0.001, 0.0003, 9.284e-4, 9.530e-4, 9.653e-4.

Independent check (`verify_disp.py`, does not use Fable's scripts): the closed form and the direct quadratic integral agree within 1e-7, ∫∂_z(q/p) = −2π, and the explicit family at 90 and 60 degrees gives the T/r values of the disp_theory.md table within 0.4 percent.

The (s₁, s₂) scan in `kappa_disp_scan.py` and `kappa_scan.py` computes a divergent integral on a finite grid. The minimum at s = 0 is correct, the curvature in the s direction is a grid artifact.

**Three independent tests.**

1. In the recorded best models the median polar angle of n relative to ẑ is 90 degrees: the far field is in the equator (a second order effect, item 2 above).
2. |δ|/√r: prediction 0.7284, measurement as r decreases 0.7258, 0.7265, 0.7270, 0.7275, 0.7278.
3. T/r: prediction 9.73e-4. Measurement from r = 0.016 to 0.0028: 8.19, 8.58, 8.88, 9.11, 9.28e-4, rising monotonically. A rough extrapolation from the ratio of differences gives 9.8e-4. Consistent within 1 percent; convergence was not shown exactly.

**Half cell displacement.** If δ = (0.5, 0.5) is held fixed (checkerboard geometry), the best T: 0.0029 at r = 0.26, 0.0033 at r = 0.52, 0.0177 at r = 0.82. So the two known sublattice geometries are already 50 to 75 times better than the same position; tuning δ gains another factor 20 at r = 0.26, 5 at r = 0.52, and no difference remains at r = 0.82.

**Reading, and what may be new.** 31/48, 5/3, 5/6 and 2/(πd²) are the law of orbitals at the same position (different orbitals on the same atom, or spin, Qi Wu Zhang type models). That short range models with displaced orbitals give near ideal bands is not new: flux lattice models (Hofstadter, Kapit Mueller) and checkerboard type models contain orbitals at different positions in a magnetic or two sublattice cell. The candidates for being new are: (1) the same position constants and lower bound, (2) that the entire lower bound comes from the average term that the displacement destroys, (3) the law |δ| = √(2P r/a)/π for the best displacement and the remaining slope 0.00097. The comparison with Kapit Mueller and the checkerboard is in Section 3b (`checkerboard.py`: the checkerboard model is also in the hopping range 1 class, δ = (0.5, 0.5); if counted as the same position, T is 0.6 to 0.7, with physical position 0.006 to 0.04).

## 3b. Comparison with a known model: Kapit Mueller, flux 1/2

`km.py`. At flux 1/2 the magnetic cell has two sites, so it is a two band model with displaced orbitals; in the √2 × √2 cell it is exactly the case δ = (0.5, 0.5). Hops up to square distance 2 lie inside the hopping range 1 class here.

| model | r | T |
|---|---|---|
| Kapit Mueller, full range | 0.707 | 0 (1e-16) |
| Kapit Mueller, square distance ≤ 13 | 0.707 | 1.5e-10 |
| Kapit Mueller, square distance ≤ 5 | 0.706 | 2.7e-5 |
| Kapit Mueller, nearest and next nearest neighbour | 0.645 | 6.4e-3 |
| checkerboard (Sun et al. 2011), φ = π/4, t2 = t1/(2+√2) | 0.414 | 4.1e-2 |
| checkerboard, φ = π/4, t2 = 0.432 t1 (best of the family) | 0.610 | 5.7e-3 |
| this work, hopping range 1, δ = (0.5, 0.5) fixed | 0.659 | 3.7e-3 |
| this work, hopping range 1, δ free (0.435, 0.435) | 0.659 | 2.1e-3 |
| this work, hopping range 1, δ = (0.5, 0.5) fixed | 0.719 | 6.4e-3 |
| this work, hopping range 1, δ free (0.447, 0.447) | 0.716 | 4.8e-3 |

Reading:

1. External validation: the full range model gives T = 0 and C = 1. The position rule used (ñ = R_z(k·δ) n, Bloch Hamiltonian with physical positions) reproduces a known result.
2. Consistency: in the same class our optimum is better than truncated Kapit Mueller (larger r at the same T, or at similar r a 1.8 times smaller T). Had it come out the other way, our optimizer would not be global. The best three of six starts came down to the same value.
3. Size of the gain: at large r Kapit Mueller is already a good design, and our gain is a factor 2 to 3. The thousandfold difference is relative to same position models and at small r. What is new relative to Kapit Mueller is not a number but the law: the T*(r) curve, |δ| ∝ √r, and the origin of the lower bound at the same position.
4. As the range grows Kapit Mueller improves very fast (2.7e-5 at square distance 5). The range dependence in the displaced case was not measured by us.

## 3c. Hopping range 2 with displaced orbitals (2026-11-27, numerical)

1. What is solid: an explicit hopping range 2 model gives T = 5.6e-8, r = 0.038 (`twoband_disp.py`, 75 parameters, `out_twoband_disp_d2_rho0.2.npy`; independent measurement with FFT derivatives in `verify_disp2.py`, N = 512, 1024, 2048 identical). Hence for r₀ ≤ 0.038, T*(r₀) ≤ 5.6e-8. At the same r, hopping range 1 displaced gives about 4e-5, hopping range 2 same position about 6e-3.
2. Not a curve: the rows at smaller r (1.5e-7, 2.3e-7, 2.5e-7) give larger T, so they are unconverged runs (status 9). Since T*(r₀) is nondecreasing in r₀, the bound in item 1 applies in their place. A curve needs a downward continuation run, not done.
3. Reduced problem (`disp_range.py`): C4 symmetric p and odd q, both of hopping range 2, (max p/π)(J − 1) = 4.3e-10, J − 1 = 4.8e-10 (ten starts reach the same point, L = 256 and 768 agree). For hopping range 1, J − 1 = 1.2e-3. This is not the slope of T*: in the same family a direct computation gives T = 0.0164 ρ⁴, and the same ρ⁴ coefficient (0.016) is present in the hopping range 1 family, so that term belongs to the ansatz, not to the range. The linear term shows only for r < 1e-9. The free optimum beats the family ten thousand times at r = 0.038.
4. Hopping range 1 free run (27 parameters): T/r = 8.80e-4, 9.18e-4, 9.40e-4 (status 9) and 9.72e-4 (status 0, at the grid boundary), at r = 0.0077, 0.0038, 0.0019, 0.00047. Upper bounds consistent with 9.727e-4.
5. Limit object (`lll_test.py`, numerical verification): the area J = 1 is the density of the lowest Landau level on the torus, p∞(k) = Σ (−1)^{rs+r+s} e^{−π(r²+s²)/2} e^{i(r kx + s ky)} (up to a constant factor), q∞ = 2∂_z̄ p∞. Checked: p∞(0) = 0 (1e-16), positive elsewhere, Δ ln p∞ = −1/π (8 digits), max p∞ = 2.871 under the normalisation Hess = I. The coefficients are e^{−π|R|²/2} in units of the cell, that is the Kapit Mueller hops at flux 1/2: the limit object is a known model, not new. Truncating p∞ at hopping range d and choosing q by least squares gives J − 1 = 2.3e-3 (d = 1), 4.3e-9 (d = 2), of order 1e-17 (d = 3, double precision floor); the optimized values are 1.2e-3 and 4.8e-10. The decrease has the same form as the square of the first discarded coefficient, e^{−π(d+1)²}. So the decrease with range for displaced orbitals is a consequence of the Gaussian tail of Kapit Mueller. Not proved, but the route to a proof is clear: a weighted L² estimate for the truncation error.

A side result for the same position (`joint_lp.py`): combining this hopping range 2 pair (J − 1 = 4.8e-10) with the best positive multiplier (linear program) gives max(s·p) ≈ 2/(d − 1)² (0.04102 at d = 8), that is d² κ_d ≤ (2/π)(d/(d − 1))². This passes 31/48 at d ≥ 140 (instead of the 183 in Theorem 4). No bound better than 31/(48 d²) was found for small d: p₀ = 1 − c is the only known choice that exactly saturates the Bernstein bound.

## 4. Honeycomb (Haldane type)

Here the displacement is fixed by the lattice and cannot be tuned. `honey.py`: in the bubble family the reduced integral diverges logarithmically (the triangular twist at the K point cannot be removed by any parameter). `honey_opt.py`, 13 free parameters, continuation run: T/r grows from 0.58 at r = 0.04 to 1.43 at r = 0.001, by about 0.13 for every factor 0.6. So there is no finite slope at small r. On the large r side (`honey_up.py`) T/r falls: T = 0.063 at r = 0.32. The thousandfold gain is not present here. These are continuation runs from a single start, not global. In the small r run the fourth step did not satisfy the constraint and the degree went from +1 to −1: the first three rows and the following four rows are different branches, and the logarithmic growth is seen separately on the two branches, not as a single curve.

Resolved (2026-11-27): the ⟨T⟩ of 1408.0843 is not dimensionless; it is (A_BZ/2π) = 7.255 times our T (|a| = 1 hexagonal cell). 0.46705/7.255 = 0.0644, consistent with the 0.066 below (parameter difference: theirs is t1 = t2 = 1, φ = 0.225). The worker recomputed from Eq. 11 and reproduced the three values of the paper. Old note:

An attempt at external validation: for the Haldane model (t1 = 1, M = 0, cos φ = t1/(4 t2) = 3√(3/43)), T is 0.066 with physical positions, and 0.571 if the two orbitals are counted at the same point. The 0.467 cited in the literature (1408.0843) matches neither; I do not have that paper's parameters and definition. The external validation of the placement rule was done with the Kapit Mueller test in Section 3b; the 0.467 mismatch is open.

## 5. Prior work

A two-target scan (about 32 searches in total). For the same position, 31/48, 2/(πd²), or a linear T and the gap relation were not found. For displaced orbitals, T values of order 1e-4 at hopping range 1, a scaling law for the best displacement, or the average and variance split were not found. The full texts of the two closest papers were partly read:

1. arXiv 2607.20624 (Zhao, Ge, Ryu, Yu): a fully ideal C = 1 band can be built only with orbitals at different positions and exponentially decaying hopping; at finite range there is no fully ideal band at any position. It has no truncation numbers, no measure of closeness to ideality, no best displacement. The result here can be seen as its quantitative counterpart.
2. arXiv 2607.21581 (Wang, Raca, Simon): if the model has a spatial symmetry, the placement that minimizes tr g also respects that symmetry. In the best models here the hops are also free, so the model is not C4 symmetric, and no contradiction is seen, but it was not checked separately.

Third scan (2026-11-27, 14 searches, abstract level only): no earlier statement was found for the range law (κ_d with 1/d² scaling) and the idea of multiplying h by a positive scalar trigonometric polynomial (Chebyshev, Bernstein). The closest: arXiv 1311.4956 (exactly flat, C ≠ 0 and local hopping cannot coexist, qualitative), arXiv 2609.31437 (a bound on the largest Chern number at finite range, no trace condition), arXiv 2405.09627 (numerically scans the trace condition violation with hopping parameters, not read). Full texts not read, citation chains not scanned.

Fourth scan (2026-11-27, full text, PDFs converted to text; three Sonnet workers, some papers read by targeted search, not line by line): 2405.09627, 1703.08006, 1311.4956, 2607.20624, 2609.31437, 2107.09039, 2105.14672, 1511.03295, 2107.06902, 1209.3861. None has a linear T and r law, κ_d or 1/d² scaling, a positive scalar multiplier, or a best displacement scale. What is known and must be cited: the impossibility of T = 0 at finite range (2607.20624 Section IV, for every placement), T ≥ 0 and the bound not being reached at C = 1 (1209.3861, the authors leave the true lower bound as an open question), the exponential growth of the flatness ratio with the truncation range (1511.03295 Eq. 5, 1703.08006 Eq. 45, 2105.14672; all three measure band flatness, not trace condition violation), that the geometry depends on the placement (2107.06902, 2607.20624; no optimization). The citation lists of 1311.4956 and 2107.09039 (129 and 91 papers) were scanned at title level, six candidate abstracts were read, no new close result came out; the closest is 2609.02199 (the locality cost of exact flatness in a Hopf insulator, three dimensions, qualitative).

Mathematics side (2026-11-27, math.AP and math.DG, one Sonnet worker; six papers partly full text, six abstracts): the building block of the unconditional lower bound, "excess ≥ c · (bubble scale)²", is known for the torus: Rupflin and Woodward, arXiv 2603.25361, Theorem 1.1, for every degree 1 map, the constant is not explicit and the method is different (flow and Łojasiewicz). The leading coefficient in the model family is also known (Sharp 2402.02875, Roberts 2602.10913): on the flat torus with our normalisation T ≈ s²/(2π), so the 1/(2π) in Theorem U is sharp; the match of normalisations was not fully verified by the worker. Not found: a lower bound with explicit constant, the Stokes and Cauchy Schwarz proof, the trigonometric polynomial constraint, the ratio min|h|/max|h| or the combination with Bernstein. So the candidate for being new is not the bubble estimate but its combination with the range and gap ratio giving 2/(πd²) and 31/(48d²). In the paper, Rupflin and Woodward should be cited for the qualitative scaling and Sharp and Roberts for the sharp coefficient.

Fifth scan (2026-11-27, seven workers). Known output: Lemma 0 (the trace sum is quadratic in δ and the best δ comes from a linear system) exists in the literature, in the superfluid weight context: Tam and Peotta arXiv 2308.10780 Eqs. 89 and 90, Huhtinen et al. 2203.11133 Eq. 35; position optimization for ideality in fixed models is Okuma 2405.11796. These will be cited, Lemma 0 is not new. Not found: joint optimization of hops and position, the hundreds-fold gain, the √r law, the positive polynomial multiplier and Bernstein saturation (closest: Udagawa and Bergholtz 1407.0329, numerical agreement with 1/d_c² for the flatness ratio), a torus lower bound with explicit constant, the 31π/96 integral, degree descent in polynomial maps. Among eleven papers that cite 2607.20624, 2607.08702, 2607.21581 there is no quantitative law. The constants (31/48, 0.000972705, 0.654693, 0.728474) leave no trace in a web search.

Sixth scan (2026-11-27, 36 slices: 23 Sonnet, 13 Haiku, 470 searches, every hit with a medium or high threat level was reread by a separate Sonnet worker). None of C1 to C9 (linear law and constants, range law, a*(S), positive multiplier, displacement law, middle band quadratic law, honeycomb logarithm, C = 2 constant, band limited bubble) was found. No high threat remained after verification. Four categories were scanned for June to November 2026 (the mes-hall list overflowed, not complete). New neighbours to cite:
1. Shiga and Fukui 2608.19770 (also Fukui 2511.07855): near ideal short range models by gradient flow, and that Bogomolny saturation and uniform Berry curvature cannot coexist in finite dimensional projections (qualitative). Two verifiers read the full text: there is no quantitative link between T and gap or range. The most frequent neighbour, must be cited.
2. Jackson, Bauer, Roy 1504.07185: in nearest neighbour Hofstadter ⟨T⟩ ≈ π²φ²/48 (from a worker summary, not read first hand). Should be compared in the displaced orbital section.
3. Onishi and Fu 2306.00078: bounds the gap from above by the quantum weight, no bandwidth and no range. Our result can be read as the finite range lattice side of this.
4. Wang and Braunstein 2610.24877 (superfluid stiffness and deviation from vortexability, a different definition of T), Telle and Lange 2608.07684 (embedding fit, hops fixed), Hashimoto, Mera, Ozawa 2512.17150 (rigidity of harmonic maps from the torus to CP^n), Haldane 1806.00876 (periodic zeta ζ − (π/A) z̄, Eq. 12), Dong and Mueller 1910.08429.
5. Mathematics: Roberts 2602.10913 Lemma 3.1 was read first hand (from a page image). Half Dirichlet energy, flat torus of unit area, λ the inverse bubble radius: E − 4π = 8π²/λ². Our writing (8π²λ²/Area if λ is the radius) is correct. The source of the expansion is Malchiodi, Rupflin, Sharp (Amer. J. Math 146, 2024), which was not in our list, and should be cited. Multivariable Bernstein (Ganzburg 1901.04400, 2212.12480) and Delsarte type LP duality (2603.11792, math/0302193) are method citations for a*(S); a*(S) itself was not found.
Places the literature explicitly leaves open and our results fill: 2607.20624 gives no quantitative ratio, Shiga and Fukui do not quantify the fixed point of the flow, Shavit and Oreg (2405.09627) say they have only numerical evidence for the deviation from ideality, the review by Cano and Wang (2606.05496 Section 6) asks for a criterion linking geometry and stability. Limits: most slices were at abstract level, PDF readings mostly went through a summarizing tool; the last roughly 17 thousand characters (appendices) of 1408.0843 and 1703.08006 were not read. The remaining three were read on 2026-11-28 by three Sonnet workers (mostly through the summarizing tool, the last 19 pages of 2611.23409 from page images), none is a threat:
1. 2611.23409 (Zhao, Chang, Azam, Yu): two displaced orbitals (δ = a2/2), infinite range Gaussian hopping, the lower band exactly flat and exactly ideal; it bases the claim that the hopping is not of finite range on 2607.20624. There is no T, r or slope at finite range. Only in the ED code they truncate at radius 6√Ω and E₋ stays zero at machine precision (the tail is about e^(−18π) ≈ 1e-25). Meaning for us: in the displaced orbital case T must fall very fast (Gaussian type) with range; the 5.6e-8 at hopping range 2 is consistent with this. If a displaced range law is written, this paper must be cited and compared.
2. 2608.24013 (Ding et al.): four band centered kagome, only the lowest band, in the t2 scan the trace deviation and flatness ratio are best at different points. No numbers and no scaling (the plots could not be read).
3. 2606.07323 (Sarkar, Zhang, Sun): arbitrarily large gap enhancement for the many particle gap, assuming T = 0 and a projected theory; according to footnote 3 the single particle gap limits the approximation. It does not contradict our physical reading, but the paper must state explicitly that Δ/W is the single particle gap.
4. 1504.07185 Eq. 40 was this time taken from the source: ⟨T⟩ = 2⟨g_xx⟩ − 1 ∼ π²/(48N²) + π³/(32N³) + …, nearest neighbour Hofstadter, φ = 1/N. It is the flux dependence for a single model, not a minimum at fixed gap. That the 2π normalisation matches ours is the worker's inference, not checked.

Gaps: the scan dismissed the Kapit Mueller model as one site per cell, which is wrong (there are several sites in the magnetic cell). 1408.0843 was read before but its tables for the T values of models with displaced orbitals were not rescanned; the tables of 1703.08006 were not read. "Not found" does not mean "does not exist".

## Open items

0. The lower bound 2/(πd²) at the same position is now unconditional (proof_unconditional.md). The displaced case is outside the scope of that proof.
1. An unconditional lower bound for κ_displaced (including sequences where δ does not go to zero) and a proof that the global minimum of κ(A) is attained.
2. Range dependence in the displaced case. The proved upper bound for hopping range 2 is 1.957e-4 (proof.md Section 4b, positive multiplier s = cos²(kx/2)cos²(ky/2), A = 0.6561). It only improves the gap ratio, not the variance. This bound is now loose: the explicit model in Section 3c gives T = 5.6e-8 at r = 0.038 (against the 7e-6 this bound gives). The law of the decrease with range is open.
3. Three and more orbitals, with the orbital positions free.
4. Global search in the honeycomb, and whether a third neighbour hop removes the logarithm.
