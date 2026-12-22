# Many-body checks: bosonic Laughlin states at ν = 1/2, and what T controls

Date: 2026-11-28. Everything here is [NUMERICAL], small clusters, flat-band limit (interaction projected to one band, band dispersion dropped) except Section 3e. No outside expert has read it. Scripts: `fci_ed.py` (fermions), `fci_boson.py`, `fci_boson_run.py`, `fci_boson_ctrl.py`, `fci_boson_flux.py`, `fci_frontier.py`.

## 0. Result in short

Same-position orbitals, |C| = 1, bosons at half filling of the band, on-site repulsion (U/2)·n(n − 1) with n the total density on a site, U = 1.

CORRECTED after an advisor review and the tests of Section 3b (same night). An earlier version of this list claimed a single law E₀/N ≈ c·U·T² and called the flux exchange a Laughlin signature. Both were overclaims; items 3 to 5 below replace them. Section 6 is withdrawn.

1. Every |C| = 1 band tried (the two orbital range one family, the frontier models of proof_uncertainty.md Section 3b, off-frontier models, the middle band of the three orbital model) has a twofold quasi-degenerate ground state at the momenta of the checkerboard boson Laughlin state on the same cluster, separated by a gap from the rest. On 4×4 both states are at (0,0), which a period two stripe would not give. The gap survives every mesh shift tried.
2. A band with the same hoppings and Chern number 0 has no such structure: its gap closes at some twists.
3. Flux insertion: the gap of the C = 1 band stays open over the whole twist period (0.057 to 0.063). The exchange of the labels (0,0) and (0,2) on 3×4 is kinematic (the mesh is relabelled and every label shifts by Np mod N2 = 2); the C = 0 control shows the same label exchange. So only "the gap stays open" is evidence.
4. T and σ_F separated (Section 3b). On one path of four models at fixed T = 0.313 (σ_F from 1.10 to 2.34, 3×4), E₀/N is 0.00694, 0.00779, 0.00715, 0.00645 and the gap 0.0761, 0.0798, 0.0776, 0.0748: no trend, largest over smallest value 1.21 and 1.07 (corrected 22 December 2026; an earlier version said "less than 20 percent" and concluded that the curvature fluctuation is not the controlling quantity, which one path does not show). T alone does not fix the energy: two models with the same (T, σ_F) ≈ (0.30, 1.48), reached by different deformations, have twist-averaged E₀/N of about 0.0077 and 0.0031.
5. Along each near-optimal family E₀/N falls with T as a power law, with a family-dependent exponent: about 2.07 for the two orbital family, 1.74 on the frontier, 1.34 for the three orbital middle band (three or four points each, 3×4). The gap falls with T as well: gap/T is 0.2 to 0.38 in the two orbital family, 0.19 to 0.21 for three orbitals, 0.27 down to 0.07 on the frontier. There is no single coefficient.
6. Scope: same-position orbitals with on-site repulsion on the total density. The checkerboard model (orbitals at different positions) has E₀/N ≈ 0.0011 at periodic-embedding T = 0.715, about thirty times below the two orbital family at comparable T.
7. Fermions at ν = 1/3 with nearest-neighbour repulsion show no triplet in the same bands, and in most of them a momentum pattern consistent with charge order (Section 4; momentum counting only). The positive result is for bosons with contact interaction.

What this is not yet: three cluster sizes only (3×4, 4×4, 3×6), one interaction. The particle entanglement spectrum is in Section 3c, the third size in Section 2, the test with band dispersion and finite U in Section 3e. For small ρ the bubble is smaller than the mesh spacing and those rows test the lattice-scale structure, not the continuum bubble.

## 1. Validation and control

Checkerboard bosons (known bosonic fractional Chern insulator; orbitals on two sublattices, on-site U on each): 3×4, N = 6: pair at (0,0), (0,2), spread 0.00027, gap 0.0825. 4×4, N = 8: pair at (0,0), (0,0), spread 0.00059, gap 0.0894.

Control, two orbital family with μ = −ρ²/2 (p − μ > 0 everywhere, C = 0), 3×4: ρ = 1.4, 1.0, 0.5: lowest levels (0,0), then a pair at (1,2), (2,2) within 0.006, no gap above the second level (gap/spread 0). 4×4, ρ = 1.0: gap/spread 0.03.

## 2. Two orbital family h = (ρq₁, ρq₂, p − ρ²/2)

| cluster | ρ | T | σ_F | E₀ | E₀/N | spread | gap | E₀/(N T²) | gap/T |
|---|---|---|---|---|---|---|---|---|---|
| 3×4, N = 6 | 1.4 | 0.466 | 1.10 | 0.11453 | 0.01909 | 0.02198 | 0.0966 | 0.088 | 0.21 |
| 3×4 | 1.0 | 0.1815 | 1.74 | 0.01837 | 0.00306 | 0.00553 | 0.0567 | 0.093 | 0.31 |
| 3×4 | 0.7 | 0.0807 | 2.71 | 0.00311 | 0.000518 | 0.00116 | 0.0268 | 0.080 | 0.33 |
| 3×4 | 0.5 | 0.0395 | 3.95 | 0.00068 | 0.000114 | 0.00028 | 0.0132 | 0.073 | 0.33 |
| 4×4, N = 8 | 1.4 | 0.466 | 1.10 | 0.12624 | 0.01578 | 0.02570 | 0.0872 | 0.073 | 0.19 |
| 4×4 | 1.0 | 0.1815 | 1.74 | 0.02225 | 0.00278 | 0.00863 | 0.0606 | 0.084 | 0.33 |
| 4×4 | 0.7 | 0.0807 | 2.71 | 0.00389 | 0.000487 | 0.00195 | 0.0309 | 0.075 | 0.38 |

| 3×6, N = 9 | 1.0 | 0.1815 | 1.74 | 0.03096 | 0.00344 | 0.00115 | 0.0616 | 0.104 | 0.34 |

Pair momenta: (0,0), (0,2) on 3×4 and (0,0), (0,0) on 4×4, as for the checkerboard; (0,3), (0,0) on 3×6 (no checkerboard run on that cluster).

Third size (3×6, N = 9, sector dimension about 1.7·10⁵, 90 minutes): at ρ = 1.0 the gap is 0.0567, 0.0606, 0.0616 for N = 6, 8, 9, so it does not decrease with size on the clusters available; the pair spread is 0.0055, 0.0086, 0.0011 and depends on the aspect ratio. Three sizes do not make a thermodynamic limit.

Flux insertion, 3×4, ρ = 1.0, twist θ_y from 0 to 2 in steps of 0.2 (`fci_boson_flux.py 3 4 6 1.0 5`): the lower state is (0,0) for θ < 0.5 and (0,2) for 0.5 < θ < 1.5, the two levels cross at θ = 0.5 and 1.5 (they are in different momentum sectors), the spectrum at θ = 1 is that at θ = 0 with the two sectors exchanged, and at θ = 2 it is back. The gap to the third level is between 0.0567 and 0.0634 for all θ.

## 3. Frontier models and the three orbital middle band, 3×4, N = 6

Frontier models (minimal T at fixed ∫F², two orbitals, range one):

| σ_F | T | E₀/N | spread | gap | E₀/(N T²) |
|---|---|---|---|---|---|
| 1.48 | 0.196 | 0.00251 | 0.0044 | 0.0529 | 0.065 |
| 1.10 | 0.313 | 0.00694 | 0.0093 | 0.0761 | 0.071 |
| 0.84 | 0.467 | 0.01493 | 0.0157 | 0.0925 | 0.068 |
| 0.59 | 0.752 | 0.03203 | 0.0256 | 0.0948 | 0.057 |
| 0.45 | 1.077 | 0.04862 | 0.0328 | 0.0767 | 0.042 |

Three orbital model, middle band (H + m, μ = 0.3, κ = 4): ρ = 1.0, 0.7, 0.5 (T = 0.343, 0.180, 0.098 on a 200 grid): E₀/N = 0.00566, 0.00217, 0.00106; gap 0.0645, 0.0372, 0.0207; pair at (0,0), (0,2).

## 3b. Tests that discriminate (3×4, N = 6; `fci_boson_tests.py`, `fci_boson_off_shift.py`, `uncertainty_off.py`)

Mesh shift, two orbital family (E₀/N at θ = (0,0), (½,½), (½,0); gap): ρ = 1.4: 0.0191, 0.0170, 0.0145; 0.097, 0.097, 0.094. ρ = 1.0: 0.00306, 0.00315, 0.00279; 0.057, 0.064, 0.061. ρ = 0.7: 0.00052, 0.00060, 0.00051; 0.027, 0.031, 0.031. ρ = 0.5: 0.000114, 0.000137, 0.000117; 0.013, 0.015, 0.015. So these rows move by at most 25 percent with the mesh position, also for ρ below the mesh spacing.

Flux insertion on the C = 0 control (ρ = 1.0, θ_y = 0, 0.4, 0.8, 1.2, 1.6, 2): gap above the second level 0.0000, 0.0113, 0.0048, 0.0048, 0.0113, 0.0000; the lowest label changes from (0,0) to (0,2) and back, as in the C = 1 band.

Fixed T, varying σ_F (start: frontier model at ∫F² = 2.2, then ∫F² raised at T = 0.313):

| ∫F² | σ_F | T | E₀/N | spread | gap |
|---|---|---|---|---|---|
| 2.2 | 1.10 | 0.313 | 0.00694 | 0.0093 | 0.0761 |
| 3.2 | 1.48 | 0.313 | 0.00779 | 0.0137 | 0.0798 |
| 4.5 | 1.87 | 0.313 | 0.00715 | 0.0135 | 0.0776 |
| 6.5 | 2.34 | 0.313 | 0.00645 | 0.0127 | 0.0748 |

Fixed σ_F = 1.48, varying T (start: frontier model at ∫F² = 3.2, T = 0.196, then T raised): at θ = 0, E₀/N = 0.00251, 0.00167, 0.00192, 0.00321 for T = 0.196, 0.30, 0.45, 0.70, gap 0.053, 0.041, 0.040, 0.042. These raised-T models are not resolved by the mesh: over five mesh shifts E₀/N ranges from 0.0017 to 0.0044 at T = 0.30 and from 0.0032 to 0.0151 at T = 0.70 (the T = 0.313 model of the first table ranges only from 0.0065 to 0.0095). Their twist averages, about 0.0031 and 0.0085, rise with T more slowly than T². Conclusion: on these clusters E₀ is not a function of T, nor of (T, σ_F).

## 3c. Particle entanglement spectrum (`fci_boson_pes.py`)

ρ_A = Tr_B of the equal mixture of the two lowest states, N_A = 3. Laughlin counting on N_k orbitals (at most one boson in two consecutive orbitals): N_k/N_A·binom(N_k − N_A − 1, N_A − 1), which is 112 for 3×4.

| model, 3×4, N = 6 | levels below the largest gap | entanglement gap there |
|---|---|---|
| checkerboard (validation) | 112 | 4.84 |
| two orbital family, ρ = 1.0 | 112 | 4.06 |
| C = 0 control, ρ = 1.0 | no gap at 112 (0.02); largest gap 2.9 after level 220 | |

So on 3×4 the ground space of the family has exactly the Laughlin quasihole counting, with an entanglement gap close to that of the checkerboard state, and the control does not.

Further runs (`out_fci_boson_pes.txt`), two orbital family, largest gap of the sorted entanglement spectrum:

| cluster | ρ | N_A | Laughlin count | largest gap after level | entanglement gap |
|---|---|---|---|---|---|
| 3×4, N = 6 | 1.4 | 3 | 112 | 112 | 3.03 |
| 3×4, N = 6 | 1.0 | 3 | 112 | 112 | 4.06 |
| 3×4, N = 6 | 0.7 | 3 | 112 | 112 | 5.22 |
| 4×4, N = 8 | 1.0 | 3 | 352 | 352 | 2.73 |

| 4×4, N = 8 | 1.0 | 4 | 660 | 660 | 2.37 |
| 4×4, N = 8 | 1.4 | 4 | 660 | 660 | 2.06 |

The last row arrived later (3876 levels in all; the largest gap among the first 1980 is the one after level 660).

## 3d. The Qi Wu Zhang model and the choice of on-site interaction (`fci_boson_qwz.py`, 3×4, N = 6)

H = sin k_x σ_x + sin k_y σ_y + (m − cos k_x − cos k_y)σ_z, m = 1 (T = 0.425, σ_F = 1.29), and the same with σ_x and σ_z exchanged.

| model | interaction | E₀/N | spread | gap | gap/spread |
|---|---|---|---|---|---|
| QWZ | total density, (U/2)n(n − 1) | 0.01209 | 0.0154 | 0.0867 | 5.6 |
| QWZ | orbital resolved, (U/2)Σ_a n_a(n_a − 1) | 0.00481 | 0.0022 | 0.0028 | 1.3 |
| σ_x ↔ σ_z | total density | 0.01209 | 0.0154 | 0.0867 | 5.6 |
| σ_x ↔ σ_z | orbital resolved | 0.00128 | 0.0009 | 0.0764 | 81 |

This reproduces what the scan reports from Okuma and Mizoguchi (no FCI-like state in QWZ, one in the rotated model) for the orbital-resolved interaction, and shows why it does not contradict Section 2: the total-density interaction is invariant under orbital rotations (identical rows 1 and 3) and gives the gapped pair in both. So the statements of this file are for the rotation-invariant contact interaction. For orbital-resolved interactions the orbital basis matters and the band geometry alone decides nothing.

## 3e. Band dispersion and finite U, no projection (`fci_boson_full.py`, 3×4, N = 6, 2026-11-28)

All orbitals kept (24 modes), kinetic term kept, on-site repulsion (U/2)n(n − 1) on the total density. Validation: with H replaced by −G·P (G = 1) and U = 0.02 the code gives E₀ = 0.000362, gap 0.001115; the projected code at U = 1 gives 0.01837 and 0.0567, times 0.02 that is 0.000367 and 0.001134.

Model: two orbital family at ρ = 1.0 (T = 0.1815) plus the scalar h₀(k) = −0.2222(cos k_x + cos k_y) − 0.1178(cos(k_x + k_y) + cos(k_x − k_y)), the range one least-squares flattening of the lower band. Lower band width 0.19, direct and indirect band gap 1.00, total width 3.13. Nothing is tuned beyond h₀.

| U | E₀ | spread of the pair | gap above it | lowest two | third level |
|---|---|---|---|---|---|
| 0.25 | −7.9937 | no pair (gap 0) | | (0,2), (2,0) | |
| 0.5 | −7.9523 | 0.0017 | 0.0036 | (0,2), (0,0) | (0,2) |
| 1 | −7.9293 | 0.00016 | 0.0342 | (0,0), (0,2) | (1,0) |
| 2 | −7.9103 | 0.0023 | 0.0625 | (0,0), (0,2) | (2,0) |
| 4 | −7.8925 | 0.0054 | 0.0909 | (0,0), (0,2) | (2,0) |
| 8 | −7.8770 | 0.0088 | 0.1142 | (0,0), (0,2) | (2,0) |
| 16 | −7.8652 | 0.0116 | 0.1298 | (0,0), (0,2) | (1,0) |
| 64 | −7.8529 | 0.0147 | 0.1439 | (0,0), (0,2) | (2,0) |

Without h₀ (lower band width 1.03, equal to the band gap) there is no pair at U = 1, 4, 16, 64: a single state at (0,0), then (1,0), (2,0) (`out_fci_boson_full_two.txt`).

Flux insertion at U = 4 (θ_y = 0, 0.25, 0.5, 0.75, 1): gap 0.0909, 0.0949, 0.1028, 0.0949, 0.0909; the two states cross at θ = 0.5 (`out_fci_boson_full_flux.txt`).

Control and a warning. The C = 0 band (μ = −ρ²/2, its own h₀, lower band width 0.47) also shows a nearly degenerate pair at (0,0), (0,2) in the unprojected model at large U: spread 0.00004 and gap 0.0138 at U = 4, spread 0.00007 and gap 0.0533 at U = 16 (none at U = 1). On 3×4 the momenta (0,0), (0,2) are also those of a stripe of period two. The control gap also stays open under flux insertion (U = 16, θ_y = 0.25, 0.5: 0.0553, 0.0512; `out_fci_boson_full_ctrl_flux.txt`). So on this cluster neither the momenta, nor the gap, nor the flux response tell the two apart. The particle entanglement spectrum does (`fci_boson_full_pes.py`, N_A = 3, 2600 levels in all, Laughlin count 112):

| model | U | entanglement gap after level 112 | largest gap among the first 672 levels |
|---|---|---|---|
| C = 1 | 1 | 0.71 | 0.77 after level 88 |
| C = 1 | 4 | 1.60 | 1.60 after level 112 |
| C = 1 | 8 | 1.70 | 1.70 after level 112 |
| C = 1 | 16 | 1.68 | 1.68 after level 112 |
| C = 1 | 64 | 1.60 | 1.60 after level 112 |
| C = 0 control | 4 | 0.17 | 0.37 after level 88 |
| C = 0 control | 16 | 0.007 | 0.61 after level 108 |

So for U = 4, 8, 16 and 64 the unprojected ground pair of the C = 1 model has the Laughlin counting (entanglement gap 1.6 to 1.7, against 4.06 in the projected state, as expected with band mixing), the control pair does not. U = 1 is marginal: the gap at 112 is there but is not the largest.

Reading. The projected estimate says the window is empty: the projected gap is 0.057·U, so it exceeds the band width 0.19 only for U > 3.3, where U is already above the band gap 1.00. The unprojected calculation shows that band mixing does not destroy the state: for U from 4 to 64 the two lowest states are at (0,0), (0,2), the gap grows with U (0.09 to 0.14), and the pair has the Laughlin entanglement counting, which is the only evidence here that separates it from the control. What does destroy it is dispersion: with the unflattened band (width equal to the band gap) there is no pair at any U, and for U ≤ 0.5 there is none either. So this model, with hoppings of range one only (including h₀) and on-site repulsion a few times the band gap up to the hard-core regime, shows the Laughlin-like state without any projection. This is a robustness check of Sections 2 and 3c, not a new kind of state: unprojected fractional Chern states of strongly repulsive bosons are known in other lattice models. What is specific is that a range one flattening is enough in this class and that dispersion, not band mixing, is what removes the state. Limits: one cluster (3×4; 4×4 has 3.8 million states per sector and was not attempted), one model (ρ = 1.0), counting checked at N_A = 3 only; at U = 1 the evidence is weaker.

## 4. Fermions (negative)

ν = 1/3, nearest-neighbour repulsion between sites (total density), with or without inter-orbital on-site U. Validation: checkerboard, 4×6, N = 8: three states at (0,0), (0,2), (0,4), spread 0.0021, gap 0.080. In the two orbital family (ρ = 1.0, 1.4), the frontier models (σ_F from 1.48 to 0.45) and the three orbital middle band (ρ = 1.0), the six lowest levels on 4×6 are at the momenta {0, 2} × {0, 2, 4}, the signature of a crystal with a 2×3 supercell; the triplet does not separate. Three orbital model at ρ = 0.5: a fourfold level at (1,0), (3,0), (1,3), (3,3). Momentum counting only.

## 5. Why T² [heuristic, not a proof]

For bosons with contact repulsion a band with T = 0 (z·band ⊂ band, z the position) has exact zero energy states obtained by multiplying by Π(z_i − z_j)². Projecting such a state back to a band with small T changes the pair factor (z_i − z_j)² = z_i² − 2z_iz_j + z_j² through P z² P − (P z P)² = P z Q z P, which is second order in the leakage Q z P, and ‖Q z P‖² per state is of order T. The term of first order in the leakage still carries a factor (z_i − z_j) and vanishes at coincidence. So the amplitude for two bosons on one site is of order T and the energy of order U·T². This predicts the exponent, not the coefficient. No band with T = 0 exists in this class (proof_nband.md, Lemma 4), so the reference state is not available as an exact object; a proof would need a different route.

## 6. WITHDRAWN (rested on a single T² law, which the data do not support)

Original text kept for the record:

For a band of range d with gap ratio r: T ≥ (2/(πd²))·r for two orbitals and for extremal bands with a constant c(N, d) (proof_unconditional.md, proof_Q.md), T ≥ c·r² for interior bands. With E₀/N ≈ c·U·T² the energy cost of the Laughlin state in a short-range model is bounded below by a power of the band gap ratio: of order U·r²/d⁴ for two orbitals. And by Theorem V a small T forces σ_F² ≳ 2/(3T), which is where the gap law gap ≈ 0.33·U·T comes from in the data: the gap closes with the area of the bubble.

## 6b. Prior work (one Sonnet scan, 36 searches, 15 papers read in full text through text conversion, 2026-11-28)

What must be said next to our statements:

1. Embedding. tr g, T and σ_F depend on the orbital embedding, the spectrum under on-site interactions does not (Simon and Rudner 2007.15008; Cano and Wang 2606.05496, Sec. 5.2; Ledwith, Vishwanath, Parker 2209.15023 define T as a minimum over vortex functions). Our T is for all orbitals at the same position, the embedding in which the Bloch projector is periodic.
2. Interaction. Okuma and Mizoguchi 2209.13215 (Table I, App. D): bosons at ν = 1/2 with on-site interaction in the original Qi Wu Zhang model at m = 1 on 4×4 show no FCI-like ground state, a basis-rotated version does. Our interaction is on the total density of a site, (U/2)n(n − 1) with n = Σ_a n_a, which is invariant under orbital rotations; theirs is orbital resolved. Checked first hand on 2026-11-28 (arXiv HTML, v1): their Eq. 1 is U Σ_{R,i} n_{R,i}(n_{R,i} − 1), projected to the lowest band (Eq. 10), 4×4, criterion ground state degeneracy only, no gap values; Table 1 lists QWZ "No", modified QWZ (σ_x and σ_z exchanged, m = 1) "Yes". They remark that curvature and metric are the same in both and the projected Hamiltonian is not basis invariant. Section 3d reproduces this and resolves the difference.
3. Exact results for ideal bands (T = 0): short-range repulsion gives exact zero energy Laughlin states whatever the curvature distribution (Wang, Cano, Millis, Liu, Yang 2105.07491; Ledwith et al. 2209.15023; Wang, Klevtsov, Liu 2210.13487). But the gap does depend on inhomogeneity there: Sarkar, Zhang, Sun 2606.07323 (spectrum equals the Landau level one times a second moment M₂ of the density modulation); Shi, Cano, Morales-Durán 2503.15900 and Moitra, Sodemann 2509.18265 (gap closing with inhomogeneity, Coulomb fermions and plasma mapping).
4. Numerical correlations: Jackson, Möller, Roy 1408.0843 (bosons, on-site, N = 8, flattened Haldane, kagome, ruby): at fixed curvature spread the gap decreases as T increases, roughly linearly; they treat σ_B as leading and T as subleading. Andrews et al. 2310.05758: 735 runs, bosons with contact interaction in Hofstadter bands, gap not monotonic in T. Neither varies σ_F at fixed T.
5. Open in the literature: Ledwith, Vishwanath, Parker ask in their outlook whether a quantitative relation between small T and the many-body gap can be derived. No power law in T was found in the scan.

Reading for our items: item 4 of Section 0 (fixed T, σ_F varied by a factor two, bosons, contact) was not found in this form; its content is in line with the exact T = 0 statements for the ground state and at odds with the M₂ dependence of the gap, so it should be stated only for the range tested. Item 5 (energy and gap falling as T → 0 along bubble families) was not found; the opposite trend at larger T is published (gap falling as T grows), so the gap must have a maximum in between, as our frontier table shows (largest near T = 0.5 to 0.75).

## 7. Open

1. Done: third cluster (Section 2) and particle entanglement spectrum (Section 3c).
2. Band dispersion and finite U: Section 3e.
3. A proof of E₀ ≤ C·U·N·T², or of a lower bound.
4. Whether any interaction gives a fermionic state at 1/3 in this class.
5. Prior work on the dependence of boson Laughlin energies on the trace condition violation: not searched.
