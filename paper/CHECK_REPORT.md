# Check report for main.tex (2026-11-28)

Scope: every theorem, corollary, constant, number and status label in `main.tex` compared with the source files in `qgeo\`. Review records and patches at the end of the proof files were taken as superseding the text above them. The referee report `out_codex_referee_new.txt` (complete, 1347 lines, ends with its verdict) was applied to the two new results. No script was run, no file outside `paper\` was changed.

Verdicts: OK (matches the source), CHANGED (the paper said more than or differently from the source and was corrected), ADDED (new text), NOTE (no change, remark only).

## Claims checked

| # | Paper label | Source label | Verdict | Change made |
|---|---|---|---|---|
| 1 | Abstract, two band bounds 2/(πd²) and 31/(48d²) | proof_unconditional.md Thm U, Cor U1; proof.md Thm 3 | OK | none |
| 2 | Abstract, range one limit 31/48 and unique profile | proof_kappa1.md Thm K, Cor K1, K2 | OK | none |
| 3 | Abstract, "one step" computer assisted | proof_kappa1.md §9 items 6, 8; proof.md Proposition 1 | CHANGED | now "three steps", matching the intro paragraph |
| 4 | Abstract, d²κ_d → 2/π | proof.md Theorem 4 (c) | OK | none |
| 5 | Abstract, T ≥ 2c_N r²/d², liminf T/r² ≥ 2/(πd²), extremal T/r² → ∞ | proof_rigidity.md Cor R2, S1, R3 and review 8b item 7 | OK | none |
| 6 | Abstract and intro (v), "interior bands reach the quadratic law" | proof_three_band.md Thm 1, Thm 3, Cor 4 (one family, middle band, N = 3) | CHANGED | "at least one interior band attains the quadratic order" |
| 7 | Abstract, "adding a multiple of the identity" | proof_three_band.md §4 (H′ = H + m(k)·1) | CHANGED | "m(k) times the identity" |
| 8 | Abstract and intro (vii), extremal bands | proof_extremal.md Thm E, Thm F; proof_extremal_reduction.md Thm F′ | CHANGED | adds the reduction to (Q); says neither (M) nor (Q) is proved |
| 9 | Abstract and intro (vi), Theorem V | proof_uncertainty.md Thm V (a), (b) | ADDED | statement, fixed N, no range or gap condition, one AI referee |
| 10 | Intro, computer assisted steps | proof.md Proposition 1; disp_theory.md Prop 6; proof_kappa1.md Prop 5, Lemma 3.4 | CHANGED | names the sympy identities in cert_kappa1.py; list of results resting on Hélein now includes Cor three, Thm V, Thm F′; "three band theorems" replaced by Thm three and Thm D |
| 11 | Intro, r = 0.285, T = 0.145 < 0.181 | README.md "Hopping range dependence" | OK | none |
| 12 | Thm U (thm:U) statement | proof_unconditional.md Thm U, Cor U2, U3 | CHANGED | the "T/r → ∞" clause now states its hypothesis h_j → f·e_∞ for the whole sequence (U3) |
| 13 | Thm U sketch: (5.1), (5.3), descent in at most ord f steps | proof_unconditional.md Prop 4, Thm U Steps 2, 3 | OK | none |
| 14 | Prop J (prop:J), coefficients 23/40, −22/15, 32/15, b = 11/32, 31π/96 | proof.md Proposition 1 | OK | none |
| 15 | Thm family (thm:family), r = (ρ²/4)(1 + O(ρ²)), T/r → 31/48; values 0.6147 to 0.6432 | proof.md Theorem 1 and its numerical check | OK | none |
| 16 | Thm rangeD (thm:rangeD), factor 31π/96 ≈ 1.0145 | proof.md Theorem 3; proof_unconditional.md §8 | OK | none |
| 17 | Thm K (thm:K) and sketch: κ(A) = max(2,4A)·min_b J/π, A = 0 gives L ≥ 1, 625 cells, slopes −97/840 and 247/210 | proof_kappa1.md Prop R, Lemmas 3.2 to 3.5, Prop 5 (cells 1 + 519 + 1 + 103 + 1), Remark after Prop 5 | OK | none |
| 18 | "A human proof of the inequality is not known to us" | proof_kappa1.md §7 item 5 | OK | none |
| 19 | Thm larged (thm:larged) (a), (b), (c) | proof.md Theorem 4 | OK | none |
| 20 | "lower bound attained asymptotically as d → ∞" (DRAFT_REPORT point 3) | proof.md §4c "is sharp" | CHANGED | "asymptotically optimal as d → ∞ in the sense of (c)"; added that it is not attained at d = 1 (Thm K) and unknown for fixed d ≥ 2 |
| 21 | J_1 = 1.01447, J_2 = 1.003393, J_3 = 1.001412, J_5 = 1.000467; d ≥ 183 | proof.md §4c numerics and "Reading" | OK | none |
| 22 | Thm Uprime (thm:Uprime), a* = d²/2, 1/4, 1/3, bounds 4/π, 0.8270 | proof_unconditional.md §5b | OK | none |
| 23 | Slopes 5/3, 5/6 numerical | genellemeler.md §1; proof_unconditional.md §5b table | OK | none |
| 24 | Numerical observation (a): 0.417 at r ≈ 0.94; 0.643 at r = 0.0045; A ≈ 0.4534; 0.6369 | README.md table; proof_kappa1.md §6 item 5 | OK | none |
| 25 | Numerical observation (b): 0.0121, 0.0042, 0.0014, 0.0004; rate r^0.75 to r^0.9 | proof_kappa1.md §7 item 2 | OK | none |
| 26 | Numerical observation (c): range two 0.1614 to 0.1617, 0.5 to 2 percent | proof.md §4b "Optimality check" | OK | none |
| 27 | Physical reading, D/W ≤ r_h and T ≥ (2/(πd²) − o(1))·D/W | proof_unconditional.md §5b "Physical reading", Cor U1 patch | OK | added one sentence: D is the single particle direct gap (genellemeler.md §5, sixth search, item 3) |
| 28 | Physical reading, T/r = 0.095 at r = 0.0058, crossover r ≈ 0.04, T ≈ 0.16 at r = 0.1 | three_band.md §1 [NUMERICAL] | OK | none (already introduced as numerical) |
| 29 | Physical reading, flat band | proof_three_band.md Prop 2 | OK | none |
| 30 | Thm R (thm:R) | proof_rigidity.md Thm R | OK | none |
| 31 | Cor R2 (cor:R2) | proof_rigidity.md Cor R1, R2; proof_nband.md Lemma 2 | OK | none |
| 32 | Prop logbound (prop:logbound) | proof_nband.md Thm A, Cor A1 | OK | none |
| 33 | Rupflin and Woodward paragraph after Thm R | genellemeler.md §5 (math search) | OK | none |
| 34 | Thm S (thm:S), "asymptotic lower bound" | proof_rigidity.md Thm S; review 8b item 7 | OK | none |
| 35 | Cor S1 (cor:S1) | proof_rigidity.md Cor S1 | OK | none |
| 36 | Paragraph after Cor S1: 16.314, "4.07 at r = 0.022" (DRAFT_REPORT point 1) | proof_three_band.md Cor 4 values; three_band.md §3 third stage (T = 1.98e-3, r = 0.02205) | CHANGED | r written as 0.02205 everywhere; README's 4.6 is the earlier second stage (noted in Appendix H) |
| 37 | Same paragraph, "leading coefficient for a free bubble is known" | genellemeler.md §5; proof_rigidity.md Remark (2) after S2, §9 A | CHANGED | says the expansion is for a known family, that we did not check whether it attains 1/(2π), and adds the project's own bubble family value T/λ_π² ≈ 0.208 (1.31 times the bound) |
| 38 | Cor R3 (cor:R3) | proof_rigidity.md Cor R3 | OK | none |
| 39 | "Its proof combines Corollary R2 with Theorem D" | proof_rigidity.md Cor R3 proof (uses Cor R1) | CHANGED | now "the first statement of Corollary R2, T ≥ c_N/Λ², with Theorem D" |
| 40 | Thm D (thm:D) and pencil example | proof_nband.md Thm D, Prop D1, Remark 2 | OK | none |
| 41 | "For N = 3 a holomorphic bubble band of an affine pencil is always the middle band" | proof_nband.md Prop D1 Remark 3 (remark with hand computation) | CHANGED | labelled as a remark of the source, not a separately labelled result |
| 42 | Thm three (thm:three) (a) to (d), ρ₁, c_κ, C_w bound | proof_three_band.md Thm 1, Prop 2, Thm 3, Cor 4 | OK | none |
| 43 | Values c(0.3,4) = 0.4511653, W₀ = 6.01335, 16.314; c(1,2) = 0.7267256, W₀ = 12, 104.65; scan minimum 16.3; rate ρ²(A log + B) | proof_three_band.md §6 values, §7 F, §10 item 1 | OK | none |
| 44 | Free optimisation T = 1.98e-3, r = 0.02205, T/r = 0.090, T/r² = 4.07 | three_band.md §3 | CHANGED | added "middle band", the three stages, "|C| = 1" |
| 45 | Cor three (cor:three), exponent two (DRAFT_REPORT point 2) | proof_three_band.md Cor 4 item 2, Cor 5; proof_rigidity.md Cor R2, review 8b | CHANGED | combination is valid: R2 covers every isolated band of every range 1 model, nearest neighbour hopping is inside range 1 (box), and Cor 4 item 2 gives D/W = r exactly for every r ≤ r₀. Rewritten with explicit quantifiers: lower bound 2c₃r² for all r ∈ (0, 1]; upper bound C₁r² only for r ≤ r₀, with r₀, C₁ depending on the fixed (μ, κ). Dependencies stated: lower bound on Thm R (Hélein; not the selection step of Thm S), Lemma 0, gradient bound; upper bound on Thm three (a) to (c), no Hélein. Says the combination is made in the paper and that proof_three_band.md Cor 5 states the lower bound only with a logarithm or in the gap scale class. The stale line "Corollary R3, not yet refereed" in Cor 5 item 4 is superseded by proof_rigidity.md 8b and is not used |
| 46 | Conj linear (conj:linear) | proof_nband.md §6.3 | OK | none |
| 47 | "No argument local to the bubble can prove the conjecture" | proof_nband.md §6.3 ("PROVEN by the formula, NUMERICAL for the table") | CHANGED | "an argument that uses only the local germ at the bubble cannot give the conjecture", with the source's status of formula and table |
| 48 | Thm E (thm:E) and its constants | proof_extremal.md Thm E; review record | OK | none |
| 49 | Lemma G (lem:G) and proof in Appendix G | proof_extremal.md Lemma G_m, (E4a) | OK | none |
| 50 | Thm F (thm:F), c and c_q | proof_extremal.md Thm F, review patch 2 | OK | none in the statement; status row now "conditional on (M)" |
| 51 | Cor E2 (cor:E2) | proof_extremal.md Cor E2, review patches 1, 3, 4 | OK | none |
| 52 | Numerical evidence (lowest band): 0.609, 0.641, 0.615, 0.63, 0.76 at r = 0.033, 1 to 1.3 times A² | three_band.md §4; proof_extremal.md §7 C, D | CHANGED | "does not gain" replaced by "no gain was found ... in these runs" |
| 53 | (Q) and Thm Fprime (thm:Fprime), constant c | proof_extremal_reduction.md (Q), Thm F′; referee findings 1, 2, 6 | ADDED | conditional theorem next to Thm F; norms fixed (operator norm for ΔH, Hilbert Schmidt for P − L); (Q) is (Q1) and (Q2) together; no implication between (M) and (Q) claimed; the (Q_q) remark marked as not written out |
| 54 | Lemma Q1 (lem:Q1) | proof_extremal_reduction.md Lemma 1; referee finding 5 | ADDED | none beyond transcription |
| 55 | Status of (Q), conic example | proof_extremal_reduction.md §4; referee finding 3 | ADDED | heuristic and referee remark labelled as such, not as proof or counterexample |
| 56 | Thm V (thm:V) (a), c′_N = min(1/4, πc_N/4) | proof_uncertainty.md Thm V (a), §1; referee finding 7 | ADDED | none beyond transcription |
| 57 | Thm V (b), 2/3 and 4π/3 | proof_uncertainty.md Thm V (b), §2; referee finding 8 | ADDED | stated as asymptotic only |
| 58 | Thm V (c) "2/3 is the value of the free bubble", "c′_N must tend to 0" | proof_uncertainty.md Thm V (c), §0; referee finding 4 | CHANGED (not carried over) | the paper says 2/3 is a product of two asymptotic lower bounds, not known to be approached; the Landau level argument is dropped |
| 59 | Thm V numerics: 1.032 ... 0.675, limit near 0.676, "minimum 0.6655 below 2/3" | proof_uncertainty.md §3 table; referee finding 9; uncertainty_check.py line 12 (grid L = 40/ρ, step 2πρ/40) | CHANGED | values reported as grid samples; the claim that the product drops below 2/3 at finite T is not made; (2/3)(31π/96) = 0.676 marked as not proved |
| 60 | Thm V three band values 1.56 to 1.9 | proof_uncertainty.md §3 last paragraph | OK | reported as coarse grid |
| 61 | Status table, definition of "proved" | README.md "Unproved items"; proof_general.md and disp_theory.md headers | CHANGED | "proved" now means a written proof exists; readings go to Notes; inherited lemmas of proof_general.md and disp_theory.md had no separate referee; added "conditional" and "numerical" |
| 62 | Status table referee counts (DRAFT_REPORT point 8) | review records of each proof file; README.md | CHANGED | added: Thm U′ one referee with three repairs; Prop logbound one referee; Thm S two referees and the doubted selection step; Thm D row (one referee); Cor R3 note (referee verdicts name R, S, R2, not R3); Cor three row; V, F′ rows with the Codex note; Thm F row marked conditional |
| 63 | Related work, Jackson Möller Roy | README.md; genellemeler.md §4 "Resolved" | CHANGED | added that their ⟨T⟩ differs from ours by A_BZ/2π |
| 64 | Related work, Jackson Bauer Roy (DRAFT_REPORT point 9) | genellemeler.md §5, sixth search, item 4 (Eq. 40 taken from the source) | CHANGED | now states the flux expansion and that the normalisation match was not checked |
| 65 | Related work, Roberts Lemma 3.1 (DRAFT_REPORT point 9) | genellemeler.md §5 item 5; README.md "What it rests on" item 5 | CHANGED | records that the lemma was read from a page image and that the normalisation match is ours |
| 66 | Related work, curvature fluctuation | proof_uncertainty.md §4 item 4; three_band.md §6; genellemeler.md §5 item 1 | ADDED | says prior work for Thm V was not searched |
| 67 | Related work, all "we did not find" statements (DRAFT_REPORT point 10) | genellemeler.md §5; three_band.md §6; README.md | OK | no novelty claim beyond "we did not find"; status table wording "new" replaced by "source file dated 2026-11-28" |
| 68 | Displaced orbitals: r = 0.26, T = 1.4e-4 against 0.133; 0.728√r (DRAFT_REPORT point 11) | genellemeler.md §3 table; disp_theory.md §0 | OK | none (numerical, out of scope) |
| 69 | Open problem 5 | three_band.md §3 | CHANGED | r = 0.02205 |
| 70 | Open problem 6 | proof_extremal.md §10; proof_extremal_reduction.md | CHANGED | adds (Q) |
| 71 | Open problem on Thm V | proof_uncertainty.md §4 | ADDED | infimum of T(1 + σ_F²), attainment of 2/3, dependence of c′_N on N |
| 72 | Open problem 7, regularity "should exist in the literature" | proof_rigidity.md §8 item 1 | CHANGED | "we expect ... we have not located one" |
| 73 | Open problem 9, C = 2 "interior minimum" (DRAFT_REPORT point 5) | README.md "Separate observation"; out_ideal_deficit.json; ideal_deficit.py header | CHANGED | "interior" is correct in the sense that the minimum over all range 1 models sits at a model with positive gap ratio (r = 0.61, 0.33, 0.34), not at r → 0; T is defined with −\|C\|; polished values agree to about 1e-13 for N = 2, 3, 4; labelled numerical |
| 74 | Appendix A (proof of Thm family) | proof.md §0 to §2 | OK | none |
| 75 | Appendix B (Thms rangeD, larged), numbers for d = 2 and d = 5 | proof.md §4b, §4c | OK | none |
| 76 | Appendix E, Lemmas bernsteinmatrix, gradient, lambdapi | proof_nband.md Lemmas 1, 2; proof_rigidity.md Lemma 0 | OK | none |
| 77 | Appendix E, derivation of Cor R2, S1, R3 | proof_rigidity.md proofs of R2, S1, R3 | OK | none |
| 78 | Appendix F, Lemmas 3interl to 3vec and proof of Thm three (a) | proof_three_band.md Lemmas 1 to 6, Thm 1 | OK | none |
| 79 | Appendix G, Lemma G proof and middle band remark | proof_extremal.md Lemma G_m and Remark 1 | OK | none |
| 80 | Appendices V and Fprime | proof_uncertainty.md §1, §2; proof_extremal_reduction.md §2, §3; referee report | ADDED | full proofs transcribed with referee fixes |
| 81 | Appendix H | all of the above | CHANGED | rows added for V, F′, (Q), Lemma Q1, appendix lemmas, numerical paragraphs, the C = 2 item and related work; Cor three row now says the combination is made in the paper |
| 82 | DRAFT_REPORT point 4 (quadratic upper bound only for the N = 3 middle band) | proof_three_band.md Cor 4, Cor 5 item 1 | OK | the paper keeps it restricted |
| 83 | DRAFT_REPORT point 6 (notation r_h, κ±_d, 𝒟, ν, 𝒯_d) | proof.md §0, §4c | NOTE | notation is the paper's own; it is defined where used and Appendix A states the renaming |
| 84 | DRAFT_REPORT point 7 (Thms U, K depend on proof_general.md and disp_theory.md) | proof_general.md Lemmas A, B, B1, A3, C2; disp_theory.md Lemmas 1, 2, Prop 6 | OK | labels in the placeholders exist in those files |
| 86 | Provenance paragraph, "checked by independent AI referees" | review records of all proof files; README.md "Unproved items" | CHANGED | now "most of them were read by one or two AI referees ... some inherited lemmas were checked only by the AI authors" |
| 85 | DRAFT_REPORT point 12 (omitted references) | genellemeler.md §5 | NOTE | not added: 2611.23409, 2608.24013, 2606.07323, 1910.08429 are named in the notes but not cited in the paper |

Claims checked: 86. Changed: 31 (the 28 CHANGED lines plus the small edits recorded in lines 27, 50 and 67). Added: 9 (lines 9, 53, 54, 55, 56, 57, 66, 71, 80).

Changes that weaken a headline claim:

1. "Interior bands reach the quadratic law" became "at least one interior band attains the quadratic order" (abstract, intro).
2. Theorem 4 (large d): "attained asymptotically" became "asymptotically optimal in the sense of d²κ_d → 2/π"; not attained at d = 1, unknown for fixed d ≥ 2.
3. The exponent 2 corollary now carries explicit quantifiers: the upper bound only for r ≤ r₀(μ, κ), the lower bound rests on Hélein through Theorem R, and the combination is the paper's.
4. "No argument local to the bubble can prove the conjecture" became a statement about the local germ, with the source's proven/numerical split.
5. Theorem V is stated as an asymptotic bound only; the source's claims that 2/3 is the free bubble value, that the product dips below 2/3 at finite T, and that c′_N must tend to 0 are not carried over.
6. "Proved" in the status table no longer implies a referee reading; Theorem F and Theorem F′ are listed as conditional.

## Could not verify

1. Bibliography: titles, years, first names and journals for every entry except Helein1991, HeleinBook (partly) and MalchiodiRupflinSharp (journal, volume, year only). TODO entries: JianGuQi, LeeClaassenThomale, JacksonMollerRoy, JacksonBauerRoy, ZhaoGeRyuYu, WangRacaSimon, UdagawaBergholtz, ShigaFukui, Fukui, OnishiFu, ShavitOreg, CanoWang, WangBraunstein, TelleLange, Haldane2018, TamPeotta, Huhtinen (full author list), Okuma, QiWuZhang (reference not identified), KapitMueller (reference not identified), EellsWood, arXiv1311.4956, arXiv2609.31437, arXiv1511.03295, arXiv2105.14672, arXiv2107.09039, arXiv2107.06902, arXiv2004.03609, arXiv2102.04470, arXiv2607.08702, arXiv2610.36738 (authors missing for these ten), RupflinWoodward, Roberts, Sharp, MalchiodiRupflinSharp (title, pages), HashimotoMeraOzawa, Helein1991 (series and pages are from the source's memory; the Codex referee confirmed journal, volume and year), HeleinBook (edition, series), SacksUhlenbeck (title, pages), Ganzburg2019, Ganzburg2022, arXiv2603.11792, arXivmath0302193. bibtex reports 41 warnings, all empty year or missing field.
2. All statements about other papers come from the project's literature notes, not from the papers.
3. No numerical value was recomputed. Every number in the paper is copied from a source file or output file; scripts were not run.
4. The proofs were not re-derived. I checked statements, constants and quantifiers against the sources and spot-checked arithmetic. Checked only at statement or heading level: proof_rigidity.md Lemmas 1 to 8 and Proposition 5 apart from its statement; proof_three_band.md Lemmas 7 and 8 and Section 5.3 beyond the final limit; the bodies of proof_general.md and disp_theory.md (only the labels and statements used were located); proof_nband.md Sections 3.1, 3.2 and 4. Arithmetic spot checks (625 = 1 + 519 + 1 + 103 + 1 cells; 31π/96·2/3 = 0.676; 16·2728 = 43648; the δ thresholds in (Q) only as quoted by the referee).
5. Whether Hélein's theorem applies as used: only the source and the Codex referee of proof_rigidity.md say so.
6. Whether the Malchiodi, Rupflin and Sharp family attains 1/(2π) in the sense of Theorem S: not checked.
7. The referee's sketch that (Q2) follows from (Q1) after shrinking δ_Q, and its conic example: not checked; reported as remarks only.
8. Whether Corollary R3 was explicitly covered by the referees of proof_rigidity.md: their verdicts name Theorems R, S and Corollary R2 only.
9. The phrase that T and σ_F are "used to judge fractional Chern insulator candidates" comes from proof_uncertainty.md §0; no reference for it is in the project files, so none is cited.
10. Placeholders remain for the full proofs of Theorems U, U′, K, R, S, D, Proposition logbound, Theorem three (b) to (d), Theorems E, F, Corollary E2 and Lemma H (Appendices C to G). Author, affiliation, date, acknowledgements and code link are left unfilled as instructed.

## Build

`pdflatex -disable-installer`, `bibtex`, `pdflatex` twice: main.pdf, 30 pages at the end of the first pass (see the follow-up below for the current build), no errors, no undefined references or citations, no overfull boxes. `longtable` (already installed with MiKTeX tools) was added for the two long tables; no package was installed.

## Follow-up pass (2026-11-28, second pass)

Sources added since the first pass: proof_Q.md (Theorem Q, Corollary Q1, review record with patches P1 to P4), out_codex_referee_Q.txt (complete), out_agy_referee_Q.txt (empty at first, complete 14 KB at 02:12, applied), the Neon patches 5 to 9 of proof_extremal_reduction.md and 4 to 7 of proof_uncertainty.md, README.md section "2026-11-28 eklemeleri". Note: main.tex was also changed on disk by another writer during this pass (the "Curvature fluctuation" paragraph was rewritten); those changes were kept and built on, not reverted.

| # | Paper label | Source label | Verdict | Change made |
|---|---|---|---|---|
| F1 | Abstract, extremal bands | proof_Q.md Thm Q, Cor Q1; proof_extremal_reduction.md Thm F′ | CHANGED | "open ... we show it would follow" became the linear law for every N with a non explicit constant, plus status |
| F2 | Abstract, review status of the newest proof | proof_Q.md review record; out_agy_referee_Q.txt | CHANGED | "two AI referee readings and a line by line reading by the session lead" |
| F3 | Abstract, "For the lowest and highest band T/r² → ∞" | proof_rigidity.md Cor R3 | CHANGED | removed from the abstract (superseded by the linear law; Cor R3 stays in the body) |
| F4 | Intro (vii) | proof_Q.md Cor Q1 | CHANGED | linear law stated as proved, constant not explicit, Thm E kept as the explicit constant partial result |
| F5 | Intro, physical summary; Section physical | proof_Q.md Cor Q1 | CHANGED | extremal bands of every N obey a linear law, constant not explicit |
| F6 | Intro, list of results resting on Hélein | proof_Q.md §9 item 11, patch P4 | CHANGED | adds Thm linear and Thm Q |
| F7 | Conj. linear (label conj:linear) | proof_Q.md Cor Q1; proof_nband.md §6.3; proof_unconditional.md Thm U, Cor U1 for N = 2 | CHANGED | now a theorem for every N ≥ 2 with c = min(δ_Q, 1/(2·10⁴C_Q), 1/(43648C_Q + 36d²/c_N)); status paragraph as instructed |
| F8 | (Q) block | proof_extremal_reduction.md (Q), patch 6 | CHANGED | "not proved" became "proved as Thm Q"; C = −1 handled by reflection; 0 < C_Q < ∞ |
| F9 | Thm F′ title | proof_extremal_reduction.md Thm F′ | CHANGED | no longer "conditional"; it is an implication, now with both hypothesis and conclusion proved |
| F10 | Thm F (via (M)) | proof_extremal.md Thm F | CHANGED | kept as history, titled "earlier reduction, superseded"; (M) itself still unproved |
| F11 | Cor E2 | proof_extremal.md Cor E2 | CHANGED | marked vacuous given the linear law, kept as history |
| F12 | Thm Q (thm:Q) statement | proof_Q.md Thm Q | ADDED | C_Q = 2.4·10¹⁸ independent of N, δ_Q(N) by compactness, same line map for (Q1) and (Q2) |
| F13 | Sharpness of the exponent 1/2 | proof_extremal_reduction.md patch 4; proof_Q.md Remark 3 | ADDED | labelled as a computation in a review record, not rechecked by the proof's author |
| F14 | Proof sketch of Thm Q | proof_Q.md §0 item 3, §5, §6, §7 | ADDED | weighted flux identity, Cauchy transform, zeta pairing |
| F15 | Appendix Q: Lemmas Q0, QA, QAp, QB, QC, QZ, Props QD, QE, proof of Thm Q | proof_Q.md Lemmas 0, A, A′, B, C, Z, Props D, E, Thm Q Steps 0 to 7; patches P1 to P4 | ADDED | transcribed with P1 (bad set {θ = 0}), P2 (integrality for the regions used), P3 (weighted energy remark), P4 (G_0 ≡ 0, indirect dependence on Lemma 8 and the projection lemma) in place |
| F16 | Appendix Q, Neon findings | out_agy_referee_Q.txt findings 2, 3, 4, 5, 6(c) | ADDED | integrality only for the regions used; smoothly embedded closed disc in Lemma QAp(d); locality of the frame identity; energy bound on D_8 before Lemma 3 |
| F17 | Constants C_B, C_H, 2.4·10¹⁸ | proof_Q.md §5, §7; review record item 2 | OK | referee recomputation 2.330·10¹⁸ quoted |
| F18 | Lemma Q1 (pointwise) | proof_extremal_reduction.md patch 5 | CHANGED | δ² ≤ 1/2 and t′ only for (i), (ii); (iii) for every δ |
| F19 | Appendix F′ | proof_extremal_reduction.md patches 3, 6, 7 | CHANGED | embedded disc case via Thm R; C = −1 by reflection; bad set measure is for bad ∩ D_{3.2λ}(c*) |
| F20 | (Q_q) remark | proof_extremal_reduction.md patch 8 | CHANGED | threshold min(δ_Q, 1, (2·10⁴C_Q)^(−1/q)) given; variant noted as unnecessary |
| F21 | Conic in orientation (N3) | proof_extremal_reduction.md patch 9 | CHANGED | the old sentence with [λ : z : Gz²] was removed in the rewrite; the conic now appears as [1 : κ̄ : εκ̄²] |
| F22 | Thm V, mean and smoothness | proof_uncertainty.md patch 6 | CHANGED | ⟨f⟩ = (4π²)⁻¹∫f; projector smooth and periodic |
| F23 | App V proof of (b) | proof_uncertainty.md patch 4 | CHANGED | reflection applied to every P_j with C_j = −1 |
| F24 | App V Remark (1) | proof_uncertainty.md patch 5 | CHANGED | max\|F_j\| |
| F25 | Thm V numerics, product below 2/3 at finite T | proof_uncertainty.md patch 3 (uncertainty_opt.py) | ADDED | local minimum 0.6059 at T = 0.0932, r = 0.135, grids 384 and 768, numerical; "2/3 is not a bound for all T"; infimum over two orbital range one models at most about 0.606 |
| F26 | Three orbital search returning to 0.6059 | coordinator message only | ADDED | attributed to the session lead; no output file found |
| F27 | Sharpness of 2/3 | proof_uncertainty.md patch 1; README.md 2026-11-28 item 1 | CHANGED | open; explicit family within about 1.5 percent |
| F28 | Status table rows V(a), V(b), F′ | review records of proof_uncertainty.md and proof_extremal_reduction.md | CHANGED | two AI referees (Codex, Neon), no fatal finding |
| F29 | Status table rows linear law, Thm Q | proof_Q.md review record; out_agy_referee_Q.txt | ADDED | proved; AI author, session lead line by line, two referees with the same fixable gap patched; δ_Q and c(N, d) not explicit; cites Hélein |
| F30 | Status table rows F, Cor E2, many body | proof_extremal.md; README.md | CHANGED/ADDED | F superseded, E2 vacuous; many body row numerical |
| F31 | Status note under the table | review records; out_agy_referee_Q.txt | CHANGED | says the Neon report on Thm Q arrived after the record and is applied in the paper only |
| F32 | Section manybody | README.md 2026-11-28 item 3; out_fci_three_4x6.txt | ADDED | negative numerical result with its limits: one filling, one or two interactions, small clusters, momentum counting only, no structure factor, no particle entanglement spectrum, no bosons |
| F33 | Related work, curvature fluctuation | README.md 2026-11-28 item 1 | CHANGED | (paragraph rewritten by the other writer to "one search was made ... did not find"); added Mera and Ozawa 2103.11583 as a listed neighbour |
| F34 | Related work, rigidity of degree one maps | README.md 2026-11-28 items 1, 2; proof_Q.md Remark 5 | ADDED | Rupflin and Woodward may contain the N = 2 case of (Q), second hand, not used; "we did not find" (Q) for N ≥ 3 or the identity |
| F35 | refs.bib | README.md 2026-11-28 item 1 | ADDED | MeraOzawa (TODO fields); arXiv2107.06902 author "Varjas and others" |
| F36 | Open problems | proof_Q.md §10; proof_uncertainty.md §4 and patch 3 | CHANGED | conjecture item replaced by explicit constants, δ_Q independence of N, H¹ version, (M); V item adds the 0.606 bound; \|C\| ≥ 2 extended; many body item added; human reading of Thm Q first |
| F37 | Appendix H | all of the above | CHANGED | rows for Thm linear, Thm Q and its lemmas, many body, 0.6059, related work; V and F′ rows point to the review record patches |

Follow-up counts: 37 claims checked, 25 changed, 11 added (F12 to F16, F25, F26, F29, F32, F34, F35), 1 unchanged (F17); F30 is counted as changed.

Headline changes in this pass: the extremal band conjecture is stated as a theorem with the status given in the source review record and the second referee report (AI author, session lead line by line, two AI referees, one fixable gap patched, no human expert); the constant is not explicit. Theorem V is now stated with the numerical fact that the product falls below 2/3 at finite T, so 2/3 is asymptotic only. Weakening of a headline claim in this pass: none beyond the ones above (the README's caution not to say "proved" before the referee reports arrived is met: both Q reports are in).

Could not verify in this pass:

1. The three orbital search returning to 0.6059 (no output file).
2. The many body numbers beyond README.md and out_fci_three_4x6.txt (out_fci_two_4x6.txt not read; no script run).
3. The proof of Theorem Q was not re-derived; statements, constants and patches were checked against proof_Q.md and the two referee reports.
4. The cited facts of proof_Q.md (Cauchy Pompeiu, Weierstrass zeta properties) are from memory in the source; Neon states it verified them from scratch.

Build after the follow-up: pdflatex, bibtex, pdflatex twice: main.pdf, 35 pages, no errors, no undefined references or citations, no overfull boxes.
## Third pass (2026-11-28): many body section

Sources: many_body.md (read in full; the corrected list of Section 0, Sections 1, 2, 3, 3b, 3c, 3d, 4, 6b used; Section 6 withdrawn and not used; the T² heuristic of Section 5 not used), out_fci_boson_pes.txt (complete, including N_A = 4 on 4×4, which appeared at 04:04 during this pass), out_fci_boson_3x6.txt (empty, not used), README.md 2026-11-28 item 3 (3×6 fermion cluster).

| # | Paper label | Source label | Verdict | Change made |
|---|---|---|---|---|
| M1 | Old subsection "A many body test (numerical, negative)" | README.md 2026-11-28 item 3 | CHANGED | removed, replaced by Section "Many-body checks" (sec:manybody) |
| M2 | Boson validation on the checkerboard model, 3×4 and 4×4 | many_body.md §1 | ADDED | numbers as in the source |
| M3 | Twofold gapped ground state in every \|C\| = 1 band tried, gaps per family | many_body.md §0 item 1, §2, §3 | ADDED | numerical; gaps 0.097 to 0.013 (3×4) and 0.087 to 0.031 (4×4) for the two orbital family, 0.053 to 0.095 frontier, 0.065 to 0.021 three orbitals |
| M4 | Both states at (0,0) on 4×4; mesh shifts change E₀/N and gap by at most 25 percent | many_body.md §0 item 1, §3b | ADDED | none beyond transcription |
| M5 | Flux insertion: gap 0.057 to 0.063; label exchange not used as evidence | many_body.md §0 item 3, §2, §3b | ADDED | the exchange is stated to occur also at C = 0; only the open gap is used |
| M6 | C = 0 control | many_body.md §1, §3b | ADDED | no gap on 3×4, gap/spread 0.03 on 4×4, gap closes at some twists |
| M7 | Entanglement counting 112 (3×4) and 352 (4×4), N_A = 3; gaps 3.03, 4.06, 5.22, 2.73; checkerboard 112 with 4.84; control no gap at 112 | many_body.md §3c; out_fci_boson_pes.txt lines 1 to 15 | ADDED | numerical |
| M8 | N_A = 4 on 4×4: count 660, largest gap 2.37 exactly after level 660 | out_fci_boson_pes.txt lines 16 to 20 | ADDED | reported because the output file has it |
| M9 | "Laughlin-like ground state on clusters up to N = 8", no thermodynamic limit claim | coordinator wording; many_body.md §0 "what this is not yet" | ADDED | as instructed |
| M10 | Fixed T = 0.313, σ_F 1.10 to 2.34: E₀/N 0.0064 to 0.0078 (under 20 percent), gap 0.075 to 0.080 (6 percent) | many_body.md §0 item 4, §3b table | ADDED | stated for the range tested only |
| M11 | Counterexample to "T alone": (T, σ_F) ≈ (0.30, 1.48), twist averaged E₀/N about 0.0077 and 0.0031; mesh range 0.0017 to 0.0044 | many_body.md §0 item 4, §3b | ADDED | the mesh sensitivity of the second model is stated |
| M12 | Family dependent exponents 2.07, 1.74, 1.34; gap/T ranges; no single law; frontier gap maximum near T = 0.5 to 0.75 | many_body.md §0 item 5, §6b reading | ADDED | three or four points each, 3×4 |
| M13 | QWZ comparison, total density against orbital resolved | many_body.md §3d | ADDED | gap/spread 5.6, 5.6, 1.3, 81 |
| M14 | Okuma and Mizoguchi | many_body.md §6b item 2 | ADDED | cited as second hand, interaction "appears to be" orbital resolved |
| M15 | Fermions at 1/3, including the frontier models | many_body.md §4; README.md item 3 (3×6) | ADDED | momentum counting only |
| M16 | Relation to Theorem V | many_body.md §0 items 4, 5, §6b items 3, 4; proof_uncertainty.md | ADDED | what V forbids, what concentration did not cost in the range tested, what is not separated (gap falls with T); no use of withdrawn Section 6 |
| M17 | Limits paragraph and embedding | many_body.md §0, §6b item 1 | ADDED | our embedding stated: all orbitals at the same position |
| M18 | Prior work of §6b | many_body.md §6b items 1 to 5 | ADDED | Simon and Rudner, Cano and Wang, Ledwith Vishwanath Parker, Okuma Mizoguchi, Wang Cano Millis Liu Yang, Wang Klevtsov Liu, Sarkar Zhang Sun, Shi Cano Morales-Durán, Moitra Sodemann, Jackson Möller Roy, Andrews et al.; search size stated |
| M19 | refs.bib | many_body.md §6b | ADDED | nine entries (SimonRudner 2007.15008, LedwithVishwanathParker 2209.15023, OkumaMizoguchi 2209.13215, WangCanoMillisLiuYang 2105.07491, WangKlevtsovLiu 2210.13487, SarkarZhangSun 2606.07323, ShiCanoMoralesDuran 2503.15900, MoitraSodemann 2509.18265, Andrews 2310.05758), all with TODO for first names, titles, years and journals |
| M20 | Abstract | many_body.md §0 | CHANGED | one sentence added: Laughlin-like ground state on clusters up to N = 8 bosons, fixed T result, fermion charge order |
| M21 | Introduction | many_body.md §0 | CHANGED | one list item added |
| M22 | Status table | many_body.md | CHANGED | one many body row replaced by four numerical rows |
| M23 | Open problems | many_body.md §7 | CHANGED | many body item rewritten |
| M24 | Appendix H | many_body.md; out_fci_boson_pes.txt | CHANGED | row points to the sections used and says Section 6 is withdrawn |
| M25 | DRAFT_REPORT.md | | CHANGED | marked superseded at the top; original text kept below |

Third pass counts: 25 claims checked, 7 changed, 18 added.

Could not verify in this pass: the many body numbers beyond many_body.md and out_fci_boson_pes.txt (no script run, out_fci_three_4x6.txt and out_fci_two_4x6.txt not reread); every prior work statement in §6b (second hand, from one scan); whether Okuma and Mizoguchi use an orbital resolved interaction.

Build after the third pass: pdflatex, bibtex, pdflatex twice: main.pdf, 38 pages, no errors, no undefined references or citations, no overfull boxes.