# Gilbarg–Trudinger: index of Lean formalizations

Status as of 2026-12-15.

**Reference.** D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, 2nd edition, Classics in Mathematics reprint of the 1998 edition (Springer, 2001). Numbers are GT's. Pages are printed pages of that reprint (the page carrying the header of the statement). Each row gives a one-line paraphrase in our own words; no text of the book is reproduced.

**Scope.** Every numbered theorem, lemma and corollary of Chapters 2–17 (GT has 17 chapters; Chapter 1, the introduction, has no numbered results). Chapters 2–9 also have rows for definitions ("Def"), section-level statements ("§") and the unnumbered statements of §6.7; a few numbered estimates that are cited as results, such as (9.51), have their own rows. Only numbered theorems, lemmas and corollaries are counted.

**Pinned Lean corpora.** Mathlib `fc4f59e5` (Lean v4.36.0); PaperLib (google-deepmind/formal-papers) `73c76b4ba`; TauCeti `d91980bd`. Paths are relative to each package root. Many PaperLib declarations live in the `TauCeti.PDE` namespace or at top level (`PDE.…`, `EllipticPDE.…`, `HolderPotential.…`); the fully qualified name is given as declared. "Armstrong et al." entries refer to S. Armstrong's repositories EllipticRegularityLean (ERL), DeGiorgi (DG) and CoarseDeGiorgi (CDG), which use older Lean versions.

**Columns.**

- *ReactionDiffusionLib*: this repository, with the repository-relative file and the fully qualified declaration name. **proved**: a frozen statement (listed in `frozen-manifest.json`, state `SEALED`) with a complete Lean proof. **in progress**: a frozen statement whose proof is not complete (none in this release). **sealed definition**: a frozen definition. "internal (not an anchor)": a declaration of this repository, not listed in `frozen-manifest.json`, that proves the result or a special case of it. "own formulation": a frozen statement of this repository that is not a statement of GT (not counted).
- *PaperLib / Mathlib / TauCeti*: the best match in the pinned libraries, as package · declaration · file, and the Armstrong et al. match where one was recorded.
- *Class / note*: the class of our statement ("ours: …") and of the library match.

**Classes.** A Lean declaration counts as GT's result only if it states GT's result as printed, allowing only (i) weaker hypotheses (a more general theorem, e.g. n ≥ 1 instead of n ≥ 2, or less regularity), (ii) Lean encodings exactly equivalent to GT's notions, and (iii) GT's conventions made explicit (a domain is a connected open set, p. 9).

- **VERBATIM**: GT's statement in the above sense; the note names the weakenings or encodings used.
- **SPECIAL**: needs extra hypotheses or covers a special case; the note says what is missing.
- **DIFFERENT**: a related statement with a different conclusion, norm or solution class.
- **not formalized**: no Lean statement found.

**Counts.** Each numbered theorem, lemma and corollary is counted once, in the first applicable column: ours proved, ours in progress, ours internal, elsewhere VERBATIM, SPECIAL, DIFFERENT, not formalized. Primed items (e.g. 6.24′, 17.18′, 17.26′), definitions, section-level rows, numbered estimates and own-formulation rows are listed but not counted.

**Checks.** Every matched declaration was read at signature level, together with the definitions it uses; a match was never recorded from a name search alone. Checks of 2026-12-12 (Chapters 2–9): for GT 4.1–4.6, 6.1–6.4, 6.6, 6.8, 6.14, 6.26–6.31, 9.1, 9.4–9.6 and 9.11–9.15, `#print axioms` was run on every matched library declaration whose module was built; rows marked † are in library modules that were not built at the time, so their axioms were not checked; for those and the other rows of Chapters 2–9 a text search of the import closure found no `sorry`. Checks of 2026-12-15: `#print axioms` was run on the library matches of GT 2.1–2.13, 4.3, Chapter 5, 6.9, 7.9, 9.2, 9.3, 9.7, Chapter 11 and 17.6. In both checks every probed declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. The other library matches of Chapters 10–17 were checked at signature level only; their axioms were not checked (in particular 16.12, and 17.22–17.24, which rest on a cited result that PaperLib does not prove). The Armstrong et al. entries are those of 2026-12-12 and were not re-checked. Entries that could not be checked are marked UNVERIFIED.

## Summary

| Ch. | title | numbered results | ours proved | ours in progress | ours internal | elsewhere VERBATIM | SPECIAL | DIFFERENT | not formalized |
|---|---|---|---|---|---|---|---|---|---|
| 2 | Laplace's Equation | 14 | 0 | 0 | 0 | 10 | 2 | 2 | 0 |
| 3 | The Classical Maximum Principle | 12 | 0 | 0 | 0 | 0 | 11 | 1 | 0 |
| 4 | Poisson's Equation and the Newtonian Potential | 16 | 0 | 0 | 1 | 1 | 4 | 7 | 3 |
| 5 | Banach and Hilbert Spaces | 12 | 0 | 0 | 0 | 9 | 2 | 1 | 0 |
| 6 | Classical Solutions; the Schauder Approach | 38 | 6 | 0 | 1 | 4 | 11 | 6 | 10 |
| 7 | Sobolev Spaces | 28 | 0 | 0 | 0 | 2 | 22 | 1 | 3 |
| 8 | Generalized Solutions and Regularity | 38 | 0 | 0 | 0 | 0 | 20 | 11 | 7 |
| 9 | Strong Solutions | 31 | 6 | 0 | 0 | 6 | 8 | 4 | 7 |
| 10 | Maximum and Comparison Principles | 10 | 0 | 0 | 0 | 0 | 1 | 1 | 8 |
| 11 | Topological Fixed Point Theorems and Their Application | 11 | 0 | 0 | 0 | 4 | 0 | 0 | 7 |
| 12 | Equations in Two Variables | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 7 |
| 13 | Hölder Estimates for the Gradient | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 8 |
| 14 | Boundary Gradient Estimates | 17 | 0 | 0 | 0 | 0 | 1 | 0 | 16 |
| 15 | Global and Interior Gradient Bounds | 19 | 0 | 0 | 0 | 0 | 0 | 0 | 19 |
| 16 | Equations of Mean Curvature Type | 21 | 0 | 0 | 0 | 1 | 0 | 0 | 20 |
| 17 | Fully Nonlinear Equations | 30 | 0 | 0 | 0 | 2 | 1 | 3 | 24 |
| total | | 312 | 12 | 0 | 2 | 39 | 83 | 37 | 139 |

# Part I. Linear Equations

## Chapter 1. Introduction

No numbered results.

## Chapter 2. Laplace's Equation

Count (14 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 10 / SPECIAL 2 / DIFFERENT 2 / not formalized 0.


### §2.1 The Mean Value Inequalities (p. 13)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def | 13 | harmonic functions (C², Δu = 0) | — | Mathlib · `InnerProductSpace.HarmonicOnNhd` · `Mathlib/Analysis/InnerProductSpace/Harmonic/Basic.lean`<br>Armstrong et al.: ERL weak harmonic functions (DIFFERENT) | **VERBATIM**: n ≥ 1 |
| 2.1 | 14 | mean-value (in)equalities on spheres and balls | — | TauCeti · `InnerProductSpace.HarmonicOnNhd.average_toSphere_eq`, `InnerProductSpace.HarmonicOnNhd.setAverage_ball_eq`, `TauCeti.le_average_toSphere_of_laplacian_nonneg`, `TauCeti.le_setAverage_ball_of_laplacian_nonneg` · `TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Basic.lean` | **VERBATIM**: any dimension; superharmonic case via −u |

### §2.2 Maximum and Minimum Principle (p. 15)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.2 | 15 | strong maximum principle for subharmonic functions | — | TauCeti · `TauCeti.eqOn_const_of_laplacian_nonneg_of_isMaxOn` · `TauCeti/Analysis/InnerProductSpace/Laplacian/StrongMaximumPrinciple.lean` | **VERBATIM** |
| 2.3 | 15 | weak maximum principle, bounded domains | — | TauCeti · `TauCeti.SubharmonicOn.le_of_le_frontier` · `TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean` | **VERBATIM**: comparison form (h ≡ sup over ∂Ω of u gives (2.7)); inf case via −u; TauCeti's subharmonic functions: equivalence with GT's comparison definition is classical, the converse direction is not in TauCeti |
| 2.4 | 15 | uniqueness for the Dirichlet problem for Poisson's equation | — | TauCeti · `TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier` · `TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean` | **VERBATIM**: connectedness not needed |

### §2.3 The Harnack Inequality (p. 16)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.5 | 16 | Harnack inequality for nonnegative harmonic functions | — | TauCeti · `IsCompact.harnack_inequality` · `TauCeti/Analysis/PDE/Harnack/Basic.lean`<br>Armstrong et al.: ERL `PDE.exists_harnack_constant` (DIFFERENT: weak, unit ball, d ≥ 3) | **VERBATIM**: any compact K ⊆ Ω in place of Ω′ ⋐ Ω (K need not be connected) |

### §2.4 Green's Representation (p. 17)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §2.4 | 17 | Green representation formula; ball Green function and Poisson kernel | — | PaperLib · `PaperLib.Analysis.PDE.SchauderLayerFoundation.green_representation_ckHolder` · `PaperLib/Analysis/PDE/SchauderLayerFoundation/GreenRepresentation.lean`<br>Armstrong et al.: ERL `PDE.greenExists` (DIFFERENT) | **SPECIAL**: harmonic u, n ≥ 3, C^{1,α} domains; ball Green function |

### §2.5 The Poisson Integral (p. 19)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.6 | 20 | Poisson integral solves the Dirichlet problem in a ball | — | TauCeti · `TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq` · `TauCeti/Analysis/PDE/PoissonIntegral/Ball.lean` | **SPECIAL**: Poisson formula for the unit ball only |

### §2.6 Convergence Theorems (p. 21)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.7 | 21 | mean-value characterization of harmonic functions | — | TauCeti · `TauCeti.harmonicOnNhd_iff_continuousOn_setAverage_ball_eq` · `TauCeti/Analysis/InnerProductSpace/Harmonic/MeanValue/Converse.lean` | **DIFFERENT**: ball means for small radii instead of sphere means |
| 2.8 | 21 | uniform limits of harmonic functions are harmonic | — | TauCeti · `TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn` · `TauCeti/Analysis/InnerProductSpace/Harmonic/Convergence.lean` | **VERBATIM**: locally uniform limits |
| 2.9 | 22 | Harnack convergence theorem | — | TauCeti · `TauCeti.tendstoLocallyUniformlyOn_iSup_of_monotone`, `TauCeti.harmonicOnNhd_iSup_of_monotone` · `TauCeti/Analysis/PDE/Harnack/Convergence.lean` | **VERBATIM** |

### §2.7 Interior Estimates of Derivatives (p. 22)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.10 | 23 | interior derivative estimates for harmonic functions | — | TauCeti · `InnerProductSpace.HarmonicOnNhd.norm_iteratedFDeriv_le_of_norm_le` · `TauCeti/Analysis/InnerProductSpace/Harmonic/IteratedFDeriv.lean`<br>Armstrong et al.: ERL `PDE.exists_harmonic_pointwise_derivative_bound` (DIFFERENT) | **DIFFERENT**: constant (2ⁿ⁺¹nk/R)^k |
| 2.11 | 23 | compactness of bounded families of harmonic functions | — | PaperLib · `Complex.isCompact_closure_range_of_isLocallyBoundedOn_harmonicOnNhd` · `PaperLib/Analysis/HarmonicMapping/Normal.lean` | **SPECIAL**: n = 2 only |

### §2.8 The Dirichlet Problem; the Method of Subharmonic Functions (p. 23)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 2.12 | 24 | Perron's method | — | TauCeti · `TauCeti.harmonicOnNhd_perronSolution` · `TauCeti/Analysis/PDE/Perron/Basic.lean` | **VERBATIM**; TauCeti's subharmonic functions: equivalence with GT's comparison definition is classical, the converse direction is not in TauCeti |
| 2.13 | 25 | barriers give boundary values of the Perron solution | — | TauCeti · `TauCeti.tendsto_perronSolution_of_isBarrier` · `TauCeti/Analysis/PDE/Perron/Barrier.lean` | **VERBATIM**; TauCeti's subharmonic functions: equivalence with GT's comparison definition is classical, the converse direction is not in TauCeti |
| 2.14 | 26 | solvability of the Dirichlet problem ⇔ regular boundary | — | TauCeti · `TauCeti.forall_mem_frontier_exists_isBarrier_iff` · `TauCeti/Analysis/PDE/Perron/Regular.lean` | **VERBATIM**: connectedness not needed; TauCeti's subharmonic functions: equivalence with GT's comparison definition is classical, the converse direction is not in TauCeti |

### §2.9 Capacity (p. 27)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §2.9 | 27 | capacity and the Wiener criterion | — | PaperLib · `TauCeti.wiener_criterion_iff` · `PaperLib/Analysis/EllipticBoundaryContinuity/WienerCriterion.lean` | **DIFFERENT**: Wiener series with condenser capacities relative to doubled balls |

## Chapter 3. The Classical Maximum Principle

Count (12 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 11 / DIFFERENT 1 / not formalized 0.


### §3.1 The Weak Maximum Principle (p. 32)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 3.1 | 32 | weak maximum principle for non-divergence operators | — | PaperLib · `PDE.MaxPrinciple.elliptic_weak_max_principle_of_c_eq_zero` · `PaperLib/Analysis/PDE/MaximumPrinciple/EllipticHopf.lean` † | **SPECIAL**: uniformly elliptic, bounded b |

### §3.2 The Strong Maximum Principle (p. 33)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 3.2 | 33 | weak maximum principle with c ≤ 0 | — | PaperLib · `PDE.MaxPrinciple.elliptic_weak_max_principle` · `PaperLib/Analysis/PDE/MaximumPrinciple/EllipticHopf.lean` † | **SPECIAL**: uniformly elliptic, bounded b |
| 3.3 | 33 | comparison principle and Dirichlet uniqueness | — | PaperLib · `PDE.MaxPrinciple.elliptic_comparison_principle` · `PaperLib/Analysis/PDE/MaximumPrinciple/EllipticHopf.lean` † | **SPECIAL**: uniformly elliptic, bounded b |
| 3.4 | 34 | Hopf boundary-point lemma | — | TauCeti · `TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv` · `TauCeti/Analysis/PDE/MaximumPrinciple/HopfLemma.lean` | **SPECIAL**: uniform ellipticity and bounded coefficients near the point |
| 3.5 | 35 | strong maximum principle (Hopf) | — | TauCeti · `TauCeti.PDE.eqOn_const_of_sum_mul_fderiv_fderiv_add_fderiv_nonneg_of_isMaxOn` · `TauCeti/Analysis/PDE/MaximumPrinciple/HopfLemma.lean` | **SPECIAL**: local uniform ellipticity bounds |
| 3.6 | 35 | uniqueness for the Neumann problem | — | PaperLib · `TauCeti.PDE.IsSmoothNeumannDomain.eqOn_of_isClassicalScreenedNeumannSolution` · `PaperLib/Analysis/ParabolicEllipticSchauder/NeumannEnergy.lean` | **SPECIAL**: L = Δ − λ, λ > 0, C^{2,θ} domain |

### §3.3 Apriori Bounds (p. 36)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 3.7 | 36 | a priori sup bound for Lu = f | — | TauCeti · `TauCeti.PDE.le_add_of_mul_sub_le_sum_mul_fderiv_fderiv_add_fderiv_le_frontier` · `TauCeti/Analysis/PDE/MaximumPrinciple/NonDivergence/Basic.lean` | **SPECIAL**: uniformly elliptic, bounded b; compact-set form |
| 3.8 | 37 | a priori bound for c of any sign in narrow domains | — | PaperLib · `PDE.MaxPrinciple.abp_narrow_domain_max_principle` · `PaperLib/Analysis/PDE/MaximumPrinciple/AleksandrovBakelmanPucci.lean` † | **DIFFERENT**: narrow-domain principle (conclusion u ≤ 0) |

### §3.4 Gradient Estimates for Poisson's Equation (p. 37)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 3.9 | 41 | interior gradient estimates for Poisson's equation | — | TauCeti · `InnerProductSpace.HarmonicOnNhd.norm_fderiv_le_of_norm_le_of_mem_ball` · `TauCeti/Analysis/InnerProductSpace/Harmonic/Decay.lean` | **SPECIAL**: harmonic functions, first estimate only |

### §3.5 A Harnack Inequality (p. 41)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 3.10 | 41 | planar Harnack inequality for non-divergence equations | — | TauCeti · `InnerProductSpace.HarmonicOnNhd.harnack_inequality` · `TauCeti/Analysis/PDE/Harnack/Planar.lean` | **SPECIAL**: Laplacian only |
| 3.11 | 44 | planar Harnack inequality on subdomains | — | TauCeti · `IsCompact.harnack_inequality` · `TauCeti/Analysis/PDE/Harnack/Basic.lean` | **SPECIAL**: Laplacian only |
| 3.12 | 44 | Liouville theorem in the plane | — | Mathlib · `InnerProductSpace.bounded_harmonic_on_complex_plane_is_constant` · `Mathlib/Analysis/Complex/Harmonic/Liouville.lean` | **SPECIAL**: Laplacian only, two-sided bound |

### §3.6 Operators in Divergence Form (p. 45)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §3.6 | 45 | weak maximum principle for divergence-form operators | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.value_le_const_of_small_drift_of_poincare` · `TauCeti/Analysis/PDE/MaximumPrinciple/Weak.lean` | **DIFFERENT**: H¹ setting with Poincaré hypothesis |

## Chapter 4. Poisson's Equation and the Newtonian Potential

Count (16 numbered results): ours proved 0 / ours in progress 0 / ours internal 1 / elsewhere VERBATIM 1 / SPECIAL 4 / DIFFERENT 7 / not formalized 3.


### §4.1 Hölder Continuity (p. 51)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def | 52 | Hölder spaces C^{k,α}(Ω̄), C^{k,α}(Ω) and their norms | — | TauCeti · `TauCeti.CkHolderSpaceOn` · `TauCeti/Analysis/Holder/OpenSet.lean` | **SPECIAL**: global space only (bounded derivative fields, globally Hölder k-th field, no extension of derivatives to Ω̄); local C^{k,α}(Ω) not covered; equivalent norm |

### §4.2 The Dirichlet Problem for Poisson's Equation (p. 54)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 4.1 | 54 | Newtonian potential of bounded integrable f is C¹, with formula for Dw | — | PaperLib · `PaperLib.PDE.hasFDerivAt_newtonianKernel_integral` · `PaperLib/Analysis/PDE/NewtonianPotentialW2p.lean` †<br>Armstrong et al.: ERL `PDE.contDiff_newtonPotential_and_coordDeriv` (DIFFERENT: smooth compactly supported vector data) | **SPECIAL**: n ≥ 3 |
| 4.2 | 55 | Newtonian potential of bounded locally Hölder f is C², Δw = f, formula for D²w | — | PaperLib · `TauCeti.PDE.exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution` · `PaperLib/Analysis/PDE/ConformalSymGrad/PlanarNewtonian.lean` † | **SPECIAL**: n = 2; compactly supported Hölder f; no formula for D²w |
| 4.3 | 56 | classical Dirichlet problem for Poisson's equation when all boundary points are regular | — | TauCeti · `TauCeti.PDE.exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier` · `TauCeti/Analysis/PDE/Perron/Poisson.lean`; TauCeti · `TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier` · `TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean` | **VERBATIM**: with companion uniqueness lemma |

### §4.3 Hölder Estimates for the Second Derivatives (p. 56)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def (4.17) | 61 | weighted interior Hölder norms | — | — | not formalized |
| 4.4 | 57 | C^{2,α} estimate for the Newtonian potential on concentric balls | — | PaperLib · `TauCeti.PDE.exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution` · `PaperLib/Analysis/PDE/ConformalSymGrad/PlanarNewtonian.lean` † | **SPECIAL**: n = 2; compactly supported Hölder f |
| 4.5 | 60 | C^{2,α} estimate for compactly supported C² solutions of Δu = f in ℝⁿ | — | TauCeti · `TauCeti.PDE.exists_holderWith_iteratedFDeriv_two_and_norm_le_of_sum_smul_fderiv_fderiv` · `TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/WholeSpace.lean` | **DIFFERENT**: sup\|u\| on the right; Hölder D²u assumed |
| 4.6 | 60 | interior Schauder estimate for Poisson's equation on concentric balls | internal (not an anchor) · `ReactionDiffusionLib/ObliqueProblem/Internal/Thm626/Interior.lean` · `ReactionDiffusionLib.ObliqueProblem.Thm626.exists_interior_estimate` | PaperLib · `PDE.Schauder.exists_higherOrder_schauder_closedBall_estimate` · `PaperLib/Analysis/PDE/HigherOrderSchauder.lean` †<br>Armstrong et al.: ERL `PDE.exists_schauderC1alpha_constant` (DIFFERENT: divergence form, C^{1,α}) | ours: SPECIAL (one fixed pair of balls at unit scale). Elsewhere: **SPECIAL**: constant depends on the radii; u ∈ C^{2,α}_loc assumed |
| 4.7 | 61 | bounded solution sets of Poisson's equation are precompact in C² | — | PaperLib · `TauCeti.PDE.exists_c2_subseq_of_uniform_c2alpha_ball` · `PaperLib/Analysis/EllipticPDE/SchauderDrift.lean` † | **DIFFERENT**: Arzelà–Ascoli under uniform C^{2,α} bounds |
| 4.8 | 62 | interior C^{2,α} estimate in weighted norms | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le` · `TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/Scaled.lean` | **DIFFERENT**: ball-wise scaled seminorm estimate |
| 4.9 | 62 | ball Dirichlet problem with boundary-singular data | — | — | not formalized |

### §4.4 Estimates at the Boundary (p. 64)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 4.10 | 64 | half-ball C^{2,a} estimate for the Newtonian potential | — | — | not formalized |
| 4.11 | 64 | C^{2,α} estimate in a half-ball for Δu = f, u = 0 on the flat part | — | PaperLib · `TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_halfBall_of_sum_smul` · `PaperLib/Analysis/EllipticPDE/HalfSpaceSchauder.lean` | **DIFFERENT**: Du, D²u bounds on the right |
| 4.12 | 66 | weighted C^{2,a} estimate up to a flat boundary portion | — | — | not formalized |
| 4.13 | 66 | solutions of Δu = f, u = 0 on a ball boundary are C^{2,α} up to the boundary | — | PaperLib · `TauCeti.PDE.exists_dirichlet_laplacian_solution` · `PaperLib/Analysis/EllipticPDE/DirichletLaplacian.lean` | **DIFFERENT**: existence with zero data, not regularity of a given solution |
| 4.14 | 67 | C^{2,α} solvability of Δu = f, u = φ in a ball | — | PaperLib · `TauCeti.PDE.exists_dirichlet_laplacian_solution` · `PaperLib/Analysis/EllipticPDE/DirichletLaplacian.lean` | **SPECIAL**: zero boundary data; existence only |

### §4.5 Hölder Estimates for the First Derivatives (p. 67)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 4.15 | 68 | interior C^{1,α} estimate for Poisson's equation with bounded f | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient` · `TauCeti/Analysis/PDE/Regularity/GradientHolder.lean`<br>Armstrong et al.: ERL `PDE.exists_schauderC1alpha_constant` (DIFFERENT) | **DIFFERENT**: weak H¹ solutions, L² gradient term |
| 4.16 | 69 | C^{1,α} estimate up to a flat boundary portion | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_sub_compHyperplaneReflectionL` · `TauCeti/Analysis/PDE/Regularity/Boundary/GradientHolder.lean` | **DIFFERENT**: Lᵠ right-hand side, weak solutions |

## Chapter 5. Banach and Hilbert Spaces

Count (12 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 9 / SPECIAL 2 / DIFFERENT 1 / not formalized 0.


### §5.1 The Contraction Mapping Principle (p. 74)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.1 | 74 | contraction mapping principle | — | Mathlib · `ContractingWith.fixedPoint_isFixedPt`, `ContractingWith.fixedPoint_unique` · `Mathlib/Topology/MetricSpace/Contracting.lean` | **VERBATIM**: nonempty complete metric space |

### §5.2 The Method of Continuity (p. 74)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.2 | 75 | method of continuity | — | TauCeti · `ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap` · `TauCeti/Analysis/Normed/Operator/MethodOfContinuity.lean` | **VERBATIM**. Used in ReactionDiffusionLib through PaperLib's `TauCeti.PDE.method_of_continuity`. |

### §5.3 The Fredholm Alternative (p. 75)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.3 | 76 | Fredholm alternative for compact operators | — | Mathlib · `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` · `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean` | **SPECIAL**: Banach space. Related internal lemma (DIFFERENT: a one-to-one compact perturbation of an isomorphism is onto): `ReactionDiffusionLib.ObliqueProblem.Remark631.surjective_add_of_injective` in `ReactionDiffusionLib/ObliqueProblem/Internal/Remark631/Fredholm.lean`. |
| 5.4 | 76 | Riesz lemma | — | Mathlib · `riesz_lemma_of_lt_one` · `Mathlib/Analysis/Normed/Module/RieszLemma.lean` | **VERBATIM** |
| 5.5 | 78 | eigenvalues of compact operators | — | TauCeti · `IsCompactOperator.countable_eigenvalues`, `IsCompactOperator.finite_eigenvalues_norm_ge` · `TauCeti/Analysis/Normed/Operator/Compact/Spectrum.lean`; TauCeti · `IsCompactOperator.finiteDimensional_eigenspace` · `TauCeti/Analysis/Normed/Operator/Compact/Eigenspace.lean` | **VERBATIM**: three declarations |

### §5.6 The Projection Theorem (p. 81)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.6 | 81 | projection theorem | — | Mathlib · `Submodule.exists_add_mem_mem_orthogonal` · `Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean` | **VERBATIM** |

### §5.7 The Riesz Representation Theorem (p. 82)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.7 | 82 | Riesz representation theorem | — | Mathlib · `InnerProductSpace.toDual` · `Mathlib/Analysis/InnerProductSpace/Dual.lean` | **VERBATIM** (an isometric equivalence; uniqueness = injectivity, ‖F‖ = ‖f‖ = isometry, plus `InnerProductSpace.toDual_symm_apply`) |

### §5.8 The Lax–Milgram Theorem (p. 83)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.8 | 83 | Lax-Milgram theorem | — | Mathlib · `IsCoercive.continuousLinearEquivOfBilin` · `Mathlib/Analysis/InnerProductSpace/LaxMilgram.lean` | **VERBATIM**: via Riesz representation (a definition, with `IsCoercive.continuousLinearEquivOfBilin_apply` and `IsCoercive.unique_continuousLinearEquivOfBilin`; unknown in the first slot, flipped form) |

### §5.9 The Fredholm Alternative in Hilbert Spaces (p. 83)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.9 | 84 | adjoint of a compact operator is compact | — | TauCeti · `IsCompactOperator.adjoint` · `TauCeti/Analysis/Normed/Operator/Compact/HilbertAdjoint.lean` | **VERBATIM** |
| 5.10 | 84 | closure of range = orthogonal complement of adjoint kernel | — | Mathlib · `ContinuousLinearMap.orthogonal_ker` · `Mathlib/Analysis/InnerProductSpace/Adjoint.lean` | **VERBATIM**: stated for the adjoint |
| 5.11 | 84 | Fredholm alternative in Hilbert spaces | — | Mathlib · `IsCompactOperator.hasEigenvalue_or_mem_resolventSet` · `Mathlib/Analysis/Normed/Operator/Compact/FredholmAlternative.lean` | **DIFFERENT**: pieces present, not packaged |

### §5.10 Weak Compactness (p. 85)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 5.12 | 85 | weak sequential compactness of bounded sets | — | TauCeti · `TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure` · `TauCeti/Analysis/Normed/Module/WeakSpace/SeqCompact.lean` | **SPECIAL**: relatively weakly compact sets |

## Chapter 6. Classical Solutions; the Schauder Approach

Count (38 numbered results): ours proved 6 / ours in progress 0 / ours internal 1 / elsewhere VERBATIM 4 / SPECIAL 11 / DIFFERENT 6 / not formalized 10.


### §6.1 Schauder Interior Estimates (p. 89)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.1 | 87 | Schauder estimates for constant-coefficient operators (interior and half-ball) | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le` · `TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/Scaled.lean` | **SPECIAL**: concentric balls, top seminorm only |
| 6.2 | 90 | interior Schauder estimate in weighted norms | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv_of_mul_rpow_le` · `TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/Scaled.lean`<br>Armstrong et al.: ERL `PDE.exists_schauderC1alpha_constant` (DIFFERENT: divergence form, C^{1,α}) | **SPECIAL**: concentric balls, b = c = 0, top seminorm only |
| 6.3 | 93 | interior C^{2,α} estimate on subdomains; compactness | — | PaperLib · `PDE.Schauder.exists_higherOrder_schauder_closedBall_estimate` · `PaperLib/Analysis/PDE/HigherOrderSchauder.lean` † | **SPECIAL**: concentric balls only |

### §6.2 Boundary and Global Estimates (p. 94)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def | 94 | C^{k,α} domains and boundary portions | — | PaperLib · `TauCeti.PDE.IsC2AlphaDomain` · `PaperLib/Analysis/EllipticPDE/RegularDomains.lean` | **SPECIAL**: k = 2 only (also C^{1,1}) |
| Def | 94 | C^{2,α} boundary portion T ⊆ ∂Ω (local flattening charts) | **sealed definition** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/IsC2AlphaBoundaryPortion.lean` · `ReactionDiffusionLib.GilbargTrudinger.IsC2AlphaBoundaryPortion` | — | ours: VERBATIM for k = 2 (n ≥ 1; Ω need not be bounded or connected; neighbourhood U in place of a ball) |
| 6.4 | 95 | Schauder estimate up to a flat boundary portion, zero data | — | PaperLib · `TauCeti.PDE.exists_holderOnWith_iteratedFDeriv_two_halfBall_of_sum_smul` · `PaperLib/Analysis/EllipticPDE/HalfSpaceSchauder.lean` | **DIFFERENT**: Du, D²u bounds on the right |
| 6.5 | 96 | local Schauder estimate near a C^{2,α} boundary portion | — | PaperLib · `TauCeti.PDE.exists_chart_boundary_c2alpha_bootstrap` · `PaperLib/Analysis/EllipticPDE/ChartBootstrap.lean` | **DIFFERENT**: C^{1,α} norm of u on the right; c ≤ 0 |
| 6.6 | 98 | global Schauder estimate on C^{2,α} domains | — | PaperLib · `TauCeti.PDE.schauder_boundary_c2alpha_estimate` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **VERBATIM**: n ≥ 1; Ω need not be connected |
| 6.7 | 100 | local boundary estimate near a C^{2,α} portion | — | PaperLib · `TauCeti.PDE.exists_chart_boundary_c2alpha_bootstrap` · `PaperLib/Analysis/EllipticPDE/ChartBootstrap.lean` | **DIFFERENT**: whole boundary, zero data; C^{1,α} norm on the right |

### §6.3 The Dirichlet Problem (p. 100)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.8 | 100 | C^{2,α} Dirichlet solvability for L (c ≤ 0) reduced to Poisson | — | PaperLib · `TauCeti.PDE.schauder_boundary_dirichlet_exists_and_unique` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **VERBATIM**: unconditional (Poisson case proved); n ≥ 1 |
| 6.9 | 101 | C^{2,α} Dirichlet problem in a ball | — | PaperLib · `TauCeti.PDE.schauder_boundary_dirichlet_ball` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **VERBATIM**: n ≥ 1 |
| 6.10 | 102 | ball Dirichlet problem, continuous data | — | — | not formalized |
| 6.11 | 103 | Perron method for L with Hölder coefficients | — | TauCeti · `TauCeti.harmonicOnNhd_perronSolution` · `TauCeti/Analysis/PDE/Perron/Basic.lean` | **SPECIAL**: Laplace equation only |
| 6.12 | 104 | local barriers give boundary continuity of the Perron solution | — | TauCeti · `TauCeti.tendsto_perronSolution_of_isBarrier` · `TauCeti/Analysis/PDE/Perron/Barrier.lean` | **SPECIAL**: Laplace equation only |
| 6.13 | 106 | Dirichlet problem with continuous data under the exterior sphere condition | — | PaperLib · `TauCeti.PDE.existsUnique_poisson_dirichlet_of_exterior_cone` · `PaperLib/Analysis/EllipticBoundaryContinuity/Modulus/BoundaryRegularity.lean` | **SPECIAL**: Laplacian only |
| 6.14 | 107 | unique C^{2,α}(Ω̄) solvability on C^{2,α} domains, c ≤ 0 | — | PaperLib · `TauCeti.PDE.schauder_boundary_dirichlet_exists_and_unique` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **VERBATIM**: n ≥ 1; Ω need not be connected |
| 6.15 | 107 | Fredholm alternative, Schauder setting | — | — | not formalized |

### §6.4 Interior and Boundary Regularity (p. 109)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.16 | 109 | C² solutions with C^α data are C^{2,α}_loc | — | TauCeti · `TauCeti.PDE.exists_mem_nhds_holderOnWith_iteratedFDeriv_two_of_laplacian` · `TauCeti/Analysis/PDE/Regularity/Hessian/Schauder/Basic.lean` | **SPECIAL**: Laplacian only |
| 6.17 | 109 | interior higher regularity C^{k+2,α} | — | PaperLib · `PDE.Schauder.locallyContDiffHolderOn_add_two_of_elliptic` · `PaperLib/Analysis/PDE/HigherOrderSchauder.lean` † | **SPECIAL**: u ∈ C^{2,α}_loc assumed |
| 6.18 | 111 | regularity up to a C^{2,α} boundary portion | — | PaperLib · `TauCeti.PDE.schauder_boundary_dirichlet_exists_and_unique` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **SPECIAL**: T = ∂Ω, c ≤ 0, via uniqueness |
| 6.19 | 111 | global higher regularity C^{k+2,α}(Ω̄) | — | PaperLib · `TauCeti.PDE.schauder_boundary_dirichlet_exists_and_unique` · `PaperLib/Analysis/EllipticPDE/BoundarySchauder.lean` | **SPECIAL**: k = 0, c ≤ 0, via uniqueness |

### §6.5 An Alternative Approach (p. 112)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.20 | 112 | weighted interior estimate, boundary-decay weights | — | — | not formalized |
| 6.21 | 113 | weighted barrier bound in a ball | — | — | not formalized |
| 6.22 | 115 | ball Dirichlet problem with weighted data | — | — | not formalized |
| 6.23 | 116 | ball Dirichlet problem, continuous data, weighted f | — | — | not formalized |

### §6.6 Non-Uniformly Elliptic Equations (p. 116)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.24 | 118 | Dirichlet problem with coefficients unbounded at the boundary | — | — | not formalized |
| 6.24′ | 118 | variant of 6.24 for strictly convex domains | — | — | not formalized |
| 6.25 | 120 | degenerate elliptic Dirichlet problem, barrier conditions | — | — | not formalized |

### §6.7 Other Boundary Conditions; the Oblique Derivative Problem (p. 120)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §6.7 (6.62)–(6.64) | 121 | half-space oblique Green function | — | — | not formalized |
| 6.26 | 123 | half-ball oblique Schauder estimate for Poisson | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_26.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_26` | — | ours: VERBATIM (n ≥ 1; normalisation (6.61) of b made explicit) |
| 6.27 | 125 | weighted oblique estimate near a flat boundary portion (Laplacian) | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_27.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_27` | — | ours: VERBATIM (n ≥ 1; normalisation (6.61) of b made explicit) |
| 6.28 | 125 | weighted oblique estimate, constant coefficients, flat boundary portion | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_28.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_28` | — | ours: VERBATIM (n ≥ 1; normalisation (6.61) of b made explicit; symmetry of A not assumed) |
| 6.29 | 126 | local oblique Schauder estimate near a flat boundary portion | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_29.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_6_29` | — | ours: VERBATIM (n ≥ 1; symmetry of a not assumed) |
| 6.30 | 127 | global Schauder estimate for the oblique derivative problem | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_30.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_30` | PaperLib · `TauCeti.PDE.screenedElliptic_neumann_schauder` · `PaperLib/Analysis/ParabolicEllipticSchauder/NeumannSchauder.lean` | ours: VERBATIM (n ≥ 1; Ω need not be connected; symmetry of a not assumed). Elsewhere: **SPECIAL**: L = Δ − λ (λ > 0), homogeneous Neumann; estimate only for the solution it constructs |
| 6.31 | 128 | unique solvability of the regular oblique derivative problem | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_31.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31` | PaperLib · `TauCeti.PDE.screenedElliptic_neumann_existsUnique` · `PaperLib/Analysis/ParabolicEllipticSchauder/NeumannSchauder.lean` | ours: VERBATIM (n ≥ 1; Ω need not be connected; uniqueness in a larger class). Elsewhere: **DIFFERENT**: only the case γ = 0, β = ν (outside the hypothesis γβ·ν > 0) |
| remark p. 130 | 130 | after 6.31: Fredholm alternative without the sign conditions; hence unique solvability when c ≤ 0, γ ≥ 0 and c ≢ 0 or γ ≢ 0 | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_31Remark.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_6_31_remark` | PaperLib · `TauCeti.PDE.screenedElliptic_neumann_existsUnique` · `PaperLib/Analysis/ParabolicEllipticSchauder/NeumannSchauder.lean` | ours: VERBATIM for the consequence stated by GT (solvability when c ≤ 0, γ ≥ 0 and c ≢ 0 or γ ≢ 0); the Fredholm alternative itself is used in the proof. Elsewhere: **SPECIAL**: L = Δ − λ (λ > 0), homogeneous Neumann |
| — | 127 | own formulation (not a GT statement): Schauder estimate for the oblique derivative problem near a C^{2,α} boundary portion (local form of 6.30) | **proved** · `ReactionDiffusionLib/ObliqueProblem/SchauderEstimateNearBoundaryPortion.lean` · `ReactionDiffusionLib.ObliqueProblem.schauder_estimate_near_boundary_portion` | — | ours: own formulation; not counted |
| — | 128 | own formulation (not a GT statement): unique solvability of (L − μ)u = f, γu + β·Du = φ for every large shift μ ≥ μ₀ | **proved** · `ReactionDiffusionLib/ObliqueProblem/ExistsUniqueOfLargeShift.lean` · `ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift` | — | ours: own formulation; proof follows 6.30–6.31; not counted |
| §6.7 third BVP | 130 | C^{2,α} solvability of the third boundary value problem for Poisson's equation (cited from potential theory) | — | — | not formalized |

### §6.8 Appendix 1: Interpolation Inequalities (p. 130)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.32 | 130 | interior interpolation inequalities (weighted norms) | — | TauCeti · `HolderOnWith.norm_fderiv_le_of_contDiffOn` · `TauCeti/Analysis/Holder/Interpolation.lean` | **DIFFERENT**: unweighted norms |
| 6.33 | 133 | precompactness in weighted interior Hölder spaces | — | TauCeti · `TauCeti.HolderSpace.isCompactOperator_inclusionL` · `TauCeti/Analysis/Holder/Inclusion.lean` | **DIFFERENT**: global norms, k = j = 0 |
| 6.34 | 134 | interpolation near a flat boundary portion (weighted Hölder norms) | — | — | not formalized |
| 6.35 | 135 | global interpolation inequality on C^{k,α} domains | — | PaperLib · `TauCeti.PDE.exists_norm_fderiv_and_iteratedFDeriv_two_le_on_c2alphaDomain` · `PaperLib/Analysis/EllipticPDE/DomainInterpolation.lean` | **SPECIAL**: k = 2, j ∈ {1, 2}, β = 0 |
| 6.36 | 136 | compact embedding of Hölder spaces on C^{k,α} domains | internal (not an anchor) · `ReactionDiffusionLib/ObliqueProblem/Internal/Remark631/Compact.lean` · `ReactionDiffusionLib.ObliqueProblem.Remark631.isCompactOperator_valueCompactL` | PaperLib · `HolderPotential.isCompactOperator_closureInclusionCLM` · `PaperLib/Analysis/Holder/BoundaryC1Holder.lean` | ours: SPECIAL (C^{2,α}(Ω̄) → C^{0,α}(Ω̄) on bounded C^{2,α} domains, for the oblique-problem space). Elsewhere: **SPECIAL**: j = k = 1 |

### §6.9 Appendix 2: Extension Lemmas (p. 136)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 6.37 | 136 | C^{k,α} extension from Ω̄ to a neighbourhood | — | — | not formalized |
| 6.38 | 137 | extension of boundary values φ ∈ C^{k,α}(∂Ω) | — | PaperLib · `HolderPotential.dirichletCLE` · `PaperLib/Analysis/PDE/HarmonicLayerPotential/SchauderTheory.lean` | **DIFFERENT**: harmonic extension into Ω̄, k = 1, n ≥ 3 |

## Chapter 7. Sobolev Spaces

Count (28 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 2 / SPECIAL 22 / DIFFERENT 1 / not formalized 3.


### §7.1 Lᵖ Spaces (p. 145)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §7.1 | 145 | Lᵖ spaces and Hölder/Minkowski | — | Mathlib · `MeasureTheory.Lp` · `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`; Mathlib · `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` · `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`; Mathlib · `MeasureTheory.eLpNorm_add_le` · `Mathlib/MeasureTheory/Function/LpSeminorm/TriangleInequality.lean`; Mathlib · `Real.young_inequality` · `Mathlib/Analysis/MeanInequalities.lean` | **VERBATIM** |

### §7.2 Regularization and Approximation by Smooth Functions (p. 147)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.1 | 147 | mollifications of continuous u converge uniformly on compact subsets | — | TauCeti · `ContDiffBump.tendstoUniformlyOn_normed_convolution` · `TauCeti/Analysis/Calculus/BumpFunction/Convolution.lean` | **SPECIAL**: standard bump mollifiers |
| 7.2 | 148 | mollifications converge in Lᵖ_loc | — | TauCeti · `TauCeti.tendsto_normedBumpLp_extendByZero_restrict` · `TauCeti/MeasureTheory/Function/Lp/LocalApproximateIdentity.lean` | **SPECIAL**: Lᵖ(Ω) form, bump mollifiers |

### §7.3 Weak Derivatives (p. 149)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def weak derivative | 149 | weak derivatives | — | TauCeti · `TauCeti.HasWeakLineDerivOn` · `TauCeti/Analysis/Sobolev/WeakDeriv/Basic.lean`<br>Armstrong et al.: ERL `PDE.HasWeakGradientOn` (VERBATIM, first order) | **SPECIAL**: first order, directional only |
| 7.3 | 150 | mollification commutes with weak derivatives | — | TauCeti · `TauCeti.HasWeakLineDerivOn.hasLineDerivAt_convolution_right` · `TauCeti/Analysis/Sobolev/Mollification/Basic.lean` | **SPECIAL**: first order for general u |
| 7.4 | 150 | weak derivative ⇔ L¹_loc limit of smooth derivatives | — | TauCeti · `TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub` · `TauCeti/Analysis/Sobolev/WeakDeriv/Limit.lean` | **SPECIAL**: one direction, L¹ convergence |

### §7.4 The Chain Rule (p. 151)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.5 | 151 | chain rule for C¹ functions with bounded derivative | — | TauCeti · `TauCeti.W1p.hasWeakFDerivOn_comp` · `TauCeti/Analysis/Sobolev/W1p/ChainRule.lean`<br>Armstrong et al.: ERL `PDE.W1pFunction.hasWeakGradient_comp_contDiff_of_deriv_bounded` (SPECIAL) | **SPECIAL**: u ∈ W^{1,p}, p < ∞ |
| 7.6 | 152 | u⁺, u⁻, \|u\| are weakly differentiable, with formulas | — | TauCeti · `TauCeti.W1p.hasWeakFDerivOn_posPart` · `TauCeti/Analysis/Sobolev/W1p/ChainRule.lean`<br>Armstrong et al.: ERL `PDE.Ch4Infra.hasWeakGradientOn_positivePart` (SPECIAL) | **SPECIAL**: u⁺ only; W^{1,p}, p < ∞ |
| 7.7 | 152 | gradient vanishes on level sets | — | TauCeti · `TauCeti.W1p.gradient_ae_eq_zero_on_level_set` · `TauCeti/Analysis/Sobolev/W1p/LevelSet.lean`<br>Armstrong et al.: ERL `PDE.Ch4Infra.grad_ae_zero_on_level_set` (SPECIAL) | **SPECIAL**: u ∈ W^{1,p}, p < ∞ |
| 7.8 | 153 | chain rule for piecewise C¹ functions | — | TauCeti · `TauCeti.W1p.hasWeakFDerivOn_posPartAbove` · `TauCeti/Analysis/Sobolev/W1p/ChainRule.lean` | **SPECIAL**: truncations (t − k)⁺ only |

### §7.5 The W^{k,p} Spaces (p. 153)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def W^{k,p} | 153 | the spaces W^{k,p}(Ω) and their norm | — | TauCeti · `TauCeti.Wkp` · `TauCeti/Analysis/Sobolev/Wkp/Basic.lean`<br>Armstrong et al.: ERL `PDE.W1pFunction` (k = 1) | **VERBATIM**: iterated weak derivatives (same space); equivalent norm |
| Def | 153 | W^{2,p}(Ω) with given weak first and second derivatives | **sealed definition** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/HasW2pWeakDerivs.lean` · `ReactionDiffusionLib.GilbargTrudinger.HasW2pWeakDerivs` | — | ours: VERBATIM for k = 2 |

### §7.6 Density Theorems (p. 154)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def W^{k,p}_0 | 154 | the spaces W^{k,p}_0(Ω) | — | TauCeti · `TauCeti.wkp0Submodule` · `TauCeti/Analysis/Sobolev/Wkp/Zero.lean`<br>Armstrong et al.: ERL `PDE.W1pFunction.HasSupportedSmoothApproximation` (k = 1) | **VERBATIM**: closure of C_c^∞(Ω) |
| 7.9 | 154 | Meyers–Serrin density | — | TauCeti · `TauCeti.Wkp.dense_contDiffOn_representatives` · `TauCeti/Analysis/Sobolev/Wkp/MeyersSerrin.lean` | **VERBATIM**: p < ∞; equivalent norm |

### §7.7 Imbedding Theorems (p. 155)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.10 | 155 | Sobolev inequality for W^{1,p}_0 (p < n) and sup bound (p > n) | — | TauCeti · `TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient` · `TauCeti/Analysis/Sobolev/Embedding.lean`<br>Armstrong et al.: ERL `PDE.exists_sobolev_constant` (SPECIAL: p < n, d ≥ 2) | **SPECIAL**: p < n only |
| 7.11 | 158 | embeddings of W^{k,p}_0(Ω) into Lebesgue and C^m spaces | — | TauCeti · `TauCeti.Wkp.exists_lpEmbeddingL_of_isLipschitzDomainWith` · `TauCeti/Analysis/Sobolev/LipschitzDomain/Wkp/Embedding.lean`; TauCeti · `TauCeti.Wkp.exists_holderEmbeddingL_of_isLipschitzDomainWith` · `TauCeti/Analysis/Sobolev/LipschitzDomain/Wkp/Morrey.lean` | **SPECIAL**: bounded Lipschitz-graph Ω; Hölder part only for m = 0 |

### §7.8 Potential Estimates and Imbedding Theorems (p. 159)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.12 | 159 | Riesz potentials map Lᵖ to L^q | — | TauCeti · `TauCeti.eLpNorm_setLIntegral_enorm_sub_rpow_mul_le` · `TauCeti/MeasureTheory/Integral/RieszPotential.lean`<br>Armstrong et al.: ERL `PDE.volume_setOf_le_rieszPotentialOne` (DIFFERENT: weak type) | **SPECIAL**: q < ∞ |
| 7.13 | 160 | exponential integrability of critical Riesz potentials | — | — | not formalized |
| 7.14 | 161 | representation of W^{1,1}_0 functions by a Riesz potential of Du | — | TauCeti · `TauCeti.enorm_le_lintegral_enorm_fderiv_mul_enorm_sub_rpow` · `TauCeti/Analysis/Sobolev/Poincare/Potential.lean` | **DIFFERENT**: inequality for C¹_c functions only |
| 7.15 | 162 | Trudinger inequality on W^{1,n}_0 | — | TauCeti · `TauCeti.W1p.setLIntegral_exp_abs_value_div_rpow_le` · `TauCeti/Analysis/Sobolev/Trudinger.lean`<br>Armstrong et al.: ERL `PDE.exists_trudinger_constant` (SPECIAL: unit ball) | **VERBATIM**: n ≥ 2 |
| 7.16 | 162 | potential estimate for oscillation on convex domains | — | TauCeti · `TauCeti.enorm_sub_setAverage_le_of_convex` · `TauCeti/Analysis/Sobolev/Poincare/Potential.lean`<br>Armstrong et al.: ERL `PDE.abs_sub_integralAverage_ae_le_riesz` (VERBATIM) | **SPECIAL**: u ∈ C¹ only |
| 7.17 | 163 | Morrey embedding of W^{1,p}_0, p > n, into C^γ | — | TauCeti · `TauCeti.W1p.exists_holderWith_ae_eq_value` · `TauCeti/Analysis/Sobolev/W1p/Morrey.lean` | **SPECIAL**: whole space W^{1,p}(ℝⁿ) |

### §7.9 The Morrey and John–Nirenberg Estimates (p. 164)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.18 | 165 | Riesz potentials of Morrey-space functions are bounded | — | — | not formalized |
| 7.19 | 165 | Morrey's Dirichlet-growth lemma | — | TauCeti · `TauCeti.W1p.holderOnWith_preciseRepresentative_of_setIntegral_norm_gradient_le` · `TauCeti/Analysis/Sobolev/W1p/DirichletGrowth.lean`<br>Armstrong et al.: ERL `PDE.exists_morrey_growth_constant` (SPECIAL: unit ball, L² growth) | **SPECIAL**: interior only |
| 7.20 | 165 | exponential integrability of potentials of Morrey-space functions | — | — | not formalized |
| 7.21 | 166 | John–Nirenberg exponential integrability | — | TauCeti · `TauCeti.W1p.exists_setLIntegral_exp_mul_abs_value_sub_setAverage_ball_le` · `TauCeti/Analysis/Sobolev/W1p/BoundedMeanOscillation.lean`<br>Armstrong et al.: ERL `PDE.exists_johnNirenberg_constant` (DIFFERENT: BMO form) | **SPECIAL**: ∇u ∈ Lⁿ, smaller concentric ball |

### §7.10 Compactness Results (p. 167)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.22 | 167 | Rellich–Kondrachov compactness of W^{1,p}_0 | — | TauCeti · `TauCeti.W1p0.isCompactOperator_valueL` · `TauCeti/Analysis/Sobolev/RellichKondrachov.lean` | **SPECIAL**: target Lᵖ only |

### §7.11 Difference Quotients (p. 168)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.23 | 168 | difference quotients bounded by the derivative | — | TauCeti · `TauCeti.W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le` · `TauCeti/Analysis/Sobolev/W1p/DifferenceQuotient.lean` | **SPECIAL**: p < ∞ |
| 7.24 | 169 | bounded difference quotients give weak derivatives | — | TauCeti · `TauCeti.exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le` · `TauCeti/Analysis/Sobolev/DifferenceQuotient.lean` | **SPECIAL**: p = 2 |

### §7.12 Extension and Interpolation (p. 169)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 7.25 | 170 | extension W^{k,p}(Ω) → W^{k,p}_0(Ω′) | — | TauCeti · `TauCeti.W1p.exists_extensionL_of_isLipschitzDomainWith` · `TauCeti/Analysis/Sobolev/LipschitzDomain/GlobalExtension.lean` | **SPECIAL**: k = 1, Lipschitz-graph domains |
| 7.26 | 171 | Sobolev embeddings on Lipschitz domains | — | TauCeti · `TauCeti.Wkp.exists_lpEmbeddingL_of_isLipschitzDomainWith` · `TauCeti/Analysis/Sobolev/LipschitzDomain/Wkp/Embedding.lean` | **SPECIAL**: Lipschitz-graph domains, partial |
| 7.27 | 171 | interpolation inequality for intermediate derivatives in W^{k,p}_0 | — | TauCeti · `TauCeti.Wkp.norm_iteratedGradient_lowerOrder_le_of_mem_wkp0Submodule` · `TauCeti/Analysis/Sobolev/Wkp/Interpolation.lean` | **SPECIAL**: k = 2, first derivatives |
| 7.28 | 173 | interpolation inequality in W^{k,p} on C^{1,1} domains | — | PaperLib · `TauCeti.PDE.DirichletW2p.exists_grad_interp_zeroTrace` · `PaperLib/Analysis/EllipticPDE/DirichletGradient.lean` | **SPECIAL**: k = 2, zero trace |

## Chapter 8. Generalized Solutions and Regularity

Count (38 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 20 / DIFFERENT 11 / not formalized 7.


### §8.1 The Weak Maximum Principle (p. 179)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def | 177 | weak solutions and the generalized Dirichlet problem | — | TauCeti · `TauCeti.PDE.IsWeakSolutionDirichlet` · `TauCeti/Analysis/PDE/DirichletProblem.lean`<br>Armstrong et al.: ERL `IsWeakDivergenceFormSolutionOn` (SPECIAL) | **SPECIAL**: no divergence lower-order term bⁱ |
| 8.1 | 179 | weak maximum principle under condition (8.8) | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.value_le_const_of_measure_ne_top` · `TauCeti/Analysis/PDE/MaximumPrinciple/Drift.lean`<br>Armstrong et al.: ERL `PDE.greenMaxPrinciple` (SPECIAL: balls, principal part) | **SPECIAL**: bⁱ = 0 |
| 8.2 | 180 | uniqueness for the weak Dirichlet problem | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.eq_of_isWeakSolutionDirichlet_of_mass_nonneg_of_measure_ne_top` · `TauCeti/Analysis/PDE/MaximumPrinciple/Drift.lean`<br>Armstrong et al.: ERL `PDE.greenDirichlet` (SPECIAL) | **SPECIAL**: bⁱ = 0 |

### §8.2 Solvability of the Dirichlet Problem (p. 181)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.3 | 181 | unique weak solvability of the generalized Dirichlet problem | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.existsUnique_isWeakSolutionDirichlet_of_mass_nonneg` · `TauCeti/Analysis/PDE/MaximumPrinciple/Drift.lean`<br>Armstrong et al.: ERL `PDE.greenDirichlet` (SPECIAL: balls, principal part) | **SPECIAL**: bⁱ = 0, zero boundary data, L² data |
| 8.4 | 181 | Gårding inequality | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.garding_energyFormH1_self_norm_of_norm_le` · `TauCeti/Analysis/PDE/EnergyForm/Sobolev.lean` | **SPECIAL**: bⁱ = 0 |
| 8.5 | 182 | compactness of the solution operator | — | TauCeti · `TauCeti.W1p0.isCompactOperator_valueL` · `TauCeti/Analysis/Sobolev/RellichKondrachov.lean` | **DIFFERENT**: compact embedding H¹₀ → L² only |
| 8.6 | 182 | Fredholm alternative for the generalized Dirichlet problem | — | PaperLib · `EllipticPDE.exists_countable_dirichletSpectrum_nonSymmetric` · `PaperLib/Analysis/EllipticPDE/NonSymmetricSpectrum.lean` | **DIFFERENT**: partial conclusion (single drift term; no finite-dimensional kernel; no solvability condition (8.15)) |
| 8.7 | 183 | a priori W^{1,2} bound off the exceptional set | — | PaperLib · `EllipticPDE.resolvent_bound_of_notMem_dirichletSpectrum` · `PaperLib/Analysis/EllipticPDE/NonSymmetricSpectrum.lean`<br>Armstrong et al.: ERL `PDE.greenDirichlet` (SPECIAL) | **SPECIAL**: bⁱ = 0, zero boundary data |

### §8.3 Differentiability of Weak Solutions (p. 183)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.8 | 183 | interior W^{2,2} regularity, Lipschitz principal coefficients | — | PaperLib · `EllipticPDE.interior_h2_estimate_of_locallyLipschitzOn` · `PaperLib/Analysis/EllipticPDE/InteriorH2Estimate.lean` | **DIFFERENT**: constant depends on the coefficients |
| 8.9 | 185 | existence of W^{2,2}_loc ∩ W^{1,2}_0 solutions | — | — | not formalized |

### §8.4 Global Regularity (p. 186)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.10 | 186 | interior W^{k+2,2} regularity | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.exists_value_eq_value_restrictL_of_contDiffOn` · `TauCeti/Analysis/PDE/Regularity/HigherOrder.lean` | **DIFFERENT**: qualitative, smooth coefficients |
| 8.11 | 186 | interior smoothness for smooth data | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn` · `TauCeti/Analysis/PDE/Regularity/Smooth.lean` | **SPECIAL**: bⁱ = 0 |
| 8.12 | 186 | global W^{2,2} regularity on C² domains | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.exists_lowerOrder_eq_of_contDiff_graph` · `TauCeti/Analysis/PDE/Regularity/CurvedBoundary.lean` | **DIFFERENT**: qualitative, zero data |
| 8.13 | 187 | global W^{k+2,2} regularity | — | — | not formalized |
| 8.14 | 188 | smooth data give a smooth classical solution | — | — | not formalized |

### §8.5 Global Boundedness of Weak Solutions (p. 188)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.15 | 189 | global L^∞ bound for subsolutions | — | TauCeti · `TauCeti.PDE.exists_ae_value_le_add_mul_div_mul_rpow` · `TauCeti/Analysis/PDE/MaximumPrinciple/GlobalBoundedness.lean` | **SPECIAL**: bⁱ = cⁱ = 0 |
| 8.16 | 191 | generalized a priori sup bound | — | TauCeti · `TauCeti.PDE.exists_ae_value_le_add_mul_div_mul_rpow` · `TauCeti/Analysis/PDE/MaximumPrinciple/GlobalBoundedness.lean` | **SPECIAL**: bⁱ = cⁱ = 0 |

### §8.6 Local Properties of Weak Solutions (p. 194)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.17 | 194 | local boundedness of subsolutions | — | TauCeti · `TauCeti.PDE.exists_ae_value_le_mul_rpow_mul_setIntegral_rpow_lowerOrder` · `TauCeti/Analysis/PDE/Regularity/LocalBoundedness/LowerOrder.lean`<br>Armstrong et al.: ERL `PDE.exists_moserLocalMax_constant`; DG `DeGiorgi.linfty_subsolution_DeGiorgi_normalized`; CDG `CoarseDeGiorgi.local_boundedness` (all SPECIAL: unit ball/cube, d ≥ 3) | **SPECIAL**: bⁱ = 0, zero right-hand side |
| 8.18 | 194 | weak Harnack inequality | — | TauCeti · `TauCeti.PDE.exists_ae_setAverage_rpow_rpow_inv_le_mul_value` · `TauCeti/Analysis/PDE/Regularity/Harnack.lean`<br>Armstrong et al.: ERL `PDE.exists_weakHarnack_constant`; DG `DeGiorgi.weak_harnack`; CDG `CoarseDeGiorgi.weak_harnack_range` (SPECIAL) | **SPECIAL**: principal part only, larger ball |

### §8.7 The Strong Maximum Principle (p. 198)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.19 | 198 | strong maximum principle for weak subsolutions | — | TauCeti · `TauCeti.PDE.UniformlyEllipticOn.ae_value_eq_of_frequently_sub_lt_of_isCompact` · `TauCeti/Analysis/PDE/MaximumPrinciple/Strong.lean` | **SPECIAL**: principal part only |

### §8.8 The Harnack Inequality (p. 199)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.20 | 199 | Harnack inequality | — | PaperLib · `EllipticPDE.exists_ae_ae_value_le_mul_value_drift` · `PaperLib/Analysis/EllipticPDE/DriftHarnack.lean`<br>Armstrong et al.: ERL `PDE.exists_harnack_constant`; DG `DeGiorgi.harnack`; CDG `CoarseDeGiorgi.harnack` (SPECIAL) | **SPECIAL**: no zeroth-order term, larger ball |
| 8.21 | 199 | Harnack inequality on compact subsets | — | PaperLib · `EllipticPDE.exists_value_le_mul_value_of_ball_chain_drift` · `PaperLib/Analysis/EllipticPDE/DriftHarnack.lean` | **DIFFERENT**: ball-chain form |

### §8.9 Hölder Continuity (p. 200)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.22 | 200 | De Giorgi–Nash interior Hölder estimate | — | TauCeti · `TauCeti.PDE.exists_ae_value_mem_Icc_add_mul_rpow_mul_add_of_memLp_add_divergence` · `TauCeti/Analysis/PDE/Regularity/Inhomogeneous.lean`<br>Armstrong et al.: ERL `PDE.exists_deGiorgi_holder_constant`; DG `DeGiorgi.holder_Moser` (SPECIAL) | **SPECIAL**: principal part only |
| 8.23 | 201 | iteration lemma for oscillation decay | — | TauCeti · `TauCeti.exists_le_mul_rpow_of_essOsc_step` · `TauCeti/Analysis/SpecificLimits/DecayIteration.lean`<br>Armstrong et al.: ERL `PDE.dyadic_decay_bound` (DIFFERENT) | **DIFFERENT**: power-type σ only |
| 8.24 | 202 | interior Hölder estimate for weak solutions | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_memLp_add_divergence` · `TauCeti/Analysis/PDE/Regularity/Inhomogeneous.lean`<br>Armstrong et al.: ERL `PDE.exists_deGiorgi_holder_constant` (SPECIAL) | **SPECIAL**: principal part only |

### §8.10 Local Estimates at the Boundary (p. 202)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.25 | 202 | boundary local boundedness | — | — | not formalized |
| 8.26 | 203 | boundary weak Harnack inequality | — | — | not formalized |
| 8.27 | 203 | boundary oscillation decay | — | TauCeti · `TauCeti.PDE.exists_ae_abs_value_le_mul_rpow_mul_add_of_mul_measureReal_le_measureReal_ball_diff` · `TauCeti/Analysis/PDE/Regularity/Boundary/Oscillation.lean` | **SPECIAL**: zero boundary data, principal part |
| 8.28 | 205 | Hölder continuity at a boundary point with an exterior cone | — | PaperLib · `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity` · `PaperLib/Analysis/EllipticBoundaryContinuity/StampacchiaRegularity/HolderContinuity.lean` | **SPECIAL**: zero boundary data, measure-density condition |
| 8.29 | 205 | global Hölder estimate under a uniform exterior cone condition | — | PaperLib · `TauCeti.PDE.exists_holderWith_and_dirichletSupNorm_le_of_hasExteriorMeasureDensity` · `PaperLib/Analysis/EllipticBoundaryContinuity/StampacchiaRegularity/HolderContinuity.lean` | **SPECIAL**: zero boundary data, T = ∂Ω |
| 8.30 | 206 | Dirichlet problem with continuous data, exterior cone condition | — | PaperLib · `TauCeti.PDE.existsUnique_poisson_dirichlet_of_exterior_cone` · `PaperLib/Analysis/EllipticBoundaryContinuity/Modulus/BoundaryRegularity.lean` | **SPECIAL**: Laplacian, classical solutions, uniqueness only among C² solutions |
| 8.31 | 209 | Dirichlet problem with continuous data under the Wiener condition | — | PaperLib · `TauCeti.PDE.hasWienerConditionAt_imp_isDivRegularBoundaryPoint` · `PaperLib/Analysis/EllipticBoundaryContinuity/WienerRegularity.lean` | **DIFFERENT**: Wiener ⇒ regular point; no existence statement |

### §8.11 Hölder Estimates for the First Derivatives (p. 209)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.32 | 210 | interior C^{1,α} estimate, divergence form with C^α coefficients | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp` · `TauCeti/Analysis/PDE/Regularity/DivergenceFormSchauder.lean`<br>Armstrong et al.: ERL `PDE.exists_schauderC1alpha_constant` (DIFFERENT) | **DIFFERENT**: different norms |
| 8.33 | 210 | global C^{1,α} estimate on C^{1,α} domains | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_sub_compHyperplaneReflectionL_of_holderOnWith` · `TauCeti/Analysis/PDE/Regularity/Boundary/GradientHolder.lean` | **DIFFERENT**: flat boundary, reflection-invariant coefficients |
| 8.34 | 211 | C^{1,α} solvability of the Dirichlet problem | — | — | not formalized |
| 8.35 | 212 | global C^{1,α} estimate for W^{1,2} solutions | — | — | not formalized |
| 8.36 | 212 | local boundary C^{1,α} regularity | — | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_sub_compHyperplaneReflectionL_of_holderOnWith` · `TauCeti/Analysis/PDE/Regularity/Boundary/GradientHolder.lean` | **DIFFERENT**: flat boundary, reflection-invariant coefficients |

### §8.12 The Eigenvalue Problem (p. 212)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 8.37 | 214 | eigenvalues and eigenfunctions of a self-adjoint operator | — | PaperLib · `EllipticPDE.exists_hilbertBasis_nat_isDirichletEigenvalue_monotone_of_ae` · `PaperLib/Analysis/EllipticPDE/NonSymmetricSpectrum.lean` | **SPECIAL**: bⁱ = 0 |
| 8.38 | 214 | principal eigenvalue: simple, positive eigenfunction | — | PaperLib · `EllipticPDE.schrodinger_groundState_strictPos_and_simple` · `PaperLib/Analysis/EllipticPDE/SchrodingerGroundState.lean` | **SPECIAL**: −Δ + V only |

## Chapter 9. Strong Solutions

Count (31 numbered results): ours proved 6 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 6 / SPECIAL 8 / DIFFERENT 4 / not formalized 7.


### §9.1 Maximum Principles for Strong Solutions (p. 220)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def (9.1) | 219 | the operator L = aⁱʲDᵢⱼ + bⁱDᵢ + c applied to a strong solution (weak derivatives) | **sealed definition** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/StrongOp.lean` · `ReactionDiffusionLib.GilbargTrudinger.strongOp` | — | ours: VERBATIM |
| 9.1 | 220 | Aleksandrov–Bakelman–Pucci maximum principle with drift, W^{2,n}_loc | — | PaperLib · `PDE.MaxPrinciple.abp_le_of_drift_wkpLoc` · `PaperLib/Analysis/PDE/MaximumPrinciple/AleksandrovBakelmanPucci.lean` † | **VERBATIM**: n ≥ 1; hypotheses only on the contact set |
| 9.2 | 221 | sup bound of u by sup over ∂Ω plus d·ω_n^{−1/n}(∫_{Γ⁺}\|det D²u\|)^{1/n} | — | TauCeti · `TauCeti.PDE.addHaar_ball_le_lintegral_abs_det_hessianOperator` · `TauCeti/Analysis/PDE/MaximumPrinciple/ContactSet.lean` | **VERBATIM**: measure form |
| 9.3 | 222 | ABP estimate for C² functions in terms of det D²u on the contact set | — | TauCeti · `TauCeti.PDE.le_add_mul_eLpNorm_negPart_div_det_rpow` · `TauCeti/Analysis/PDE/MaximumPrinciple/AleksandrovBakelmanPucci/Basic.lean` | **VERBATIM** |
| 9.4 | 223 | weighted version of the gradient-image estimate | — | PaperLib · `PDE.MaxPrinciple.setLIntegral_image_gradient_le_lintegral_abs_det_hessianOperator` · `PaperLib/Analysis/PDE/MaximumPrinciple/AleksandrovBakelmanPucci.lean` † | **DIFFERENT**: area-formula inequality only |
| 9.5 | 225 | uniqueness for W^{2,n}_loc ∩ C⁰ Dirichlet problems | — | PaperLib · `PDE.MaxPrinciple.abp_comparison_of_drift` · `PaperLib/Analysis/PDE/MaximumPrinciple/AleksandrovBakelmanPucci.lean` † | **SPECIAL**: C² solutions only |
| 9.6 | 225 | strong maximum principle for W^{2,n}_loc solutions | — | PaperLib · `PDE.MaxPrinciple.elliptic_strong_max_principle` · `PaperLib/Analysis/PDE/MaximumPrinciple/EllipticHopf.lean` † | **SPECIAL**: C² solutions only |

### §9.2 Lᵖ Estimates: Preliminary Analysis (p. 225)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| §9.2 | 226 | Calderón–Zygmund cube decomposition | — | TauCeti · `TauCeti.calderonZygmundCubes` · `TauCeti/MeasureTheory/Integral/CalderonZygmund/Decomposition.lean` | **SPECIAL**: dyadic grid of ℝⁿ |

### §9.3 The Marcinkiewicz Interpolation Theorem (p. 227)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.7 | 227 | Lᵖ norm via the distribution function; Chebyshev bound | — | Mathlib · `MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul` · `Mathlib/Analysis/SpecialFunctions/Pow/Integral.lean`; Mathlib · `MeasureTheory.mul_meas_ge_le_pow_eLpNorm'` · `Mathlib/MeasureTheory/Function/LpSeminorm/ChebyshevMarkov.lean` | **VERBATIM**: two lemmas |
| 9.8 | 228 | Marcinkiewicz interpolation theorem | — | TauCeti · `TauCeti.lintegral_rpow_le_of_rpow_mul_meas_lt_le` · `TauCeti/MeasureTheory/Integral/Marcinkiewicz/General.lean` | **SPECIAL**: operator defined on all measurable functions |

### §9.4 The Calderón–Zygmund Inequality (p. 230)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.9 | 230 | Newtonian potential of Lᵖ data is W^{2,p}, Calderón–Zygmund estimate | — | TauCeti · `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian` · `TauCeti/Analysis/PDE/Regularity/Hessian/Lp.lean`<br>Armstrong et al.: ERL `PDE.exists_calderonZygmund`, `PDE.exists_newtonPotential_weakTypeOne` (DIFFERENT: divergence form / smooth data) | **DIFFERENT**: a priori estimate, not regularity of the potential |
| 9.10 | 235 | ‖D²u‖_p ≤ C‖Δu‖_p for u ∈ W^{2,p}_0(Ω) | — | TauCeti · `TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_traceCLM_compLpL_eq` · `TauCeti/Analysis/PDE/Regularity/Hessian/Sobolev.lean` | **SPECIAL**: Ω = ℝⁿ only |

### §9.5 Lᵖ Estimates (p. 235)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.11 | 235 | interior W^{2,p} estimate, continuous principal coefficients | — | PaperLib · `TauCeti.PDE.exists_lpNorm_value_add_iteratedGradient_le_of_strongNonDivergenceOp_ae_eq` · `PaperLib/Analysis/EllipticPDE/CalderonZygmund.lean` | **SPECIAL**: u ∈ W^{2,p}(Ω) assumed; C depends on the coefficients themselves |
| 9.12 | 238 | W^{2,p} estimate in a half-ball for Poisson's equation, zero data | — | TauCeti · `TauCeti.exists_norm_iteratedGradient_le_mul_norm_of_integral_laplacian_smul_eq_of_normalHalfSpace` · `TauCeti/Analysis/PDE/Regularity/Hessian/HalfSpace/Basic.lean` † | **DIFFERENT**: a priori estimate for u ∈ W^{2,p} |
| 9.13 | 239 | W^{2,p} estimate near a C^{1,1} boundary portion, zero data | — | PaperLib · `TauCeti.PDE.calderonZygmund_global_w2p_estimate` · `PaperLib/Analysis/EllipticPDE/BoundaryCalderonZygmund.lean` † | **SPECIAL**: T = ∂Ω only (global form) |
| 9.14 | 240 | ‖u‖_{2,p} ≤ C‖(L − σ)u‖_p for σ ≥ σ₀ on C^{1,1} domains | — | PaperLib · `TauCeti.PDE.calderonZygmund_global_w2p_coercive_estimate` · `PaperLib/Analysis/EllipticPDE/BoundaryCalderonZygmund.lean` † | **DIFFERENT**: no σ-uniform shifted estimate |

### §9.6 The Dirichlet Problem (p. 241)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.15 | 241 | unique strong solvability in W^{2,p}, c ≤ 0, C^{1,1} domains | — | PaperLib · `TauCeti.PDE.calderonZygmund_dirichlet_w2p_inhomogeneous_existsUnique` · `PaperLib/Analysis/EllipticPDE/BoundaryCalderonZygmund.lean` † | **VERBATIM**: n ≥ 1; Ω need not be connected |
| 9.16 | 241 | Lᵖ to L^q improvement of W^{2,p} regularity | — | PaperLib · `TauCeti.PDE.DirichletW2p.exists_wkp2_bootstrap` · `PaperLib/Analysis/EllipticPDE/DirichletBootstrap.lean` | **SPECIAL**: T = ∂Ω only (global form) |
| 9.17 | 242 | ‖u‖_{2,p} ≤ C‖Lu‖_p, c ≤ 0 | — | PaperLib · `TauCeti.PDE.calderonZygmund_global_w2p_coercive_estimate` · `PaperLib/Analysis/EllipticPDE/BoundaryCalderonZygmund.lean` † | **VERBATIM**: n ≥ 1 |
| 9.18 | 243 | Dirichlet problem with continuous data on C^{1,1} domains, W^{2,p}_loc ∩ C⁰ | — | — | not formalized |
| 9.19 | 243 | higher W^{k+2,q} and C^{k+1,α} regularity of strong solutions | — | PaperLib · `EllipticRegularity.isInteriorWkp_of_weakDiv_lowerOrder` · `PaperLib/Analysis/EllipticPDE/InteriorEllipticBootstrap.lean` | **SPECIAL**: constant principal coefficients, q = 2; H¹ weak solution; b, c in W^{k,∞}; no C^{k+1,α} part |

### §9.7 A Local Maximum Principle (p. 244)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def (9.47) | 244 | standing setting of §9.7–9.9: strictly elliptic L, bounded coefficients, Λ/λ ≤ γ, (\|b\|/λ)², \|c\|/λ ≤ ν | **sealed definition** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Condition947.lean` · `ReactionDiffusionLib.GilbargTrudinger.Condition947` | — | ours: VERBATIM (pointwise ellipticity bounds in place of eigenvalues; symmetry and measurability not assumed) |
| 9.20 | 244 | local maximum principle for W^{2,n} subsolutions | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Thm9_20.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_20` | TauCeti · `TauCeti.PDE.exists_le_mul_rpow_mul_eLpNorm_posPart_add_of_wkp` · `TauCeti/Analysis/PDE/Regularity/KrylovSafonov/Sobolev.lean` | ours: VERBATIM (n ≥ 1; Ω open, not necessarily connected; symmetry and measurability of the coefficients not assumed). Elsewhere: **SPECIAL**: no lower-order terms |
| 9.21 | 246 | local maximum principle for supersolutions and solutions | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_21.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_21` | TauCeti · `TauCeti.PDE.exists_le_mul_rpow_mul_eLpNorm_posPart_add_of_wkp` · `TauCeti/Analysis/PDE/Regularity/KrylovSafonov/Sobolev.lean` | ours: VERBATIM (both readings of (9.50); same weakenings as 9.20). Elsewhere: **SPECIAL**: no lower-order terms, via −u |
| (9.51) | 246 | mean value inequality for nonnegative W^{2,n} subsolutions of Lu ≥ 0 on a ball | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Eq9_51.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_eq_9_51` | — | ours: VERBATIM; numbered estimate, not counted |

### §9.8 Hölder and Harnack Estimates (p. 246)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.22 | 246 | weak Harnack inequality for W^{2,n} supersolutions | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Thm9_22.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_thm_9_22` | TauCeti · `TauCeti.PDE.exists_eLpNorm_le_mul_rpow_mul_add_eLpNorm_posPart_of_wkp` · `TauCeti/Analysis/PDE/Regularity/KrylovSafonov/WeakHarnack.lean` | ours: VERBATIM (same weakenings as 9.20). Elsewhere: **SPECIAL**: no lower-order terms, smaller radii |
| 9.23 | 248 | cube-decomposition lemma with logarithmic bound | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Lemma9_23.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_lemma_9_23` | TauCeti · `TauCeti.volume_le_mul_volume_of_subset_dyadicCube` · `TauCeti/MeasureTheory/Integral/CalderonZygmund/KrylovSafonov.lean` | ours: VERBATIM. Elsewhere: **DIFFERENT**: dyadic measure-decay lemma |
| 9.24 | 250 | interior Hölder estimate (Krylov–Safonov) | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_24.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24` | TauCeti · `TauCeti.PDE.exists_holderOnWith_preciseRepresentative_of_sum_mul_iteratedGradient_eq` · `TauCeti/Analysis/PDE/Regularity/KrylovSafonov/Sobolev.lean` | ours: VERBATIM (estimate (9.62); k̄ read with the factor λ⁻¹ of the normalisation λ ≡ 1). Elsewhere: **SPECIAL**: no lower-order terms |
| 9.25 | 250 | Harnack inequality for W^{2,n} solutions | **proved** · `ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_25.lean` · `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_25` | — | ours: VERBATIM (estimate (9.63); same weakenings as 9.20) |

### §9.9 Local Estimates at the Boundary (p. 250)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 9.26 | 250 | local maximum principle at the boundary | — | — | not formalized |
| 9.27 | 251 | weak Harnack inequality at the boundary | — | — | not formalized |
| 9.28 | 251 | Hölder estimate at an exterior-cone boundary point | — | — | not formalized |
| 9.29 | 252 | global Hölder estimate, uniform exterior cone | — | — | not formalized |
| 9.30 | 252 | Dirichlet problem with continuous data under the exterior cone condition | — | — | not formalized |
| 9.31 | 253 | Krylov's boundary estimate on a flat portion | — | — | not formalized |

# Part II. Quasilinear Equations

Chapters 10–17. No result of these chapters is formalized in ReactionDiffusionLib.

## Chapter 10. Maximum and Comparison Principles

Count (10 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 1 / DIFFERENT 1 / not formalized 8.

### §10.1 The Comparison Principle (p. 263)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 10.1 | 263 | comparison principle for quasilinear operators: $Qu \ge Qv$ in Ω, $u \le v$ on ∂Ω give $u \le v$, under local uniform ellipticity, $a^{ij}$ independent of z, b non-increasing in z, C¹ dependence on p; strict version | — | PaperLib · `EllipticPDE.eqOn_of_meanCurvDivOp_le_of_le_of_eq` · `PaperLib/Analysis/EllipticPDE/QuasilinearComparison.lean` | **DIFFERENT**: strong comparison (tangency) for the planar mean-curvature operator only |
| 10.2 | 264 | uniqueness for the Dirichlet problem under the hypotheses of 10.1 | — | — | not formalized |

### §10.2 Maximum Principles (p. 264)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 10.3 | 264 | sup bound for subsolutions of elliptic quasilinear equations when $b\,\mathrm{sign}\,z$ grows at most linearly in $\vert p\vert$ relative to the minimal eigenvalue | — | — | not formalized |
| 10.4 | 265 | sup bound under a growth condition relative to the trace-type quantity $\mathcal{E}$ (bounded domains) | — | — | not formalized |
| 10.5 | 266 | sup bound under the integral-type structure condition with $g \in L^n_{loc}$, $h \in L^n$ (Aleksandrov-type) | — | — | not formalized |
| 10.6 | 267 | bound for solutions of the prescribed mean curvature equation when the $L^n$ norm of H is small | — | — | not formalized |

### §10.3 A Counterexample (p. 267)

No numbered results.

### §10.4 Comparison Principles for Divergence Form Operators (p. 268)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 10.7 | 268 | weak comparison principle for divergence-form operators $\mathrm{div}\,A(x,u,Du) + B(x,u,Du)$, B non-increasing in z, if A is independent of z, or B independent of p, or a matrix condition holds | — | TauCeti · `TauCeti.PDE.value_le_of_energyFormH1_quasilinear_le` · `TauCeti/Analysis/PDE/Quasilinear/Comparison.lean` | **SPECIAL**: case (ii) with $A = A(x,z)p$, $B = 0$, uniformly elliptic and Lipschitz in z, plus a Poincaré inequality; $W^{1,2}$ weak sub/supersolutions (more general than GT's $C^1(\bar\Omega)$) |

### §10.5 Maximum Principles for Divergence Form Operators (p. 271)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 10.8 | 271 | preliminary sup estimate for weak subsolutions under the structure conditions (10.23) | — | — | not formalized |
| 10.9 | 272 | global sup bound for weak sub/solutions under (10.23) with $\alpha \gt 1$, $b_1 = 0$ | — | — | not formalized |
| 10.10 | 275 | global sup bound under (10.23) when a smallness condition holds | — | — | not formalized |

## Chapter 11. Topological Fixed Point Theorems and Their Application

Count (11 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 4 / SPECIAL 0 / DIFFERENT 0 / not formalized 7.

### §11.1 The Schauder Fixed Point Theorem (p. 279)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 11.1 | 279 | Schauder: a continuous self-map of a compact convex subset of a Banach space has a fixed point | — | TauCeti · `TauCeti.schauderFixedPoint_compactConvex` · `TauCeti/Analysis/Convex/SchauderFixedPoint.lean`; also PaperLib · `PaperLib.exists_isFixedPt_of_mapsTo_isCompact` · `PaperLib/Topology/FixedPoint/Himmelberg.lean` | **VERBATIM**: any real normed space (TauCeti); Hausdorff locally convex space (PaperLib) |
| 11.2 | 280 | a continuous self-map of a closed convex set with precompact image has a fixed point | — | TauCeti · `TauCeti.schauderFixedPoint_closedConvex_continuousOn` · `TauCeti/Analysis/Convex/SchauderFixedPoint.lean` | **VERBATIM**: "precompact" encoded as compact closure of the image; no completeness needed |

### §11.2 The Leray–Schauder Theorem: a Special Case (p. 280)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 11.3 | 280 | a compact map of a Banach space whose solutions of $x = \sigma Tx$, $0 \le \sigma \le 1$, are uniformly bounded has a fixed point | — | TauCeti · `TauCeti.schaeferFixedPoint` · `TauCeti/Analysis/Convex/SchauderFixedPoint.lean` | **VERBATIM**: bound needed only for $0 \lt \sigma \lt 1$; compactness as "bounded sets have relatively compact images" plus continuity |
| 11.4 | 281 | Dirichlet problem for quasilinear equations solvable in $C^{2,\alpha}$ given an a priori $C^{1,\beta}$ bound for the family $Q_\sigma u = 0$, $u = \sigma\varphi$ | — | — | not formalized |

### §11.3 An Application (p. 282)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 11.5 | 283 | for operators of the special forms (11.7)/(11.8), the bounded slope condition gives classical solvability of the Dirichlet problem | — | — | not formalized |

### §11.4 The Leray–Schauder Fixed Point Theorem (p. 286)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 11.6 | 286 | Leray–Schauder: a compact family $T(x,\sigma)$ with $T(\cdot,0) = 0$ and uniformly bounded fixed points has a fixed point at $\sigma = 1$ | — | — | not formalized (TauCeti proves the special case $T(x,\sigma) = \sigma T x$, row 11.3) |
| 11.7 | 286 | a continuous map of the closed unit ball with precompact image mapping the sphere into the ball has a fixed point | — | TauCeti · `TauCeti.leraySchauderFixedPoint_closedBall` · `TauCeti/Analysis/Convex/SchauderFixedPoint.lean` | **VERBATIM**: any radius; boundary hypothesis "no $u = \theta T u$ on the sphere, $0 \lt \theta \lt 1$", implied by GT's |
| 11.8 | 287 | quasilinear Dirichlet problem solvable given a priori $C^{1,\beta}$ bounds for a family $Q_\sigma$ satisfying (i)–(iii) | — | — | not formalized |

### §11.5 Variational Problems (p. 288)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 11.9 | 289 | for a regular integrand jointly convex in (z, p), the variational problem has at most one solution and is equivalent to the Euler–Lagrange Dirichlet problem in $C^{0,1}$ | — | — | not formalized |
| 11.10 | 290 | existence of minimizers among Lipschitz functions with Lipschitz constant ≤ K for integrands convex in p | — | — | not formalized |
| 11.11 | 291 | a K-quasisolution with Lipschitz constant below K is a solution when the integrand is jointly convex | — | — | not formalized |

## Chapter 12. Equations in Two Variables

Count (7 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 7.

### §12.1 Quasiconformal Mappings (p. 294)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 12.1 | 295 | Dirichlet-integral growth bound on discs for a (K, K')-quasiconformal map with bounded real part | — | — | not formalized |
| 12.2 | 298 | Morrey-type lemma: power growth of the Dirichlet integral on discs gives a Hölder estimate | — | — | not formalized |
| 12.3 | 299 | interior Hölder estimate for bounded (K, K')-quasiconformal maps | — | — | not formalized |

### §12.2 Hölder Gradient Estimates for Linear Equations (p. 300)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 12.4 | 302 | interior $C^{1,\alpha}$ estimate for bounded solutions of planar uniformly elliptic linear equations with only bounded measurable coefficients | — | — | not formalized |

### §12.3 The Dirichlet Problem for Uniformly Elliptic Equations (p. 304)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 12.5 | 305 | planar quasilinear uniformly elliptic Dirichlet problem with continuous boundary data solvable on domains with exterior sphere condition | — | — | not formalized |

### §12.4 Non-Uniformly Elliptic Equations (p. 309)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 12.6 | 311 | a solution of a planar linear elliptic equation with boundary data satisfying a bounded slope condition is Lipschitz with the same constant | — | — | not formalized |
| 12.7 | 312 | planar quasilinear (non-uniformly) elliptic Dirichlet problem solvable for boundary data with bounded slope condition | — | — | not formalized |

## Chapter 13. Hölder Estimates for the Gradient

Count (8 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 8.

### §13.1 Equations of Divergence Form (p. 319)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 13.1 | 320 | interior Hölder estimate for the gradient of solutions of divergence-form quasilinear equations, in terms of bounds on u and Du | — | — | not formalized |
| 13.2 | 323 | global gradient Hölder estimate for divergence-form equations with $C^2$ boundary data | — | — | not formalized |

### §13.2 Equations in Two Variables (p. 323)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 13.3 | 323 | interior gradient Hölder estimate for planar quasilinear equations with continuous coefficients | — | — | not formalized |
| 13.4 | 324 | global planar gradient Hölder estimate with $C^2$ boundary and data | — | — | not formalized |

### §13.3 Equations of General Form; the Interior Estimate (p. 324)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 13.5 | 328 | iteration lemma: oscillation-type functions satisfying a coupled decay inequality decay like a power of R | — | — | not formalized |
| 13.6 | 328 | interior gradient Hölder estimate for general quasilinear equations with $C^1$ coefficients $a^{ij}$ | — | — | not formalized |

### §13.4 Equations of General Form; the Boundary Estimate (p. 328)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 13.7 | 331 | global gradient Hölder estimate for general quasilinear equations with $C^2$ boundary data | — | — | not formalized |

### §13.5 Application to the Dirichlet Problem (p. 331)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 13.8 | 331 | quasilinear Dirichlet problem solvable in $C^{2,\alpha}$ given an a priori $C^1$ bound for the family $Q_\sigma$ | — | — | not formalized |

## Chapter 14. Boundary Gradient Estimates

Count (17 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 1 / DIFFERENT 0 / not formalized 16.

### §14.1 General Domains (p. 335)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.1 | 337 | boundary gradient bound under structure condition (14.9) on domains with a uniform exterior sphere condition | — | — | not formalized |

### §14.2 Convex Domains (p. 337)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.2 | 338 | boundary gradient bound on convex domains under (14.22) | — | — | not formalized |
| 14.3 | 338 | boundary gradient bound on convex domains under (14.24) or (14.25) (e.g. minimal surface operator) | — | — | not formalized |
| 14.4 | 339 | boundary gradient bound on uniformly convex domains under (14.30) | — | — | not formalized |
| 14.5 | 340 | boundary gradient bound on uniformly convex domains under (14.32) or (14.33) (e.g. prescribed mean curvature) | — | — | not formalized |

### §14.3 Boundary Curvature Conditions (p. 341)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.6 | 344 | boundary gradient bound under (14.43), (14.50) and a boundary-curvature inequality (14.51) | — | — | not formalized |
| 14.7 | 345 | boundary gradient bound under (14.53) or (14.54) and (14.51) | — | — | not formalized |
| 14.8 | 345 | boundary gradient bound for the prescribed mean curvature equation when the boundary mean curvature dominates $\frac{n}{n-1}\vert H\vert$ | — | — | not formalized |
| 14.9 | 346 | boundary gradient bound under (14.43), (14.59), (14.60) | — | — | not formalized |

### §14.4 Non-Existence Results (p. 347)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.10 | 347 | comparison principle when v has infinite inward normal derivative on a boundary portion T where u ≤ v is not assumed | — | — | not formalized |
| 14.11 | 350 | under (14.74) there is smooth boundary data for which the Dirichlet problem has no solution | — | — | not formalized |
| 14.12 | 352 | non-solvability for some smooth data when a boundary-curvature inequality (14.83) fails at a point | — | — | not formalized |
| 14.13 | 352 | prescribed mean curvature: non-solvability for some smooth data if the boundary mean curvature is below $\frac{n}{n-1}\vert H\vert$ at some point | — | — | not formalized |
| 14.14 | 352 | the minimal surface Dirichlet problem is solvable for all $C^{2,\gamma}$ data iff ∂Ω has non-negative mean curvature | — | — | not formalized |

### §14.5 Continuity Estimates (p. 353)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.15 | 353 | under the hypotheses of 14.1/14.3/14.5/14.7/14.9 the boundary modulus of continuity of u is controlled by that of φ | — | — | not formalized |

### §14.6 Appendix: Boundary Curvatures and the Distance Function (p. 354)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 14.16 | 355 | for bounded Ω with $C^k$ boundary, $k \ge 2$, the distance to ∂Ω is $C^k$ in a boundary strip $\Gamma_\mu$ | — | PaperLib · `PaperLib.PDE.exists_tubular_c2_inwardSignedDist_of_isC2Domain` · `PaperLib/Analysis/EllipticPDE/DistanceRegularity.lean`; also `EllipticPDE.exists_collar_contDiffOn_two_infDist_frontier_of_isC2Domain` · `PaperLib/Analysis/EllipticPDE/C2DistanceFunction.lean` | **SPECIAL**: k = 2 only (two-sided tube for the signed distance, so it covers $\Gamma_\mu$) |
| 14.17 | 355 | in principal coordinates at the nearest boundary point, $D^2 d$ is diagonal with entries $-\kappa_i/(1-\kappa_i d)$ | — | — | not formalized |

## Chapter 15. Global and Interior Gradient Bounds

Count (19 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 19.

### §15.1 A Maximum Principle for the Gradient (p. 359)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.1 | 362 | under (15.2), (15.11) the gradient attains its supremum on the boundary | — | — | not formalized |

### §15.2 The General Case (p. 362)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.2 | 367 | global gradient bound in terms of boundary gradient under structure conditions (15.32) with multipliers r, s | — | — | not formalized |

### §15.3 Interior Gradient Bounds (p. 369)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.3 | 372 | interior gradient bound under (15.32), (15.47) | — | — | not formalized |
| 15.4 | 372 | a $W^{2,n}$ function satisfying a differential inequality with a quadratic gradient term obeys a local maximum-principle type estimate | — | — | not formalized |
| 15.5 | 373 | pointwise interior gradient bound under (15.53) | — | — | not formalized |

### §15.4 Equations in Divergence Form (p. 373)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.6 | 374 | global gradient bound for divergence-form equations under (15.59), (15.60) | — | — | not formalized |
| 15.7 | 379 | interior Hölder (Morrey-type oscillation) estimate for $C^1$ weak solutions of divergence-form equations under (15.76) | — | — | not formalized |
| 15.8 | 379 | interior gradient bound for divergence-form equations under (15.60), (15.64), (15.66) | — | — | not formalized |
| 15.9 | 380 | global gradient bound for divergence-form equations on domains with a uniform exterior sphere condition | — | — | not formalized |

### §15.5 Selected Existence Theorems (p. 380)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.10 | 380 | $C^{2,\gamma}$ solvability of the Dirichlet problem under (15.81) or (15.53) and (10.10) | — | — | not formalized |
| 15.11 | 381 | $C^{2,\gamma}$ solvability for divergence-form operators under (15.82) and the hypotheses of 10.9 | — | — | not formalized |
| 15.12 | 382 | $C^{2,\gamma}$ solvability for operators of the form (15.84) | — | — | not formalized |
| 15.13 | 382 | $C^{2,\gamma}$ solvability under (15.85) and (10.10), extending 15.10 | — | — | not formalized |
| 15.14 | 382 | $C^{2,\gamma}$ solvability on uniformly convex domains under the structure conditions of §14.2 | — | — | not formalized |
| 15.15 | 383 | $C^{2,\gamma}$ solvability on uniformly convex domains for divergence-form operators, given uniform bounds for the family (13.42) | — | — | not formalized |
| 15.16 | 384 | $C^{2,\gamma}$ solvability under (15.89), (15.90) and boundary-curvature inequalities | — | — | not formalized |
| 15.17 | 384 | $C^{2,\gamma}$ solvability under (15.89), (15.92) and boundary-curvature inequalities (15.93) | — | — | not formalized |

### §15.6 Existence Theorems for Continuous Boundary Values (p. 384)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 15.18 | 385 | Dirichlet problem with continuous boundary data solvable in $C^0(\bar\Omega)\cap C^2(\Omega)$ on domains with exterior sphere condition | — | — | not formalized |
| 15.19 | 385 | the same for divergence-structure operators, solution in $C^0(\bar\Omega)\cap C^{2,\gamma}(\Omega)$ | — | — | not formalized |

## Chapter 16. Equations of Mean Curvature Type

Count (21 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 1 / SPECIAL 0 / DIFFERENT 0 / not formalized 20.

### §16.1 Hypersurfaces in $\mathbb{R}^{n+1}$ (p. 388)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.1 | 390 | divergence identity on a hypersurface: the integral of the tangential divergence of a compactly supported function equals minus n times the integral of $gH\nu$ | — | — | not formalized |
| 16.2 | 393 | mean value inequality for non-negative subharmonic functions on minimal hypersurfaces | — | — | not formalized |
| 16.3 | 396 | mean value inequality (16.29) for non-negative $C^1$ functions on hypersurfaces with mean curvature term | — | — | not formalized |
| 16.4 | 398 | for n = 2, a power decay of the integral of the tangential gradient gives a Hölder-type bound | — | — | not formalized |

### §16.2 Interior Gradient Bounds (p. 401)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.5 | 406 | interior gradient bound for prescribed mean curvature graphs, exponential in the oscillation over the distance to the boundary | — | — | not formalized |
| 16.6 | 406 | the same bound for non-negative solutions in terms of u(y)/d | — | — | not formalized |
| 16.7 | 407 | higher interior derivative bounds when the mean curvature is $C^k$ | — | — | not formalized |

### §16.3 Application to the Dirichlet Problem (p. 407)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.8 | 407 | minimal surface Dirichlet problem solvable for all continuous data iff ∂Ω has non-negative mean curvature | — | — | not formalized |
| 16.9 | 407 | prescribed mean curvature Dirichlet problem solvable in $C^{2,\alpha}$ under (16.58) and an integral smallness condition on H | — | — | not formalized |
| 16.10 | 408 | unique solvability for prescribed mean curvature under (16.58), (16.60), also for continuous data | — | — | not formalized |
| 16.11 | 409 | for constant H: solvable for all continuous data iff the boundary mean curvature is at least $\frac{n}{n-1}\vert H\vert$ | — | — | not formalized |

### §16.4 Equations in Two Independent Variables (p. 410)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.12 | 412 | Bernstein-type theorem: an entire $C^2$ solution on $\mathbb{R}^2$ of an equation of mean curvature type with b = 0 is affine | — | PaperLib · `TauCeti.simon_meanCurvatureType_bernstein` · `PaperLib/Geometry/MeanCurvatureBernstein/SimonBernstein.lean` | **VERBATIM**: (16.64) encoded with constant 1 + C, C ≥ 0; symmetric coefficients; proof in `SimonBernsteinProof.lean`, axioms not checked |

### §16.5 Quasiconformal Mappings (p. 413)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.13 | 418 | Dirichlet-energy bound on half balls for a (K, K')-quasiconformal $C^1$ map from a surface into the sphere | — | — | not formalized |
| 16.14 | 420 | energy decay estimate (16.84) for such maps | — | — | not formalized |
| 16.15 | 422 | Hölder estimate for such maps | — | — | not formalized |

### §16.6 Graphs with Quasiconformal Gauss Map (p. 423)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.16 | 425 | area/energy bound (16.90) for graphs with (K, K')-quasiconformal Gauss map | — | — | not formalized |
| 16.17 | 427 | small intrinsic balls of such graphs are connected | — | — | not formalized |
| 16.18 | 429 | Hölder estimate for the unit normal of graphs with quasiconformal Gauss map | — | — | not formalized |
| 16.19 | 429 | if the Gauss map is (K, 0)-quasiconformal and Ω = ℝ², u is affine | — | — | not formalized (compare 16.12) |

### §16.7 Applications to Equations of Mean Curvature Type (p. 429)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 16.20 | 430 | curvature estimate for graphs of solutions of mean curvature type equations | — | — | not formalized |
| 16.21 | 432 | interior gradient bound for planar mean curvature type equations with measurable coefficients | — | — | not formalized |

### §16.8 Appendix: Elliptic Parametric Functionals (p. 434)

No numbered results.

## Chapter 17. Fully Nonlinear Equations

Count (30 numbered results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 2 / SPECIAL 1 / DIFFERENT 3 / not formalized 24.

### §17.1 Maximum and Comparison Principles (p. 443)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.1 | 443 | comparison principle for fully nonlinear operators $C^1$ in (z, p, r), elliptic along the segment, non-increasing in z | — | — | not formalized |
| 17.2 | 444 | uniqueness for the Dirichlet problem under the hypotheses of 17.1 | — | — | not formalized |
| 17.3 | 445 | sup bound for fully nonlinear equations under a sign-growth condition | — | — | not formalized |
| 17.4 | 445 | sup bound for Monge–Ampère type operators (17.4) under an integral structure condition | — | — | not formalized |
| 17.5 | 446 | comparison principle for locally Lipschitz elliptic F, non-increasing in z, with $\vert F_p\vert/\lambda$ locally bounded | — | — | not formalized |

### §17.2 The Method of Continuity (p. 446)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.6 | 447 | implicit function theorem in Banach spaces: invertible partial derivative gives solvability of $G[u,\sigma] = 0$ near $\sigma_0$ | — | Mathlib · `HasStrictFDerivAt.eventually_apply_implicitFunctionOfProdDomain` (with `HasStrictFDerivAt.eventually_apply_eq_iff_implicitFunctionOfProdDomain` for uniqueness) · `Mathlib/Analysis/Calculus/ImplicitFunction/ProdDomain.lean` | **VERBATIM**: GT's "continuously differentiable at the point" encoded as strict differentiability (implied); factors of the product in the other order |
| 17.7 | 448 | method of continuity: $F[u] = 0$ is solvable if the set S of solvable parameters is closed | — | — | not formalized |
| 17.8 | 449 | Dirichlet problem solvable given $C^{2,\alpha}$ a priori bounds for the family $F[u] = \sigma F[\varphi]$ | — | — | not formalized |

### §17.3 Equations in Two Variables (p. 450)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.9 | 451 | interior Hölder estimate for second derivatives of planar fully nonlinear equations | — | — | not formalized |
| 17.10 | 452 | global planar second-derivative Hölder estimate | — | — | not formalized |
| 17.11 | 452 | interior planar estimate under the structure conditions (17.29) | — | — | not formalized |
| 17.12 | 453 | unique classical solvability of the planar fully nonlinear Dirichlet problem | — | — | not formalized |

### §17.4 Hölder Estimates for Second Derivatives (p. 453)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.13 | 454 | every positive matrix with eigenvalues in [λ, Λ] is a combination of finitely many fixed rank-one projections $\gamma_k\otimes\gamma_k$ with coefficients in $[\lambda_*, \Lambda_*]$; the $\gamma_k$ may include $e_i$, $(e_i \pm e_j)/\sqrt2$ | — | PaperLib · `TauCeti.PDE.exists_finite_directions_decomp` · `PaperLib/Analysis/PDE/MongeAmpere/Sb/MatrixDecomp.lean` | **VERBATIM**: n ≥ 1; symmetric matrices with quadratic-form bounds |
| 17.14 | 461 | Evans–Krylov: interior $C^{2,\alpha}$ estimate for solutions of concave uniformly elliptic F | — | PaperLib · `TauCeti.PDE.exists_evansKrylov_interior_holder` · `PaperLib/Analysis/PDE/MongeAmpere/Sb/EvansKrylovInterior.lean` | **SPECIAL**: Monge–Ampère operator only, with assumed ellipticity of the Hessian |
| 17.15 | 462 | interior estimate for F concave/convex in (z, p, r) under (17.53) | — | — | not formalized |

### §17.5 Dirichlet Problem for Uniformly Elliptic Equations (p. 463)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.16 | 463 | $C^2$ solutions of elliptic F are $W^{k+2,p}_{loc}$ (resp. $C^{k+2,\alpha}$) when F is $C^k$ (resp. $C^{k,\alpha}$) | — | — | not formalized |
| 17.17 | 464 | unique classical solvability with continuous data for concave (or convex) F under (17.53) on exterior-sphere domains | — | — | not formalized |
| 17.18 | 466 | the same for Bellman-type operators $\inf_k F^k$ | — | — | not formalized |

### §17.6 Second Derivative Estimates for Equations of Monge–Ampère Type (p. 467)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.19 | 470 | interior second-derivative bound for convex solutions of Monge–Ampère type equations (17.63) | — | — | not formalized |
| 17.20 | 471 | global second-derivative bound for convex solutions of (17.64) on uniformly convex $C^3$ domains | — | — | not formalized |

### §17.7 Dirichlet Problem for Equations of Monge–Ampère Type (p. 471)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.21 | 472 | gradient bound for convex solutions of $\det D^2u = f(x,u,Du)$ on uniformly convex domains | — | — | not formalized |
| 17.22 | 473 | planar Monge–Ampère Dirichlet problem with zero data solvable in $C^{2,\alpha}$ | — | PaperLib · `TauCeti.PDE.mongeAmpere_dirichlet_c2beta_existsUnique` · `PaperLib/Analysis/PDE/MongeAmpere/DirichletSolvability.lean` | **DIFFERENT**: f = g(x) Hölder, $C^5$ domain and data, convex $C^2(\Omega)$ solution with $C^{2,\beta}$ bounds; depends on the PaperLib megatheorem `savinTrudingerWang_mongeAmpere_global_c2alpha` (generic in n) |
| 17.23 | 474 | Monge–Ampère Dirichlet problem with zero data on uniformly convex $C^4$ domains solvable in $C^{3,\alpha}(\bar\Omega)$ | — | PaperLib · `TauCeti.PDE.mongeAmpere_dirichlet_c2beta_existsUnique` · `PaperLib/Analysis/PDE/MongeAmpere/DirichletSolvability.lean` | **DIFFERENT**: f = g(x) Hölder, $C^5$ domain and data, convex $C^2(\Omega)$ solution with $C^{2,\beta}$ bounds; depends on the PaperLib megatheorem `savinTrudingerWang_mongeAmpere_global_c2alpha` |
| 17.24 | 474 | the same on arbitrary uniformly convex domains, solution in $C^{3,\alpha}(\Omega)\cap C^{0,1}(\bar\Omega)$ | — | PaperLib · same as 17.23 | **DIFFERENT**: as for 17.23 |
| 17.25 | 474 | existence of convex hypersurfaces with prescribed Gauss curvature K vanishing on the boundary | — | — | not formalized |

### §17.8 Global Second Derivative Hölder Estimates (p. 476)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.26 | 476 | global $C^{2,\alpha}$ estimate for concave uniformly elliptic F with $C^4$ boundary data, under (17.85) | — | — | not formalized |
| 17.27 | 478 | Krylov's boundary lemma: a solution of a uniformly elliptic inequality with convex boundary trace has tangential derivatives with log-modulus of continuity | — | — | not formalized |
| 17.26′ | 481 | variant of 17.26 with $C^3$ boundary and data | — | — | not formalized |
| 17.18′ | 482 | variant of 17.18 on $C^3$ domains with $C^{2,\alpha}(\bar\Omega)$ solution | — | — | not formalized |

### §17.9 Nonlinear Boundary Value Problems (p. 481)

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| 17.28 | 483 | method of continuity for $F[u] = 0$ with an oblique nonlinear boundary condition $G[u] = 0$ | — | — | not formalized |
| 17.29 | 484 | compactness lemma for quasilinear oblique problems with converging data | — | — | not formalized |
| 17.30 | 485 | solvability of quasilinear equations with nonlinear oblique boundary conditions given a priori bounds | — | — | not formalized |

## Credits

- **Mathlib**: the Mathlib community, https://github.com/leanprover-community/mathlib4 (Apache-2.0), commit `fc4f59e5`.
- **TauCeti**: the TauCeti library, commit `d91980bd`.
- **PaperLib**: google-deepmind/formal-papers, https://github.com/google-deepmind/formal-papers, commit `73c76b4ba`.
- **Armstrong et al.**: S. Armstrong and coauthors, https://github.com/scottnarmstrong (EllipticRegularityLean, DeGiorgi, CoarseDeGiorgi).
- Classifications are ours and reflect the pinned versions; corrections are welcome.
