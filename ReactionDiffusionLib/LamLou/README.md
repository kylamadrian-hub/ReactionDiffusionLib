# Lam–Lou: *Introduction to Reaction-Diffusion Equations*

A Lean 4 formalization of

> K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations: Theory and Applications to
> Spatial Ecology and Evolutionary Biology*, Lecture Notes on Mathematical Modelling in the Life
> Sciences, Springer, Cham, 2022,
> [doi:10.1007/978-3-031-20422-7](https://doi.org/10.1007/978-3-031-20422-7).

Results are numbered as in the book. Each numbered result is stated as printed: hypotheses may
only be weakened or encoded equivalently. Proofs may take a different route from the book's.
Everything is proved from Mathlib, PaperLib, Tau Ceti and ReactionDiffusionLib, using only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## What is in this folder now

| Folder | Contents |
| --- | --- |
| `Ch01/` | Chapter 1, The Maximum Principle and the Principal Eigenvalues for Single Equations: all numbered results of §§1.1–1.3 and their definitions (parabolic operators; classical, strong and generalized sub- and supersolutions and equilibria; oblique-derivative boundary problems and their principal eigenvalue) |
| `Ch02/` | Chapter 2, The Principal Eigenvalue for Periodic-Parabolic Problems: all numbered results (Theorem 2.1.1, §2.2, §2.3) and their definitions |
| `Ch03/` | Chapter 3, The Maximum Principle and the Principal Eigenvalue for Systems: all numbered results of §§3.1–3.3 and their definitions (principal eigenvalues of elliptic and periodic-parabolic systems, the Perron–Frobenius eigenvalue) |
| `Ch04/` | Chapter 4, The Principal Floquet Bundle for Parabolic Equations: Theorem 4.2.2, assertions 1–3, Remark 4.2.3, Lemma 4.3.1, Remark 4.3.2, Corollary 4.3.3, and their definitions (Floquet bundles, parabolic Hölder classes, `IsC21UpToBoundary`) |
| `Ch05/` | Chapter 5, The Logistic Equation With Diffusion: the eleven results proved so far (table below) |
| `AppB/` | Appendix B, The Krein–Rutman Theorem: §B.3 (Theorems B.3.1, B.3.2, B.3.4), the cone definitions and the Bonsall cone spectral radius |
| `AppC/` | Appendix C, Subhomogeneous Dynamics: all numbered results (Lemma C.1.2, Theorems C.1.3, C.2.1, Corollaries C.1.4, C.1.5, C.2.2, C.2.3) and the definition of compact maps |
| `AppE/` | Appendix E, Abstract Competition Systems in Ordered Banach Spaces: §E.1 (Lemmas E.1.4, E.1.5 (first half), E.1.11, E.1.14, Theorems E.1.7, E.1.15–E.1.17, Proposition E.1.9, Corollaries E.1.8, E.1.10, E.1.18) and its definitions (competition systems, (H5), order intervals, stability relative to a set) |
| `Huska06/` | statements modelled on J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on Lipschitz domains*, J. Differential Equations 226 (2006) 541–557 (cited for Theorem 1.2.6): Lemmas 3.1, 3.2 (nonnegative and positive versions), 3.5, Propositions 3.6, 3.7 |
| `Internal/` | Proofs: comparison and strong maximum principles, Hopf lemma, Harnack inequality, Krylov–Safonov estimates, the generalized maximum principle, principal eigenvalues, dependence on parameters and diffusion rate, the evolution and source-solution tools of Chapters 2–3, the periodic-parabolic eigenvalue theory of Chapter 2, interior parabolic Schauder estimates (`Internal/ParabolicSchauder/`, constant and variable coefficients), and the logistic equation of Chapter 5 |

Each numbered result is one file (one declaration; results with several parts have one file per
part) whose docstring restates the printed statement (with short quotations) and lists every encoding choice and every difference from the print; its proof is a single line
that calls the proof module `ReactionDiffusionLib/Proof/LamLou_<number>.lean`, which proves
exactly the same type. Two statements carry the suffix `_v2` (`lamlou_rem_1_1_2_ii_v2`,
`lamlou_cor_1_2_1_v2`): they replace earlier formulations that were not adopted; see LL-D16 and
LL-D17. The oblique-derivative problem has its own Palomar entry; see
`Palomar/ObliqueRobin/`.

## Results in this folder

| Book result | Content | Declaration |
| --- | --- | --- |
| Remark 1.1.2 (2) (p. 5) | the inequalities `u_t + L u ≤ f`, `u_t + L u < f` and `B u ≤ 0` in the classical sense imply the same in the generalized sense (the boundary one for `u` of class `C^{2,1}` up to `SΩ_T`) | `lamlou_rem_1_1_2_ii_v2` |
| Remark 1.1.2 (3) (p. 5) | the maximum of two classical subsolutions is a generalized subsolution | `lamlou_rem_1_1_2_iii` |
| Remark 1.1.2 (4) (p. 5) | the minimum of two classical supersolutions is a generalized supersolution | `lamlou_rem_1_1_2_iv` |
| Remark 1.1.2 (5) (p. 5) | gluing: generalized sub- (super-)solutions on two overlapping relatively open sets, ordered on the relative boundaries, combine by max (min) into a generalized sub- (super-)solution, with or without the boundary condition | `lamlou_rem_1_1_2_v_i`, `lamlou_rem_1_1_2_v_ii`, `lamlou_rem_1_1_2_v_iii`, `lamlou_rem_1_1_2_v_iv` |
| Theorem 1.1.3 (p. 6) | weak maximum principle: `u ≤ 0` on `PΩ_T` implies `u ≤ 0` in `Ω_T`; if `c ≤ 0`, then `max u ≤ max_{PΩ_T} u⁺` | `lamlou_thm_1_1_3_i`, `lamlou_thm_1_1_3_ii` |
| Remark 1.1.4 (p. 6) | for a generalized solution with `c ≤ 0`: `max \|u\|` over `Ω̄_T` is attained on `PΩ_T` | `lamlou_rem_1_1_4` |
| Lemma 1.1.6 (p. 7) | if `c < 0`, a generalized subsolution has no positive local maximum in `Ω_T` | `lamlou_lem_1_1_6` |
| Theorem 1.1.7 (p. 7) | boundary point lemma on the lower paraboloid `P_R`: the outward difference quotient at a strict maximum on the lateral boundary is bounded below by a positive constant | `lamlou_thm_1_1_7` |
| Lemma 1.1.8 (p. 8) | growth lemma of Krylov–Safonov: a nonnegative generalized supersolution in `Q` with `u ≥ h` on `{\|x\| < εR}` at the initial time satisfies `u ≥ ε^κ h/2` on `{\|x\| < R/2}` at `t = 0` | `lamlou_lem_1_1_8` |
| Theorem 1.1.9 (p. 8) | strong maximum principle for the oblique problem: `u(·, 0) ≤ 0` implies `u ≤ 0`; if moreover `u(x_0, t_0) = 0`, then `u ≡ 0` on `Ω̄ × (0, t_0]` | `lamlou_thm_1_1_9_i`, `lamlou_thm_1_1_9_ii` |
| Corollary 1.2.1 (p. 10) | comparison principle for the semilinear oblique problem: a generalized subsolution below a generalized supersolution at `t = 0` stays below | `lamlou_cor_1_2_1_v2` |
| Remark 1.2.3 (p. 10) | sub-/superequilibria are sub-/supersolutions of the evolution problem | `lamlou_rem_1_2_3` |
| Corollary 1.2.4 (p. 11) | monotone iteration: a solution starting from a sub- (super-)equilibrium is nondecreasing (nonincreasing) in `t`; if bounded, it converges in `C(Ω̄)` to a strong solution of the equilibrium problem | `lamlou_cor_1_2_4_i`, `lamlou_cor_1_2_4_ii` |
| Theorem 1.2.5 (pp. 11–12) | Harnack inequality for nonnegative strong solutions: (1.17) on compact subsets of `Ω`, and (1.18) up to the boundary under the oblique boundary condition | `lamlou_thm_1_2_5_i`, `lamlou_thm_1_2_5_ii` |
| Theorem 1.2.6 (p. 12) | parabolic Harnack inequality with a constant independent of `T`, in the uniform form of Húska (2006), Theorem 2.5 | `lamlou_thm_1_2_6` |
| Theorem 1.2.7 (p. 13) | local maximum principle: `sup` of a strong subsolution on `Q(X_0, rR)` bounded by an `L^p` norm of `u⁺` and the `L^{N+1}` norm of `f` | `lamlou_thm_1_2_7` |
| Corollary 1.2.8 (p. 13) | local maximum principle up to a Neumann boundary on `Ω × (t_0, T]` | `lamlou_cor_1_2_8` |
| Theorem 1.3.3 (p. 14) | Krein–Rutman theorem, weak form | `lamlou_thm_1_3_3` |
| Theorem 1.3.4 (p. 14) | Krein–Rutman theorem, strong form | `lamlou_thm_1_3_4` |
| Lemma 1.3.5 (p. 15) | a nonnegative strong solution of `L w ≥ 0`, `B w ≥ 0` with `inf w = 0` vanishes | `lamlou_lem_1_3_5` |
| Theorem 1.3.6 (p. 15) | existence and properties of the principal eigenvalue of the elliptic oblique problem | `lamlou_thm_1_3_6` |
| Remark 1.3.7 (p. 15) | an eigenvalue with a positive eigenfunction is the principal eigenvalue | `lamlou_rem_1_3_7` |
| Remark 1.3.8 (p. 16) | the weighted problem `L φ = μ β φ`, `β > 0`, has a principal eigenvalue with the properties of Theorem 1.3.6 | `lamlou_rem_1_3_8` |
| Lemma 1.3.9 (p. 18) | maximum principle on a subdomain `Ω'` given a positive supersolution there: `u ≡ 0` in `Ω'` or `u < 0` in `Ω' ∪ (∂Ω' ∩ ∂Ω)` | `lamlou_lem_1_3_9` |
| Corollary 1.3.10 (p. 19) | given a positive supersolution `w`, a subsolution satisfies `u < 0`, `u ≡ 0`, or `u ≡ k w` with equality in (1.33) | `lamlou_cor_1_3_10` |
| Remark 1.3.11 (p. 19) | a strict positive supersolution gives the maximum principle; without one, `μ_1 ≤ 0` and the principal eigenfunction violates the maximum principle | `lamlou_rem_1_3_11_i`, `lamlou_rem_1_3_11_ii` |
| Lemma 1.3.12 (p. 19) | a positive supersolution of `L w ≥ μ̲ w` gives `μ_1 ≥ μ̲`, with equality iff `w` is an eigenfunction | `lamlou_lem_1_3_12` |
| Lemma 1.3.13 (p. 20) | a nonnegative nontrivial subsolution of `L w ≤ μ̄ w` gives `μ_1 ≤ μ̄`, with equality iff `w` is an eigenfunction | `lamlou_lem_1_3_13` |
| Lemma 1.3.14 (p. 20) | `c ≤ c'` implies `μ_1(c) ≥ μ_1(c')` | `lamlou_lem_1_3_14` |
| Proposition 1.3.15 (p. 20) | smoothness and monotonicity of `μ_1` in the diffusion rate | `lamlou_prop_1_3_15` |
| Proposition 1.3.16 (p. 23) | the lower bound (1.42) and the limit (1.43) of `μ_1` as `d → 0` | `lamlou_prop_1_3_16` |
| Proposition 1.3.17 (p. 24) | the normalized principal eigenfunction tends to `0` locally uniformly in `{c < sup c}` as `d → 0` | `lamlou_prop_1_3_17` |
| Remark 1.3.18 (p. 24) | the normalized principal eigenfunction concentrates where `c` is maximal: `φ_1 → 0` uniformly on `{c ≤ sup c − δ}` as `d → 0` | `lamlou_rem_1_3_18` |
| Proposition 1.3.19 (p. 26) | for `p^0 ≡ 0`: the bounds (1.49) and the limits of `μ_1` and `φ_1` as `d → 0` and `d → ∞` | `lamlou_prop_1_3_19` |
| Lemma 1.3.20 (p. 27) | on `(0, L)` with Neumann conditions and `c` nonconstant and nonincreasing: `∂μ_1/∂α > 0` for the drift `α` | `lamlou_lem_1_3_20` |
| Theorem 2.1.1 (pp. 33–34) | existence and properties of the principal eigenvalue of periodic-parabolic problems | `lamlou_thm_2_1_1` |
| Lemma 2.2.1 (p. 37) | bounds (2.7)–(2.8) for `λ_1` | `lamlou_lem_2_2_1` |
| Remark 2.2.2 (p. 38) | the bounds (2.8) for more general operators with `p^0 ≡ 0` | `lamlou_rem_2_2_2` |
| Remark 2.2.3 (p. 38) | the characterization (2.9) | `lamlou_rem_2_2_3` |
| Remark 2.2.4 (p. 38) | the inequalities (2.10) and their cases of equality | `lamlou_rem_2_2_4` |
| Lemma 2.2.5 (p. 39) | `λ_1 ≤ μ_1` (`μ_1` for the time-averaged potential), with equality iff `c − ĉ` is independent of `x` | `lamlou_lem_2_2_5` |
| Remark 2.2.6 (p. 40) | comparison of the upper bounds | `lamlou_rem_2_2_6` |
| Lemma 2.2.8 (p. 40) | the limit (2.14) of `λ_1` as `d → 0` | `lamlou_lem_2_2_8` |
| Remark 2.2.9 (p. 42) | the case of `c` independent of `t` | `lamlou_rem_2_2_9` |
| Lemma 2.2.10 (p. 43) | the limit (2.20) of `λ_1` as `d → ∞` | `lamlou_lem_2_2_10` |
| Corollary 2.2.11 (p. 44) | if `ĉ` is constant in `x` and `c` is not: `∂_d λ(d_1, c) < 0` for some `d_1`, and `λ(d_1, c) = λ(d_2, c)` for some `d_1 < d_2` | `lamlou_cor_2_2_11` |
| Remark 2.2.12 (p. 45) | monotonicity of `λ_1` for large diffusion | `lamlou_rem_2_2_12` |
| Theorem 2.2.13 (p. 45) | monotonicity of `λ(τ)` in the frequency | `lamlou_thm_2_2_13` |
| Lemma 2.2.14 (p. 46) | the identity (2.27) for the functional `J_τ` | `lamlou_lem_2_2_14` |
| Remark 2.2.15 (p. 50) | the limits of `λ(τ)` as `τ → 0` and `τ → ∞` | `lamlou_rem_2_2_15` |
| Theorem 2.3.1 (p. 51) | some `m` and `0 < d_1 < d_2` for which the semi-trivial periodic state `(0, ṽ)` of (2.35) is globally asymptotically stable | `lamlou_thm_2_3_1` |
| Theorem 2.3.2 (p. 53) | equal diffusion rates: `(0, ṽ)` is globally asymptotically stable if `τ > 1`, and `(ũ, 0)` if `τ < 1` | `lamlou_thm_2_3_2` |
| Theorem 3.1.2 (p. 60) | strong maximum principle for cooperative systems: a zero of `u_{k_0}` at `(x_0, t_0)` forces `u_{k_0} ≡ 0` on `Ω × (0, t_0]`, and every `u_k ≡ 0` there if `inf c_{kℓ} > 0` for `k ≠ ℓ` | `lamlou_thm_3_1_2_i`, `lamlou_thm_3_1_2_ii` |
| Remark 3.1.3 (p. 60) | the second conclusion of Theorem 3.1.2 under irreducibility of `(sup c_{kℓ})` in place of `inf c_{kℓ} > 0` | `lamlou_rem_3_1_3` |
| Theorem 3.1.4 (p. 60) | weak maximum principle for cooperative systems with oblique boundary conditions | `lamlou_thm_3_1_4` |
| Theorem 3.1.5 (p. 61) | comparison principle for cooperative systems | `lamlou_thm_3_1_5` |
| Theorem 3.2.1 (p. 62) | cooperative periodic-parabolic systems have a principal eigenvalue with a nonnegative eigenfunction | `lamlou_thm_3_2_1` |
| Theorem 3.2.2 (p. 63) | if `inf c_{kℓ} > 0` for `k ≠ ℓ`: the principal eigenvalue is simple, strictly dominant, with a positive eigenfunction, and the only eigenvalue with a nonnegative eigenfunction | `lamlou_thm_3_2_2` |
| Remark 3.2.3 (p. 63) | the conclusion of Theorem 3.2.2 under irreducibility of `(sup c_{kℓ})` | `lamlou_rem_3_2_3` |
| Theorem 3.2.4 (p. 63) | cooperative elliptic systems have a principal eigenvalue with a nonnegative eigenfunction | `lamlou_thm_3_2_4` |
| Theorem 3.2.5 (p. 64) | the strong form of Theorem 3.2.4 when `inf c_{kℓ} > 0` for `k ≠ ℓ` | `lamlou_thm_3_2_5` |
| Theorem 3.2.6 (p. 65) | Perron–Frobenius theorem for matrices with nonnegative off-diagonal entries, and its strong form for irreducible ones | `lamlou_thm_3_2_6` |
| Remark 3.2.7 (p. 65) | if moreover `c_{ii} ≥ 0`, the Perron–Frobenius eigenvalue equals the spectral radius `lim ‖C^m‖^{1/m}` | `lamlou_rem_3_2_7` |
| Theorem 3.2.8 (p. 65) | the limit (3.14) of `λ_1` as `max d_k → 0` | `lamlou_thm_3_2_8` |
| Lemma 3.2.9 (p. 65) | a positive supersolution of (3.15) gives `λ_1 ≥ λ̲` | `lamlou_lem_3_2_9` |
| Lemma 3.2.10 (p. 66) | a nonnegative subsolution of (3.16) with nontrivial components gives `λ_1 ≤ λ̄` | `lamlou_lem_3_2_10` |
| Corollary 3.2.11 (p. 68) | the limit of `λ_1(n)` as `max d^n_k → 0` and `c^n → c^*` | `lamlou_cor_3_2_11` |
| Theorem 3.3.1 (p. 69) | maximum principle for competitive systems of two equations: `u ≤ 0 ≤ v`, the strong maximum principle for each component, and `u ≡ v ≡ 0` up to `t_0` after a zero of `min{−u, v}` when `c_{12}, c_{21} < 0` | `lamlou_thm_3_3_1_i`, `lamlou_thm_3_3_1_ii` |
| Theorem 3.3.2 (p. 69) | competitive periodic-parabolic systems of two equations have a principal eigenvalue with an eigenfunction `φ ≤ 0 ≤ ψ` | `lamlou_thm_3_3_2` |
| Theorem 3.3.3 (pp. 69–70) | the strong form of Theorem 3.3.2 when `max{c_{12}, c_{21}} < 0` | `lamlou_thm_3_3_3` |
| Theorem 3.3.4 (p. 70) | comparison principle for competitive systems of two equations, and its strict form | `lamlou_thm_3_3_4_i`, `lamlou_thm_3_3_4_ii` |
| Theorem 4.2.2, assertions 1–3 (pp. 81–82) | for a principal Floquet bundle `(φ, ψ, H)`: the Harnack bounds (4.21), forward invariance of `X¹(t)`, `X²(t)` with `L²(Ω) = X¹(t) ⊕ X²(t)`, and exponential separation (4.25) | `lamlou_thm_4_2_2_harnack`, `lamlou_thm_4_2_2_decomposition`, `lamlou_thm_4_2_2_exponential_separation` |
| Remark 4.2.3 (pp. 84–85) | time-independent coefficients: `H`, `φ`, `ψ` do not depend on `t`, and solutions with data in `X²` decay at the rate `λ_1 + γ` | `lamlou_rem_4_2_3_i`, `lamlou_rem_4_2_3_ii` |
| Lemma 4.3.1 (p. 85) | the relative entropy identity (4.32) for convex `C²` functions `G` | `lamlou_lem_4_3_1` |
| Remark 4.3.2 (p. 86) | (4.32) with `≤` for general convex `G` | `lamlou_rem_4_3_2` |
| Corollary 4.3.3 (p. 86) | exponential separation (4.25) | `lamlou_cor_4_3_3` |
| Remark 5.1.3 (p. 97) | a sufficient condition for (5.5) | `lamlou_rem_5_1_3` |
| Proposition 5.1.6, first part (p. 97) | solutions starting from a super- (sub-)equilibrium are nonincreasing (nondecreasing) in `t`, for finite times | `lamlou_prop_5_1_6_i` |
| Corollary 5.1.9 (p. 98) | bounds of the globally stable positive equilibrium by sub- and superequilibria | `lamlou_cor_5_1_9` |
| Proposition 5.1.12 (p. 99) | a linearly stable equilibrium attracts nearby solutions and is isolated | `lamlou_prop_5_1_12` |
| Proposition 5.2.1 (p. 101) | (5.11) has a nonnegative nontrivial equilibrium iff `μ_1 < 0` | `lamlou_prop_5_2_1` |
| Theorem 5.2.2 (p. 101) | the dichotomy for (5.11): extinction if `μ_1 ≥ 0`, a unique globally stable positive equilibrium if `μ_1 < 0` | `lamlou_thm_5_2_2_i`, `lamlou_thm_5_2_2_ii` |
| Remark 5.2.3 (p. 102) | the dichotomy for general elliptic operators and oblique boundary conditions | `lamlou_rem_5_2_3` |
| Theorem 5.2.4 (p. 103) | the cases `∫ m ≥ 0`, `max m ≤ 0`, and `∫ m < 0 < max m` (a critical diffusion rate) for nonconstant `m` | `lamlou_thm_5_2_4` |
| Theorem 5.2.5 (p. 104) | limits of the positive equilibrium as `d → 0` and `d → ∞` | `lamlou_thm_5_2_5` |
| Corollary 5.2.6 (p. 105) | the total population exceeds the total resource | `lamlou_cor_5_2_6` |
| Theorem B.3.1 (p. 258) | Krein–Rutman theorem, weak form | `lamlou_thm_B_3_1` |
| Theorem B.3.2 (p. 258) | Krein–Rutman theorem, strong form, for strongly monotone compact operators on a solid cone | `lamlou_thm_B_3_2` |
| Theorem B.3.4 (p. 259) | `λx − Tx = h`, `h ∈ K \ {0}`: a unique solution, in `Int K`, if `λ > r(T)`; none in `K` if `λ ≤ r(T)`; none outside `K` if `λ ≥ r(T)` | `lamlou_thm_B_3_4` |
| Lemma C.1.2 (p. 274) | properties of the limit map `f` of (S4): homogeneous, monotone, `f(x) >_K S(x)`, `f(x) ≫_K 0`, with a positive eigenvector for `r̃_C(f) > 0` | `lamlou_lem_C_1_2` |
| Theorem C.1.3 (p. 275) | threshold dichotomy for strictly subhomogeneous maps: `Sⁿ(x) → 0` if `r̃_C(f) ≤ 1`, convergence to a unique positive fixed point if `r̃_C(f) > 1` | `lamlou_thm_C_1_3` |
| Corollary C.1.4 (p. 275) | the same dichotomy with `r(DS(0))` in place of `r̃_C(f)` | `lamlou_cor_C_1_4` |
| Corollary C.1.5 (p. 275) | either `S` has no positive fixed point and orbits tend to `0`, or some `S(x₀) ≥_K x₀` and orbits tend to a unique positive fixed point | `lamlou_cor_C_1_5` |
| Theorem C.2.1 (p. 277) | the threshold dichotomy of Theorem C.1.3 for strictly subhomogeneous semiflows | `lamlou_thm_C_2_1` |
| Corollary C.2.2 (p. 277) | the semiflow dichotomy with `r(DΦ₁(0))` | `lamlou_cor_C_2_2` |
| Corollary C.2.3 (p. 278) | the alternative of Corollary C.1.5 for semiflows | `lamlou_cor_C_2_3` |
| Lemma E.1.4 (p. 293) | under (H3), no orbit starting strictly below or above `E₀` converges to `E₀` | `lamlou_lem_E_1_4` |
| Lemma E.1.5, first half (p. 294) | under (H2), `E₀` is the only fixed point of `S` in a ball `B_δ(E₀)` | `lamlou_lem_E_1_5` |
| Theorem E.1.7 (p. 294) | `ω(x) ⊂ I`; without fixed points in `I \ {E₀, E₁, E₂}`, orbits tend to `E₁` or `E₂`, and exactly one of them attracts all coexistence states in `I` | `lamlou_thm_E_1_7` |
| Corollary E.1.8 (p. 296) | a positive fixed point exists if `E₁`, `E₂` are both locally asymptotically stable, or both not, or some `ω(x)` meets `Int C` | `lamlou_cor_E_1_8` |
| Proposition E.1.9 (p. 297) | invasion criterion at `E₂`: under (E.4) or `r(D₁S₁(E₂)) > 1`, all coexistence states converge to `E₁` | `lamlou_prop_E_1_9` |
| Corollary E.1.10 (p. 298) | if `E₁` and `E₂` are both linearly unstable, a positive fixed point exists | `lamlou_cor_E_1_10` |
| Lemma E.1.11 (p. 298) | a sufficient condition, through `DS(E₂)`, for (H5) at `E₂` | `lamlou_lem_E_1_11` |
| Lemma E.1.14 (p. 300) | under (H1)–(H5), an isolated `E₂` attracting no orbit from `[E₂, E*]` attracts no coexistence state | `lamlou_lem_E_1_14` |
| Theorem E.1.15 (p. 302) | trichotomy under (H5): a fixed point in `I \ {E₀, E₁, E₂}`, or all coexistence states tend to `E₁`, or all tend to `E₂` | `lamlou_thm_E_1_15` |
| Theorem E.1.16 (p. 302) | if all positive fixed points are locally asymptotically stable, there is a unique one and it attracts all coexistence states | `lamlou_thm_E_1_16` |
| Theorem E.1.17 (p. 303) | compression result of Hess and Lazer: fixed points `E₂ ≪ E_* ≤ E^* ≪ E₁` attracting the coexistence states into `[E_*, E^*]` | `lamlou_thm_E_1_17` |
| Corollary E.1.18 (p. 303) | under Theorem E.1.17, if all positive fixed points are locally asymptotically stable, a unique positive fixed point attracts all coexistence states | `lamlou_cor_E_1_18` |
| Húska (2006), Lemma 3.1 | exponential sup bound | `huska_lem_3_1` |
| Húska (2006), Lemma 3.2 | weak maximum principle (nonnegative data stay nonnegative) and strict positivity up to the boundary | `huska_lem_3_2_nonneg`, `huska_lem_3_2_pos` |
| Húska (2006), Lemma 3.5 | boundary local maximum principle | `huska_lem_3_5` |
| Húska (2006), Proposition 3.6 | boundary weak Harnack inequality | `huska_prop_3_6` |
| Húska (2006), Proposition 3.7 | interior Harnack inequality | `huska_prop_3_7` |

The differences from the printed statements (errata LL-E1–LL-E14, deviations LL-D1–LL-D26) are in
[`docs/ERRATA-AND-DEVIATIONS.md`](../../docs/ERRATA-AND-DEVIATIONS.md#lamlou); each declaration's
docstring also lists its encoding choices.

## Roadmap

Status on 31 December 2026. "Proved" means that every numbered result of the named section is a
theorem in Lean, checked by the kernel, with no `sorry`. Order: Chapters 4–5, then the
appendices, then Chapters 6–10. Everything proved is in this folder; statements whose proofs are
not finished are not published and are added when they are proved.

| Part of the book | Status |
| --- | --- |
| **Ch. 1** The Maximum Principle and the Principal Eigenvalues for Single Equations | **Proved, in this folder**: all numbered results of §§1.1–1.3 (43 statements; theorems, lemmas, propositions, corollaries and remarks with mathematical content). Corollary 1.2.1 is proved with the additional hypothesis `v ∈ C^{1,0}` (see LL-D17). |
| Húska (2006), Lemmas 3.1, 3.2, 3.5, Propositions 3.6, 3.7 | Proved, in this folder; used in Chapter 1. |
| **Ch. 2** The Principal Eigenvalue for Periodic-Parabolic Problems | **Proved, in this folder**: all numbered results of §§2.1–2.3 (17 statements). |
| **Ch. 3** The Maximum Principle and the Principal Eigenvalue for Systems | **Proved, in this folder**: all numbered results of §§3.1–3.3 (22 statements). |
| **Ch. 4** The Principal Floquet Bundle for Parabolic Equations | Proved: Theorem 4.2.2, assertions 1–3 (Harnack inequality, decomposition, exponential separation), Remarks 4.2.3, 4.3.2, Lemma 4.3.1, Corollary 4.3.3, in this folder. To go: Theorems 4.1.2, 4.1.4 and the existence and uniqueness part of Theorem 4.2.2; Theorem 4.3.4 waits for parabolic Hölder spaces on $\bar\Omega\times\mathbb{R}$. |
| **Ch. 5** The Logistic Equation With Diffusion | 11 of 16 statements proved, **in this folder** (table above). To go: Theorem 5.1.2, Proposition 5.1.6 (second part), Proposition 5.1.8, Proposition 5.1.13. |
| **Ch. 6** Spreading in Homogeneous and Shifting Environments | Planned. |
| **Ch. 7** The Lotka–Volterra Competition-Diffusion Systems for Two Species | Planned. |
| **Ch. 8** Dynamics of Phytoplankton Populations | Planned. |
| **Ch. 9** Elements of Adaptive Dynamics | Planned. |
| **Ch. 10** Selection-Mutation Models | Planned. |
| **App. A** The Fixed Point Index | Next after Ch. 4–5. |
| **App. B** The Krein–Rutman Theorem | §B.3 proved, in this folder (Theorems B.3.1, B.3.2, B.3.4). §B.4 (Theorem B.4.1 and its lemmas and corollaries): next after Ch. 4–5. |
| **App. C** Subhomogeneous Dynamics | Proved, in this folder (all of App. C): Lemma C.1.2, Theorems C.1.3, C.2.1, Corollaries C.1.4, C.1.5, C.2.2, C.2.3. |
| **App. D** Existence of Connecting Orbits | Next after Ch. 4–5. |
| **App. E** Abstract Competition Systems in Ordered Banach Spaces | §E.1 proved, in this folder (Lemmas E.1.4, E.1.5, E.1.11, E.1.14, Theorems E.1.7, E.1.15–E.1.17, Proposition E.1.9, Corollaries E.1.8, E.1.10, E.1.18). §E.2 (continuous-time systems): next after Ch. 4–5. |

## Corrections

Corrections to the book, including those found during the formalization, are collected in the
errata: [lamlou_errata.pdf](lamlou_errata.pdf) (December 2026). Any
correction a Lean statement depends on is recorded in `docs/ERRATA-AND-DEVIATIONS.md`.
