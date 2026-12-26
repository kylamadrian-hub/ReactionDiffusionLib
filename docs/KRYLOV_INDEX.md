# Krylov: index of Lean formalizations

Status as of 2026-12-15.

**Reference.** N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies in Mathematics 96, American Mathematical Society, Providence, RI, 2008. Numbers are Krylov's: items are numbered within each section, so Theorem 2.2.8 is item 8 of Chapter 2, Section 2 (chapter introductions are Section 0). Pages are printed pages. Each row gives a one-line paraphrase in our own words; no text of the book is reproduced.

**Scope.** Every numbered theorem, lemma and corollary of Chapters 1–13, and the numbered examples, remarks with a claim, and exercises that this repository formalizes. Rows for definitions and for unnumbered statements that this repository formalizes are included but not counted.

**Pinned Lean corpora.** Mathlib `fc4f59e5` (Lean v4.36.0); PaperLib (google-deepmind/formal-papers) `73c76b4ba`; TauCeti `d91980bd`. Paths are relative to each package root; fully qualified names are given as declared. No matches in S. Armstrong's repositories (EllipticRegularityLean, DeGiorgi, CoarseDeGiorgi) were recorded for this book.

**Columns.**

- *ReactionDiffusionLib*: this repository, with the repository-relative file and the fully qualified declaration name. **proved**: a frozen statement (listed in `frozen-manifest.json`, state `SEALED`) with a complete Lean proof. **in progress** (statement frozen): listed in `frozen-manifest.json` with state `DRAFT_SORRY`. **sealed definition**: a frozen definition. "internal (not an anchor)": a declaration of this repository, not listed in `frozen-manifest.json`, that proves the result, a special case, or a variant of it (class in the last column). "own formulation": a frozen statement of this repository that is related to, but not a statement of, the book.
- *PaperLib / Mathlib / TauCeti*: the best match in the pinned libraries, as package · declaration · file.
- *Class / note*: the class of our statement ("ours: …") and of the library match.

**Classes.** A Lean declaration counts as Krylov's result only if it states the result as printed, allowing only (i) weaker hypotheses (a more general theorem), (ii) Lean encodings exactly equivalent to the book's notions, and (iii) the book's conventions made explicit.

- **VERBATIM**: the book's statement in the above sense; the note names the weakenings or encodings used.
- **SPECIAL**: needs extra hypotheses or covers a special case; the note says what is missing.
- **DIFFERENT**: a related statement with a different conclusion, norm or solution class.
- **not formalized**: no Lean statement found.

**Counts.** Each counted result is counted once, in the first applicable column: ours proved, ours in progress, ours internal, elsewhere VERBATIM, SPECIAL, DIFFERENT, not formalized. Lemma 2.2.11 is counted as proved: parts (i) and (ii) are proved, part (iii) is not formalized. Primed items, definitions, unnumbered statements and own-formulation rows (such as Exercise 10.1.14) are listed but not counted.

**Checks.** Every library match was read at signature level, together with the definitions it uses; a match was never recorded from a name search alone. Axioms of library matches were not checked. The real-analysis, Sobolev and Fourier results (Chapters 1–4, 10, 12, 13) were searched in all three libraries; for the PDE results of Chapters 5–9 and 11 the search was coarse, so "not formalized" there means that no match was found. Entries that could not be checked are marked UNVERIFIED.

## Summary

| Ch. | title | counted results | ours proved | ours in progress | ours internal | elsewhere VERBATIM | SPECIAL | DIFFERENT | not formalized |
|---|---|---|---|---|---|---|---|---|---|
| 1 | Second-order elliptic equations in $W^2_2(\mathbb R^d)$ | 27 | 0 | 0 | 0 | 1 | 0 | 0 | 26 |
| 2 | Second-order parabolic equations in $W^{1,2}_2(\mathbb R^{d+1})$ | 18 | 6 | 0 | 0 | 0 | 0 | 0 | 12 |
| 3 | Some tools from real analysis | 13 | 12 | 0 | 1 | 0 | 0 | 0 | 0 |
| 4 | Basic $\mathcal L_p$ estimates for parabolic and elliptic equations | 12 | 4 | 0 | 3 | 1 | 0 | 0 | 4 |
| 5 | Parabolic and elliptic equations in $W^{1,2}_p$ and $W^2_p$ | 9 | 0 | 0 | 0 | 0 | 0 | 0 | 9 |
| 6 | Equations with VMO coefficients | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 12 |
| 7 | Parabolic equations with VMO coefficients in spaces with mixed norms | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 7 |
| 8 | Second-order elliptic equations in $W^2_p(\Omega)$ | 17 | 0 | 0 | 0 | 0 | 0 | 0 | 17 |
| 9 | Second-order elliptic equations in $W^k_p(\Omega)$ | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 13 |
| 10 | Sobolev embedding theorems for $W^k_p(\Omega)$ | 9 | 0 | 0 | 0 | 0 | 3 | 2 | 4 |
| 11 | Second-order elliptic equations $Lu-\lambda u=f$ with $\lambda$ small | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 22 |
| 12 | Fourier transform and elliptic operators | 25 | 0 | 0 | 0 | 2 | 1 | 1 | 21 |
| 13 | Elliptic operators and the spaces $H^\gamma_p$ | 24 | 0 | 0 | 0 | 1 | 2 | 0 | 21 |
| total | | 208 | 22 | 0 | 4 | 5 | 6 | 3 | 168 |

## Chapter 1. Second-order elliptic equations in $W^2_2(\mathbb R^d)$

Count (27 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 1 / SPECIAL 0 / DIFFERENT 0 / not formalized 26.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def 1.3.1–1.3.2 | 8 | completion of $C^k(\bar\Omega)$ under the $W^k_p$ norm; generalized derivatives (here $k=2$, $\Omega=\mathbb R^d$; Sobolev derivatives are Definition 1.3.4, p. 9) | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch01_Elliptic/IsW2pSobolev.lean` · `ReactionDiffusionLib.Krylov.IsW2pSobolev`; `ReactionDiffusionLib/Krylov/Ch01_Elliptic/MemW2p.lean` · `ReactionDiffusionLib.Krylov.MemW2p`; `ReactionDiffusionLib/Krylov/Ch01_Elliptic/IsC2Witness.lean` · `ReactionDiffusionLib.Krylov.IsC2Witness` | — | ours: definitions (special case $k=2$, $\Omega=\mathbb R^d$) |
| Lem 1.1.1 | 2 | $L_2$ identity for $\lambda u-\Delta u=f$ with $u\in C_0^\infty$: $\lambda^2$, $2\lambda$ and $1$ times the squared $L_2$ norms of $u$, $u_x$, $u_{xx}$ add up to the squared norm of $f$ | — | — | not formalized |
| Thm 1.1.6 | 3 | for $\lambda \gt 0$ the set $(\lambda-\Delta)C_0^\infty$ is dense in $L_p(\mathbb R^d)$, $1\le p \lt \infty$ | — | — | not formalized |
| Lem 1.1.7 | 4 | maximum principle on $\mathbb R^d$: a bounded-above $C^2$ function with $\Delta u-\lambda u\ge 0$, $\lambda\gt 0$, is nonpositive | — | — | not formalized |
| Lem 1.3.3 | 9 | Sobolev derivatives of $u\in W^k_p(\Omega)$ exist and do not depend on the defining sequence | — | — | not formalized |
| Cor 1.3.5 | 10 | for a $C^k$ function in $W^k_p(\Omega)$ the classical and the Sobolev derivatives agree a.e. | — | — | not formalized |
| Thm 1.3.11 | 11 | $W^k_p(\Omega)$ is a Banach space; $C_0^\infty$ is dense in $W^k_p$ of $\mathbb R^d$ and of the half-space | — | — | not formalized |
| Cor 1.3.14 | 12 | bounded sets of $W^k_p(\Omega)$, $1\lt p\lt\infty$, are weakly sequentially compact (all derivatives converge weakly in $L_p$) | — | — | not formalized |
| Thm 1.3.16 | 13 | for $f\in L_2$ the equation $\lambda u-\Delta u=f$ has a unique solution in $W^2_2$; the $L_2$ identity of Lemma 1.1.1 holds on $W^2_2$ | — | — | not formalized |
| Thm 1.4.4 | 15 | method of continuity: uniform $W^2_2$ a priori bounds along $L_t$ and solvability at $t=0$ give solvability at $t=1$ | — | — | not formalized |
| Thm 1.5.1 | 17 | multiplicative inequality: $L_p$ norm of $u_x$ bounded by $N$ times the geometric mean of the $L_p$ norms of $u$ and $u_{xx}$ | — | — | not formalized |
| Cor 1.5.2 | 18 | interpolation: $u_x$ in $L_p$ bounded by $\varepsilon$ times $u_{xx}$ plus $N(\varepsilon)$ times $u$ | — | — | not formalized |
| Cor 1.5.4 | 18 | with bounded lower-order coefficients, $\lambda u-\Delta u-b^iD_iu-cu=f$ is uniquely solvable in $W^2_2$ for $\lambda$ large | — | — | not formalized |
| Cor 1.5.7 | 20 | the $W^n_p$ norm is controlled by the $L_p$ norm and the top-order seminorm | — | — | not formalized |
| Cor 1.5.8 | 20 | interpolation of the intermediate $W^k_p$ norms between $L_p$ and $W^n_p$, with an $\varepsilon$ | — | — | not formalized |
| Lem 1.6.2 | 21 | constant leading coefficients: $W^2_2$ a priori estimate of $u$ by $Lu-\lambda u$ for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Lem 1.6.3 | 22 | the same estimate (constant doubled) for $u$ supported in a small ball, uniformly continuous leading coefficients | — | — | not formalized |
| Thm 1.6.4 | 22 | uniformly continuous leading coefficients: $W^2_2$ estimate and unique solvability of $Lu-\lambda u=f$ for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 1.6.5 | 24 | for every $\lambda\ge 0$: $W^2_2$ norm of $u$ bounded by $\lambda u-Lu$ and $u$ in $L_2$ | — | — | not formalized |
| Thm 1.7.1 | 27 | the resolvent $f\mapsto G_\lambda * f$ of $\lambda-\Delta$ is bounded on $L_p$, $1\le p\le\infty$, with the corresponding derivative formulas | — | — | not formalized |
| Cor 1.7.2 | 28 | for $f\in W^n_2$ the solution of $\lambda u-\Delta u=f$ lies in $W^{n+2}_2$, with derivative estimates | — | — | not formalized |
| Thm 1.7.5 | 28 | a priori $W^{n+2}_2$ estimate for $Lu-\lambda u$ when the coefficients are in $C^n$ | — | — | not formalized |
| Cor 1.7.6 | 29 | regularity: $u\in W^2_2$ and $Lu-\lambda u\in W^n_2$ imply $u\in W^{n+2}_2$, with estimate | — | — | not formalized |
| Thm 1.7.7 | 30 | interior higher regularity on concentric balls $B_\rho\subset B_R$ | — | — | not formalized |
| Thm 1.7.8 | 31 | embedding: if $2(n-k)\gt d$, every $u\in W^n_2$ has a $C^k$ modification, with norm bound | — | — | not formalized |
| Lem 1.8.1 | 33 | Young's inequality $\Vert g*h\Vert_p\le\Vert g\Vert_p\Vert h\Vert_1$ and related convolution facts | — | TauCeti · `MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq` · `TauCeti/Analysis/Convolution/Young.lean` | VERBATIM: estimates (1) and (3) for any bounded bilinear pairing, exponents in $[1,\infty]$, measurable $g,h$ (no integrability needed) |
| Lem 1.8.2 | 34 | mollifications of locally integrable $u$ are smooth; derivatives commute with mollification; convergence in $L_p$ and $W^k_p$ | — | — | not formalized |
| Thm 1.8.5 | 36 | on $\mathbb R^d$ or the half-space, $u\in W^k_p$ iff its weak derivatives up to order $k$ are in $L_p$; mollifier approximation | — | — | not formalized |

## Chapter 2. Second-order parabolic equations in $W^{1,2}_2(\mathbb R^{d+1})$

Count (18 counted results): ours proved 6 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 12.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Rem 2.1.3 | 48 | definition of the heat kernel $p(t,s,x)$ and of the operator $\mathcal G_\lambda$ (6) | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/HeatKernelP.lean` · `ReactionDiffusionLib.Krylov.heatKernelP`; `ReactionDiffusionLib/Krylov/Ch02_Parabolic/GreenOp.lean` · `ReactionDiffusionLib.Krylov.greenOp` | — | ours: definitions |
| Def 2.2.1 | 51 | the spaces $W^{r,k+2r}_p(\Omega)$, their norms and Sobolev derivatives | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/IsW1k2pSobolev.lean` · `ReactionDiffusionLib.Krylov.IsW1k2pSobolev`; also `IsW12pSobolev`, `IsW0kpSobolev`, `MemW12p`, `MemW0kp`, `w0kNorm` in `ReactionDiffusionLib/Krylov/Ch02_Parabolic/` | — | ours: definitions ($r\in\{0,1\}$) |
| p. 51 | 51 | unnumbered: $C_0^{1,2}$ is dense in $W^{1,2}_p(\mathbb R^{d+1}_T)$ | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/DensityC012W12p.lean` · `ReactionDiffusionLib.Krylov.krylov_density_C012_W12p` | — | ours: VERBATIM ($r=1$, $k=0$); unnumbered, not counted |
| Lem 2.1.1 | 46 | $L_2$ estimate for $u_t+Lu-\lambda u=f$, $a=a(t)$, $u\in C_0^{1,k+2}$: derivatives of order $n\le k$ of $u_t$, $u_{xx}$, $\sqrt\lambda u_x$, $\lambda u$ bounded by those of $f$ | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_1_1.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_2_1_1` | — | ours: VERBATIM |
| Thm 2.1.6 | 50 | $(\partial_t+\Delta-\lambda)C_0^\infty(\mathbb R^{d+1})$ is dense in $L_p(\mathbb R^{d+1})$, $1\le p\lt\infty$ | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_1_6.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_2_1_6` | — | ours: VERBATIM ($\lambda\gt0$, the standing assumption of §2.1) |
| Lem 2.1.7 | 50 | parabolic maximum principle on $\mathbb R^{d+1}$: bounded-above $u$ with $u_t+\Delta u-\lambda u\ge0$ is $\le 0$; bounded solutions of the equation vanish | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_1_7.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_2_1_7` | — | ours: VERBATIM |
| Thm 2.2.6 | 52 | parabolic embedding: $L_2$ bounds on enough time and space derivatives give bounded continuous mixed derivatives | — | — | not formalized |
| Thm 2.2.8 | 54 | for $f\in L_2(\mathbb R^{d+1}_T)$, unique $u\in W^{1,2}_2(\mathbb R^{d+1}_T)$ with $u_t+\Delta u-\lambda u=f$, with the a priori estimate | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_2_8.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_2_2_8` | — | ours: VERBATIM |
| Lem 2.2.11 | 55 | (i) $\mathcal G_\lambda$ is bounded on $L_p(\mathbb R^{d+1}_T)$ with norm $\le\lambda^{-1}$; (ii) $u=\mathcal G_\lambda(\lambda u-Lu-u_t)$ for $u\in W^{1,2}_p$; (iii) for $f\in W^{0,k}_2$, $\mathcal G^0_\lambda f\in W^{1,k+2}_2$ and solves the equation | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_2_11i.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_2_2_11_i` (part (i));<br>**proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_2_11ii.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_2_2_11_ii` (part (ii)) | — | ours: VERBATIM for (i) and (ii) (both proved); (iii) not formalized |
| Thm 2.2.12 | 56 | for $a=a(t)$ and $f\in W^{0,k}_2$: unique solution $u\in W^{1,k+2}_2(\mathbb R^{d+1}_T)$ of $u_t+Lu-\lambda u=f$, and the estimate (10) for all $\lambda\ge0$ | **proved** · `ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_2_12.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_2_2_12` | — | ours: VERBATIM |
| Thm 2.3.1 | 57 | continuous coefficients: $W^{1,2}_2$ estimate and unique solvability of $Lu+u_t-\lambda u=f$ for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 2.3.2 | 57 | coefficients in $C^k$ in $x$: higher-order a priori estimate in $W^{1,k+2}_2$ | — | — | not formalized |
| Cor 2.3.3 | 58 | regularity: $f\in W^{0,k}_2$ implies $u\in W^{1,k+2}_2$, with estimate | — | — | not formalized |
| Cor 2.3.4 | 58 | if all derivatives of $Lu+u_t$ up to parabolic order $2k$ are in $L_2$, so are those of $u$ | — | — | not formalized |
| Cor 2.4.1 | 61 | interior regularity in a cylinder $Q_r$ for smooth coefficients | — | — | not formalized |
| Cor 2.4.3 | 61 | interior smoothness: smooth coefficients and smooth $Lu+u_t$ in $Q_r$ give smooth $u$ in $Q_r$ | — | — | not formalized |
| Lem 2.4.4 | 62 | interior (Caccioppoli-type) $W^{1,2}_2$ estimate on $Q_r\subset Q_R$ | — | — | not formalized |
| Thm 2.4.7 | 64 | higher-order interior estimates on $Q_r\subset Q_R$ | — | — | not formalized |
| Thm 2.4.9 | 66 | interior embedding: if $2(k-m)\gt d$, derivatives of order $\le m$ of $u$ are continuous in $Q_r$ and bounded by local norms | — | — | not formalized |
| Thm 2.5.2 | 68 | time-reversed Theorem 2.3.1: estimate and unique solvability of $Lu-u_t-\lambda u=f$ on $(-\infty,T)\times\mathbb R^d$, $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 2.5.3 | 68 | Cauchy problem: for $f\in L_2$ and initial data $v$, unique $u\in W^{1,2}_2(\Omega)$ with $u-v$ vanishing at the initial time | — | — | not formalized as printed; its oblique/Robin analogue on $(0,T)\times\Omega$ for $1\lt p\lt\infty$ is `parabolic_obliqueRobin_ivp` (zero initial value: `parabolic_obliqueRobin_ivp_zeroInitial`), own statements |

## Chapter 3. Some tools from real analysis

Count (13 counted results): ours proved 12 / ours in progress 0 / ours internal 1 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 0.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Def 3.1.1 | 73 | filtration of partitions | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/IsFiltrationOfPartitions.lean` · `ReactionDiffusionLib.Krylov.IsFiltrationOfPartitions` | — | ours: definition |
| Def 3.1.4 | 75 | stopping times and the averages $f\vert_n$, $f\vert_\tau$ | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/IsStoppingTime.lean` · `ReactionDiffusionLib.Krylov.IsStoppingTime`; `condAvg`, `stopAvg` in `ReactionDiffusionLib/Krylov/Ch03_Filtrations/` | — | ours: definitions |
| Def 3.2.13 | 83 | dyadic BMO and its seminorm | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/MemDyadicBMO.lean` · `ReactionDiffusionLib.Krylov.MemDyadicBMO`; `ReactionDiffusionLib.Krylov.dyadicBMOSeminorm` | — | ours: definitions |
| §3.2–3.3 | 78 | unnumbered: maximal and sharp functions (dyadic $\mathcal M$, $f^\#$, $f^\#_p$; over balls and cylinders) | **sealed definitions** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/` · `dyadicMaximal`, `dyadicSharp`, `dyadicSharpP`, `ballMaximal`, `ballSharp`, `cylMaximal`, `cylSharp` | — | ours: definitions |
| Ex. 3.1.2 | 74 | the dyadic cubes form a filtration of partitions of $\mathbb R^d$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Example3_1_2.lean` · `ReactionDiffusionLib.Krylov.krylov_example_3_1_2` | — | ours: VERBATIM (claim of the example) |
| Ex. 3.1.3 | 74 | the parabolic dyadic cubes form a filtration of partitions of $\mathbb R^{d+1}$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Example3_1_3.lean` · `ReactionDiffusionLib.Krylov.krylov_example_3_1_3` | — | ours: VERBATIM (claim of the example) |
| Lem 3.1.6 | 75 | stopping-time identities for averages along a filtration of partitions, and the first-exit time of $g\vert_n$ above $\lambda$ is a stopping time with property (4) | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Lemma3_1_6.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_3_1_6` | — | ours: VERBATIM |
| Cor 3.2.1 | 78 | maximal inequality: $\lambda$ times the measure of $\{\mathcal Mg\gt\lambda\}$ is at most the integral of $g$ over that set | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_2_1.lean` · `ReactionDiffusionLib.Krylov.krylov_cor_3_2_1` | Mathlib · `MeasureTheory.maximal_ineq` · `Mathlib/Probability/Martingale/OptionalStopping.lean`<br>TauCeti · `TauCeti.mul_volume_lt_dyadicMaximalFunction_le` · `TauCeti/MeasureTheory/Integral/DyadicMaximalFunction.lean` | ours: VERBATIM. Mathlib: DIFFERENT (Doob, finite measure and finite horizon); TauCeti: DIFFERENT (dyadic cubes of $\mathbb R^n$, integral over the whole space) |
| Cor 3.2.3 | 78 | $L_p$ bound of the dyadic maximal function with constant $q=p/(p-1)$, for nonnegative $g\in L_1$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_2_3.lean` · `ReactionDiffusionLib.Krylov.krylov_cor_3_2_3` | — | ours: VERBATIM |
| Thm 3.2.4 | 79 | Doob-type inequality $\Vert\mathcal Mg\Vert_p\le q\Vert g\Vert_p$, $1\lt p\lt\infty$, for filtrations of partitions | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_2_4.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_3_2_4` | TauCeti · `MeasureTheory.Submartingale.eLpNorm_partialSups_le` · `TauCeti/Probability/Martingale/MaximalInequality/Lp.lean` | ours: VERBATIM. TauCeti: DIFFERENT (Doob $L^p$ for submartingales, $1\lt p\lt\infty$, constant $p/(p-1)$, finite measure) |
| Exerc. 3.2.7 | 80 | Exercise*: Lebesgue differentiation along a filtration ($f\vert_n\to f$ a.e.), hence $\lvert f\rvert\le\mathcal Mf$ a.e. | internal (not an anchor) · `ReactionDiffusionLib/Krylov/Internal/Ch03/Differentiation.lean` · `ReactionDiffusionLib.Krylov.IsFiltrationOfPartitionsR.ex_3_2_7`; complex form `ReactionDiffusionLib.Krylov.IsFiltrationOfPartitionsR.ex_3_2_7_complex` in `ReactionDiffusionLib/Krylov/Internal/Ch03/ComplexMaximal.lean` | — | ours: VERBATIM (internal) |
| Lem 3.2.9 | 80 | good-$\lambda$ type estimate: measure of $\{\lvert f\rvert\ge c\}$ bounded by $4/c$ times the integral of $f^\#$ over $\{\mathcal Mf\gt\alpha c\}$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Lemma3_2_9.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_3_2_9` | — | ours: VERBATIM |
| Thm 3.2.10 | 81 | Fefferman–Stein for filtrations: $\Vert f\Vert_p\le N\Vert f^\#\Vert_p$ with $N=(2q)^pN_0^{p-1}$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_2_10.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_3_2_10` | TauCeti · `TauCeti.eLpNorm_le_eLpNorm_sharpMaximalFunction` · `TauCeti/MeasureTheory/Integral/SharpMaximalFunction.lean` | ours: VERBATIM. TauCeti: DIFFERENT (sharp function over balls of the sup distance on $\mathbb R^n$, not over a filtration) |
| Rem 3.2.12 | 82 | Remark, claim (4): $\Vert f^\#_p\Vert_q\le N\Vert f^\#\Vert_q$ for $1\lt p\lt q\lt\infty$, $N=N(p,q,N_0)$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Remark3_2_12.lean` · `ReactionDiffusionLib.Krylov.krylov_remark_3_2_12` | — | ours: VERBATIM (claim (4) of the remark) |
| Thm 3.3.1 | 87 | parabolic dyadic sharp function $\le N\cdot$ cylinder sharp function; hence $\Vert g\Vert_p\le N\Vert g^\sharp\Vert_p$ in $\mathbb R^{d+1}$ and $\Vert f\Vert_p\le N\Vert f^\sharp\Vert_p$ in $\mathbb R^d$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_3_1.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_3_3_1` | TauCeti · `TauCeti.exists_eLpNorm_le_mul_eLpNorm_sharpMaximalFunction` · `TauCeti/MeasureTheory/Integral/SharpMaximalFunction.lean` | ours: VERBATIM. TauCeti: SPECIAL (elliptic $L_p$ part only, for integrable $f$; no pointwise comparison, no parabolic cylinders) |
| Thm 3.3.2 | 88 | Hardy–Littlewood: the maximal functions over cylinders ($\mathbb R^{d+1}$) and balls ($\mathbb R^d$) are bounded on $L_p$, $1\lt p\lt\infty$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_3_2.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_3_3_2` | TauCeti · `TauCeti.eLpNorm_maximalFunction_le` with `TauCeti.uncenteredMaximalFunction_le_two_pow_mul_maximalFunction` · `TauCeti/MeasureTheory/Integral/MaximalFunction.lean`, `TauCeti/MeasureTheory/Integral/UncenteredMaximalFunction.lean` | ours: VERBATIM. TauCeti: SPECIAL (elliptic part only; the uncentred ball maximal function via the comparison lemma) |
| Cor 3.3.3 | 90 | comparison of sharp functions in $L_p$: the ball/cylinder sharp function is bounded by the dyadic one, $\mathbb R^{d+1}$ and $\mathbb R^d$ | **proved** · `ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_3_3.lean` · `ReactionDiffusionLib.Krylov.krylov_cor_3_3_3` | — | ours: VERBATIM |

## Chapter 4. Basic $\mathcal L_p$ estimates for parabolic and elliptic equations

Count (12 counted results): ours proved 4 / ours in progress 0 / ours internal 3 / elsewhere VERBATIM 1 / SPECIAL 0 / DIFFERENT 0 / not formalized 4.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| p. 93 | 93 | unnumbered: the operator $L=a^{ij}(t)D_{ij}$ of Chapter 4 and its coefficient class | **sealed definition** · `ReactionDiffusionLib/Krylov/Ch04_Parabolic/IsCh4Coeff.lean` · `ReactionDiffusionLib.Krylov.IsCh4Coeff`; `modelOp`, `constOp`, `hessNorm` in `ReactionDiffusionLib/Krylov/Ch04_Parabolic/` | — | ours: definitions |
| Lem 4.1.1 | 94 | pointwise bound for $u\in C_0^\infty(\mathbb R^d)$: sharp function of $u_{xx}$ squared by the maximal function of $(\Delta u)^2$ | — | — | not formalized |
| Thm 4.1.2 | 97 | Calderón–Zygmund estimate $\Vert u_{xx}\Vert_p\le N(p,d)\Vert\Delta u\Vert_p$ for $u\in C_0^\infty$, $d\ge3$, $p\ge2$ | — | TauCeti · `TauCeti.exists_eLpNorm_iteratedFDeriv_two_le_eLpNorm_laplacian` · `TauCeti/Analysis/PDE/Regularity/Hessian/Lp.lean` | VERBATIM: any dimension, $1\lt p\lt\infty$, Schwartz $u$ with values in a complex Hilbert space; operator norm of $D^2u$ (Krylov: any fixed norm) |
| Lem 4.2.1 | 98 | Poincaré-type estimate on $Q_r$ for $u_t+Lu=\mathrm{div}f+g$ | — | — | not formalized |
| Lem 4.2.2 | 99 | Poincaré-type bounds on cylinders: oscillation of $u_x$, and of $u$ minus an affine function of $x$, by $u_{xx}$ and $u_t$ | internal (not an anchor) · `ReactionDiffusionLib/ParabolicSobolev/Internal/GradBox.lean` · `ReactionDiffusionLib.ParabolicSobolev.lintegral_lintegral_pbox_grad_le` | — | ours: DIFFERENT (internal variant of (3): $p=1$, double-oscillation form on boxes) |
| Lem 4.2.3 | 100 | embedding-type estimate on $Q_\rho$ of $u$ minus its first-order Taylor polynomial | — | — | not formalized |
| Lem 4.2.5 | 102 | interior bound for caloric $u$: at points of $Q_1$, squared $D^mu_{xx}$ and $D^mu_t$ bounded by the $L_2(Q_2)$ norm of $u_{xx}$ | **proved** · `ReactionDiffusionLib/Krylov/Ch04_Parabolic/Lemma4_2_5.lean` · `ReactionDiffusionLib.Krylov.krylov_lemma_4_2_5` | — | ours: VERBATIM |
| Thm 4.2.6 | 103 | mean oscillation of $u_{xx}$ on $Q_r$ at most $N\nu^{-2}$ times the mean of the square of $u_{xx}$ on $Q_{\nu r}$, for $Lu+u_t=0$ in $Q_{\nu r}$ | **proved** · `ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_2_6.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_4_2_6` | — | ours: VERBATIM |
| Thm 4.3.1 | 104 | mean oscillation estimate of $u_{xx}$ on $Q_r$ by $Lu+u_t$ and $u_{xx}$ on $Q_{\nu r}$, $\nu\ge4$, $u\in W^{1,2}_{2,loc}$ | internal (not an anchor) · `ReactionDiffusionLib/Krylov/Internal/Ch04/Thm4_3_1.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_4_3_1` | — | ours: VERBATIM (internal) |
| Thm 4.3.7 | 107 | $p\ge2$: $\Vert u_{xx}\Vert_p+\Vert u_t\Vert_p\le N\Vert Lu+u_t\Vert_p$ on $W^{1,2}_p(\mathbb R^{d+1})$, and the elliptic analogue | internal (not an anchor) · `ReactionDiffusionLib/Krylov/Internal/Ch04b/SharpLp.lean` · `ReactionDiffusionLib.Krylov.Ch04b.hess_lp_le_test` | — | ours: SPECIAL (internal; (i): $u_{xx}$ part only, $u\in C_0^\infty$, $p\gt2$; (ii) not covered) |
| Thm 4.3.8 | 109 | for $1\lt p\lt\infty$, $a=a(t)$: unique solvability in $W^{1,2}_p(\mathbb R^{d+1}_T)$ of $Lu+u_t-\lambda u=f$ with estimate (7); elliptic constant-coefficient case in $W^2_p$ | **proved** · `ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_3_8.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_4_3_8` | — | ours: VERBATIM |
| Thm 4.3.12 | 111 | integrability improvement: $u\in W^{1,2}_p$ with $Lu+u_t-\lambda u\in L_q$ lies in $W^{1,2}_q$; elliptic analogue | **proved** · `ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_3_12.lean` · `ReactionDiffusionLib.Krylov.krylov_thm_4_3_12` | — | ours: VERBATIM |
| Thm 4.4.2 | 114 | $\Delta u-\lambda u=D_if^i+g$ has a unique solution in $W^1_p$, with an estimate of $u_x$ and $\sqrt\lambda u$ | — | — | not formalized |

## Chapter 5. Parabolic and elliptic equations in $W^{1,2}_p$ and $W^2_p$

Count (9 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 9.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Thm 5.1.1 | 118 | coefficients depending on $t$ only: solvability in $W^{1,k+2}_p(\mathbb R^{d+1}_T)$ with estimate; elliptic constant-coefficient case | — | — | not formalized |
| Thm 5.2.1 | 120 | continuous coefficients: $W^{1,2}_p$ estimate and unique solvability of the parabolic equation for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 5.2.2 | 121 | coefficients in $C^k$: higher-order $W^{1,k+2}_p$ estimates and solvability | — | — | not formalized |
| Cor 5.2.4 | 121 | regularity: $u\in W^{1,2}_p$ with $f\in W^{0,k}_p$ lies in $W^{1,k+2}_p$ (parabolic and elliptic) | — | — | not formalized |
| Thm 5.2.5 | 122 | interior $W^{1,2}_p$ estimate on $Q_r\subset Q_R$ | — | — | not formalized |
| Thm 5.2.7 | 122 | embedding: $p(k-m)\gt d$ implies $W^k_p(B_R)\subset C^m(\bar B_R)$ with norm bound | — | — | not formalized |
| Thm 5.2.8 | 122 | interior smoothness of solutions when $p(k-m)\gt d$ | — | — | not formalized |
| Cor 5.2.9 | 123 | smooth coefficients and smooth right-hand side in $Q_r$ give smooth $u$ in $Q_r$ | — | — | not formalized |
| Thm 5.2.10 | 123 | Cauchy problem in $W^{1,2}_p$: unique solution with given initial data | — | — | not formalized |

## Chapter 6. Equations with VMO coefficients

Count (12 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 12.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Thm 6.1.1 | 126 | $L_q$ version of Theorem 4.2.6: oscillation of $u_{xx}$ for caloric $u$ | — | — | not formalized |
| Thm 6.1.2 | 126 | $L_q$ mean oscillation estimate of $u_{xx}$ by $Lu+u_t$ and $u_{xx}$ ($a=a(t)$) | — | — | not formalized |
| Cor 6.1.4 | 128 | the same estimate for $u\in W^{1,2}_q$ (global form) | — | — | not formalized |
| Lem 6.2.2 | 131 | oscillation estimate of $u_{xx}$ for $u$ supported in $Q_R$, with VMO-type coefficient oscillation | — | — | not formalized |
| Thm 6.2.4 | 132 | pointwise bound of the sharp function of $u_{xx}$ by maximal functions, coefficients with small mean oscillation | — | — | not formalized |
| Cor 6.2.5 | 133 | optimized form of Theorem 6.2.4 | — | — | not formalized |
| Lem 6.3.6 | 135 | a priori $W^{1,2}_p$ estimate for VMO coefficients modulo lower-order terms | — | — | not formalized |
| Lem 6.3.8 | 137 | a priori estimate $\lambda\Vert u\Vert_p+\Vert u\Vert_{W^{1,2}_p}\le N\Vert Lu+u_t-\lambda u\Vert_p$ for $\lambda\ge\lambda_0$, VMO coefficients | — | — | not formalized |
| Thm 6.4.1 | 139 | VMO coefficients: estimate and unique solvability in $W^{1,2}_p$ (parabolic) and $W^2_p$ (elliptic) for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 6.4.2 | 141 | interior $W^{1,2}_p$ estimate, VMO coefficients | — | — | not formalized |
| Cor 6.4.3 | 141 | reverse-Hölder-type interior bound for $u_{xx}$ of caloric $u$ | — | — | not formalized |
| Thm 6.4.4 | 143 | Cauchy problem with VMO coefficients: unique solvability in $W^{1,2}_p$ | — | — | not formalized |

## Chapter 7. Parabolic equations with VMO coefficients in spaces with mixed norms

Count (7 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 7.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Lem 7.1.1 | 146 | mixed-norm sharp-function estimate of $u_{xx}$ ($b=c=0$) | — | — | not formalized |
| Cor 7.1.2 | 148 | consequence of Lemma 7.1.1 for $\nu r\lt 1$ | — | — | not formalized |
| Lem 7.1.3 | 148 | estimate for $u$ vanishing outside a time interval | — | — | not formalized |
| Lem 7.2.1 | 150 | a priori estimate in mixed norms $L_p(L_q)$ modulo lower-order terms | — | — | not formalized |
| Lem 7.2.3 | 151 | a priori estimate in $L_p(L_q)$ for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Thm 7.2.8 | 154 | estimate and unique solvability in $W^{1,2}_{p,q}$ (mixed norms) | — | — | not formalized |
| Thm 7.2.9 | 155 | Cauchy problem in mixed-norm spaces | — | — | not formalized |

## Chapter 8. Second-order elliptic equations in $W^2_p(\Omega)$

Count (17 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 17.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Thm 8.0.1 | 158 | main theorem: $W^2_p$ estimate and solvability of the Dirichlet problem in $C^{1,1}$-type domains for $\lambda$ large | — | — | not formalized |
| Thm 8.1.2 | 158 | the spaces $\mathring W^k_p(\Omega)$ are Banach, closed in $W^k_p(\Omega)$ | — | — | not formalized |
| Cor 8.1.3 | 159 | weak sequential compactness in $\mathring W^k_p(\Omega)$ | — | — | not formalized |
| Lem 8.2.1 | 160 | odd reflection characterizes $\mathring W^k_p$ of the half-space, $k=1,2$, with norm equivalence | — | — | not formalized |
| Cor 8.2.2 | 162 | approximation in $\mathring W^k_p$ of the half-space by smooth functions vanishing on the boundary | — | — | not formalized |
| Thm 8.2.7 | 162 | constant coefficients in the half-space: unique solvability of the Dirichlet problem in $W^2_p\cap\mathring W^1_p$ | — | — | not formalized |
| Thm 8.2.8 | 163 | half-space, divergence right-hand side: solvability in $\mathring W^1_p$ | — | — | not formalized |
| Thm 8.2.10 | 165 | half-space, variable coefficients: estimate and solvability for $\lambda\ge\lambda_0$ | — | — | not formalized |
| Lem 8.3.4 | 167 | flattening the boundary preserves $W^k_p$ with norm equivalence | — | — | not formalized |
| Lem 8.3.6 | 167 | bounds on the transformed coefficients after flattening | — | — | not formalized |
| Thm 8.3.7 | 169 | local representation of solutions near the boundary and local estimate | — | — | not formalized |
| Lem 8.4.1 | 172 | representation of solutions via the regularizer | — | — | not formalized |
| Thm 8.4.3 | 173 | boundedness of the regularizer in $W^k_p$ | — | — | not formalized |
| Lem 8.5.1 | 174 | a $\mathring W^1_p$ solution of the regularizer equation (8.4.2) lies in $\mathring W^2_p$ and, for $\lambda\ge\lambda_1$, solves $\lambda u-Lu=f$ | — | — | not formalized |
| Lem 8.5.2 | 176 | existence for the Dirichlet problem, $\lambda$ large | — | — | not formalized |
| Thm 8.5.3 | 177 | unique solvability of the Dirichlet problem $\lambda u-Lu=f$, $u-g\in\mathring W^1_p$, in bounded $C^{1,1}$ domains, $\lambda$ large | — | — | not formalized |
| Thm 8.5.6 | 177 | global $W^2_p$ estimate for all $\lambda\ge0$ modulo $\Vert u\Vert_p$ | — | — | not formalized |

## Chapter 9. Second-order elliptic equations in $W^k_p(\Omega)$

Count (13 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 13.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Thm 9.1.1 | 182 | finite-difference characterization of $W^k_p$ on $\mathbb R^d$ and the half-space | — | — | not formalized |
| Cor 9.1.2 | 183 | tangential derivatives of $u\in W^k_p$ of the half-space lie in $W^{k-1}_p$ | — | — | not formalized |
| Cor 9.1.3 | 184 | mollification error bounded by $\varepsilon$ times the gradient in $L_p$ | — | — | not formalized |
| Thm 9.1.10 | 185 | half-space Dirichlet problem for $\lambda-\Delta$: higher regularity in $W^{k+2}_p$ | — | — | not formalized |
| Thm 9.2.1 | 187 | half-space, $C^k$ coefficients: higher-order a priori estimates | — | — | not formalized |
| Cor 9.2.2 | 189 | half-space regularity: $u\in W^{k+2}_p$ when data are regular | — | — | not formalized |
| Thm 9.2.3 | 189 | bounded $C^{k+2}$ domains: higher-order a priori estimates | — | — | not formalized |
| Cor 9.2.4 | 190 | bounded $C^{k+2}$ domains: unique solvability in $W^{k+2}_p$, $\lambda$ large | — | — | not formalized |
| Lem 9.3.1 | 191 | lift of Neumann-type boundary data in the half-space with estimate | — | — | not formalized; related: a parabolic lift is used internally in `ReactionDiffusionLib/ParabolicOblique` (not Krylov's statement) |
| Thm 9.3.2 | 191 | Neumann problem for $\Delta-\lambda$ in the half-space: unique solvability in $W^2_p$ | — | — | not formalized |
| Lem 9.3.4 | 192 | a priori estimate for the oblique derivative problem in the half-space | — | — | not formalized; related: a parabolic analogue of the proof is used internally in `ReactionDiffusionLib/ParabolicOblique` (not Krylov's statement) |
| Thm 9.3.5 | 194 | oblique derivative problem in the half-space: unique solvability in $W^2_p$ | — | — | not formalized |
| Thm 9.4.1 | 196 | local regularity near the boundary in $C^{k+2}$ domains | — | — | not formalized |

## Chapter 10. Sobolev embedding theorems for $W^k_p(\Omega)$

Count (9 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 3 / DIFFERENT 2 / not formalized 4.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Lem 10.1.2 | 203 | Campanato-type lemma on convex domains: oscillation bounds on balls give Hölder continuity | — | TauCeti · `TauCeti.MeasureTheory.exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top` · `TauCeti/MeasureTheory/Function/Campanato.lean` | DIFFERENT: Campanato characterization of Hölder continuity (iff, measure-density domains), not the ball-oscillation lemma as stated |
| Exerc. 10.1.14 | 209 | Exercise: mixed-norm parabolic embedding: $u\in W^{1,2}_{p,q}$ with $\alpha=1-d/q-2/p\in(0,1]$ has Hölder $u_x$ | own formulation (proved, not Krylov's statement) · `ReactionDiffusionLib/ParabolicEmbedding/SobolevEmbeddingWholeSpace.lean` · `ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_wholeSpace` | — | own formulation (whole space, $p=q\gt d+2$, parabolic Hölder norms of another reference); not counted |
| Thm 10.2.1 | 210 | Morrey's theorem: Morrey growth of $u_x$ on balls implies Hölder continuity on convex domains | — | TauCeti · Morrey's inequality for $C^1$ functions with $Du\in L^p$, $p\gt n$ · `TauCeti/Analysis/Sobolev/Morrey/Basic.lean` | DIFFERENT (Lᵖ hypothesis instead of the Morrey growth condition; UNVERIFIED declaration name) |
| Thm 10.2.5 | 213 | Poincaré inequality on bounded convex domains with explicit constant | — | — | not formalized |
| Thm 10.3.2 | 215 | Gagliardo–Nirenberg: $\Vert u\Vert_{d/(d-1)}$ bounded by the product of the $L_1$ norms of the partial derivatives, $\Omega=\mathbb R^d$ or half-space | — | Mathlib · `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one` · `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`<br>TauCeti · `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_one_of_integrable` · `TauCeti/Analysis/FunctionalSpaces/SobolevInequality.lean`<br>TauCeti · `TauCeti.W1p.norm_sobolevEmbeddingTopL_le` · `TauCeti/Analysis/Sobolev/W1p/SobolevEmbedding.lean` | SPECIAL: whole space, $C^1$ functions (compactly supported, resp. integrable), $d\ge2$, unspecified constant times $\Vert Du\Vert_1$; TauCeti `W1p.norm_sobolevEmbeddingTopL_le`: SPECIAL ($\mathbb R^d$ only, $d\ge2$, $\Vert\nabla u\Vert_1$ in place of the product form) |
| Lem 10.4.1 | 216 | Gagliardo–Nirenberg–Sobolev for seminorms on $\mathbb R^d$ or the half-space: $k-d/p=m-d/q$ gives $[u]_{W^m_q}\le N[u]_{W^k_p}$ | — | Mathlib · `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` · `Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean` | SPECIAL: $k=1$, $m=0$, compactly supported $C^1$ functions on $\mathbb R^d$ |
| Thm 10.4.4 | 218 | Sobolev embedding $W^k_p\subset W^m_q$ on $\mathbb R^d$, half-space, or $C^k$ domains | — | — | not formalized |
| Cor 10.4.5 | 219 | $pk\gt d$: $W^k_p\subset L_q$ for all $q\ge p$ | — | — | not formalized |
| Thm 10.4.10 | 220 | $k-d/p\gt0$ not an integer: $W^k_p\subset C^{k-d/p}$ | — | — | not formalized |
| Thm 10.5.1 | 223 | Kondrashov: bounded sets of $W^k_p(\Omega)$, $\Omega\in C^k$ bounded, are precompact in $W^m_q$ below the critical exponent | — | TauCeti · `TauCeti.Wkp.isCompactOperator_lowerOrderL_of_isLipschitzDomainWith` · `TauCeti/Analysis/Sobolev/LipschitzDomain/Wkp/RellichKondrachov.lean` | SPECIAL: $q=p$, $m=k-1$ (bounded Lipschitz domains); UNVERIFIED (signature not read in full) |

## Chapter 11. Second-order elliptic equations $Lu-\lambda u=f$ with $\lambda$ small

Count (22 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 0 / SPECIAL 0 / DIFFERENT 0 / not formalized 22.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Lem 11.1.1 | 232 | maximum principle for $L$ with $L1\le0$ on bounded domains, classical subsolutions | — | — | not formalized |
| Lem 11.1.2 | 232 | barrier function $\cosh(\mu R)-\cosh(\mu x_1)$ for $c\le 0$ | — | — | not formalized |
| Thm 11.1.3 | 233 | weak maximum principle: bounded domain, $c\le0$, $u\in C^2_{loc}\cap C(\bar\Omega)$, $Lu\ge0$ imply $u\le\max_{\partial\Omega}u^+$ | — | — | not formalized |
| Cor 11.1.4 | 234 | comparison of $u$ and $v$ with zero boundary values | — | — | not formalized |
| Thm 11.2.1 | 236 | smooth coefficients, $\lambda$ large: properties of the resolvent of the Dirichlet problem ($C^{1+\alpha}$, $L_p$ bounds) | — | — | not formalized |
| Thm 11.2.3 | 237 | local $L_q$–$L_p$ estimate near the boundary for the resolvent | — | — | not formalized |
| Lem 11.3.1 | 241 | $W^2_p$ estimate for $\lambda\ge\nu\gt0$ in $C^2$ domains, $L1\le0$ | — | — | not formalized |
| Thm 11.3.2 | 242 | Dirichlet problem in $C^2$ domains: unique solvability for every $\lambda\gt0$ | — | — | not formalized |
| Thm 11.3.3 | 243 | maximum principle in $W^2_p$: $L_p$ bound of $u^+$ by $(\lambda u-Lu)^+$ | — | — | not formalized |
| Lem 11.5.1 | 246 | decay estimate in a ball for subsolutions with $L1\le-1$ | — | — | not formalized |
| Lem 11.5.3 | 247 | exponential decay in exterior domains | — | — | not formalized |
| Cor 11.5.4 | 248 | comparison principle in $\mathbb R^d$ for $c\le-\delta$ | — | — | not formalized |
| Lem 11.6.1 | 249 | estimate for smooth bounded solutions with compactly supported right-hand side | — | — | not formalized |
| Thm 11.6.2 | 251 | $L1\le-\delta$: unique solvability of $Lu=f$ in $W^2_p(\mathbb R^d)$ with estimate | — | — | not formalized |
| Cor 11.6.3 | 253 | estimate of $u^\pm$ by $(\lambda u-Lu)^\pm$ in $L_p$ | — | — | not formalized |
| Cor 11.6.4 | 254 | maximum principle in $W^2_p(\mathbb R^d)$ for $L1\le-\delta$ | — | — | not formalized |
| Thm 11.7.2 | 256 | traces on hyperplanes of the half-space: bounded trace operators with Hölder dependence on the level | — | — | not formalized |
| Cor 11.7.5 | 258 | integration by parts for traces in the half-space | — | — | not formalized |
| Thm 11.7.6 | 259 | approximation preserving boundary inequalities in the half-space | — | — | not formalized |
| Thm 11.7.7 | 260 | trace operator on $C^1$ domains; boundary inequalities | — | — | not formalized |
| Thm 11.8.1 | 262 | maximum principle in $W^2_p(\Omega)$, $C^2$ domain, with nonpositive trace | — | — | not formalized |
| Cor 11.8.2 | 262 | monotonicity of solutions with respect to the domain | — | — | not formalized |

## Chapter 12. Fourier transform and elliptic operators

Count (25 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 2 / SPECIAL 1 / DIFFERENT 1 / not formalized 21.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Lem 12.1.3 | 269 | the Fourier transform and its inverse map $\mathcal S$ onto $\mathcal S$ continuously | — | Mathlib · `FourierTransform.fourierCLE` (instance for Schwartz space: `SchwartzMap.instFourierPair`) · `Mathlib/Analysis/Fourier/Notation.lean`, `Mathlib/Analysis/Distribution/SchwartzSpace/Fourier.lean` | DIFFERENT normalization of the Fourier transform ($e^{-2\pi i x\cdot\xi}$); same assertion otherwise |
| Lem 12.2.3 | 270 | for a constant-coefficient operator, $L$ maps $\mathcal S$ to $\mathcal S$ and acts on the Fourier side by its symbol | — | Mathlib · `SchwartzMap.laplacian_eq_fourierMultiplierCLM` · `Mathlib/Analysis/Distribution/FourierMultiplier.lean` | SPECIAL: Laplacian only (Mathlib's $2\pi$ normalization) |
| Lem 12.2.8 | 271 | ellipticity constant: strongly elliptic symbols are bounded below by $\kappa(1+\lvert\xi\rvert^2)^{m/2}$ | — | — | not formalized |
| Lem 12.4.3 | 275 | bounds for positively homogeneous functions and their derivatives | — | — | not formalized |
| Lem 12.4.4 | 275 | inverses and products of symbols are symbols | — | — | not formalized |
| Lem 12.4.17 | 279 | strongly elliptic pseudo-differential operators are bijections of $\mathcal S$ | — | — | not formalized |
| Thm 12.4.18 | 280 | composition of pseudo-differential operators multiplies symbols (and they commute) | — | — | not formalized |
| Lem 12.4.19 | 280 | adjoint relation $(Lg,\phi)=(g,L^*\phi)$ on $\mathcal S$ | — | — | not formalized |
| Lem 12.5.7 | 283 | order $\mu\gt0$: $\varphi(n\,\cdot)G\to0$ in distributions (no mass at the origin) | — | — | not formalized |
| Lem 12.6.1 | 285 | (i) order $\mu\gt d$: the Green's function $G$ is bounded, with formulas for $\lvert x\rvert^{2r}G$; (ii) general $\mu$: $G=(1-\Delta)^kG'$ with $G'$ the Green's function of $(1-\Delta)^kL$ | — | — | not formalized |
| Lem 12.6.2 | 286 | distributional identity for $x^\beta D^\alpha G$ | — | — | not formalized |
| Cor 12.6.3 | 287 | radial symbols give radial Green's functions | — | — | not formalized |
| Thm 12.7.1 | 288 | away from the origin the Green's function is smooth and decays faster than any power | — | — | not formalized |
| Cor 12.7.2 | 289 | for differential operators $LG=0$ classically off the origin | — | — | not formalized |
| Thm 12.7.4 | 289 | pointwise bounds of $D^\alpha G$ near the origin | — | — | not formalized |
| Cor 12.7.5 | 291 | $\mu\gt0$: the Green's function is integrable | — | — | not formalized |
| Cor 12.7.6 | 291 | representation $\int G L^*\phi=\phi(0)$ for $\phi\in\mathcal S$ | — | — | not formalized |
| Lem 12.8.1 | 293 | tail estimate of $\int_{\lvert y\rvert\gt\rho}$ by the maximal function | — | — | not formalized |
| Thm 12.8.2 | 294 | zeroth-order pseudo-differential operators are bounded on $L_p$, $p\ge2$ | — | TauCeti · `TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le` · `TauCeti/Analysis/Fourier/MihlinHormander.lean` | VERBATIM (Mihlin–Hörmander; finitely many symbol derivatives, $f\in L^2$; Mathlib's $2\pi$ normalization, which preserves the symbol class) |
| Thm 12.8.3 | 296 | zeroth-order pseudo-differential operators are bounded on $L_p$, $1\lt p\lt\infty$ | — | TauCeti · `TauCeti.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le` · `TauCeti/Analysis/Fourier/MihlinHormander.lean` | VERBATIM (as for Theorem 12.8.2) |
| Thm 12.9.3 | 298 | $L_p$ bounds for the operator with symbol $(1+\lvert\xi\rvert^2)^{1/2}$ and its inverse, relating $\Vert g\Vert_{W^1_p}$ and $\Vert\mathcal Kg\Vert_p$ | — | — | not formalized |
| Thm 12.9.12 | 301 | Bessel potential $(1-\Delta)^{-\gamma/2}$ is convolution with a positive integrable kernel, $\gamma\gt0$ | — | — | not formalized |
| Cor 12.9.13 | 302 | $L_p$ contractivity: $(1-\Delta)^{-\gamma/2}$ decreases norms relative to lower orders | — | — | not formalized |
| Lem 12.10.1 | 304 | Hölder-type modulus of the Bessel kernel | — | — | not formalized |
| Lem 12.10.2 | 305 | embedding: sup and Hölder bounds of $\phi$ by $\Vert(1-\Delta)^{\gamma/2}\phi\Vert_p$ when $0\lt\gamma-d/p\lt1$ | — | — | not formalized |

## Chapter 13. Elliptic operators and the spaces $H^\gamma_p$

Count (24 counted results): ours proved 0 / ours in progress 0 / ours internal 0 / elsewhere VERBATIM 1 / SPECIAL 2 / DIFFERENT 0 / not formalized 21.

| No. | p. | Statement (paraphrase) | ReactionDiffusionLib | PaperLib / Mathlib / TauCeti | Class / note |
|---|---|---|---|---|---|
| Lem 13.1.1 | 311 | duality $(Lg,\phi)=(g,L^*\phi)$ for distributions and constant-coefficient operators | — | — | not formalized |
| Thm 13.1.2 | 312 | pseudo-differential operators act on $L_{[1,\infty]}$ as distributions, injectively if strongly elliptic | — | — | not formalized |
| Thm 13.1.7 | 314 | the Green's function of a strongly elliptic operator lies in the space $\mathcal H$ and $LG=\delta_0$ | — | — | not formalized |
| Thm 13.2.1 | 315 | pseudo-differential operators map $\mathcal H$ into itself, determined by their symbols | — | — | not formalized |
| Thm 13.2.5 | 316 | $(1-\Delta)^{-\gamma/2}M$ bounded on $L_p$ for $M$ of order $\gamma$; consequences | — | — | not formalized |
| Thm 13.3.7 | 319 | $H^\gamma_p$ is a Banach space, $C_0^\infty$ is dense, $(1-\Delta)^{\nu/2}$ is an isometry $H^\gamma_p\to H^{\gamma-\nu}_p$ | — | — | not formalized |
| Cor 13.3.8 | 320 | unique solvability of $(1-\Delta)u=f$ in $H^{\gamma+2}_p$ for $f\in H^\gamma_p$ | — | — | not formalized |
| Cor 13.3.9 | 320 | monotone inclusion $H^\nu_p\subset H^\gamma_p$ for $\gamma\lt\nu$, norm-decreasing | — | TauCeti · `BesselPotentialSpace.inclusion` · `TauCeti/Analysis/Sobolev/BesselPotential/Inclusion.lean` | SPECIAL: continuous inclusion; norm $\le1$ only for $p=2$ (TauCeti's Bessel-potential space; UNVERIFIED equivalence with Krylov's construction) |
| Thm 13.3.10 | 321 | pseudo-differential operators of order $\mu$ map $H^\nu_p$ to $H^{\nu-\mu}_p$ | — | — | not formalized |
| Cor 13.3.11 | 321 | $u\in H^{\gamma+n}_p$ iff $D^\alpha u\in H^\gamma_p$ for $\lvert\alpha\rvert\le n$ | — | — | not formalized |
| Thm 13.3.12 | 322 | $H^n_p=W^n_p$ with equivalent norms, $n\ge1$ | — | TauCeti · `MeasureTheory.Lp.memSobolev_natCast_iff_exists_wkp_value_eq` · `TauCeti/Analysis/Sobolev/BesselPotential/Basic.lean` (norms: `TauCeti/Analysis/Sobolev/BesselPotential/NormEquivalence.lean`) | SPECIAL: real-valued functions, $1\lt p\lt\infty$, TauCeti's Bessel-potential space and weak $W^{k,p}$ (UNVERIFIED equivalence of frameworks) |
| Lem 13.4.1 | 328 | higher-order constant-coefficient operators: unique solvability and $W^m_p$ estimate | — | — | not formalized |
| Lem 13.4.3 | 329 | small-support estimate for higher-order operators with continuous coefficients | — | — | not formalized |
| Lem 13.4.4 | 329 | a priori estimate for $\lvert\lambda\rvert$ large, higher-order operators | — | — | not formalized |
| Thm 13.4.5 | 331 | unique solvability of $L_\lambda u+Bu=f$ in $W^m_p$ for $\lvert\lambda\rvert$ large | — | — | not formalized |
| Lem 13.6.1 | 335 | divergence-form equation, constant coefficients: unique solvability in $W^1_p$ | — | — | not formalized |
| Lem 13.6.2 | 336 | same with lower-order terms, $\lambda$ large | — | — | not formalized |
| Thm 13.6.3 | 337 | divergence-form equations with continuous coefficients: unique solvability in $W^1_p$, $\lambda$ large | — | — | not formalized |
| Thm 13.7.2 | 339 | nonzero Dirichlet data: extension from $H^{\gamma+\varepsilon-1/p}_p(\partial\Omega)$ to $W^\gamma_p(\Omega)$ | — | — | not formalized |
| Thm 13.8.1 | 342 | $p\gamma\gt d$, $\gamma-d/p$ not an integer: $H^\gamma_p\subset C^{\gamma-d/p}$ | — | — | not formalized |
| Lem 13.8.5 | 344 | Hardy–Littlewood–Sobolev-type lemma for the kernel $\lvert x\rvert^{-\nu}$ | — | — | not formalized |
| Thm 13.8.7 | 345 | Sobolev embedding $H^\gamma_p\subset H^\mu_q$ for $\mu\lt\gamma$, $\gamma-d/p=\mu-d/q$ | — | TauCeti · `TemperedDistribution.MemSobolev.of_add_of_inv_eq`, `BesselPotentialSpace.sobolevEmbedding` · `TauCeti/Analysis/Sobolev/BesselPotential/SobolevEmbedding.lean` | VERBATIM in TauCeti's Bessel-potential framework. Caveat: there $H^{s,p}$ is defined on $\mathcal S'$ with $(1-\Delta/4\pi^2)^{s/2}$, Krylov uses $(1-\Delta)^{\gamma/2}$; the spaces coincide for $1\lt p\lt\infty$ by the Mihlin multiplier theorem (12.8.3), a theorem, not an encoding |
| Thm 13.9.1 | 346 | convolution with $\zeta\in C_0^\infty$ on $\mathcal H$: smoothing and commutation with pseudo-differential operators | — | — | not formalized |
| Thm 13.9.2 | 349 | Sobolev mollifiers on $H^\gamma_p$: smoothness and norm bound | — | — | not formalized |

## Credits

- **Mathlib**: the Mathlib community, https://github.com/leanprover-community/mathlib4 (Apache-2.0), commit `fc4f59e5`.
- **TauCeti**: the TauCeti library, commit `d91980bd`.
- **PaperLib**: google-deepmind/formal-papers, https://github.com/google-deepmind/formal-papers, commit `73c76b4ba`.
- Classifications are ours and reflect the pinned versions; corrections are welcome.
