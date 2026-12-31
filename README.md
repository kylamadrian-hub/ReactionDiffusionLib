# ReactionDiffusionLib

[![CI](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/ci.yml/badge.svg)](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/ci.yml)
[![Kernel replay](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/kernel-replay.yml/badge.svg)](https://github.com/kylamadrian-hub/ReactionDiffusionLib/actions/workflows/kernel-replay.yml)

A Lean 4 library of proved results on reaction–diffusion equations and the linear elliptic and
parabolic theory behind them: classical foundations (comparison principles, heat-kernel and
Duhamel calculus, the Cauchy problem, maximum principles, regularity and compactness, ODE tools),
published results on travelling waves, forced waves, front tails and Liouville theorems, and
formalized chapters of two textbooks, Gilbarg–Trudinger and Krylov, together with the elliptic
and parabolic oblique/Robin problems and the parabolic Sobolev embedding, and the bound
`c⋆ < 2` on the minimal speed of Lotka–Volterra competition waves, the spreading theorems of
Girardin–Lam for two competitors invading open space, the uniqueness theorems of Calvez–Lam for a
constrained Hamilton–Jacobi equation, the spreading theorems of Liu–Liu–Lam for two and three
competitors with several fronts, and the proved parts of the Lam–Lou book on reaction–diffusion
equations (Chapters 1–3, parts of Chapters 4 and 5, Appendices B, C and E: maximum principles,
principal eigenvalues, competition systems, the logistic equation).
Everything here is proved in Lean from
Mathlib, PaperLib and Tau Ceti; nothing is assumed.

**Status:** 2,222 Lean files, 438,439 lines; no `sorry`, and every declaration
depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`.

**Overview pages:** [Lean formalizations](https://www.asc.ohio-state.edu/lam.184/lean.html) (all
projects) · [Elliptic and parabolic estimates](https://www.asc.ohio-state.edu/lam.184/gt.html)
(Gilbarg–Trudinger results and their parabolic counterparts, with one-page PDFs) ·
[The oblique derivative problem](https://www.asc.ohio-state.edu/lam.184/oblique.html) (results,
dependencies and PDFs).

**Contents:**
1. [Schauder theory and the oblique derivative problem](#1-schauder-theory-and-the-oblique-derivative-problem)
2. [Strong solutions: local maximum principle, Hölder and Harnack estimates](#2-strong-solutions-local-maximum-principle-hölder-and-harnack-estimates)
3. [Parabolic L<sub>p</sub> theory (Krylov, Chapters 1–4)](#3-parabolic-lp-theory-krylov-chapters-14)
4. [The parabolic oblique/Robin problem](#4-the-parabolic-obliquerobin-problem)
5. [Parabolic Sobolev embeddings](#5-parabolic-sobolev-embeddings)
6. [The minimal speed of Lotka–Volterra competition waves](#6-the-minimal-speed-of-lotkavolterra-competition-waves)
7. [Spreading of two competitors into open space (Girardin–Lam)](#7-spreading-of-two-competitors-into-open-space-girardinlam)
8. [Uniqueness for a constrained Hamilton–Jacobi equation (Calvez–Lam)](#8-uniqueness-for-a-constrained-hamiltonjacobi-equation-calvezlam)
9. [Spreading of two and three competitors with several fronts (Liu–Liu–Lam)](#9-spreading-of-two-and-three-competitors-with-several-fronts-liuliulam)
10. [The Lam–Lou book: maximum principles, principal eigenvalues and the logistic equation](#10-the-lamlou-book-maximum-principles-principal-eigenvalues-and-the-logistic-equation)

## How to read the main results

The sections below list the main theorems of the textbook and PDE-theory folders by topic: the
statement, the book reference (printed page of the edition cited in [Citation](#citation)), the
Lean name, a link **[Lean]** to the Lean statement (its docstring quotes the printed statement,
if any, and lists every encoding choice) and, where available, a link **[PDF]** to a one-page typeset version.

Conventions: a constant $C = C(n, \alpha, \dots)$ is chosen before the data and depends only on
the listed quantities; where a norm is a sum of parts, the Lean statement bounds each part
(equivalent up to a numerical factor in $C$). Dimension $n \ge 1$ throughout, and domains need
not be connected unless stated. Krylov's functions are complex-valued (the real case is a
special case). The differences from the printed statements are listed in
[Errata and deviations](#errata-and-deviations).

## 1. Schauder theory and the oblique derivative problem

Folders `GilbargTrudinger/Ch06_Schauder/` (Gilbarg–Trudinger §6.7, "Other boundary conditions;
the oblique derivative problem"), `ObliqueProblem/` and `EllipticOblique/`.

Setting: $Lu = a^{ij}D_{ij}u + b^iD_iu + cu$ with $a^{ij}\xi_i\xi_j \ge \lambda\lvert\xi\rvert^2$,
$Nu = \gamma u + \beta\cdot Du$; Hölder norms as in GT (4.5)–(4.6), with GT's weighted norms
$\lvert\cdot\rvert'$ and $\lvert\cdot\rvert^{\ast}$. The gradient of $u$ on the boundary is a
continuous extension of $Du$, used in the boundary condition. In Lemma 6.29 and Theorem 6.30 the
bound $\Lambda$ applies to the sup norm and the Hölder seminorm of each coefficient separately.
Lean names are in `ReactionDiffusionLib.GilbargTrudinger` unless written in full.

* **Theorem 6.26** (GT p. 123). Let $x_0 \in \overline{\mathbb R^n_+}$, $B_R^+ = B_R(x_0)\cap\mathbb R^n_+$, $T = B_{2R}(x_0)\cap\lbrace x_n = 0\rbrace$, and let $u \in C^2(B_{2R}^+)\cap C^1(B_{2R}^+\cup T)$ solve $\Delta u = f$ in $B_{2R}^+$, $au + b\cdot Du = \varphi$ on $T$, with $a \le 0$, $b_n \gt 0$, $f \in C^\alpha$, $\varphi \in C^{1,\alpha}(T)$. Then $u \in C^{2,\alpha}(\overline{B_R^+})$ and
  $$\lvert u\rvert'_{2,\alpha;B_R^+} \le C\left(\lvert u\rvert_{0;B_{2R}^+} + R\lvert b\rvert^{-1}\lvert\varphi\rvert'_{1,\alpha;T} + R^2\lvert f\rvert'_{0,\alpha;B_{2R}^+}\right),\qquad C = C(n,\alpha,b_n/\lvert b\rvert).$$
  GT normalises $\lvert b\rvert = 1$; the Lean statement allows any $b$, hence the factor $\lvert b\rvert^{-1}$.
  `gt_thm_6_26` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_26.lean)
* **Lemma 6.27** (GT p. 125). For a bounded open $\Omega \subset \mathbb R^n_+$ with boundary portion $T$ on $\lbrace x_n = 0\rbrace$ and $u$, $f$, $\varphi$, $a$, $b$ as in Theorem 6.26: $\lvert u\rvert^{\ast}_{2,\alpha;\Omega\cup T} \le C(\lvert u\rvert_{0;\Omega} + \lvert b\rvert^{-1}\lvert\varphi\rvert_{1,\alpha;T} + \lvert f\rvert_{0,\alpha;\Omega})$, $C = C(n,\alpha,b_n/\lvert b\rvert,\mathrm{diam}(\Omega))$.
  `gt_lemma_6_27` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_27.lean)
* **Lemma 6.28** (GT p. 125). The same estimate (6.71) for $A^{ij}D_{ij}u = f$, with a constant matrix satisfying $\lambda\lvert\xi\rvert^2 \le A^{ij}\xi_i\xi_j \le \Lambda\lvert\xi\rvert^2$, and $C = C(n,\alpha,\lambda,\Lambda,b_n/\lvert b\rvert,\mathrm{diam}(\Omega))$.
  `gt_lemma_6_28` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_28.lean)
* **Lemma 6.29** (GT p. 126). For $Lu = f$ in a bounded open $\Omega\subset\mathbb R^n_+$ and $\gamma u + \beta\cdot Du = \varphi$ on the boundary portion $T$, with $\lvert\beta_n\rvert \ge \kappa \gt 0$ and coefficient norms at most $\Lambda$: (6.73) $\lvert u\rvert^{\ast}_{2,\alpha;\Omega\cup T} \le C(\lvert u\rvert_{0;\Omega} + \lvert\varphi\rvert_{1,\alpha;T} + \lvert f\rvert_{0,\alpha;\Omega})$, $C = C(n,\alpha,\lambda,\Lambda,\kappa,\mathrm{diam}(\Omega))$.
  `gt_lemma_6_29` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Lemma6_29.lean)
* **Theorem 6.30** (GT p. 127). On a $C^{2,\alpha}$ domain, for $u \in C^{2,\alpha}(\overline\Omega)$ with $Lu = f$ in $\Omega$, $Nu = \varphi$ on $\partial\Omega$, $\lvert\beta\cdot\nu\rvert \ge \kappa \gt 0$ on $\partial\Omega$ and coefficient norms at most $\Lambda$: (6.77) $\lvert u\rvert_{2,\alpha;\Omega} \le C(\lvert u\rvert_{0;\Omega} + \lvert\varphi\rvert_{1,\alpha;\Omega} + \lvert f\rvert_{0,\alpha;\Omega})$, $C = C(n,\alpha,\lambda,\Lambda,\kappa,\Omega)$.
  `gt_thm_6_30` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_30.lean)
* **Theorem 6.31** (GT p. 128). On a $C^{2,\alpha}$ domain, with $c \le 0$, coefficients in $C^\alpha(\overline\Omega)$, $\gamma,\beta \in C^{1,\alpha}(\partial\Omega)$ and $\gamma(\beta\cdot\nu) \gt 0$ on $\partial\Omega$: for all $f \in C^\alpha(\overline\Omega)$, $\varphi \in C^{1,\alpha}(\partial\Omega)$ the problem $Lu = f$ in $\Omega$, $Nu = \varphi$ on $\partial\Omega$ has a solution $u \in C^{2,\alpha}(\overline\Omega)$, unique even among $u \in C(\overline\Omega)\cap C^2(\Omega)$ whose gradient extends continuously to $\overline\Omega$.
  `gt_thm_6_31` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_31.lean)
* **Remark after Theorem 6.31** (GT p. 130). The same conclusion for connected $\Omega$ when $\gamma(\beta\cdot\nu) \gt 0$ is replaced by $\beta\cdot\nu \ne 0$, $\gamma(\beta\cdot\nu) \ge 0$ on $\partial\Omega$, and $c \not\equiv 0$ in $\Omega$ or $\gamma \not\equiv 0$ on $\partial\Omega$.
  `gt_thm_6_31_remark` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch06_Schauder/Thm6_31Remark.lean)
* **Schauder estimate near a boundary portion** (own statement; a local form of GT Theorem 6.30). Let $T$ be a $C^{2,\alpha}$ boundary portion of an open set $\Omega$ (possibly unbounded) and $\Omega' \subset \Omega$ with compact closure in $\Omega\cup T$. If $Lu = f$ in $\Omega$, $\gamma u + \beta\cdot Du = \varphi$ on $T$, $\lvert\beta\cdot\nu\rvert \ge \kappa$ on $T$ and $\lvert u\rvert \le M_0$, then $\lVert Du\rVert_{0;\Omega'} + \lVert D^2u\rVert_{0;\Omega'} + [D^2u]_{\alpha;\Omega'} \le C(M_0 + \lvert\varphi\rvert_{1,\alpha;\Omega} + \lvert f\rvert_{0,\alpha;\Omega})$, with $C$ depending only on $n,\alpha,\Omega,T,\Omega',\lambda,\Lambda,\kappa$ and the coefficient bound.
  `ReactionDiffusionLib.ObliqueProblem.schauder_estimate_near_boundary_portion` · [Lean](ReactionDiffusionLib/ObliqueProblem/SchauderEstimateNearBoundaryPortion.lean)
* **Unique solvability for a large shift** (own statement; proof along GT Theorems 6.30–6.31). On a bounded $C^{2,\alpha}$ domain with $\lvert\beta\cdot\nu\rvert \ge \kappa$ on $\partial\Omega$ and no sign condition on $c$ or $\gamma$, there is $\mu_0$ such that for $\mu \ge \mu_0$ the problem $(L-\mu)u = f$ in $\Omega$, $\gamma u + \beta\cdot Du = \varphi$ on $\partial\Omega$ has a solution $u \in C^{2,\alpha}(\overline\Omega)$ with $\lvert u\rvert_{2,\alpha;\Omega} \le C(\lvert f\rvert_{0,\alpha;\Omega} + \lvert\varphi\rvert_{1,\alpha;\Omega})$, unique among $u \in C(\overline\Omega)\cap C^2(\Omega)$ whose gradient extends continuously to $\overline\Omega$; $\mu_0$ depends only on $n,\alpha,\Omega,\lambda,\Lambda,\kappa$ and the coefficient bound, $C$ also on $\mu$.
  `ReactionDiffusionLib.ObliqueProblem.exists_unique_of_large_shift` · [Lean](ReactionDiffusionLib/ObliqueProblem/ExistsUniqueOfLargeShift.lean)

**Elliptic oblique/Robin problem in $W^2_p$** (own statements, modelled on Krylov §9.3: Theorem
9.3.5, estimate (9.3.10), Exercises 9.3.6–9.3.7, pp. 194–196). Here $W^2_p(\Omega)$ is Krylov's
space (Definitions 1.3.1–1.3.2), $\mathring W^1_p(\Omega)$ the closure of $C^\infty_c(\Omega)$ in
$W^1_p(\Omega)$, and the boundary condition $Bu = g$ on $\partial\Omega$ is encoded as
$Bu - g \in \mathring W^1_p(\Omega)$.

* **Main theorem.** Let $\Omega\subset\mathbb R^d$ be a bounded $C^{1,1}$ domain, $1 \lt p \lt \infty$, $a$ symmetric, $\kappa$-elliptic and continuous on $\overline\Omega$, $b$, $c$ measurable and bounded, $\beta$, $\gamma$ Lipschitz on $\overline\Omega$, $\lvert\beta\cdot\nu\rvert \ge \delta \gt 0$ on $\partial\Omega$; $Lu = a^{ij}D_{ij}u + b^iD_iu + cu$, $Bu = \beta^iD_iu + \gamma u$. There are $\lambda_0 \gt 0$ and $N$ such that for $\lambda \ge \lambda_0$: (i) for $f \in L_p(\Omega)$ and $g \in W^1_p(\Omega)$ there is a unique $u \in W^2_p(\Omega)$ with $Lu - \lambda u = f$ and $Bu - g \in \mathring W^1_p(\Omega)$; (ii) every such $u$ satisfies
  $$\lVert D^2u\rVert + \sqrt\lambda\lVert Du\rVert + \lambda\lVert u\rVert \le N\left(\lVert Lu-\lambda u\rVert + \lVert Dg\rVert + \sqrt\lambda\lVert g\rVert\right)\qquad(\text{norms in } L_p(\Omega)).$$
  $\lambda_0$ and $N$ are chosen after the domain and the coefficients; the statement does not record how they depend on them.
  `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p` · [Lean](ReactionDiffusionLib/EllipticOblique/ObliqueRobinW2p.lean)
* **Boundary coefficients on $\partial\Omega$ only.** The same conclusions when $\beta$, $\gamma$ are given and Lipschitz on $\partial\Omega$ only, the boundary operator being formed with any Lipschitz extension to $\overline\Omega$; the solution and the constants do not depend on the extension.
  `ReactionDiffusionLib.EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier` · [Lean](ReactionDiffusionLib/EllipticOblique/ObliqueRobinW2pOfFrontier.lean)

## 2. Strong solutions: local maximum principle, Hölder and Harnack estimates

Folder `GilbargTrudinger/Ch09_StrongSolutions/` (Gilbarg–Trudinger §9.7, "A local maximum
principle", and §9.8, "Hölder and Harnack estimates"). Lean names are in the namespace
`ReactionDiffusionLib.GilbargTrudinger`.

Setting: strong solutions $u \in W^{2,n}(\Omega)$, with weak derivatives; equations and
inequalities hold almost everywhere, and suprema, infima and oscillations are essential ones
(for the continuous representative, the pointwise ones). $L = a^{ij}D_{ij} + b^iD_i + c$ is
strictly elliptic with constant $\lambda$, has bounded coefficients and satisfies (9.47):
$\Lambda/\lambda \le \gamma$ and $(\lvert b\rvert/\lambda)^2,\ \lvert c\rvert/\lambda \le \nu$. A
constant $C = C(n,\gamma,\nu R^2,p)$ is one constant serving all data with $\nu R^2 \le K$, for
each bound $K$. Balls are $B = B_{2R}(y) \subset \Omega$.

* **Theorem 9.20** (GT p. 244). If $Lu \ge f$ with $f \in L^n(\Omega)$, then for $p \gt 0$, (9.48) $\sup_{B_R(y)} u \le C\left(\left(\frac{1}{\lvert B\rvert}\int_B (u^+)^p\right)^{1/p} + \frac{R}{\lambda}\lVert f\rVert_{L^n(B)}\right)$, $C = C(n,\gamma,\nu R^2,p)$.
  `gt_thm_9_20` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Thm9_20.lean) · [PDF](docs/results/GT_9_20_elliptic.pdf)
* **Corollary 9.21** (GT p. 246). If $Lu \le f$, (9.50) holds for $\sup(-u)$ with $(u^-)^p$; if $Lu = f$, it holds for $\sup\lvert u\rvert$ with $\lvert u\rvert^p$; one constant serves both.
  `gt_cor_9_21` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_21.lean) · [PDF](docs/results/GT_9_21_elliptic.pdf)
* **(9.51)** (GT p. 246). If $u \in W^{2,n}(B_R(y))$ and $Lu \ge 0$, $u \ge 0$ in $B_R(y)$, then $u(y) \le \frac{C}{R^n}\int_{B_R(y)} u$, $C = C(n,\gamma,\nu R^2)$.
  `gt_eq_9_51` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Eq9_51.lean)
* **Theorem 9.22** (weak Harnack inequality, GT p. 246). If $Lu \le f$ in $\Omega$, $f \in L^n(\Omega)$ and $u \ge 0$ in $B$, then (9.52) $\left(\frac{1}{\lvert B_R\rvert}\int_{B_R} u^p\right)^{1/p} \le C\left(\inf_{B_R} u + \frac{R}{\lambda}\lVert f\rVert_{L^n(B)}\right)$, with $p \gt 0$ and $C$ depending only on $n,\gamma,\nu R^2$.
  `gt_thm_9_22` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Thm9_22.lean) · [PDF](docs/results/GT_9_22_elliptic.pdf)
* **Lemma 9.23** (GT p. 248). Let $K_0$ be a cube, $w \in L^1(K_0)$, $\Gamma_k = \lbrace x \in K_0 : w(x) \le k\rbrace$. If there are $0 \lt \delta \lt 1$ and $C$ with $\sup_{K_0\cap K_{3r}(z)}(w-k) \le C$ whenever $K_r(z) \subset K_0$ and $\lvert\Gamma_k\cap K_r(z)\rvert \ge \delta\lvert K_r(z)\rvert$, then (9.59) $\sup_{K_0}(w-k) \le C\left(1 + \log(\lvert\Gamma_k\rvert/\lvert K_0\rvert)/\log\delta\right)$ for every $k$ with $\lvert\Gamma_k\rvert \gt 0$ (for $\lvert\Gamma_k\rvert = 0$ the right side is $+\infty$).
  `gt_lemma_9_23` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Lemma9_23.lean)
* **Corollary 9.24** (Hölder estimate, GT p. 250). If $Lu = f$ in $\Omega$, $B_0 = B_{R_0}(y) \subset \Omega$ and $R \le R_0$, then (9.62) $\mathrm{osc}_{B_R(y)} u \le C(R/R_0)^\alpha(\mathrm{osc}_{B_0} u + \bar kR_0)$ with $\bar k = \lambda^{-1}\lVert f - cu\rVert_{L^n(B_0)}$ and $C$, $\alpha \gt 0$ depending only on $n,\gamma,\nu R_0^2$. As printed, (9.62) is the case $\lambda = 1$, the normalisation made in the proof of Theorem 9.22; by scaling, the general form has the factor $\lambda^{-1}$ in $\bar k$, and that is the form formalized here (see [Errata and deviations](#errata-and-deviations), GT-E1).
  `gt_cor_9_24` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_24.lean) · [PDF](docs/results/GT_9_24_elliptic.pdf)
* **Corollary 9.25** (Harnack inequality, GT p. 250). If $Lu = 0$ and $u \ge 0$ in $\Omega$, then (9.63) $\sup_{B_R(y)} u \le C\inf_{B_R(y)} u$, $C = C(n,\gamma,\nu R^2)$.
  `gt_cor_9_25` · [Lean](ReactionDiffusionLib/GilbargTrudinger/Ch09_StrongSolutions/Cor9_25.lean) · [PDF](docs/results/GT_9_25_elliptic.pdf)

## 3. Parabolic L<sub>p</sub> theory (Krylov, Chapters 1–4)

Folder `Krylov/` (N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*,
Chapters 1–4). Lean names are in the namespace `ReactionDiffusionLib.Krylov`.

Setting: $\mathbb R^{d+1}_T = \lbrace (t,x) : t \gt T\rbrace$ for $T \in [-\infty,\infty)$, and
$Lu = a^{ij}(t)D_{ij}u$ with $a$ measurable in $t$, symmetric and
$\kappa\lvert\xi\rvert^2 \le a^{ij}\xi_i\xi_j \le \kappa^{-1}\lvert\xi\rvert^2$. Equations are
backward: $u_t + Lu - \lambda u = f$. $W^{1,2}_p(\mathbb R^{d+1}_T)$ is the class of $u$ with
$u, u_t, Du, D^2u \in L_p$ in the sense of Krylov's Definition 2.2.1, and $W^2_p(\mathbb R^d)$
the class of Chapter 1; norms are in $L_p(\mathbb R^{d+1}_T)$ unless stated. $Q_r = (0,r^2)\times B_r$.
The folder `ParabolicSobolev/` is internal (Campanato and Poincaré steps of the parabolic
embedding).

**Chapter 2.**

* **Lemma 2.1.1** (p. 46). For $u \in C^{1,k+2}_0(\mathbb R^{d+1}_T)$, $f = u_t + Lu - \lambda u$, $\lambda \gt 0$ and $n \le k$: $\lVert D^nu_t\rVert_2 + \lVert D^nD^2u\rVert_2 + \sqrt\lambda\lVert D^nDu\rVert_2 + \lambda\lVert D^nu\rVert_2 \le N\lVert D^nf\rVert_2$, $N = N(d,\kappa,k)$.
  `krylov_lemma_2_1_1` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_1_1.lean)
* **Theorem 2.1.6** (p. 50). For $\lambda \gt 0$ and $1 \le p \lt \infty$, the set $\lbrace(\partial_t + \Delta - \lambda)\phi : \phi \in C^\infty_0(\mathbb R^{d+1})\rbrace$ is dense in $L_p(\mathbb R^{d+1})$.
  `krylov_thm_2_1_6` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_1_6.lean)
* **Lemma 2.1.7** (p. 50). Let $\lambda \gt 0$ and $u$ have continuous $u_t$, $Du$, $D^2u$ on $\mathbb R^{d+1}$. If $u$ is bounded above and $u_t + \Delta u - \lambda u \ge 0$, then $u \le 0$; if $u$ is bounded and $u_t + \Delta u - \lambda u = 0$, then $u \equiv 0$.
  `krylov_lemma_2_1_7` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_1_7.lean)
* **Density** (p. 51, case $r = 1$, $k = 0$). For $1 \le p \lt \infty$, $C^{1,2}_0(\overline{\mathbb R^{d+1}_T})$ is dense in $W^{1,2}_p(\mathbb R^{d+1}_T)$.
  `krylov_density_C012_W12p` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/DensityC012W12p.lean)
* **Theorem 2.2.8** (p. 54). For $\lambda \gt 0$ and $f \in L_2(\mathbb R^{d+1}_T)$, $u_t + \Delta u - \lambda u = f$ has a unique solution $u \in W^{1,2}_2(\mathbb R^{d+1}_T)$, and $\lVert u_t\rVert_2 + \lVert D^2u\rVert_2 + \lambda\lVert u\rVert_2 \le N\lVert u_t + \Delta u - \lambda u\rVert_2$ for all $u \in W^{1,2}_2$.
  `krylov_thm_2_2_8` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_2_8.lean)
* **Lemma 2.2.11 (i)** (p. 55). For $\lambda \gt 0$, $1 \le p \lt \infty$ and $f \in L_p(\mathbb R^{d+1}_T)$, the integral defining $\mathcal G_\lambda f$ (Krylov, Remark 2.1.3, (6), p. 48) converges absolutely almost everywhere and $\lVert\mathcal G_\lambda f\rVert_p \le \lambda^{-1}\lVert f\rVert_p$.
  `krylov_lemma_2_2_11_i` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_2_11i.lean)
* **Lemma 2.2.11 (ii)** (p. 55). For $u \in W^{1,2}_p(\mathbb R^{d+1}_T)$, $1 \le p \lt \infty$: $u = \mathcal G_\lambda(\lambda u - Lu - u_t)$ almost everywhere.
  `krylov_lemma_2_2_11_ii` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Lemma2_2_11ii.lean)
* **Theorem 2.2.12** (p. 56). For $\lambda \gt 0$ and $f \in W^{0,k}_2(\mathbb R^{d+1}_T)$, $u_t + Lu - \lambda u = f$ has a unique solution $u \in W^{1,k+2}_2(\mathbb R^{d+1}_T)$; and for $\lambda \ge 0$, $\lVert u_t\rVert_{W^{0,k}_2} + \lVert D^2u\rVert_{W^{0,k}_2} + \lambda\lVert u\rVert_{W^{0,k}_2} \le N\lVert u_t + Lu - \lambda u\rVert_{W^{0,k}_2}$, $N = N(d,\kappa,k)$.
  `krylov_thm_2_2_12` · [Lean](ReactionDiffusionLib/Krylov/Ch02_Parabolic/Theorem2_2_12.lean)

**Chapter 3** (filtrations of partitions, maximal and sharp functions). $(\mathbb C_n)$ is a
filtration of partitions of a measure space $(\Omega,\mu)$ with constant $N_0$ (Definition
3.1.1), `𝓜f` and `f^#` are the dyadic maximal and sharp functions, and on
$\mathbb R^{d+1}$, $\mathbb R^d$ `𝕄f` and `f^♯` denote the maximal and sharp
functions over cylinders and balls (§3.3); $q = p/(p-1)$. Each Lean statement assumes the
standing assumptions of p. 73 that it uses.

| Result | Statement | Lean |
| --- | --- | --- |
| Example 3.1.2 (p. 74) | for `d ≥ 1`, the dyadic cubes form a filtration of partitions of `ℝ^d` | `krylov_example_3_1_2` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Example3_1_2.lean) |
| Example 3.1.3 (p. 74) | the parabolic dyadic cubes form a filtration of partitions of `ℝ^{d+1}` | `krylov_example_3_1_3` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Example3_1_3.lean) · [PDF](docs/results/GT_9_further_Krylov_Example_3_1_3.pdf) |
| Lemma 3.1.6 (pp. 75–76) | (i) `∫ f_τ dμ = ∫ f dμ`, also over `{τ < ∞}`, for `f ≥ 0` and a stopping time `τ`; (ii) `τ = inf{n : g_n > λ}` is a stopping time with `g_τ ≤ N₀λ` and `μ{τ < ∞} ≤ λ⁻¹ ∫_{τ<∞} g dμ` | `krylov_lemma_3_1_6` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Lemma3_1_6.lean) · [PDF](docs/results/GT_9_further_Krylov_Lemma_3_1_6.pdf) |
| Corollary 3.2.1 (p. 78) | weak (1,1): `μ{𝓜g > λ} ≤ λ⁻¹ ∫ g 1{𝓜g > λ} dμ` for `g ≥ 0` integrable | `krylov_cor_3_2_1` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_2_1.lean) |
| Corollary 3.2.3 (p. 78) | `‖𝓜g‖_p ≤ q ‖g‖_p` for `g ≥ 0` integrable, `1 < p < ∞` | `krylov_cor_3_2_3` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_2_3.lean) |
| Theorem 3.2.4 (p. 79) | Hardy–Littlewood: `‖𝓜g‖_p ≤ q ‖g‖_p` for `g ∈ L_p`, `1 < p < ∞` | `krylov_thm_3_2_4` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_2_4.lean) |
| Lemma 3.2.9 (p. 80) | `μ{‖f‖ ≥ c} ≤ (4/c) ∫ 1{𝓜f > c/(2N₀)} f^# dμ` (with `2/c` if `f ≥ 0`) | `krylov_lemma_3_2_9` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Lemma3_2_9.lean) |
| Theorem 3.2.10 (p. 81) | Fefferman–Stein: `‖f‖_p ≤ N ‖f^#‖_p`, `N = (2q)^p N₀^(p−1)` | `krylov_thm_3_2_10` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_2_10.lean) |
| Remark 3.2.12 (4) (p. 82) | `‖f^#_p‖_q ≤ N ‖f^#‖_q` for `1 < p < q < ∞`, `N = N(p, q, N₀)` | `krylov_remark_3_2_12` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Remark3_2_12.lean) |
| Theorem 3.3.1 (p. 87) | dyadic `g^#` ≤ `N g^♯` pointwise; `‖g‖_p ≤ N ‖g^♯‖_p` on `ℝ^{d+1}` and (for `d ≥ 1`) on `ℝ^d` | `krylov_thm_3_3_1` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_3_1.lean) |
| Theorem 3.3.2 (p. 88) | the cylinder and ball maximal functions are bounded on `L_p`, `1 < p < ∞` | `krylov_thm_3_3_2` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Theorem3_3_2.lean) |
| Corollary 3.3.3 (p. 90) | `‖g^♯‖_p ≤ N(d, p) ‖g^#‖_p` on `ℝ^{d+1}` and on `ℝ^d` | `krylov_cor_3_3_3` · [Lean](ReactionDiffusionLib/Krylov/Ch03_Filtrations/Corollary3_3_3.lean) |

**Chapter 4** ($0 \lt \kappa \lt 1$).

* **Lemma 4.2.5** (p. 102). If $u \in C^\infty_0(\mathbb R^{d+1})$ and $u_t + Lu = 0$ in $Q_2$, then $\lvert D^mD^2u\rvert^2 + \lvert D^mu_t\rvert^2 \le N\int_{Q_2}\lvert D^2u\rvert^2$ at every point of $Q_1$, $N = N(d,m,\kappa)$.
  `krylov_lemma_4_2_5` · [Lean](ReactionDiffusionLib/Krylov/Ch04_Parabolic/Lemma4_2_5.lean)
* **Theorem 4.2.6** (p. 103). If $u$ is smooth, $u_t + Lu = 0$ in $Q_{\nu r}$, $\nu \ge 2$, $r \gt 0$, then the mean square oscillation of $D^2u$ over $Q_r$ is at most $N\nu^{-2}$ times the mean of $\lvert D^2u\rvert^2$ over $Q_{\nu r}$, $N = N(d,\kappa)$.
  `krylov_thm_4_2_6` · [Lean](ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_2_6.lean)
* **Theorem 4.3.8** (p. 109). Let $1 \lt p \lt \infty$. (i) For $\lambda \gt 0$ and $f \in L_p(\mathbb R^{d+1}_T)$, $u_t + Lu - \lambda u = f$ has a unique solution $u \in W^{1,2}_p(\mathbb R^{d+1}_T)$, and $\lVert u_t\rVert_p + \lVert D^2u\rVert_p + \lambda\lVert u\rVert_p \le N\lVert u_t + Lu - \lambda u\rVert_p$ for all $u \in W^{1,2}_p$. (ii) For constant coefficients, the same in $W^2_p(\mathbb R^d)$ for $Lu - \lambda u = f$, with $\lVert D^2u\rVert_p + \lambda\lVert u\rVert_p \le N\lVert Lu - \lambda u\rVert_p$. In both, $N = N(d,\kappa,p)$.
  `krylov_thm_4_3_8` · [Lean](ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_3_8.lean) · [PDF](docs/results/GT_9_9_parabolic_Krylov_4_3_8.pdf)
* **Theorem 4.3.12** (p. 111). For $1 \lt p, q \lt \infty$ and $\lambda \gt 0$: if $u \in W^{1,2}_p(\mathbb R^{d+1}_T)$ and $u_t + Lu - \lambda u \in L_q$, then $u \in W^{1,2}_q(\mathbb R^{d+1}_T)$; the same for $W^2_p(\mathbb R^d)$ with constant coefficients.
  `krylov_thm_4_3_12` · [Lean](ReactionDiffusionLib/Krylov/Ch04_Parabolic/Theorem4_3_12.lean) · [PDF](docs/results/GT_9_further_Krylov_4_3_12.pdf)

## 4. The parabolic oblique/Robin problem

Folder `ParabolicOblique/` (own statement, extending Krylov's Theorem 4.3.8 and the elliptic
oblique theory of Krylov §9.3). The equation is backward on $Q = (T,\infty)\times\Omega$,
$T \in [-\infty,\infty)$, with no condition at $t = T$, as in Krylov's Theorem 4.3.8. The
boundary condition $Bu = g$ on $(T,\infty)\times\partial\Omega$ is encoded as
$Bu - g \in \mathring W^{0,1}_p(Q)$, the closure of $C^\infty_c(Q)$ in the norm
$\lVert h\rVert_{L_p(Q)} + \lVert Dh\rVert_{L_p(Q)}$, and the boundary data range over
$G(Q) = \lbrace g : g, g_t, Dg \in L_p(Q)\rbrace$.

* **Theorem.** Let $\Omega\subset\mathbb R^d$ be a bounded $C^{1,1}$ domain, $1 \lt p \lt \infty$, $a$ real, symmetric, $\kappa$-elliptic and uniformly continuous on $\mathbb R\times\Omega$, $b$, $c$ measurable and bounded by $K$, $\beta$, $\gamma$ bounded by $K$, Lipschitz in $x$ and Hölder of order $\theta \in (1/2, 1]$ in $t$, with $\lvert\beta\cdot\nu\rvert \ge \delta \gt 0$ on $\mathbb R\times\partial\Omega$. Let $Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu - \lambda u$ and $Bu = \beta^iD_iu + \gamma u$. There are $\lambda_0 \gt 0$ and $N$ such that for every $T$ and $\lambda \ge \lambda_0$: (i) for $f \in L_p(Q)$ and $g \in G(Q)$ there is a unique $u \in W^{1,2}_p(Q)$ with $Lu = f$ and $Bu - g \in \mathring W^{0,1}_p(Q)$; (ii) every such $u$ satisfies
  $$\lVert u_t\rVert + \lVert D^2u\rVert + \sqrt\lambda\lVert Du\rVert + \lambda\lVert u\rVert \le N\left(\lVert Lu\rVert + \lVert Dg\rVert + \sqrt\lambda\lVert g\rVert + \lambda^{-1/2}\lVert g_t\rVert\right)\qquad(\text{norms in } L_p(Q)).$$
  $\lambda_0$ and $N$ are chosen after the domain and the coefficients and do not depend on $T$; the statement does not record how they depend on the data.
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` · [Lean](ReactionDiffusionLib/ParabolicOblique/ObliqueRobinW12p.lean) · [PDF](docs/results/GT_9_14_parabolic_oblique_Robin.pdf)

* **Initial-value problems.** Same hypotheses, $Q_T = (0,T)\times\Omega$, $Au = a^{ij}D_{ij}u + b^iD_iu + cu$. For every $T \gt 0$ there is $N$ such that:
  (A) for $f \in L_p(Q_T)$ and $g$ whose extension by zero to $t \le 0$ is in $G((-\infty,T)\times\Omega)$, there is a unique $u \in \mathring W^{1,2}_p(Q_T)$ (zero initial value, Krylov Def. 2.5.1) with $u_t = Au + f$ a.e. and $Bu - g \in \mathring W^{0,1}_p(Q_T)$, and every such $u$ satisfies $\lVert u_t\rVert + \lVert D^2u\rVert + \lVert Du\rVert + \lVert u\rVert \le N(\lVert u_t - Au\rVert + \lVert Dg\rVert + \lVert g\rVert + \lVert g_t\rVert)$;
  (B) for $f \in L_p(Q_T)$, $g$, and $v \in W^{1,2}_p(Q_T)$ with $Bv - g \in \mathring W^{0,1}_p(Q_T)$, there is a unique $u \in W^{1,2}_p(Q_T)$ with $u_t = Au + f$ a.e., $Bu - g \in \mathring W^{0,1}_p(Q_T)$ and $u - v \in \mathring W^{1,2}_p(Q_T)$, and $\lVert u_t\rVert + \lVert D^2u\rVert + \lVert Du\rVert + \lVert u\rVert \le N(\lVert f\rVert + \lVert v_t\rVert + \lVert D^2v\rVert + \lVert Dv\rVert + \lVert v\rVert)$
  (norms in $L_p(Q_T)$; uniqueness up to a.e. equality). The case $p = 2$ on $\mathbb R^d$ with no boundary is Krylov's Theorem 2.5.3.
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp_zeroInitial` · [Lean](ReactionDiffusionLib/ParabolicOblique/ObliqueRobinIVPZeroInitial.lean),
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp` · [Lean](ReactionDiffusionLib/ParabolicOblique/ObliqueRobinIVP.lean)

The docstring of the Lean statement explains why each hypothesis is needed.

## 5. Parabolic Sobolev embeddings

Folder `ParabolicEmbedding/` (Y.-Z. Chen, 二阶抛物型偏微分方程 [Second Order Parabolic Partial
Differential Equations], Ch. 2; the classical embedding is Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II,
Lemma 3.3). Lean names are in the namespace `ReactionDiffusionLib.ParabolicEmbedding`. The
conclusion "$u \in C^{m,m/2}$" means: $u$ has a representative $U$, continuous up to the
boundary, whose Hölder norm (Chen (3.12)–(3.13)) is bounded as stated; for $m \gt 1$ the
spatial derivatives of $U$ exist at every point.

* **Bounded $C^2$ cylinder** (Chen, Ch. 2, Theorem 3.4, p. 38). Let $\Omega\subset\mathbb R^n$ be a bounded $C^2$ domain, $Q_T = \Omega\times(0,T]$, $p \ge 1$, and $m = 2 - (n+2)/p \gt 0$ not an integer. For every $T_0 \gt 0$ there is $C$ such that for all $T \ge T_0$ and $u \in W^{2,1}_p(Q_T)$: $u \in C^{m,m/2}(\overline{Q_T})$ and $\lvert u\rvert_{m;Q_T} \le C\lVert u\rVert_{W^{2,1}_p(Q_T)}$ (3.13).
  `parabolic_sobolev_embedding` · [Lean](ReactionDiffusionLib/ParabolicEmbedding/SobolevEmbeddingBounded.lean)
* **Whole space** (own formulation with Chen's norms). For $p \gt d + 2$ and $\alpha = 1 - (d+2)/p$, every $u \in W^{1,2}_p(\mathbb R^{d+1})$ (Krylov's class) has a continuous representative $U$ with spatial derivatives everywhere and $\lvert U\rvert_{1+\alpha;\mathbb R^{d+1}} \le C(d,p)\lVert u\rVert_{W^{2,1}_p(\mathbb R^{d+1})}$.
  `parabolic_sobolev_embedding_wholeSpace` · [Lean](ReactionDiffusionLib/ParabolicEmbedding/SobolevEmbeddingWholeSpace.lean)
* **Gradient in $L^q$** (Chen, Ch. 2, Theorem 2.3 (1), p. 29; Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3). Let $\Omega\subset\mathbb R^n$ be a bounded $C^2$ domain, $Q_T = \Omega\times(0,T]$, $1 \le p \lt n+2$ and $q = (n+2)p/(n+2-p)$. For every $T_0 \gt 0$ there is $C$ such that for all $T \ge T_0$ and $u \in W^{2,1}_p(Q_T)$: $\lVert Du\rVert_{L^q(Q_T)} \le C\lVert u\rVert_{W^{2,1}_p(Q_T)}$ (2.21).
  `parabolic_sobolev_embedding_gradient` · [Lean](ReactionDiffusionLib/ParabolicEmbedding/SobolevEmbeddingGradient.lean)
* **Embedding into $L^{q_1}$** (Chen, Ch. 2, Theorem 2.3 (2), p. 29; Ladyzhenskaya–Solonnikov–Ural'tseva, Ch. II, Lemma 3.3). With $\Omega$ and $Q_T$ as above, $1 \le p \lt (n+2)/2$ and $q_1 = (n+2)p/(n+2-2p)$: for every $T_0 \gt 0$ there is $C$ such that for all $T \ge T_0$ and $u \in W^{2,1}_p(Q_T)$: $\lVert u\rVert_{L^{q_1}(Q_T)} \le C\lVert u\rVert_{W^{2,1}_p(Q_T)}$ (2.22).
  `parabolic_sobolev_embedding_lp` · [Lean](ReactionDiffusionLib/ParabolicEmbedding/SobolevEmbeddingLp.lean)

Several headline theorems come with Lean examples showing that their hypotheses can be met (for instance
`ParabolicEmbedding/Internal/Bounded/NonVacuity.lean`: a nonzero function satisfying the
hypotheses of the bounded embedding in both regimes `0 < m < 1` and `1 < m < 2`).

## 6. The minimal speed of Lotka–Volterra competition waves

Folder `Competition/` (K.-Y. Lam,
[*`c_LLW < 2`*](https://www.asc.ohio-state.edu/lam.184/paper/cLLW-less-than-2.pdf), note,
December 2026). Lean names are in the namespace `ReactionDiffusionLib.Competition`. For $d, r \gt 0$, $0 \lt a \lt 1$ and
$b \gt 0$, a travelling wave of speed $c$ of the Lotka–Volterra competition system
$u_t = u_{xx} + u(1 - u - av)$, $v_t = dv_{xx} + rv(1 - v - bu)$ is a $C^2$ solution of
$U'' + cU' + U(1 - U - aV) = 0$, $dV'' + cV' + rV(1 - V - bU) = 0$ on $\mathbb R$ with
$(U, V)(-\infty) = (u^\ast, v^\ast)$ and $(U, V)(+\infty) = (0, 1)$, where
$(u^\ast, v^\ast) = (1, 0)$ if $b \ge 1$ and $(u^\ast, v^\ast) = \bigl(\frac{1-a}{1-ab}, \frac{1-b}{1-ab}\bigr)$
if $b \lt 1$ (`IsLVTravelingWave`, `lvUStar`, `lvVStar` in `LVTravelingWaves/`). A wave is
monotone if $U$ is nonincreasing and $V$ nondecreasing, and $c^\ast$ is the infimum of the speeds
$c \gt 0$ of monotone waves with $0 \le U \le u^\ast$, $v^\ast \le V \le 1$ (note, (1.4)).

* **Theorem 3.4** (note, p. 7). $c^\ast \lt 2$. The Lean statement does not name $c^\ast$: some speed $0 \lt c \lt 2$ carries a wave with $U, V \ge 0$ and $U' \lt 0 \lt V'$.
  `cLLW_lt_two` · [Lean](ReactionDiffusionLib/Competition/CLLWLtTwo.lean)
* **Proposition 3.2** (note, p. 5; Conjecture 1 of Roques, Hosono, Bonnefon and Boivin, J. Math. Biol. 71 (2015), here for all $b \gt 0$). If $c^\ast \gt 2\sqrt{1-a}$, then every monotone wave of speed $c^\ast$ with $0 \le U \le u^\ast$, $v^\ast \le V \le 1$ has the fast tail
  $$\frac{U'(\xi)}{U(\xi)} \to -\lambda_+(c^\ast)\quad(\xi \to +\infty),\qquad \lambda_+(c) = \frac{c + \sqrt{c^2 - 4(1-a)}}{2}.$$
  In Lean, $c^\ast$ is given as a lower bound of the speeds in (1.4) that carries a wave of that class.
  `minimal_lvWave_fast_tail` · [Lean](ReactionDiffusionLib/Competition/MinimalLVWaveFastTail.lean)
* **Lemma 3.3** (note, p. 5). If $c \ge 2$ and $(U, V)$ is a monotone wave of speed $c$ with $0 \le U \le u^\ast$, $v^\ast \le V \le 1$, then $U(\xi)e^{\nu(c)\xi}$ does not tend to $0$ as $\xi \to \infty$, where $\nu(c) = (c - \sqrt{c^2 - 4})/2$.
  `lvWave_not_thin_of_two_le` · [Lean](ReactionDiffusionLib/Competition/LVWaveNotThinOfTwoLe.lean)
* **Minimal wave speed** (A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of parabolic systems*, AMS 1994, Ch. 3, §4.2, Theorem 4.2, pp. 178–182; the bounds: Girardin–Lam (2019), p. 2, for $b \gt 1$, and Q. Liu, S. Liu, K.-Y. Lam, arXiv:1908.05025v2, Theorem 1.1, for $b \lt 1$). There is $c^\ast \in [2\sqrt{1-a}, 2]$ such that every speed $c \ge c^\ast$ carries a wave with $U, V \ge 0$ and $U' \lt 0 \lt V'$, and every wave with $U, V \ge 0$ has speed at least $c^\ast$; such a $c^\ast$ is the least speed of nonnegative waves.
  `exists_minimal_lvWave_speed` · [Lean](ReactionDiffusionLib/Competition/ExistsMinimalLVWaveSpeed.lean)

## 7. Spreading of two competitors into open space (Girardin–Lam)

Folder [`Papers/GirardinLam/`](ReactionDiffusionLib/Papers/GirardinLam) — L. Girardin,
K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of monostable
two-species competition–diffusion systems*, Proc. London Math. Soc. (3) 119 (2019), 1279–1335
([doi:10.1112/plms.12270](https://doi.org/10.1112/plms.12270),
[arXiv:1803.00454](https://arxiv.org/abs/1803.00454)). Lean names are in the namespace
`GirardinLam`; the [folder README](ReactionDiffusionLib/Papers/GirardinLam/README.md) quotes the
Lean statements in full and shows the dependency graph of the proofs.

Setting: the Lotka–Volterra competition–diffusion system
$\partial_t u - \partial_{xx} u = u(1 - u - av)$, $\partial_t v - d\,\partial_{xx} v = rv(1 - v - bu)$
on $(0,\infty) \times \mathbb{R}$, $d, r \gt 0$, $0 \lt a \lt 1 \lt b$, bounded classical
solutions; $c_{\mathrm{LLW}}$ is the minimal speed of the traveling waves connecting $(1,0)$ to
$(0,1)$, $f(c) = c - \sqrt{c^2 - 4(1-a)} + 2\sqrt a$ and $c_{\mathrm{nlp}} = f^{-1}(2\sqrt{rd})$.

* **Theorem 1.1** (GL pp. 1282–1283). For $u_0, v_0 \in C(\mathbb{R}, [0,1]) \setminus \lbrace 0\rbrace$, $u_0$ supported in a left half-line and $v_0$ compactly supported: (1) if $2\sqrt{rd} \lt 2$, $v$ goes extinct on $x \ge 0$ and $u$ spreads at speed $2$; (2) if $2 \lt 2\sqrt{rd} \lt f(c_{\mathrm{LLW}})$, then $c_{\mathrm{nlp}} \in (c_{\mathrm{LLW}}, 2)$ and $(u,v)$ converges to $(1,0)$, $(0,1)$, $(0,0)$ on $0 \le x \lt (c_{\mathrm{nlp}} - \varepsilon)t$, $(c_{\mathrm{nlp}} + \varepsilon)t \lt x \lt (2\sqrt{rd} - \varepsilon)t$, $x \gt (2\sqrt{rd} + \varepsilon)t$; (3) if $2\sqrt{rd} \ge f(c_{\mathrm{LLW}})$, the same with $c_{\mathrm{LLW}}$ in place of $c_{\mathrm{nlp}}$.
  `thm1_1_i`, `thm1_1_ii`, `thm1_1_iii` · [Lean (1)](ReactionDiffusionLib/Papers/GirardinLam/Thm1_1_i.lean) · [Lean (2)](ReactionDiffusionLib/Papers/GirardinLam/Thm1_1_ii.lean) · [Lean (3)](ReactionDiffusionLib/Papers/GirardinLam/Thm1_1_iii.lean)
* **Theorem 1.2** (GL p. 1283). If $c_1 \ge 2\sqrt{rd}$, $c_{\mathrm{LLW}} \le c_2 \le c_1$, $u$ spreads at speed $c_2$ and $v$ is not ahead of $c_1$ (initial tail $v(0,x) \lesssim e^{-\lambda_v(c_1)x}$, or spreading speed of $v$ at most $c_1$), then $f(c_2) \le c_1$.
  `thm1_2` · [Lean](ReactionDiffusionLib/Papers/GirardinLam/Thm1_2.lean)
* **Theorem 1.3** (GL p. 1284). For $c_1 \gt 2\sqrt{rd}$, $c_{\mathrm{LLW}} \lt c_2 \lt c_1$ and $f(c_2) \lt c_1$ there are initial data for which $u$ spreads at speed $c_2$ and $v$ at speed $c_1$.
  `thm1_3` · [Lean](ReactionDiffusionLib/Papers/GirardinLam/Thm1_3.lean)

Propositions 1.4–1.6 of the paper are not formalized as printed; the proofs prove what the
theorems need, partly by other routes (folder README, "Proof routes"). Lemma 4.18 of the paper
is false as printed; it enters only the proof of Proposition 1.4, and the Lean proof of
Theorem 1.2 avoids it (see [Errata and deviations](#errata-and-deviations), GL-E1).
A Palomar entry restating the five theorems for Comparator is in
[`Palomar/GirardinLam`](Palomar/GirardinLam).

## 8. Uniqueness for a constrained Hamilton–Jacobi equation (Calvez–Lam)

Folder [`Papers/CalvezLam/`](ReactionDiffusionLib/Papers/CalvezLam) — V. Calvez, K.-Y. Lam,
*Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi equation*,
[arXiv:1809.05317v1](https://arxiv.org/abs/1809.05317v1) (2018); published in Calc. Var. Partial
Differential Equations 59 (2020), Article 163
([doi:10.1007/s00526-020-01819-0](https://doi.org/10.1007/s00526-020-01819-0)). Theorem and page
numbers are those of arXiv:1809.05317v1; the
[folder README](ReactionDiffusionLib/Papers/CalvezLam/README.md) gives the numbering of the
journal version, quotes the Lean statements in full and shows the dependency graph of the
proofs. Lean names are in the namespace `CalvezLam`.

Setting: $\partial_t u + H(I(t), x, d_x u) = 0$, $\min_x u(t, \cdot) = 0$, $u(0, \cdot) = g$ on
$(0, T) \times \mathbb R^d$, with $H \in C^2$ strictly convex and superlinear in $p$ (H1), its
Lagrangian $L$ satisfying (L1)–(L4), $g$ satisfying (G), and $V$ the variational solution (1.4)
for a given $I$. Viscosity solutions for the measurable time dependence $t \mapsto H(I(t), x, p)$:
supersolutions as in Definition 13 of the paper, subsolutions as in Lions–Perthame (1987),
formulation (9), both imposed on every time subinterval.

* **Theorem 1** (p. 4). If $I_1, I_2$ have bounded variation on $(0, T)$ and their variational
  solutions satisfy $\min_x V_j(t, x) = 0$ for $t \in (0, T)$, then $I_1 = I_2$ a.e. and
  $V_1 = V_2$.
  `thm1` · [Lean](ReactionDiffusionLib/Papers/CalvezLam/Thm1.lean)
* **Theorem 2** (p. 5). For $I$ of bounded variation, $V$ is a locally Lipschitz viscosity
  solution on $[0, T) \times \mathbb R^d$ with $V(0, \cdot) = g$, and every locally Lipschitz
  viscosity solution $u \ge 0$ with $u(0, \cdot) = g$ equals $V$. The hypothesis $u \ge 0$ is the
  paper's "the solution is nonnegative by definition" (p. 5); without it uniqueness fails
  (CL-D1 in [Errata and deviations](#errata-and-deviations)).
  `thm2_v2` · [Lean](ReactionDiffusionLib/Papers/CalvezLam/Thm2_v2.lean)
* **Theorem 9** (pessimization principle, p. 13; Theorem 5 in the journal version). Under (L5),
  for every solution pair $(u, I)$ ($u$ a locally Lipschitz viscosity solution of the
  constrained problem, $I$ of bounded variation), $I$ agrees a.e. with a non-decreasing function.
  `thm5` · [Lean](ReactionDiffusionLib/Papers/CalvezLam/Thm5.lean)

A Palomar entry restating the three theorems for Comparator is in
[`Palomar/CalvezLam`](Palomar/CalvezLam).

## 9. Spreading of two and three competitors with several fronts (Liu–Liu–Lam)

Folder [`Papers/LiuLiuLam/`](ReactionDiffusionLib/Papers/LiuLiuLam) — Q. Liu, S. Liu, K.-Y. Lam,
*Asymptotic spreading of interacting species with multiple fronts I: a geometric optics approach*,
Discrete Contin. Dyn. Syst. 40 (2020), 3683–3714
([doi:10.3934/dcds.2020050](https://doi.org/10.3934/dcds.2020050),
[arXiv:1908.05025](https://arxiv.org/abs/1908.05025)); S. Liu, Q. Liu, K.-Y. Lam, *… II:
exponentially decaying initial data*, J. Differential Equations 303 (2021), 407–455
([doi:10.1016/j.jde.2021.09.023](https://doi.org/10.1016/j.jde.2021.09.023),
[arXiv:1908.05026](https://arxiv.org/abs/1908.05026)); Q. Liu, S. Liu, K.-Y. Lam, *Stacked
invasion waves in a competition–diffusion model with three species*, J. Differential Equations
271 (2021), 665–718 ([doi:10.1016/j.jde.2020.09.008](https://doi.org/10.1016/j.jde.2020.09.008),
[arXiv:1910.04217](https://arxiv.org/abs/1910.04217)). Numbers and pages are those of the arXiv
versions (I v2, II v3, III v2); the published version of III omits Theorem C. Lean names are in
the namespaces `LiuLiuLam.I`, `LiuLiuLam.II`, `LiuLiuLam.III`; the
[folder README](ReactionDiffusionLib/Papers/LiuLiuLam/README.md) quotes the Lean statements in
full and shows the dependency graph of the proofs.

Setting: I and II, the system $\partial_t u - \partial_{xx} u = u(1 - u - av)$,
$\partial_t v - d\,\partial_{xx} v = rv(1 - bu - v)$ with $0 \lt a, b \lt 1$ (weak competition) and
the coexistence state $(k_1, k_2)$, with compactly supported (I) or exponentially decaying (II)
data; III, the three-species system $\partial_t u_i - d_i\partial_{xx} u_i = r_i u_i(1 - \sum_j a_{ij} u_j)$
($a_{ii} = 1$, $d_2 = r_2 = 1$) under $d_3r_3 \lt 1 \lt d_1r_1$, $a_{21} \lt 1 \lt a_{12}$,
$a_{31} + a_{32} \lt 1$. Bounded classical solutions throughout.

* **I, Theorems 1.3 and 1.4** (I pp. 3–5). For $dr \gt 1$ the solution develops three fronts, at
  $2\sqrt{dr}$, at $\max\lbrace c_{\mathrm{LLW}}, c_{\mathrm{nlp}}\rbrace$ and at
  $-\tilde c_{\mathrm{LLW}}$, separating the states $(0,0)$, $(0,1)$, $(k_1,k_2)$, $(1,0)$; for
  $dr = 1$ two fronts, at $2$ and $-\tilde c_{\mathrm{LLW}}$.
  `I.thm1_3`, `I.thm1_4` · [Lean (1.3)](ReactionDiffusionLib/Papers/LiuLiuLam/I/Thm1_3.lean) · [Lean (1.4)](ReactionDiffusionLib/Papers/LiuLiuLam/I/Thm1_4.lean)
* **II, Theorems 1.3 and 1.5** (II pp. 6–8). For exponentially decaying data the fronts are at
  $\sigma_1$, $\max\lbrace c_{\mathrm{LLW}}, \hat c_{\mathrm{nlp}}\rbrace$ and
  $-\max\lbrace \tilde c_{\mathrm{LLW}}, \sigma_3\rbrace$ if $\sigma_1 \gt \sigma_2$; if
  $\sigma_1 = \sigma_2$ the middle state $(0,1)$ disappears (the Tang–Fife invasion mode).
  `II.thm1_3`, `II.thm1_5` · [Lean (1.3)](ReactionDiffusionLib/Papers/LiuLiuLam/II/Thm1_3.lean) · [Lean (1.5)](ReactionDiffusionLib/Papers/LiuLiuLam/II/Thm1_5.lean)
* **III, Theorem 1.2** (III pp. 3–4). If $\hat c_{\mathrm{LLW}} = 2\sqrt{1-a_{21}}$ and
  $\sigma_3(\lambda) \lt \hat s_{\mathrm{nlp}}(2\sqrt{d_1r_1})$, the two faster species spread at
  $c_1 = 2\sqrt{d_1r_1}$ and $c_2 = \hat s_{\mathrm{nlp}}(c_1)$, and $u_3$ stays behind
  $\sigma_3(\lambda)$.
  `III.thm1_2` · [Lean](ReactionDiffusionLib/Papers/LiuLiuLam/III/Thm1_2.lean)
* **III, Theorem A** (III pp. 5–6). Under $(\mathrm{H}_{c_1,c_2,\lambda})$, $d_1 = 1$ and
  $a_{31}a_{12} \le a_{32}$: the speeds of the third species satisfy
  $2\sqrt{d_3r_3(1-a_{31}-a_{32})} \le \underline{c}_3 \le \overline{c}_3 \le \max\lbrace s_{\mathrm{nlp}}, c_{\mathrm{LLW}}\rbrace \lt c_2$,
  with the limits in each zone, and $\underline{c}_3 = \overline{c}_3 = s_{\mathrm{nlp}}$ if
  $s_{\mathrm{nlp}} \ge c_{\mathrm{LLW}}$.
  `III.thmA` · [Lean](ReactionDiffusionLib/Papers/LiuLiuLam/III/ThmA.lean)
* **III, Theorem B** (III p. 6). If $a_{13}, a_{23} \gt 1$, then
  $\underline{c}_3 \ge 2\sqrt{d_3r_3}\sqrt{1-a_{31}-a_{32}}$ and $u_3$ takes over behind
  $\underline{c}_3$.
  `III.thmB` · [Lean](ReactionDiffusionLib/Papers/LiuLiuLam/III/ThmB.lean)
* **III, Theorem C** (III pp. 6–7). The explicit formula (1.17)–(1.18) for $s_{\mathrm{nlp}}$,
  the free boundary point of the variational inequality (1.9), under the hypothesis
  $\sigma_3(\lambda) \lt c_2$ (see LLL-E1 below).
  `III.thmC` · [Lean](ReactionDiffusionLib/Papers/LiuLiuLam/III/ThmC.lean)

Minimal wave speeds and the maximal and minimal spreading speeds are expressed through the sets
of speeds whose infimum or supremum they are. Most proofs follow routes different from the
papers' (folder README, "Proof routes"). A Palomar entry restating the eight theorems for
Comparator is in [`Palomar/LiuLiuLam`](Palomar/LiuLiuLam).

## 10. The Lam–Lou book: maximum principles, principal eigenvalues and the logistic equation

Folder [`LamLou/`](ReactionDiffusionLib/LamLou) — K.-Y. Lam, Y. Lou, *Introduction to
Reaction-Diffusion Equations: Theory and Applications to Spatial Ecology and Evolutionary
Biology*, Springer, Cham, 2022 ([doi:10.1007/978-3-031-20422-7](https://doi.org/10.1007/978-3-031-20422-7)).
The formalization of the book is a growing part of this library: each numbered result is a Lean
statement, or several for results with several parts (hypotheses only weakened or encoded
equivalently) in the namespace
`ReactionDiffusionLib.LamLou`, and results are added as their proofs are finished. The
[folder README](ReactionDiffusionLib/LamLou/README.md) lists all 129 statements with their Lean
names and gives the status of the whole book.

* **Chapter 1** (all numbered results of §§1.1–1.3): the maximum principle, comparison and Hopf
  lemma for parabolic equations with oblique boundary conditions, generalized sub- and
  supersolutions, the Harnack inequality (Theorem 1.2.6, in the uniform form of Húska (2006)),
  Krylov–Safonov estimates, the Krein–Rutman theorem, and the principal eigenvalue of elliptic
  oblique problems with its dependence on the diffusion rate.
* **Chapter 2** (all of §§2.1–2.3): the principal eigenvalue of periodic-parabolic problems
  (Theorem 2.1.1), its bounds, limits and monotonicity in the diffusion rate and the frequency
  (§2.2), and two periodic competition systems in which the diffusion rates or the time scale
  decide which species persists (Theorems 2.3.1, 2.3.2).
* **Chapter 3** (all of §§3.1–3.3): maximum and comparison principles and the principal
  eigenvalue for cooperative and competitive systems.
* **Chapter 4** (in part): the Harnack inequality, decomposition and exponential separation of
  Theorem 4.2.2, Remarks 4.2.3, 4.3.2, Lemma 4.3.1, Corollary 4.3.3.
* **Chapter 5** (eleven statements): the dichotomy for the diffusive logistic equation
  (Proposition 5.2.1, Theorem 5.2.2, Remark 5.2.3), persistence and extinction for a nonconstant
  growth rate (Theorem 5.2.4), the limits of the positive equilibrium in the diffusion rate
  (Theorem 5.2.5), total population versus total resource (Corollary 5.2.6), and Remark 5.1.3,
  Propositions 5.1.6 (first part), 5.1.12, Corollary 5.1.9.
* **Appendices**: §B.3 (Krein–Rutman, Theorems B.3.1, B.3.2, B.3.4), all of Appendix C
  (subhomogeneous dynamics), §E.1 (abstract competition systems, discrete time); and statements
  modelled on Húska (2006), Lemmas 3.1, 3.2, 3.5 and Propositions 3.6, 3.7.

The proofs include interior parabolic Schauder estimates with constant and variable Hölder
coefficients (`LamLou/Internal/ParabolicSchauder/`). Statements whose proofs are not finished
(Theorems 4.1.2, 4.1.4, 4.3.4, the existence and uniqueness part of 4.2.2, Theorem 5.1.2, Propositions 5.1.6
(second part), 5.1.8, 5.1.13) are not published. Corrections to the book are collected in the
[errata](ReactionDiffusionLib/LamLou/lamlou_errata.pdf); those the Lean statements depend on are
LL-E1–LL-E14 below.

## Layout

All folders are under `ReactionDiffusionLib/`. Folders named `Internal/` hold the proofs; their
declarations are not part of the stable interface.

### Earlier folders

Each of these folders has its own README giving the exact source (paper, theorem) and saying
whether the full result or only the case used is proved.

| Folder | Content | Source |
| --- | --- | --- |
| `Foundations/` (`ComPrinSuperSub/`, `HeatKernelDuhamel/`, `CauchyProblemRegularity/`, `StrongMaxPrinCoopSys/`, `LinearODETools/`, `SharedDefs/`) | comparison principles and generalized super/subsolutions; heat kernel and Duhamel formula; Cauchy theory; maximum principles for cooperative systems; regularity and compactness; ODE tools; shared definitions | textbook material |
| `HeatExpTailAheadOfFront/` | exponential tails ahead of the front, for the linear equation `ψ_t − ψ_xx = (1 − a)ψ` and for the logistic equation `w_t − w_xx = w(1 − a − w)` | Bouin–Lam–Wu, Lemmas B.1 and B.2(i) (arXiv:2610.26702); the proof of B.2(i) uses Lam–Wu, Prop. 3.1 (arXiv:2509.11521) |
| `BerestyckiFangForcedWaves/` | forced waves of speed `2` in a shifting environment: the ordered continuum of forced profiles | Berestycki–Fang (2018), Theorems 1.1 and 1.4, case `c = 2` |
| `HalfLineOscillatorSpectralGap/` | a spectral gap for the half-line harmonic oscillator with inverse-square potential (constant `1/80` for `𝔞 = 0`; not sharp) | own proof; sharp constant: Teschl (2014), Thm 8.5 |
| `KPPTravelingWaves/` | KPP travelling waves: existence at critical and supercritical speed, shape, uniqueness up to translation | Kolmogorov–Petrovsky–Piskunov (1937); Fisher (1937); Aronson–Weinberger (1978) |
| `LVTravelingWaves/` | travelling waves of the Lotka–Volterra competition system: waves at faster speeds, strict monotonicity, tail asymptotics, a corrector | Volpert–Volpert–Volpert (1994); Kan-on (1995); Morita–Tachibana (2009); Girardin–Lam (2019) |
| `LiouvilleKPPAndLV/` | logistic bounds for entire scalar sub/supersolutions; entire Lotka–Volterra solutions with positive infima are constant | Girardin–Lam (2019); Liu–Liu–Lam (2020) |

There is no umbrella module; `lake build` builds every module of the library.

#### Deviations from the sources

[`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) records where the Lean
statements differ from the cited sources: 8 deviations (one per source, two for
Lam–Wu). The main ones:

* **Spectral gap.** `halfLineForm_spectralGap` gives the half-line oscillator some positive
  gap constant `γ` (the proof uses `γ = 1/(16(4p+1))`); the case `𝔞 = 0`
  (`halfLineForm_spectralGap_zero`) is stated with the explicit constant `1/80`. The sharp
  constant `1` is not formalized.
* **Forced waves.** Berestycki–Fang, Theorems 1.1 and 1.4, are proved for speed `2`, reaction
  term `u(g(x) − u)` and a `C¹` environment.
* **Lotka–Volterra waves.** The faster-wave theorem, the tail asymptotics and the corrector are
  stated for strictly monotone waves; the last two also assume exponential bounds on `U`.
* **Logistic tail.** The library states Bouin–Lam–Wu, Lemma B.2(i)
  (`logistic_rightTail_asymptotics`), whose proof combines Lam–Wu, Proposition 3.1 (here for
  `f(w) = w(1 − a − w)`), with Lemma B.1; the statements (3.1)–(3.3) of Proposition 3.1 are not
  formalized as such, and Lam–Wu, Lemma 3.3, is replaced by an analogue with different
  hypotheses.

All solutions are classical (or, for the Cauchy problem, mild and strong solutions in explicit
classes); see the record for the conventions.

### Textbook and PDE-theory folders

| Folder | Content | Source |
| --- | --- | --- |
| `GilbargTrudinger/` | §6.7, Other boundary conditions; the oblique derivative problem (Theorem 6.26, Lemmas 6.27–6.29, Theorems 6.30–6.31 and the remark after 6.31), §9.7, A local maximum principle (Theorem 9.20, Corollary 9.21, (9.51)), and §9.8, Hölder and Harnack estimates (Theorem 9.22, Lemma 9.23, Corollaries 9.24–9.25), for strong solutions, with the definitions they use | D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, reprint of the 1998 ed., Springer, 2001 |
| `ObliqueProblem/` | a Schauder estimate near a curved `C^{2,α}` boundary portion for the oblique derivative problem (a local form of GT Theorem 6.30, `Ω` possibly unbounded), and unique solvability of `(L − μ)u = f`, `γu + β·Du = φ` for large shifts `μ` | own statements built on GT §6.7 |
| `EllipticOblique/` | the elliptic oblique/Robin problem on a bounded `C^{1,1}` domain: unique solvability in `W^2_p` and the a priori estimate for `λ ≥ λ₀` (`elliptic_obliqueRobin_W2p`), and the version with boundary coefficients given on `∂Ω` only (`elliptic_obliqueRobin_W2p_of_frontier`) | own statements, modelled on Krylov §9.3 |
| `Krylov/` | Chapter 1 (the class `W^2_p(ℝ^d)`), Chapter 2 (Lemmas 2.1.1, 2.1.7, 2.2.11 (i)–(ii), Theorems 2.1.6, 2.2.8, 2.2.12, density of `C_0^{1,2}` in `W^{1,2}_p`), Chapter 3 (filtrations of partitions, maximal and sharp functions: Examples 3.1.2–3.1.3, Lemmas 3.1.6, 3.2.9, Theorems 3.2.4, 3.2.10 (Fefferman–Stein), 3.3.1, 3.3.2, Corollaries 3.2.1, 3.2.3, 3.3.3, Remark 3.2.12), Chapter 4 (Lemma 4.2.5, Theorems 4.2.6, 4.3.8, 4.3.12), with the definitions they use | N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate Studies in Mathematics 96, AMS, 2008 |
| `ParabolicOblique/` | the parabolic oblique/Robin problem on a bounded `C^{1,1}` cylinder: `W^{1,2}_p` estimate and unique solvability for `λ ≥ λ₀` (`parabolic_obliqueRobin_W12p`), and the initial-value problems with zero and with general initial value (`parabolic_obliqueRobin_ivp_zeroInitial`, `parabolic_obliqueRobin_ivp`) | own statement, extending Krylov, Theorem 4.3.8, and the elliptic oblique theory of Krylov §9.3 |
| `ParabolicEmbedding/` | the parabolic Sobolev embedding `W^{2,1}_p(Q_T) ↪ C^{m,m/2}(Q̄_T)` on a bounded `C²` cylinder (`parabolic_sobolev_embedding`) on the whole space (`parabolic_sobolev_embedding_wholeSpace`), and the bounds `‖Du‖_{L^q} ≤ C‖u‖_{W^{2,1}_p}` (`parabolic_sobolev_embedding_gradient`) and `‖u‖_{L^{q₁}} ≤ C‖u‖_{W^{2,1}_p}` (`parabolic_sobolev_embedding_lp`) | Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese), Peking University Press, 2003, Ch. 2, Theorems 2.3 and 3.4 (formulation); whole space: own formulation with Chen's norms |
| `ParabolicSobolev/` | internal: Campanato and Poincaré steps of the embedding | |
| `Competition/` | the minimal speed of monotone Lotka–Volterra waves: its existence and the bounds `2√(1 − a) ≤ c⋆ ≤ 2` (`exists_minimal_lvWave_speed`), `c⋆ < 2` (`cLLW_lt_two`), the fast tail of a pushed minimal wave (`minimal_lvWave_fast_tail`), waves of speed `c ≥ 2` are not thin (`lvWave_not_thin_of_two_le`) | K.-Y. Lam, [`c_LLW < 2`](https://www.asc.ohio-state.edu/lam.184/paper/cLLW-less-than-2.pdf) (note, 2026), Theorem 3.4, Proposition 3.2, Lemma 3.3; minimal speed: Volpert–Volpert–Volpert (1994), Ch. 3, Theorem 4.2 |
| `Papers/GirardinLam/` | spreading of two competitors into open space: the three regimes of Theorem 1.1 (`thm1_1_i`, `thm1_1_ii`, `thm1_1_iii`), the necessary condition `f(c₂) ≤ c₁` (`thm1_2`) and generalized propagating terraces (`thm1_3`); a [folder README](ReactionDiffusionLib/Papers/GirardinLam/README.md) with the statements and the dependency graph | L. Girardin, K.-Y. Lam, Proc. London Math. Soc. (3) 119 (2019), 1279–1335, Theorems 1.1–1.3 |
| `Papers/CalvezLam/` | uniqueness for the constrained Hamilton–Jacobi equation: Theorem 1 (`thm1`), Theorem 2 with uniqueness among solutions `u ≥ 0` (`thm2_v2`) and the pessimization principle, Theorem 9 (`thm5`), with the definitions they use; a [folder README](ReactionDiffusionLib/Papers/CalvezLam/README.md) with the statements and the dependency graph | V. Calvez, K.-Y. Lam, arXiv:1809.05317v1, Theorems 1, 2 and 9; Calc. Var. PDE 59 (2020), Article 163 |
| `Papers/LiuLiuLam/` | spreading of two and three competitors with several fronts: I, Theorems 1.3–1.4 (`I.thm1_3`, `I.thm1_4`), II, Theorems 1.3 and 1.5 (`II.thm1_3`, `II.thm1_5`), III, Theorems 1.2, A, B, C (`III.thm1_2`, `III.thmA`, `III.thmB`, `III.thmC`); a [folder README](ReactionDiffusionLib/Papers/LiuLiuLam/README.md) with the statements and the dependency graph | Q. Liu, S. Liu, K.-Y. Lam, arXiv:1908.05025v2, arXiv:1908.05026v3, arXiv:1910.04217v2 (published in Discrete Contin. Dyn. Syst. 40 (2020); J. Differential Equations 303 (2021); J. Differential Equations 271 (2021)) |
| `Spreading/` | the maximal and minimal spreading speeds of a density, as the sets `upperSpeedSet`, `lowerSpeedSet` | Hamel–Nadin (2012), Definition 1.2, as used in Liu–Liu–Lam III |
| `Viscosity/` | viscosity sub- and supersolutions of `∂ₜu + F(t, x, Dₓu) = 0` for Hamiltonians measurable in `t`, and the Legendre transform, used by `Papers/CalvezLam/`; and viscosity solutions of the variational inequality `min{ρ − sρ' + d(ρ')² + R(s), ρ} = 0` in the speed variable (`IsSpeedVISolution`) | Lions–Perthame (1987), formulation (9); Calvez–Lam, Definition 13; Liu–Liu–Lam III, Definition 2.1 |
| `Proof/` | one proof module per main theorem of the textbook folders, of `Competition/`, of `Papers/` and of `LamLou/` (see "How the main statements are organised") | |

`LamLou/` contains the proved parts of the Lam–Lou book (Chapters 1–3, parts of Chapters 4 and 5, Appendices B, C, E §E.1), statements modelled on Húska (2006), and the internal tools of their proofs; statements whose proofs are not finished are added later ([results, status and roadmap](ReactionDiffusionLib/LamLou/README.md)).

### How the main statements are organised

Each main statement of the textbook folders, of `Competition/`, of `Papers/` and of `LamLou/` is in
its own file, with a docstring quoting the printed statement (for the Lam–Lou book, restating it,
with short quotations) and listing every encoding choice and every difference from the print. The
statement was fixed and reviewed against its source before its proof was written; its proof is a
single line `by exact ReactionDiffusionLib.Proof.<name> …` that calls the proof module
`ReactionDiffusionLib/Proof/<File>.lean`, which proves exactly the same type. The definitions
the statements use are in the same folders (one definition per file).

## Book indexes

[`docs/GT_INDEX.md`](docs/GT_INDEX.md) and [`docs/KRYLOV_INDEX.md`](docs/KRYLOV_INDEX.md) list
the numbered results of Gilbarg–Trudinger and Krylov and say, for each one, whether and where it
is formalized (in this library, in Mathlib, in PaperLib or in Tau Ceti).

See also: [Elliptic and parabolic estimates in Lean: where to find each Gilbarg–Trudinger
result](https://www.asc.ohio-state.edu/lam.184/gt.html).

## Errata and deviations

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) records where the Lean
statements of the textbook and PDE-theory folders, of `Papers/` and of `LamLou/` differ from the printed
sources: 20 errata (Gilbarg–Trudinger 1, Girardin–Lam 1, Calvez–Lam 1, Liu–Liu–Lam 3,
Lam–Lou 14) and 72 deviations (Gilbarg–Trudinger 8, Krylov 7, Chen 5, Girardin–Lam 7, Calvez–Lam 5,
Liu–Liu–Lam 10, Lam–Lou 26, own statements 4). The main items:

* **Dimension and domains.** Gilbarg–Trudinger's standing assumption `n ≥ 2` is replaced by
  `n ≥ 1`; domains need not be connected unless the statement needs it; symmetry of `aⁱʲ` is not
  assumed.
* **Corollary 9.24 (GT-E1).** Gilbarg–Trudinger print estimate (9.62) for the normalisation
  `λ = 1` used in the proof of Theorem 9.22; by scaling, the general form has the factor `λ⁻¹` in
  `k̄`, and the Lean statement is this general form.
* **Normalisations made explicit.** Where Gilbarg–Trudinger normalises a constant in the proof
  (`|b| = 1` in Theorem 6.26), the Lean statement carries the normalisation explicitly.
* **Constants.** In Krylov's Remark 3.2.12 the constant depends on `p`, `q` and the constant
  `N₀` of the filtration (fixed throughout the section).
* **Girardin–Lam, Lemma 4.18 (GL-E1).** The interface asserted by Lemma 4.18 does not exist for
  large times (the profile `χ_c` decays more slowly than the lemma uses). The lemma enters only
  the proof of Proposition 1.4, used for Theorem 1.2; the Lean proof of Theorem 1.2 uses a
  modified profile `χ̂` and the theorems hold as stated. An erratum by the authors is
  in preparation.
* **Calvez–Lam (CL-E1, CL-D1).** The hypothesis `u ≥ 0` (or `u` bounded below) on viscosity
  solutions is implicit throughout the paper and is missing from the printed statement of
  Proposition 14 (a typo, CL-E1). The formalization does not use Proposition 14. Theorem 2 is
  formalized with the hypothesis `u ≥ 0` accordingly ("the solution is nonnegative by definition",
  p. 5; CL-D1), without which its uniqueness clause fails (an explicit example is given in the
  record).
* **Liu–Liu–Lam III (LLL-E1–E3).** Theorem C needs the hypothesis `σ₃(λ) < c₂` of
  Definition 1.4(i), which the authors assumed implicitly; without it the formula (1.17) can be
  negative. The Lean statement includes it. In the proof of Lemma 3.12 the cap `(1 − a₂₁)/2`
  should be `1 − a₂₁`, and in Proposition A.4 the `sup` of display (A.2) should be `inf`; both
  are corrected in the Lean proof of Theorem A, which holds as stated.
* **Lam–Lou (LL-E1–E14).** The corrections of the book's errata that the Lean statements depend
  on, among them: regularity of the boundary coefficients in Theorem 1.3.6 and Corollary 1.2.4;
  the spectral gap of Theorems 2.1.1 and 3.2.2 holds for the eigenvalues outside
  `λ_1 + (2πi/T)ℤ`; the range of `ε` in Lemma 1.1.8 and the dependence of the constant in
  Theorem 1.2.7; irreducibility on every time slice in Remark 3.1.3; added sign and regularity
  conditions in Theorems 3.1.5, 3.3.1, 3.3.4 and Corollaries C.1.4, C.2.2; the boundary points in
  Lemma C.1.2(3); `m` nonconstant in Corollary 5.2.6.
  The full errata of the book are in `LamLou/lamlou_errata.pdf`.
* **Proof routes.** Some proofs follow a different route from the book (for example the
  `L_p` estimate of Krylov's Theorem 4.3.8 (i) by a dissipativity argument); the statements are
  unaffected.

The deviations of the earlier folders are in [`docs/DEVIATIONS.md`](docs/DEVIATIONS.md) (see
also [above](#deviations-from-the-sources)).

## Building

Lean `v4.36.0` (`lean-toolchain`). Dependencies, pinned in `lake-manifest.json`: Mathlib
`v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) and Tau Ceti
(`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`). The modules of PaperLib
([google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), rev
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`) that the library uses are included unchanged under
[`vendor/PaperLib`](vendor/PaperLib) (Apache 2.0; see its README and [`NOTICE`](NOTICE)). With
[elan](https://github.com/leanprover/elan) installed:

```sh
git clone https://github.com/kylamadrian-hub/ReactionDiffusionLib.git
cd ReactionDiffusionLib
lake exe cache get   # download the compiled Mathlib
lake build           # builds the vendored PaperLib modules and Tau Ceti the first time
```

The first build compiles the vendored PaperLib modules and the parts of Tau Ceti that the library
imports; this takes considerably longer than the library itself.

## Checking

* **Build.** `lake build` checks every proof.
* **Axiom audit.** After `lake build`, run `python3 scripts/axiom_audit.py`. It generates a Lean
  file under `.lake/axiom_audit/` that imports every module, checks that every declaration of the
  library depends only on `propext`, `Classical.choice` and `Quot.sound` (a `sorry` would show up
  as the axiom `sorryAx`), checks that every declaration named in the folder READMEs exists, and
  prints its axioms. It exits with status 0 if the audit passes.
* **Forbidden tokens.** `scripts/forbidden_tokens.sh` greps the sources for `sorry`, `admit`,
  `native_decide` and `axiom` declarations.
* **Kernel replay.** Lean's `leanchecker` re-checks the declarations of a compiled module in the
  kernel, on top of the module's imports. Replay the modules one at a time, for example

  ```sh
  lake env leanchecker ReactionDiffusionLib.KPPTravelingWaves.WaveUniqueUpToTranslation
  ```

  or all of them in turn:

  ```sh
  find ReactionDiffusionLib -name '*.lean' | sed 's/\.lean$//; s|/|.|g' | sort |
    while read -r m; do echo "$m"; lake env leanchecker "$m" || exit 1; done
  ```

  Do not pass a folder or package name (such as `ReactionDiffusionLib`): `leanchecker` then
  replays every module with that prefix in parallel, which needs far more memory.
* **Statement check.** Each main statement was fixed and approved before its proof was written;
  these checks confirm that the published statements are, byte for byte, the fixed ones and that
  each proof is a one-line call to its proof module. `frozen-manifest.json` lists each main statement of the textbook folders and of
  `Competition/` and each definition it uses (127 entries), with its source location and the sha256 hashes of its bytes
  and of its elaborated type. `python3 scripts/check_frozen_anchors.py --root . --manifest
  frozen-manifest.json` checks the bytes and that each proof is the one-line call to its proof
  module (`python3 scripts/test_guard.py` is the checker's self-test); `scripts/check.sh` adds the
  module check, the build of these modules and the comparison of the elaborated hashes
  (`scripts/abi_dump.py`), including those of the PaperLib and Tau Ceti definitions they use.

Continuous integration runs on every push and pull request to `main`:
`.github/workflows/ci.yml` runs the forbidden-token check, the module check, the statement
guard and its self-test, the build, the axiom audit and `scripts/check.sh`;
`.github/workflows/kernel-replay.yml` then replays every module of the same commit with
`leanchecker`, one module per process (pull requests from forks: CI only).

## How this was made

The mathematics comes from the sources cited in each file and in this README. Claude (Anthropic)
wrote the Lean formalization under the supervision of Adrian Lam, who chose and approved every
formal statement. Lean checks every proof. Where a formal proof follows a different route from its
source, this is recorded in docs/ERRATA-AND-DEVIATIONS.md and docs/DEVIATIONS.md.

Lean checks the proofs, but the formal statements were chosen and approved by hand, so a statement
may say something different from what was intended, or from its source. If you find a theorem
whose formal statement should be changed (for example a missing case, an unnecessary hypothesis or
a different reading of the source), please open an issue on GitHub.

## Acknowledgements

Some proofs adapt code from PaperLib and Tau Ceti (Apache 2.0); the files concerned carry a
"Portions copyright" line in their headers and are listed in [`NOTICE`](NOTICE). The PaperLib
modules the library uses are included unchanged under [`vendor/PaperLib`](vendor/PaperLib).

## Citation

To cite the library:

```bibtex
@software{ReactionDiffusionLib,
  author = {Lam, King-Yeung},
  title  = {{ReactionDiffusionLib}: a {Lean} 4 library on reaction--diffusion equations},
  url    = {https://github.com/kylamadrian-hub/ReactionDiffusionLib},
  year   = {2026}
}
```

The results of `HeatExpTailAheadOfFront` formalize Lemmas B.1 and B.2(i) of Bouin–Lam–Wu
(arXiv:2610.26702); the proof of Lemma B.2(i) uses Proposition 3.1 of Lam–Wu (arXiv:2509.11521).
The linear theory of the textbook folders is part of the groundwork for the formalization of the
papers of Bouin, Lam and Wu (arXiv:2610.26702 and arXiv:2612.13373):

* É. Bouin, K.-Y. Lam, C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting
  environments and competition systems*, arXiv:2610.26702 (Lemmas B.1 and B.2(i));
* É. Bouin, K.-Y. Lam, C.-H. Wu, *Enhanced front corrections in shifting environments with heavy
  tails*, arXiv:2612.13373;
* K.-Y. Lam, C.-H. Wu, *On the logarithmic correction of transition fronts in shifting
  environments*, Indiana Univ. Math. J. (to appear), arXiv:2509.11521 (Proposition 3.1).

The textbooks formalized in the new folders:

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001;
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, American Mathematical Society, 2008;
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese), Peking University Press, 2003.

The results of `Competition/`:

* K.-Y. Lam, *`c_LLW < 2`: a strict upper bound for the minimal speed of Lotka–Volterra
  competition waves*, note, December 2026, https://www.asc.ohio-state.edu/lam.184/paper/cLLW-less-than-2.pdf
  (Theorem 3.4, Proposition 3.2, Lemma 3.3);
* L. Roques, Y. Hosono, O. Bonnefon, T. Boivin, *The effect of competition on the neutral
  intraspecific diversity of invasive species*, J. Math. Biol. 71 (2015), 465–489 (Conjecture 1).

The results of `Papers/GirardinLam/`:

* L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of
  monostable two-species competition–diffusion systems*, Proc. London Math. Soc. (3) 119 (2019),
  no. 5, 1279–1335, doi:10.1112/plms.12270, arXiv:1803.00454 (Theorems 1.1–1.3).

The results of `Papers/CalvezLam/` (theorem numbers of arXiv:1809.05317v1):

* V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
  equation*, arXiv:1809.05317v1 (2018) (Theorems 1, 2 and 9); Calc. Var. Partial Differential
  Equations 59 (2020), Article 163, doi:10.1007/s00526-020-01819-0.

The results of `Papers/LiuLiuLam/`:

* Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I:
  a geometric optics approach*, Discrete Contin. Dyn. Syst. 40 (2020), no. 6, 3683–3714,
  doi:10.3934/dcds.2020050, arXiv:1908.05025 (Theorems 1.3, 1.4);
* S. Liu, Q. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts II:
  exponentially decaying initial data*, J. Differential Equations 303 (2021), 407–455,
  doi:10.1016/j.jde.2021.09.023, arXiv:1908.05026 (Theorems 1.3, 1.5);
* Q. Liu, S. Liu, K.-Y. Lam, *Stacked invasion waves in a competition–diffusion model with three
  species*, J. Differential Equations 271 (2021), 665–718, doi:10.1016/j.jde.2020.09.008,
  arXiv:1910.04217 (Theorems 1.2, A, B; Theorem C is in the arXiv version only).

The results of `LamLou/`:

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations: Theory and Applications to
  Spatial Ecology and Evolutionary Biology*, Lecture Notes on Mathematical Modelling in the Life
  Sciences, Springer, Cham, 2022, doi:10.1007/978-3-031-20422-7 (Chapters 1–3; Chapter 4 in
  part; Chapter 5, eleven statements; Appendices B §B.3, C, E §E.1);
* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), 541–557 (Lemmas 3.1, 3.2, 3.5,
  Propositions 3.6, 3.7, our statements modelled on them).

The folder READMEs give the references for the other folders.

## License

Apache 2.0; see `LICENSE` and `NOTICE`.
