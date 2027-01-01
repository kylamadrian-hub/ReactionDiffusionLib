# Errata and deviations

This record lists where the Lean statements of the folders `GilbargTrudinger/`, `Krylov/`,
`ParabolicEmbedding/`, `ObliqueProblem/`, `ParabolicOblique/`, `EllipticOblique/`,
`Papers/GirardinLam/`, `Papers/CalvezLam/`, `Papers/LiuLiuLam/`, `Viscosity/` and `LamLou/` differ from the printed sources, and why. An **erratum** is a printed
statement that is false as written; it is listed only when the evidence is a counterexample.
Everything else, including conventions that the source fixes elsewhere (a standing assumption, a
normalisation stated in a proof) and different proof routes, is a **deviation**. A missing argument
that the formalization supplies for a true step is a deviation (proof supplement), not an erratum.
For Liu–Liu–Lam III the record also lists as errata a wrong constant in a proof and a misprint in
a proposition used in a proof, which the formal proof corrects (LLL-E2, LLL-E3); they affect no
theorem. Locations are printed page numbers of the pinned editions (for Girardin–Lam, of the
journal version; for Calvez–Lam, of arXiv:1809.05317v1; for Liu–Liu–Lam, of the arXiv versions;
for Lam–Lou, of the Springer edition):

* GT: D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001;
* Krylov: N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008;
* Chen: Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese), Peking University Press, 2003;
* GL: L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of
  monostable two-species competition–diffusion systems*, Proc. London Math. Soc. (3) 119 (2019),
  no. 5, 1279–1335 (arXiv:1803.00454v5; same numbering);
* Calvez–Lam: V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained
  Hamilton–Jacobi equation*, arXiv:1809.05317v1 (2018) (journal version: Calc. Var. Partial
  Differential Equations 59 (2020), Article 163).
* LLL: Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
  fronts I: a geometric optics approach*, arXiv:1908.05025v2 (Discrete Contin. Dyn. Syst. 40
  (2020), 3683–3714); *… II: exponentially decaying initial data*, arXiv:1908.05026v3
  (J. Differential Equations 303 (2021), 407–455); *Stacked invasion waves in a
  competition–diffusion model with three species*, arXiv:1910.04217v2 (J. Differential Equations
  271 (2021), 665–718; this version omits Theorem C);
* Lam–Lou: K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations: Theory and
  Applications to Spatial Ecology and Evolutionary Biology*, Lecture Notes on Mathematical
  Modelling in the Life Sciences, Springer, Cham, 2022.

Entries are counted once even when they recur in several statements. Every main theorem of
these folders is proved from Mathlib, PaperLib and Tau Ceti with the axioms `propext`,
`Classical.choice`, `Quot.sound` only; the errata that affect a main theorem are LLL-E1 and
LL-E1–LL-E14, and the Lean statements include the corrections.

| Source | Errata | Deviations |
| --- | --- | --- |
| Gilbarg–Trudinger | 1 | 8 |
| Krylov | 0 | 7 |
| Chen | 0 | 5 |
| Girardin–Lam | 1 | 7 |
| Calvez–Lam | 1 | 5 |
| Liu–Liu–Lam | 3 | 10 |
| Lam–Lou (incl. statements modelled on Húska 2006) | 14 | 26 |
| Own statements (`ObliqueProblem/`, `ParabolicOblique/`, `EllipticOblique/`, whole-space embedding) | — | 4 |
| **Total** | **20** | **72** |

## Gilbarg–Trudinger

### Errata

1. **GT-E1. Corollary 9.24, (9.62), p. 250: missing factor `λ⁻¹` in `k̄`.** Printed:
   "`k̄ = ‖f − cu‖_{n;B₀}`", with `C = C(n, γ, νR₀²)`, `α = α(n, γ, νR₀²)`. Correction:
   `k̄ = λ⁻¹‖f − cu‖_{n;B₀}`, `λ` the ellipticity constant, as in (9.48), (9.50), (9.52) (`R/λ`)
   and in Theorem 8.22 (`k = λ⁻¹(…)`); the printed form is the normalisation `λ ≡ 1` made inside
   the proof of Theorem 9.22 (p. 246). Evidence: `L = tΔ` satisfies (9.47) with `γ = 1`, `ν = 0`
   for all `t > 0`; for `u_ρ = φ(·/ρ)`, `f = tΔu_ρ`, `B₀ = B₁`, `R = 2ρ`, the printed (9.62)
   reads `1 ≤ C(2ρ)^α(1 + tρ⁻¹‖Δφ‖_n)`, and `t → 0` gives `1 ≤ C(2ρ)^α`, false for small `ρ`.
   The Lean statement `gt_cor_9_24` uses the corrected constant.

### Deviations

(GT-D3 became the erratum GT-E1; the other identifiers are unchanged.)

1. **GT-D1. Dimension (all statements of §6.7 and §§9.7–9.8).** GT's standing assumption `n ≥ 2`
   (p. 9) is replaced by `n ≥ 1` (Lemma 9.23: no restriction). Weaker hypothesis; the statements
   become more general.
2. **GT-D2. Domains and coefficients.** `Ω` is an open set, not necessarily connected (GT's
   "domain", p. 9, is connected), except in the remark after Theorem 6.31 (p. 130), where
   connectedness is used and stated. Symmetry `aⁱʲ = aʲⁱ` ((6.1), (9.1)) and, in §§9.7–9.8,
   measurability of the coefficients are not assumed. Weaker hypotheses.
3. **GT-D4. Theorem 6.26 (p. 123) and Lemmas 6.27–6.28 (p. 125): normalisation of `b`.** GT
   normalises `|b| = 1` ((6.61), p. 121) and, for `|b| ≠ 1`, replaces `a` by `a/|b|` and `bₙ` by
   `bₙ/|b|` (p. 123). The Lean statements are for the normalised condition
   `(a/|b|)u + (b/|b|)·Du = φ/|b|`, so the `φ`-term of (6.65) carries the factor `1/|b|`; with
   `C = C(n, α, bₙ/|b|)` the estimate cannot hold otherwise (as `b = εeₙ` with `ε → 0`
   shows; not a Lean theorem).
4. **GT-D5. Gradient up to the boundary (§6.7).** `u ∈ C¹(Ω ∪ T)` is encoded by an explicit
   continuous extension `Du` of the derivative from `Ω` to `Ω ∪ T`; the boundary condition uses
   this extension. In Theorem 6.31 and its remark the uniqueness class `C(Ω̄) ∩ C²(Ω)` with a
   continuous gradient extension to `Ω̄` is larger than GT's `C^{2,α}(Ω̄)`.
5. **GT-D6. Norms and constants (§6.7).** The weighted norms on the left of (6.65), (6.73) and of
   Theorem 6.30 are bounded part by part (`R|Du|₀`, `R²|D²u|₀`, `R^{2+α}[D²u]_α`, resp. the
   parts of `|u|*_{2,α}`), equivalent up to a numerical factor in `C`; in Lemma 6.29 and
   Theorem 6.30 the coefficient bound bounds the sup and the Hölder seminorm separately (weaker
   than a bound on their sum).
6. **GT-D7. §9.7: constants and suprema.** "`C = C(n, γ, νR², p)`" is encoded as one constant that
   serves every datum with `νR² ≤ K` (equivalent); suprema are essential suprema (equivalent to
   the sup of the continuous representative); `λ` in (9.48) is a constant lower bound on `Ω`.
7. **GT-D8. Corollary 9.21 (p. 246).** The printed statement carries two readings (`Lu ≤ f` with
   `sup(−u)` and `(u⁻)^p`; in parentheses `Lu = f` with `sup |u|` and `|u|^p`); the Lean statement
   is their conjunction with one constant. `(u⁻)^p` is read as `((−u)⁺)^p` (GT p. 152:
   `u⁻ = min{u, 0}`; "replacement of `u` with `−u`", p. 245).
8. **GT-D9. Lemma 9.23 (p. 248) and (9.51) (p. 246).** Lemma 9.23: the conclusion is stated for
   every `k` with `|Γ_k| > 0`; when `|Γ_k| = 0` the printed right side is `+∞` and the claim is
   empty (in Lean `Real.log 0 = 0`, so this case is excluded). (9.51): the implicit setting
   (`u ∈ W^{2,n}(B_R(y))`, (9.47) in `B_R(y)`, continuity at `y`) is made explicit; it is weaker
   than `u ∈ W^{2,n}(Ω)`, `B_R(y) ⊂ Ω`.

## Krylov

### Errata

None.

### Deviations

1. **K-D1. Remark 3.2.12, (4), p. 82: the constant.** Printed: `N = N(p, q)`. The filtration of
   partitions and its constant `N₀` (Definition 3.1.1) are fixed throughout §3.2; the Lean
   statement (`krylov_remark_3_2_12`) chooses `N` after `p, q, N₀`, so the dependence on `N₀` is
   explicit. Krylov's argument (`f^#_p ≤ 2(𝓜|f|^p)^{1/p}`, Theorems 3.2.4 and 3.2.10) gives
   exactly this.
2. **K-D2. Complex-valued functions.** Krylov's `𝓛_p` spaces are complex-valued (Preface,
   p. xv); the Lean statements of Chapters 2–4 use complex-valued functions throughout, so the
   real case is a special case.
3. **K-D3. Chapter 3 conventions.** Averages of nonnegative functions are taken in `[0, ∞]`
   (lower averages `⨍⁻`), which agree with the printed averages for functions summable on the
   cell, ball or cylinder; so `𝓜f`, `f^#`, `f^#_p` (§3.2) and the ball and cylinder maximal and
   sharp functions (§3.3) take values in `[0, ∞]` and agree with the printed ones for
   `f ∈ 𝓛_{1,loc}`. `[f]_BMO` is `∞` when `f^#` is unbounded. Definition 3.1.1 (ii)–(iii) is
   applied to nonempty cells. The standing assumptions of p. 73 (`μ` complete and σ-finite,
   `μ(Ω) = ∞`) are not part of Definition 3.1.1; each statement assumes those it uses, and for
   `Ω = ℝ^d` the assumption `μ(Ω) = ∞` is the hypothesis `d ≥ 1` (Example 3.1.2 and the
   elliptic inequality of Theorem 3.3.1).
4. **K-D4. Sobolev classes (Definition 2.2.1, p. 51).** "Cauchy in `L_p(Ω)`" is replaced by
   "converges in `L_p(Ω)` to the given limit" (equivalent, `L_p` being complete); the Sobolev
   derivatives are explicit data of the predicate.
5. **K-D5. Proof route, Lemma 2.1.1 and Theorems 2.1.6, 2.2.8.** Lemma 2.1.1 by an energy identity
   for each frequency instead of the representation (4) and Minkowski's inequality; Theorem 2.1.6
   (`p = 2`) and Theorem 2.2.8 by duality in `L_2` with the estimate already proved, instead of
   the kernel representation. Statements unaffected.
6. **K-D6. Proof routes, Theorems 4.3.1 and 4.3.8.** In Theorem 4.3.1, existence by mollification
   in `x` only (the coefficients depend on `t` only, so `x`-mollification commutes with `L`) and
   induction on `k`, instead of Corollary 2.4.3. In Theorem 4.3.8, the `L_p` estimate of part (i)
   by testing with `(|u|² + ε)^{(p−2)/2} u` (dissipativity) instead of Lemma 2.2.11, and existence
   in part (ii) by the method of continuity in `W²_p(ℝ^d)`. Statements unaffected.
7. **K-D7. Scope (Chapter 2).** Lemma 2.2.11 is formalized in parts (i) and (ii); part (iii) is
   not formalized. The density of `C_0^{r,k+2r}(ℝ̄^{d+1}_T)` in `W^{r,k+2r}_p(ℝ^{d+1}_T)`
   (p. 51, unnumbered) is stated for `r = 1`, `k = 0`. The other Chapter 2 results listed in
   `docs/KRYLOV_INDEX.md` are stated in full.

## Chen

### Errata

None.

### Deviations

1. **C-D1. Theorem 3.4 (Ch. 2, p. 38): range of `m`.** `C^{m,m/2}` is defined for `m > 0` only
   (Definition 3.1 and Ch. 1, Definition 1.3), and the proof treats `(n+2)/2 < p < n+2` and
   `p > n+2`; the Lean statement assumes `m = 2 − (n+2)/p > 0` explicitly.
2. **C-D2. Dimension.** §§2–3 of Chapter 2 assume `n ≥ 2` (p. 24; restated in Theorem 2.3,
   p. 29); the Lean statements of Theorem 2.3 (1)–(2) and Theorem 3.4 allow `n ≥ 1`, so the case
   `n = 1` is included.
3. **C-D3. Dependence on `T` (Theorems 2.3 and 3.4).** "`C` depends only on `n, p, ∂Ω,
   (diam Ω)^{-1}, T^{-1}`" is encoded as one constant for all `T ≥ T₀`, for each `T₀ > 0`.
4. **C-D4. The conclusion `u ∈ C^{m,m/2}(Q̄_T)`.** Encoded as a representative `U = u` a.e. on
   `Q_T`, continuous on `Q̄_T`, with the norm (3.13): `|U|₀ + [U]_m` for `0 < m < 1`, and for
   `1 < m < 2` the norm (3.12) with `k = 1`, `α = m − 1` and spatial derivatives `D_iU` at every
   point of `Q_T`. Time Hölder seminorms are taken over the closed interval `[0, T]` as in (3.10).
5. **C-D5. Weak derivatives.** Definition 1.1 (p. 16) does not say how the derivatives of
   `W^{l,l/2}_p` are understood; the Lean definition `IsW21pSobolev` uses weak derivatives.
   Functions are complex-valued.

## Own statements

1. **O-D1. `ObliqueProblem.schauder_estimate_near_boundary_portion`.** Not a statement of GT: a
   local form of Theorem 6.30 (p. 127), in the spirit of Lemma 6.29, with an unweighted norm on
   `Ω' ⊆ Ω` whose closure is compact in `Ω ∪ T`, a curved boundary portion `T`, and `Ω` possibly
   unbounded.
2. **O-D2. `ObliqueProblem.exists_unique_of_large_shift`.** Unique solvability of the oblique
   problem for `(L − μ)u = f` with large `μ`, following the method of proof of Theorem 6.31
   (pp. 127–130); obliqueness `|β·ν| ≥ κ > 0` as in (6.76).
3. **O-D3. `ParabolicOblique.parabolic_obliqueRobin_W12p` and the whole-space embedding.** Own
   results: the first extends Krylov, Theorem 4.3.8 (whole space, `a = a(t)`), and the elliptic
   oblique theory of Krylov §9.3 to the backward parabolic oblique/Robin problem on a bounded
   `C^{1,1}` cylinder; its docstring explains each hypothesis. The second is an own formulation
   of the parabolic embedding on `ℝ^{d+1}` for Krylov's class `W^{1,2}_p`, `p > d + 2`, with
   Chen's norms.
4. **O-D4. `EllipticOblique.elliptic_obliqueRobin_W2p` and
   `EllipticOblique.elliptic_obliqueRobin_W2p_of_frontier`.** Own results: the elliptic
   counterpart of `ParabolicOblique.parabolic_obliqueRobin_W12p`, modelled on Krylov §9.3
   (Theorem 9.3.5, estimate (9.3.10), Exercises 9.3.6–9.3.7, pp. 194–196). On a bounded `C^{1,1}`
   domain, with `a` symmetric, `κ`-elliptic and continuous on `Ω̄`, `b`, `c` measurable and bounded,
   and `|β·ν| ≥ δ` on `∂Ω`, they give unique solvability in `W^2_p(Ω)` of
   `a^{ij}D_{ij}u + b^iD_iu + cu − λu = f`, `β^iD_iu + γu − g ∈ W̊^1_p(Ω)`, for `λ ≥ λ₀`, and the
   a priori estimate. Differences from the printed model:
   * the term `√λ‖Du‖_{L_p(Ω)}` is added on the left of (9.3.10), as in the parabolic theorem;
   * `λ₀` and `N` are chosen after the domain and the coefficients (and before `λ`, `f`, `g`, `u`);
     the statement does not record how they depend on the data;
   * `β` and `γ` are Lipschitz on `Ω̄` (Krylov, Exercise 9.3.6: first derivatives bounded); no
     separate bounds on them are assumed, since a function Lipschitz on the bounded set `Ω̄` is
     bounded;
   * the corollary `elliptic_obliqueRobin_W2p_of_frontier` assumes `β`, `γ` Lipschitz on `∂Ω`
     only and forms the boundary operator with any Lipschitz extension to `Ω̄` (one exists by
     McShane's theorem); the solution satisfies the boundary condition for every extension, and
     the solution and the constants do not depend on the extension;
   * `W^2_p(Ω)` is Krylov's Definitions 1.3.1–1.3.2 (`C^2(Ω̄)` approximants); `W^1_p(Ω)` (for `g`)
     uses `C^∞(ℝ^d)` approximants, which give the same space on domains with the segment
     condition; `W̊^1_p(Ω)` is the closure of `C_c^∞(Ω)` in `W^1_p(Ω)` (Krylov, Definition 8.1.1,
     p. 158).

## Girardin–Lam

Folder `Papers/GirardinLam/`: Theorems 1.1(1)–(3), 1.2 and 1.3. The theorems hold as stated;
every one is proved in Lean with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

### Errata

1. **GL-E1. Lemma 4.18, p. 1314: the interface `x₁(t)` does not exist for large `t`.** The lemma
   asserts, for `c > 2√(1 − a)`, `c̃ ≥ c` with `c̃ ∈ (f(c) − 4√a, f(c))`, small `δ` and
   `ζ > χ_c^{−1}(δ/2)`, that the equation
   `χ_c(x − ct) = (χ_c(ζ)/z(0, X_z)) z(t, x − ζ)` has for every `t ≥ 0` a solution
   `x₁(t) ∈ (c̃t + ζ, X_z + c̃t + ζ)`. Here `χ_c` is the profile of §4.1.11 (p. 1302), the
   traveling wave of `∂ₜu − ∂ₓₓu = u((1 − a)/2 − u)` with `χ_c(0) = (1 − a)/4`, and
   `z = z_{c,c̃,δ}` (§4.1.15) decays in time like `e^{−λ(c)(c̃ − c)t}`,
   `λ(c) = (c − √(c² − 4(1 − a)))/2`. The decay rate of `χ_c` is the smaller root of
   `m² − cm + (1 − a)/2 = 0`, `λ_χ(c) = (c − √(c² − 2(1 − a)))/2`, which is strictly smaller
   than `λ(c)`; indeed `χ_c(ξ + h) ≥ χ_c(ξ)e^{−λ_χ(c)h}` for all `ξ` and `h ≥ 0` (Riccati
   argument for `−χ_c'/χ_c`). Evidence: let `c̃ > c`. On the interval of the lemma the right side
   is at most `χ_c(ζ)e^{−λ(c)(c̃ − c)t}`, while
   `χ_c(x − ct) ≥ χ_c(ζ)e^{−λ_χ(c)(X_z + (c̃ − c)t)}`; for
   `t > λ_χ(c)X_z/((λ(c) − λ_χ(c))(c̃ − c))` the left side is strictly larger on the whole
   interval, so no solution `x₁(t)` exists. The case `c̃ > c` is the one used in §4.5.1 (there
   `c` is taken close to `c₂ < c₁` and `c̃ > c₁`). The asymptotics
   `χ_c(x + ζ) ∼ e^{−λ(c)x}` used in the construction hold for the wave of `u(1 − a − u)`, not
   for the profile of §4.1.11.

   *Consequence.* Lemma 4.18 is used only in the construction of the sub-solution of §4.5.1, in
   the proof of Proposition 1.4 (p. 1286), and Proposition 1.4 is used only in the proof of
   Theorem 1.2 (§3.1), which in turn is used for Theorem 1.1(2) (§3.2.2). The proof of
   Proposition 1.4 is therefore incomplete as printed. Theorems 1.1, 1.2 and 1.3 and
   Propositions 1.5 and 1.6 are not affected.

   *Formalized route.* Proposition 1.4 is not formalized; the Lean proof of Theorem 1.2
   (`Internal/Thm12Core.lean`, `Internal/SpeedUpSub.lean`, `Internal/HatChi.lean`) builds the
   sub-solution of §4.5.1 with `χ_c` replaced by `χ̂`, the traveling wave of
   `∂ₜu − ∂ₓₓu = u(k − u)` at speed `c' = λ(c) + k/λ(c)`, `λ(c)² < k < 1 − a`, moved at speed
   `c`. Its decay rate is exactly `λ(c)`, and `−χ̂' ≤ λ(c)χ̂` makes `χ̂(x − ct)` a sub-solution of
   `∂ₜw − ∂ₓₓw = w(1 − a − w)`; the interface is obtained with a prefactor in front of `z`. The
   construction is carried out on a moving right half-line with a scalar comparison (`v` fixed),
   which also replaces the left part `α_L` and Lemma 4.17. With `χ̂` in place of `χ_c`, the
   construction gives Proposition 1.4 with `(1 − a)/2` replaced by `k` in item (6) (the printed
   item when `λ(c)² < (1 − a)/2`, i.e. `c > 3√((1 − a)/2)`), which is all that the proof of
   Theorem 1.2 uses.

   *Alternative route (not formalized).* Theorem 1.2 can also be proved without Proposition 1.4
   by comparison with a scalar Fisher–KPP equation in a shifting habitat. Suppose
   `c₁ < f(c₂)` and fix `s ∈ (max(2, c₁), f(c₂))`. Since `u ≥ 0`, `v` lies below a front of
   speed `c₁`, so `∂ₜu − ∂ₓₓu ≥ u(g(x − st) − u)` for a nondecreasing habitat `g` from `1 − a`
   to `1`. By Theorem 1.4 of É. Bouin, K.-Y. Lam and C.-H. Wu, *Logarithmic corrections and
   interacting fronts in shifting environments and competition systems* (arXiv:2610.26702), the
   solutions of this scalar problem spread at speed `f⁻¹(s) > c₂`; a comparison on the half-line
   `x > 0` and the limiting argument of §3.1 then contradict the definition of `c₂`.

### Deviations

1. **GL-D1. Lemma 4.11 (p. 1308) and §4.3.2 (p. 1316): reading of `χ_c`.** In Lemma 4.11 and
   in the sub-solution of §4.3.2, `χ_c` is read as the traveling wave of
   `∂ₜu − ∂ₓₓu = u(1 − a − u)` connecting `1 − a` to `0` at speed `c` (decay rate `λ(c)`), not
   the profile of §4.1.11. This is the profile used in the verification of §4.3.5 (p. 1317), in
   item (4) of Proposition 1.6 (limit `1 − a`) and in the hypothesis `c > 2√(1 − a)` of
   Lemma 4.11; with this reading Lemma 4.11 and its proof are correct as printed. Lean:
   `hatChi (1 − a) λ(c₂)` (`Internal/TerraceSub.lean`).
2. **GL-D2. The minimal speed `c_LLW` (Theorems 1.1(2)–(3), 1.2, 1.3).** `c_LLW` is not
   introduced as an object. Each hypothesis or conclusion involving it is stated through the
   speeds of nonnegative traveling waves (`IsLVTravelingWave` with `U, V ≥ 0`), whose infimum
   `c_LLW` is: `c₂ > c_LLW` as "some nonnegative wave has speed `< c₂`", `c₂ ≥ c_LLW` as "for
   every `c'' > c₂` some nonnegative wave has speed `< c''`", and in Theorem 1.1(2)–(3) the case
   hypotheses through `f` and `f⁻¹` (equivalent since `f` is a decreasing bijection onto its
   range). In Theorem 1.1(3) the hypothesis `2√(rd) ≥ 2`, implied by the printed one since
   `c_LLW ≤ 2`, is stated, and the limits at `(c_LLW ∓ ε)t` are stated for every speed below,
   resp. above, `c_LLW` in the same sense. Equivalent.
3. **GL-D3. Solutions of (1.1).** "The solution of (1.1)" is a bounded classical solution:
   continuous on `[0, ∞) × ℝ`, of class `C^{1,2}` on `(0, ∞) × ℝ` (the class
   `C¹((0, ∞), C²(ℝ))` read pointwise), bounded, with the equations holding pointwise.
   Existence of the solution is not part of the statements (Theorem 1.3 asserts the conclusion
   for every such solution with the constructed data, which are continuous, `[0, 1]`-valued and
   nonzero).
4. **GL-D4. Theorem 1.1(2) (p. 1283).** The printed "`c_nlp = f⁻¹(2√(rd)) = √(rd) − √a +
   (1 − a)/(√(rd) − √a) ∈ (c_LLW, 2)`" is part of the conclusion (closed form and `c_nlp < 2`;
   `c_LLW < c_nlp` is the case hypothesis).
5. **GL-D5. Theorem 1.2 (p. 1283).** The standing assumption `u₀, v₀ ≠ 0` of (1.1) is not
   assumed (weaker hypothesis; the Discussion applies the theorem with `v₀ = 0`). The supremum
   defining `c₂` is encoded as a least upper bound, and `c₁ ≥ inf T` in (2) as
   `∀ c' > c₁, ∃ c ∈ T, c < c'`.
6. **GL-D6. Proof routes (Propositions 1.4–1.6).** Propositions 1.4, 1.5 and 1.6 are not
   formalized as printed; only what the theorems need is proved. Theorem 1.2: see GL-E1.
   Second limit of Theorem 1.1(2)–(3): a wave of the perturbed system `F_δ` with a slow tail,
   used as a super-pair on a moving left half-line, in place of the whole-line super-solution of
   §4.4 (Lemmas 4.5, 4.10, 4.12, 4.14, 4.15 are not used). Theorem 1.3: the initial data are the
   sub-solution of §4.3.2 at `t = 0`, so the super-solution of Proposition 1.6 and its items 1–3
   are not needed. In the proof of Theorem 1.1 and in Proposition 1.5, `c⋆ =
   max(c_LLW, f⁻¹(2√(rd)))` is used only where `f⁻¹(2√(rd))` is defined; when
   `2√(rd) > 2(√(1 − a) + √a)` the Lean proof uses `c⋆ = c_LLW` (hypothesis `f(c) < 2√(rd)` of
   `secondLimit`).
7. **GL-D7. Cited results proved by other routes.** Spreading at the minimal wave speed, cited
   from Lewis–Li–Weinberger (2002) in §3.2, and the continuity of `c_LLW` in the parameters,
   cited from Kan-on (1997), Lemma 4.2, in §4.1.4, are proved in Lean (boundary profile on a
   half-line, semicontinuity of the minimal speed, ratio bounds for monotone waves). Theorem 1.1(1)
   is proved with exponential barriers, a hair-trigger cone and moving cosine bumps, without the
   Du–Lin steady state.

## Calvez–Lam

Folder `Papers/CalvezLam/` and the two viscosity notions in `Viscosity/`. Theorem 9 of
arXiv:1809.05317v1 is Theorem 5 in the journal version (Lean name `thm5`).

### Errata

1. **CL-E1 (typo). Proposition 14, p. 15 (l. 34–35): the hypothesis that `u` is bounded below is
   not written.** The hypothesis `u ≥ 0` (or `u` bounded below) is implicit throughout the paper
   ("the solution is nonnegative by definition", p. 5) and is missing from the printed statement
   of Proposition 14; Theorem 2 is formalized with `u ≥ 0` accordingly (CL-D1). Printed: "Assume
   that `u` is a locally Lipschitz viscosity super-solution, in the sense of Definition 13, and
   that `u(0, x) ≥ g(x)` for all `x`. Then, `u ≥ V`." Correction: add that `u` is bounded below
   on `[0, T′] × ℝᵈ` for every `T′ < T` (for instance `u ≥ 0`, as for the solutions of (1.1)).
   Evidence: `d = 1`, `H(I, x, p) = p²/2 − x⁴ − I`, so `L(I, x, v) = v²/2 + x⁴ + I`, `I ≡ 0`,
   `g(x) = (√2/3)|x|³`. These satisfy (H1), (L1)–(L4) (`Θ(r) = r²/2`, `C_Θ = J`; `α = 4K³ + J`,
   `β = 1`) and (G), and `V = g` (`g′²/2 = x⁴`). Let `U` solve
   `U′ = −ξ − √(ξ² + 6U + 2ξ⁴)`, `U(0) = 10` (global on `[0, ∞)`, `U(ξ) → −∞`), and
   `u(t, x) = t⁻³ min(G, U)(|x| t)` for `t > 0`, `u(0, ·) = g`, where `G(ξ) = (√2/3) ξ³`. Then
   `u = g` near `t = 0` on every compact set, `u` is locally Lipschitz on `[0, T) × ℝ`, solves the
   equation classically off the curve `|x| t = ξ*` (`ξ* ≈ 1.3715`), where it is the minimum of two
   `C¹` solutions, and is a viscosity supersolution in the sense of Definition 13 (and a
   subsolution); but `u(t, x) < V(t, x)` for `|x| t > ξ*` (where the two branches meet), and
   `u(t, x) < 0 ≤ V(t, x)` for `|x| t > ξ₀` (`ξ₀ ≈ 1.595`), so `u ≠ V` and `u ≥ 0` fails. The
   argument that fails is Step #6 (p. 19): the extraction of a convergent sequence of backward curves needs the curves to stay in
   a compact set, which follows when `u` is bounded below (the backward characteristics of
   `ẍ = 4x³` reach infinity in finite time). The example was checked by hand and numerically, and
   its algebraic identities in Lean; it is not a Lean theorem. Proposition 14 is not used by the
   formalization (route CL-R3), and the main theorems are unaffected: Theorems 1 and 9 concern
   functions `≥ 0`, and Theorem 2 is formalized with `u ≥ 0` (CL-D1).

### Deviations

1. **CL-D1. Theorem 2, p. 5 (l. 1–3): uniqueness among solutions `u ≥ 0`.** Printed: "the
   variational solution `V(t, x)` given by (1.4) is the unique locally Lipschitz viscosity
   solution of (1.1) over `[0, T) × ℝᵈ`." For a given `I`, "(1.1)" is read as the equation with
   the initial condition (the constraint `min u(t, ·) = 0` fails for an arbitrary `I`), with
   solutions `u ≥ 0`: "the solution is nonnegative by definition" (p. 5, l. 9). The hypothesis
   `u ≥ 0` is stated in the uniqueness clause. Without it the clause is false: the function `u`
   of CL-E1 is a second locally Lipschitz viscosity solution with `u(0, ·) = g`. The existence
   half ("`V` is a locally Lipschitz viscosity solution", with `V(0, ·) = g`) is stated as printed
   and proved (route CL-R3); `V ≥ 0` is not asserted, since it fails for an arbitrary `I`.
2. **CL-D2. Theorem 1, p. 4 (l. 38–42).** Printed: "`I₁` and `I₂` are two non-negative BV
   functions associated with two variational solutions `V₁` and `V₂` of (1.4) with the same
   initial data `g` satisfying (G)." "Associated" is read as the constraint
   `min_x Vⱼ(t, x) = 0` for `t ∈ (0, T)` (p. 4, l. 7: "the problem (1.1) becomes the
   determination of `I(t)` so that the value function `V(t, x)` satisfies the constraint"), with
   the minimum attained. The non-negativity of `I₁, I₂` is not assumed (weaker hypothesis). The
   conclusion `V₁ = V₂` holds at every point of `(0, T) × ℝᵈ`. Bounded variation is finite
   pointwise variation on `(0, T)`.
3. **CL-D3. Theorem 9, p. 13 (l. 18–21).** "The unique solution pair `(u, I)` to (1.1)" is read
   as: any solution pair in the class in which it is unique, `u` a locally Lipschitz viscosity
   solution and `I` of bounded variation (Corollaries 3–4, p. 5 l. 20 and p. 6 l. 10: "unique,
   in the class of locally Lipschitz viscosity solutions `u`, and BV functions `I`"); existence is
   not part of the claim. (G) is assumed (standing assumption, p. 4). "`I` is non-decreasing" is
   read up to a.e. equality on `(0, T)` (the proof chooses the right-continuous representative,
   p. 13); pointwise, the claim fails, since changing `I` at one time gives another solution pair.
4. **CL-D4. Viscosity solutions (Definition 13, p. 15; subsolutions).** Definition 13 is imposed
   on every subinterval `(a, b)` of `(0, T)` separately (the localisation of Lions–Perthame
   (1987), Remarks after Theorem 1). Read literally on `[0, T]` ("for all `t ∈ [0, T]`", in
   `𝒟′(0, T)`), the condition on the test functions cannot hold for functions on `[0, T)` that
   are unbounded as `t → T⁻` (for example `u = (x − c(t))²`, `c(t) = 1/(T − t) − 1/T`), so that
   every such function would count as a supersolution; the localised form excludes this and
   contains the printed one (`(a, b) = (0, T)`). The paper does not print a definition of subsolution; the
   formalization uses Lions–Perthame (1987), formulation (9), localised in the same way. In both
   notions "in `𝒟′`" includes the local integrability of `m` and of the inf/sup term.
5. **CL-D5. Encodings of the assumptions.** (L3), p. 4: "a constant `C_Θ`" is taken positive
   (no restriction); `Θ` is a real function, nonnegative on `[0, ∞)`. (L4), p. 4: `B(0, K)` is the
   open ball `{|x| < K}`. (G), p. 4: `W^{1,∞}_loc` as local Lipschitz continuity. (1.4),
   pp. 3–4: `AC(0, t)` is read as the curves absolutely continuous on `[0, t]` (extension to the
   endpoints), the infimum is taken in `EReal` over curves with integrable action. (1.5): the
   Legendre transform is the real supremum, finite under (H1). The standing assumptions of p. 3
   (`H ∈ C²`, (H1)) are hypotheses of every statement, and all printed hypotheses are kept,
   including those that the proofs do not use.

### Proof routes

The statements are unaffected.

* **CL-R1 (Section 2).** Minimising curves of (1.4), used throughout Section 2 ("any minimizing
  curve `γ` in (1.4)", p. 7), are constructed: minimisers among `R`-Lipschitz curves exist
  (Arzelà–Ascoli and convexity), have a velocity bound independent of `R` (dynamic programming
  with the Lipschitz bound of the value function and (L3)), and agree with the infimum (1.4)
  after truncating velocities (with (L4)). Lemma 6 is proved for one minimising curve at each
  point, which is what the proof of Theorem 1 uses.
* **CL-R2 (Theorem 9, pp. 13–14).** Steps #1 and #2 are derived from the two viscosity
  inequalities of the solution pair (Definition 13 with the test function `−|y − xᵗ|²`, and
  Lions–Perthame (9) with `κ|y − x|² + χ`, `κ → ∞`), without the identification `u = V` and
  without minimising curves. Step #3 is a lemma on the right-continuous representative of a BV
  function, proved by a level-set argument; it also covers the case `t₀ = t₁` of the choice
  of `t₀` on p. 14.
* **CL-R3 (Theorem 2, Appendix A).** Existence half: `V` satisfies the two viscosity notions, by
  dynamic programming along segments and along a minimising curve; the integrability of the
  inf/sup term comes from its semicontinuity off the countable set of discontinuities of `I`.
  `u ≤ V`: as in Proposition 12, integrating along translates of a minimising curve. `V ≤ u`
  for `u ≥ 0`: the spatial inf-convolution of `u` satisfies a one-step backward inequality
  derived from Definition 13, and a continuation argument along Lipschitz curves (kept in a
  compact set by (L3) and `u ≥ 0`) gives the comparison; this replaces the contingent cones,
  the viability theorem and the approximation `I_k ↑ I` of Proposition 14.

## Liu–Liu–Lam

Folder `Papers/LiuLiuLam/`: I, Theorems 1.3 and 1.4; II, Theorems 1.3 and 1.5; III, Theorems 1.2,
A, B and C. Every one is proved in Lean with the axioms `propext`, `Classical.choice`, `Quot.sound`
only. Theorem C of III is proved with one added hypothesis (LLL-E1); the other theorems hold as
stated. Locations are those of the arXiv versions (I: arXiv:1908.05025v2; II: arXiv:1908.05026v3;
III: arXiv:1910.04217v2).

### Errata

1. **LLL-E1. III, Theorem C, p. 6: the hypothesis `σ₃(λ) < c₂` is needed.** Theorem C asserts
   the formula (1.17)–(1.18) for `s_nlp(c₁, c₂, λ)` "for given `c₁ > c₂ > 0` and `λ ∈ (0,∞]`",
   under the standing assumption (1.2). Evidence: for `d₃ = 1`, `r₃ = 0.9`, `a₃₁ = 0.05`,
   `a₃₂ = 0.9`, `c₁ = 10`, `c₂ = 0.5`, `λ = ∞` (so that `d₃r₃ < 1`, `a₃₁ + a₃₂ < 1`), one has
   `ζ₁ = 5 − √0.045 > c₂/(2d₃)`, `a₃₁ < a₃₂` and `λ_nlp1 = 0.25 − √0.765 < 0`, so the first
   branch of (1.17) applies and gives `d₃λ_nlp1 + r₃(1 − a₃₂)/λ_nlp1 ≈ −0.77 < 0`; but
   `s_nlp = sup {s : ρ_nlp(s) = 0} ≥ 0` because `ρ_nlp(0) = 0` (numerically `s_nlp ≈ 1.84`). Here
   `σ₃(∞) = 2√(d₃r₃) ≈ 1.90 > c₂`.

   *Correction.* Add the hypothesis `c₂ > σ₃(λ)`, part (i) of Definition 1.4 (p. 4). Theorem C
   is used only in the setting of Theorem A, where `(H_{c₁,c₂,λ})`, and hence `c₁ > c₂ > σ₃(λ)`,
   is assumed; the authors confirm that the hypothesis was assumed implicitly. The proof of
   Proposition C.1 (Step 2, p. 43) uses `c₂ ≥ 2√(d₃r₃(1 − a₃₂))`, and the positivity of `ζ₁`,
   `λ_nlp1`, `λ_nlp2` used in the proof holds under `σ₃(λ) < c₂`. The weaker conditions
   `2√(d₃r₃) < c₂ ∧ ζ₁ > 0` and `c₂ ≥ 2√(d₃r₃(1 − a₃₂))` do not suffice (numerical
   counterexamples: `d₃ = 1`, `r₃ = 0.9`, `a₃₁ = 0.05`, `a₃₂ = 0.5` with `c₁ = 5`, `c₂ = 2`,
   `λ = 0.4`, resp. `c₁ = 10`, `c₂ = 1.5`, `λ = ∞`). The published version of III (J.
   Differential Equations 271 (2021)) does not contain Theorem C. The Lean statement
   `LiuLiuLam.III.thmC` has the hypothesis `σ₃(λ) < c₂`.

2. **LLL-E2. III, proof of Lemma 3.12, p. 21: the cap `(1 − a₂₁)/2` should be `1 − a₂₁`.** The
   proof compares `(u₂, u₃)` with the solution `(u̲₂, ū₃)` of an initial-boundary value problem with
   boundary data `u̲₂ = min{u₂, (1 − a₂₁)/2}`, and then applies Lemma A.2 (p. 36) to it. Then
   `u̲₂(t, ĉⱼt) → (1 − a₂₁)/2`, whereas hypothesis (i) of Lemma A.2 requires the limit `1 − a₂₁`,
   and the cited proof (I, Lemma 2.4) uses the full value at the right edge. *Correction:* take
   `u̲₂ = min{u₂, 1 − a₂₁}`. By `(H_{c₁,c₂,λ})` (third line of (1.8)), `u₂(t, ĉⱼt) → 1` for
   `ĉⱼ ∈ (c̄₃, c₂)`, so `u̲₂(t, ĉⱼt) → 1 − a₂₁` and Lemma A.2 applies as stated; nothing else in
   the proof changes. Lemma 3.12, Proposition 3.13 and Theorem A are unaffected. The Lean proof
   applies the comparison to `(u₂, u₃)` directly (no auxiliary problem), with the right-edge
   datum `u₂(t, bt) → 1`.

3. **LLL-E3. III, Proposition A.4, display (A.2), p. 37: `sup` should be `inf` (typo).** Printed:
   "`lim_{t→∞} sup_{(c̲₂−η)t<x<(c̄₂+η)t} (a₃₁u₁(t,x) + a₃₂u₂(t,x)) ≥ min{a₃₁, a₃₂}`". Remark 1.10(i)
   after Theorem A (p. 6) states the same limit with `inf` over `(c₂ − η)t < x < (c₂ + η)t`, the
   proof of Proposition A.4 gives this form, and it is the form used where the proposition is
   applied (the super-solution property of `w_{3,*}` at the discontinuity `s = c₂` of `𝓡`). The
   Lean proof proves the `inf` form.

LLL-E2 and LLL-E3 concern a proof and a proposition used in a proof; no theorem is affected.

### Deviations

1. **LLL-D1. Solutions.** "The (any) solution" of the systems is a bounded classical solution:
   continuous on `[0, ∞) × ℝ`, of class `C^{1,2}` on `(0, ∞) × ℝ`, bounded, with the equations
   holding pointwise (`IsLVClassicalSolution`; for III the three-species instance of
   `IsLVnClassicalSolution`). Existence is not part of the statements. In III, Theorem B, "any
   solution of (1.1) with `u_{3,0} ≢ 0`" has data in `C(ℝ; [0, 1])`, the class of
   `(H_∞)` and `(H_λ)`.
2. **LLL-D2. Minimal wave speeds.** `c_LLW`, `c̃_LLW` (I, Theorem 1.1 and Remark 1.2; II),
   `ĉ_LLW` (III, p. 2) and `c_LLW` of III, Definition 1.8 are not introduced as numbers. Each is
   the infimum of the speeds of nonnegative traveling waves with the stated end states (II, p. 2,
   identifies the spreading speeds of I, Theorem 1.1 and Remark 1.2 with these minimal wave speeds,
   citing Li–Weinberger–Lewis (2005) and Liang–Zhao (2007)); every hypothesis or conclusion is
   written through this set with an exact equivalent (`c > inf W` as `∃ c' ∈ W, c' < c`,
   `c < inf W` as `∃ c₁ > c, ∀ c' ∈ W, c₁ ≤ c'`, `inf W ≤ m` as `∀ c > m, ∃ c' ∈ W, c' < c`), with
   no attainment assumption; `max{c_LLW, ĉ_nlp}` and `−max{c̃_LLW, σ₃}` are rewritten componentwise.
   The profiles are required to be nonnegative. In III, Definition 1.8, `(u*, v*)` "the unique
   stable constant equilibrium such that `v* > 0`" is `(0, 1)` if `a₂₃ ≥ 1 − a₂₁` and the
   coexistence state otherwise.
3. **LLL-D3. Maximal and minimal spreading speeds (III, p. 3).** `c̄₃`, `c̲₃` are not introduced as
   numbers; statements use the sets `upperSpeedSet`, `lowerSpeedSet` whose infimum, resp.
   supremum, they are. `limsup_{t→∞} sup_{x>ct} u = 0` is written `limsup ≤ 0` (the same for
   `u ≥ 0`).
4. **LLL-D4. `ρ_nlp` (III, Definition 1.5).** `ρ_nlp` is not introduced as an object: Theorem A
   quantifies over all solutions `ρ` of (1.9) and sets `s_nlp = sSup {s ≥ 0 | ρ(s) = 0}`;
   Theorem C asserts in addition that a solution exists (the existence claimed in Definition 1.5;
   the proof constructs it).
5. **LLL-D5. Viscosity solutions of (1.9) (III, Definition 2.1).** `R*`, `R_*` are the upper and
   lower semicontinuous envelopes (`limsup`, `liminf` along the neighbourhoods of the point, the
   point included). At `s = c₂` this gives `R_*(c₂) = r₃(1 − a₃₁ − a₃₂)`; Appendix C (p. 43)
   evaluates `R_*(c₂) = r₃(1 − max{a₃₁, a₃₂})`, the punctured value, which is larger, so the
   verification there implies the inequality for the envelope. The local boundedness of `R`
   assumed in the paper ("we will henceforth assume that the function `R̂(s)` is bounded", p. 12)
   is part of the definition. Test functions are `C¹` on `ℝ`; extrema are relative to `(0, ∞)`.
6. **LLL-D6. Form of the conclusions.** "There exist `c₁, c₂, c₃`" is replaced by the printed
   values ("Precisely, …"). In I, Theorem 1.3 and II, Theorem 1.3 the printed `c₃ ∈ ℝ` is the
   conclusion that some nonnegative wave from `(k₁, k₂)` to `(1, 0)` exists (stronger
   conclusion). "For each small `η > 0`" is stated for every admissible speed and every `ε > 0`
   (equivalent); `lim sup … = 0` of a nonnegative quantity is written `∀ η > 0, eventually … ≤ η`.
7. **LLL-D7. III, Theorem 1.2 (pp. 3–4).** The hypothesis `ĉ_LLW = 2√(1 − a₂₁)` is used in the
   weaker form `ĉ_LLW ≤ 2√(1 − a₂₁)` (the other inequality is the linearisation bound recalled on
   p. 2). Cases (i) and (ii) are the cases `λ = ∞` and `λ < ∞`. The conclusion is
   `σ₃(λ) ≥ c̄₃` together with `(H_{c₁,c₂,λ})` (the paper: "The conclusion of Theorem 1.2 can be
   rephrased as `(H_{c₁,c₂,λ})` being satisfied").
8. **LLL-D8. Standing assumptions.** III, Theorem C keeps of (1.2) only `d₃r₃ < 1` and
   `a₃₁ + a₃₂ < 1`, the parts on the parameters of (1.9) (weaker hypotheses).
9. **LLL-D9. Encodings.** `λ ∈ (0, ∞]` is an extended nonnegative real, with `σ₃(∞) = 2√(d₃r₃)`
   and the first branch of `ζ₁` for `λ = ∞`. In `(H_λ)` of II the rates `λ_u`, `λ_v^±` are
   parameters of the hypothesis (they enter the conclusions through `σ₁, σ₂, σ₃`), and
   `g(x) ∼ e^{−λx}` (`0 < liminf ≤ limsup < ∞`) is written as eventual two-sided bounds
   `0 < m ≤ e^{λx}g(x) ≤ M`. In the fourth line of (1.8) of III, `|u₃(x, t)|` is read as
   `|u₃(t, x)|`.
10. **LLL-D10. Proof routes and cited results.** The statements are unaffected; the routes are
    described in the folder README ("Proof routes"). III, Theorem 1.2 is not a direct
    application of II, Theorem 7.1 (which assumes exponentially decaying data, a stronger bound on
    the forcing, and concludes only positivity behind the second front); the formal proof proves
    the variant with compactly supported data, forcing `σ₃(λ) < ŝ_nlp(c₁)` and convergence to
    `(0, 1)` behind `ŝ_nlp(c₁)`. III, Lemma A.2 is cited from I, Lemma 2.4, which is stated for
    weak competition and with a limit at `x = 0`; the formal proof proves what Lemma 3.12 needs
    for every `a₂₃ > 0`, including the left-edge order. In the proof of Proposition 3.13 the set
    `𝓓_μ` is replaced by half-open intervals, whose infimum is attained (closedness of `𝓓_μ` does
    not follow from lower semicontinuity of `w_{3,*}` alone). The geometric optics arguments of I,
    §3 (Evans–Souganidis) are not used.

## Lam–Lou

Folder `LamLou/` (namespace `ReactionDiffusionLib.LamLou`): K.-Y. Lam, Y. Lou, *Introduction to
Reaction-Diffusion Equations: Theory and Applications to Spatial Ecology and Evolutionary Biology*,
Springer, Cham, 2022. This release contains:

* Chapter 1: Remarks 1.1.2 (items 2–5), 1.1.4, Theorems 1.1.3, 1.1.7, 1.1.9, Lemmas 1.1.6,
  1.1.8; Corollaries 1.2.1, 1.2.4, 1.2.8, Remark 1.2.3, Theorems 1.2.5–1.2.7; Theorems 1.3.3,
  1.3.4, 1.3.6, Lemmas 1.3.5, 1.3.9, 1.3.12–1.3.14, 1.3.20, Remarks 1.3.7, 1.3.8, 1.3.11, 1.3.18,
  Corollary 1.3.10 and Propositions 1.3.15–1.3.17, 1.3.19 (Corollary 1.2.1 and Remark 1.1.2(2)
  under the Lean names `lamlou_cor_1_2_1_v2`, `lamlou_rem_1_1_2_ii_v2`);
* Chapter 2: Theorem 2.1.1, all numbered results of §2.2 with mathematical content (Lemmas 2.2.1,
  2.2.5, 2.2.8, 2.2.10, 2.2.14, Remarks 2.2.2–2.2.4, 2.2.6, 2.2.9, 2.2.12, 2.2.15, Corollary
  2.2.11, Theorem 2.2.13) and Theorems 2.3.1, 2.3.2;
* Chapter 3: Theorems 3.1.2, 3.1.4, 3.1.5, Remark 3.1.3; Theorems 3.2.1, 3.2.2, 3.2.4–3.2.6,
  3.2.8, Remarks 3.2.3, 3.2.7, Lemmas 3.2.9, 3.2.10, Corollary 3.2.11; Theorems 3.3.1–3.3.4;
* Chapter 4: Theorem 4.2.2 (assertions 1–3), Remark 4.2.3, Lemma 4.3.1, Remark 4.3.2 and
  Corollary 4.3.3;
* Chapter 5: Remark 5.1.3, Proposition 5.1.6 (first part), Corollary 5.1.9, Propositions 5.1.12,
  5.2.1, Theorems 5.2.2, 5.2.4, 5.2.5, Remark 5.2.3 and Corollary 5.2.6;
* Appendix B: Theorems B.3.1, B.3.2, B.3.4; Appendix C: Lemma C.1.2, Theorems C.1.3, C.2.1,
  Corollaries C.1.4, C.1.5, C.2.2, C.2.3; Appendix E, §E.1: Lemmas E.1.4, E.1.5 (first half),
  E.1.11, E.1.14, Theorems E.1.7, E.1.15–E.1.17, Corollaries E.1.8, E.1.10, E.1.18 and
  Proposition E.1.9;
* statements modelled on J. Húska, J. Differential Equations 226 (2006) 541–557 (Lemmas 3.1,
  3.2, 3.5, Propositions 3.6, 3.7), used in the proofs of the Harnack inequalities of §1.2.

Not in this release: Theorems 4.1.2, 4.1.4, the existence and uniqueness part of Theorem 4.2.2,
Theorem 4.3.4, Theorem 5.1.2 and Propositions 5.1.6 (second part), 5.1.8, 5.1.13. Locations are
printed page numbers of the book. The errata of the book (corrections to statements, to proofs, and
typos) are in [`LamLou/lamlou_errata.pdf`](../ReactionDiffusionLib/LamLou/lamlou_errata.pdf); this section lists
only the corrections that a Lean statement of this release depends on, and the deliberate
differences of encoding. Where a Lean proof takes a different route from the book's, the statement
is unaffected; the results the book quotes from the literature without proof (Remarks 2.2.3,
2.2.12, 2.2.15) are proved in Lean.

### Errata

1. **LL-E1. Theorem 1.3.6, p. 15, Remarks 1.3.7, 1.3.8 (setting pp. 3–4): regularity of the
   boundary coefficients.**
   Chapter 1 states no regularity for the coefficients `p^i`, `p^0` of the boundary operator
   `B u = p^i D_i u + p^0 u`, and some regularity is needed. Evidence: let `p = n` and let `p^0`
   be the indicator function of an arc of `∂Ω`. A positive principal eigenfunction `φ_1` lies in
   `W^{2,p}(Ω)` for all `p < ∞`, hence in `C^1(Ω̄)`, and `B φ_1 = 0` would force
   `p^0 = −∂_n φ_1 / φ_1` to be continuous on `∂Ω`. *Correction* (as in the errata): assume `p^i`,
   `p^0` Lipschitz on `∂Ω`. The Lean statement `lamlou_thm_1_3_6` assumes `p` and `p^0` Lipschitz
   on `∂Ω`, the regularity under which the `W^{2,p}` theory of oblique problems used in the proof
   (p. 16) is available in this library (`EllipticOblique.elliptic_obliqueRobin_W2p`). Remarks
   1.3.7 (p. 15) and 1.3.8 (p. 16), which restate the conclusion of Theorem 1.3.6, carry the same
   assumption (`lamlou_rem_1_3_7`, `lamlou_rem_1_3_8`); for the elliptic systems of Chapter 3 see
   LL-D22.

2. **LL-E2. Theorem 2.1.1, item 2, p. 33, Theorem 3.2.2, item 2, and Remark 3.2.3, p. 63: the
   spectral gap.** Printed: "`λ_1 < inf_{λ≠λ_1} Re λ`,
   where the infimum is taken over all eigenvalues `λ` of (2.1) which are distinct from `λ_1`".
   Evidence: if `(λ_1, φ_1)` is the principal eigenpair, then for every `k ∈ ℤ`,
   `λ_1 + 2πik/T` is an eigenvalue of (2.1) with the eigenfunction `e^{2πikt/T} φ_1`; its real part
   is `λ_1`, so the infimum equals `λ_1`. *Correction* (as in the errata): every eigenvalue with
   `Re λ = λ_1` is of the form `λ_1 + 2πik/T`, `k ∈ ℤ`, and `λ_1 < inf Re λ` over the eigenvalues
   `λ ∉ λ_1 + (2πi/T)ℤ`. The Lean definition `IsPeriodicParabolicPrincipalEigenvalue` (item 2)
   asks for `δ > 0` with `λ_1 + δ ≤ Re μ` for every eigenvalue `μ ∉ λ_1 + (2πi/T)ℤ`, which
   contains both parts of the correction; it is the conclusion of `lamlou_thm_2_1_1` and the
   meaning of "the principal eigenvalue `λ_1`" in §§2.2–2.3. The same correction applies to the
   periodic-parabolic systems (3.9) (eigenfunctions `e^{2πimt/T} φ`, `m ∈ ℤ`): in Theorem 3.2.2
   and Remark 3.2.3 (`lamlou_thm_3_2_2`, `lamlou_rem_3_2_3`),
   `IsPeriodicParabolicSystemPrincipalEigenvalue` states the gap for the eigenvalues outside `λ_1 + (2πi/T)ℤ`, and item 2 of Theorem 3.3.3
   (pp. 69–70, `lamlou_thm_3_3_3`) is stated in the same way.

3. **LL-E3. Corollary 5.2.6, (5.24), p. 105: `m` must be nonconstant.** Printed: "Suppose that `m`
   is nonnegative and not identically zero. Then for all `d > 0` it holds that
   `∫_Ω θ_d dx > ∫_Ω m dx = lim_{d→0+} ∫_Ω θ_d dx = lim_{d→∞} ∫_Ω θ_d dx`." Evidence: for a
   constant `m ≡ k > 0`, the positive equilibrium of (5.11) is `θ_d ≡ k` for every `d > 0`, so
   `∫_Ω θ_d = ∫_Ω m` and the strict inequality fails. *Correction* (as in the errata): assume in addition that `m` is
   nonconstant (the setting of Theorem 5.2.4). The Lean statement `lamlou_cor_5_2_6` has the
   hypothesis `m x ≠ m y` for some `x, y ∈ Ω`.

4. **LL-E4. Lemma 1.1.8, p. 8: the range of `ε`.** Printed: the constant `κ`, determined by `R`,
   `α` and the operator, serves every `0 < ε < 1`. Evidence (as in the errata): `N = 1`,
   `R = α = 1`, `L = −∂_{xx}`; let `φ_ε = 1` on `[−ε, ε]`, linear down to `0` at `±1`, and
   `u = h w` with `w_t = w_{xx}` in `Q`, `w(±1, t) = 0`, `w(x, −1) = φ_ε(x)`. Then `u ≥ h` on
   `{|x| < ε, t = −1}`, but `u(0, 0) ≤ 0.108 h` for every `ε < 1` (comparison with the solution
   for the initial value `1`), so the lower bound of the conclusion fails for `ε` close to `1`.
   *Correction* (as in the errata): `0 < ε ≤ 1/2` (more generally `0 < ε ≤ ε_0 < 1`, with `κ`
   depending also on `ε_0`); Step 4 of the proof of Theorem 1.1.9 uses one fixed `ε`. The Lean
   statement `lamlou_lem_1_1_8` assumes `0 < ε ≤ 1/2`, with `κ` chosen after `R`, `α` and the
   operator and uniform in `u`, `h`, `ε`. For the sign of `ũ_t + L ũ` see LL-D16.

5. **LL-E5. Corollary 1.2.4, second part, p. 11: regularity of the boundary coefficients.** As for
   Theorem 1.3.6 (LL-E1), the `L^p` estimates up to the boundary that give
   `u_∞ ∈ W^{2,p}(Ω)` need regularity of `p^i`, `p^0` beyond continuity. Evidence (as in the
   errata): `N = 2`, `Ω` the unit disc, `L = −Δ`, `p = n`; fix `α ∈ (0, 1)` and a positive
   `ψ ∈ C^α(∂Ω)` with `ψ ∉ C^β(∂Ω)` for `β > α`, let `U ≥ 1` solve `−ΔU = k` in `Ω`,
   `n · ∇U = −ψ` on `∂Ω` (`k = (1/π) ∫_{∂Ω} ψ`), and set `p^0 = ψ/U`,
   `f(x, s) = U(x) − s + ks/U(x)`. Then `u = (1 − e^{−t}) U` is a bounded classical solution with
   `B u = 0`, `u_0 ≡ 0` is a subequilibrium and `u_∞ = U`, but `U ∈ W^{2,q}(Ω)` with
   `q > 2/(1 − α)` would give `ψ ∈ C^{1−2/q}(∂Ω)`. *Correction* (as in the errata): assume
   `p^i, p^0 ∈ C^1(∂Ω)` in the second part. The Lean statement `lamlou_cor_1_2_4_ii` assumes that
   `p` and `p^0` agree on `∂Ω` with `C^1` functions on `ℝ^N` (equivalent to `C^1` on the compact
   smooth hypersurface `∂Ω`).

6. **LL-E6. Theorem 1.2.7, p. 13: the constant depends on an upper bound of the radius.** Printed:
   "there is a constant `C` determined only by `p`, `r` and bounds of the coefficients",
   independent of `R`. Evidence (as in the errata): with `a^{ij} = δ_{ij}`, `b = 0`, `f = 0`, a
   nonzero constant `c` and `u = e^{Λ(t − t_0)}` with `Λ` chosen so that `u_t + L u = 0`, the
   supremum of `u` over `Q(X_0, rR)` is `1`, while `(R^{−N−2} ∫_{Q(X_0, R)} u^p)^{1/p} → 0` as
   `R → ∞`. *Correction* (as in the errata): `C` is determined by `p`, `r`, an upper bound `R_0`
   of `R` and bounds of the coefficients (by scaling, one `C` serves all `R ≤ R_0`). The Lean
   statement `lamlou_thm_1_2_7` chooses `C` after `p`, `r`, an ellipticity constant, a bound of
   the coefficients and `R_0`, uniformly in `R ∈ (0, R_0]`, `X_0`, the coefficients, `f` and `u`.

7. **LL-E7. Lemma 1.3.9, p. 18: corner points.** Write `Γ_1 = (∂Ω') ∩ (∂Ω)` and
   `Γ_2 = (∂Ω') ∩ Ω`. Printed second alternative: "`u < 0` in `Ω' ∪ Γ_1`". Evidence (as in the
   errata): `N = 2`, `Ω` the unit disc centred at `(0, 1)`, `L = −Δ`, `p = n`, `p^0 = 0`,
   `Ω' = {(x, y) : y > |x|, y < 1/2}`, so that `Γ_1 = {0}`; `w ≡ 1` and `u = x² − y²` satisfy all
   hypotheses and `u < 0` in `Ω'`, but `u(0) = 0`. The Hopf lemma is not available at points where
   `Γ_1` meets the closure of `Γ_2`. *Correction* (as in the errata): the strict inequality holds
   away from these corner points. The Lean statement `lamlou_lem_1_3_9` states it on
   `Ω' ∪ (Γ_1 \ closure Γ_2)`; the first alternative and the hypotheses are as printed.

8. **LL-E8. Corollary 1.3.10, p. 19: the third alternative.** Printed: "`u ≡ kw` in `Ω`, and
   equalities hold in (1.33) in the classical sense". Evidence (as in the errata): with merely
   continuous coefficients a generalized solution need not be `C^2`; on the unit disc with
   `L = −Δ − c` and the Neumann condition, `w = 1 + v` with `v` a sum of rescaled bumps
   accumulating at `0` (`D^2 v` bounded but discontinuous at `0`) and `c = −Δv/(1 + v)` is a
   generalized solution, and `u = w` satisfies the hypotheses, but `w ∉ C^2` near `0`.
   *Correction* (as in the errata): "`u ≡ kw` in `Ω` for some `k > 0`, and equalities hold in
   (1.33) in the generalized sense". The Lean statement `lamlou_cor_1_3_10` gives `k > 0` with
   `u = kw` in `Ω` and `w` also a generalized subsolution of (1.33) with right side `0`.

9. **LL-E9. Remark 3.1.3, p. 60: time-dependent coupling.** Printed: the condition
   `inf_{Ω_T} c_{kℓ} > 0` (`k ≠ ℓ`) of Theorem 3.1.2 may be replaced by `c_{kℓ} ≥ 0` together with
   irreducibility of the matrix `(sup_{Ω_T} c_{kℓ})`. Evidence (as in the errata): `K = 2`,
   `T = 1`, `L_k = −Δ`, `B_k = n · ∇`, `c_{11} = c_{22} = 0`, `c_{12} = (t − 1/2)^+`,
   `c_{21} = 1`, and the spatially constant functions `u_2 = −1 − t`, `u_1 = 0` for `t ≤ 1/2`,
   `u_1 = −∫_{1/2}^t (s − 1/2)(1 + s) ds` for `t > 1/2`: hypotheses 1–3 of Theorem 3.1.2 hold with
   `k_0 = 1`, `t_0 = 1/2` and `(sup_{Ω_T} c_{kℓ})` is irreducible, but `u_2 ≢ 0` in
   `Ω × (0, 1/2]`. *Correction* (as in the errata): irreducibility of `(sup_{x∈Ω} c_{kℓ}(x, t))`
   for every `t ∈ (0, T]`; for coefficients independent of `t` the two conditions agree. The Lean
   statement `lamlou_rem_3_1_3` assumes the corrected condition.

10. **LL-E10. Theorem 3.1.5, pp. 61–62: regularity of `f_k`.** The statement assumes no regularity
    of `f_k` in `u`, and the proof uses `D_ℓ f_k`. Evidence (as in the errata): for `K = 1`,
    `f(u) = √|u|` and the Neumann condition, `u = t²/4` and `v ≡ 0` are classical solutions with
    `u(·, 0) = v(·, 0)`, but `u > v` for `t > 0`. *Correction* (as in the errata): `f_k`
    differentiable in `u`, with `D_u f_k` continuous on `Ω̄_T × ℝ^K`. The Lean statement
    `lamlou_thm_3_1_5` assumes this; Theorem 3.3.4 (p. 70), whose proof uses Theorem 3.1.5, is
    stated with `f_k` differentiable in `(u, v)` with continuous derivative on `Ω̄_T × ℝ²`
    (`lamlou_thm_3_3_4_i`, `lamlou_thm_3_3_4_ii`).

11. **LL-E11. Theorem 3.3.1, last part, p. 69: the sign of `c_{12}`, `c_{21}`.** Printed: "Assuming
    in addition that both `c_{12}, c_{21}` are nonnegative and nontrivial", `min{−u(x_0, t_0),
    v(x_0, t_0)} = 0` gives `u ≡ v ≡ 0` in `Ω × [0, t_0]`. Evidence (as in the errata): the
    added assumption contradicts the standing condition `c_{12}, c_{21} ≤ 0`, and the reading
    "nonpositive and nontrivial" is still not enough: the conclusion can fail if `c_{21} < 0`
    only for small `t`. *Correction* (as in the errata): `c_{12} < 0` and `c_{21} < 0` at every
    point of `Ω_T`. The Lean statement `lamlou_thm_3_3_1_ii` assumes this.

12. **LL-E12. Theorem 3.3.4, second part, p. 70: a sign condition on the solutions.** Printed: if
    moreover `∂_v f_1 < 0` and `∂_u f_2 < 0` in `Ω_T × [0, ∞) × [0, ∞)`, then (3.23) with
    `(u_1, v_1) ≢ (u_2, v_2)` in `Ω × {0}` gives the strict comparison. Evidence (as in the
    errata): with `f_k` constant on `(−∞, −1]²` in `(u, v)`, negative constant solutions with
    `u_1 = u_2`, `v_1 ≠ v_2` satisfy the hypotheses, but `u_1 < u_2` fails. *Correction* (as in
    the errata): assume in addition `u_1 ≥ 0` and `v_2 ≥ 0` in `Ω_T`. The Lean statement
    `lamlou_thm_3_3_4_ii` assumes this.

13. **LL-E13. Lemma C.1.2, assertion 3, p. 274.** Printed: "`f(x) >_K S(x)` for all
    `x ∈ C \ {0}`"; (S3) is only assumed on `C ∩ Int K`. Evidence (as in the errata): `X = ℝ²`,
    `K = C = ℝ²_+`, `S(x, y) = (x/4 + y/(1 + y))(1, 1)`, `f(x, y) = (x/4 + y)(1, 1)`; `S`
    satisfies (S1)–(S4), but `f(1, 0) = S(1, 0)`. *Correction* (as in the errata): (a)
    `f(x) >_K S(x)` for `x ∈ C ∩ Int K`; (b) `f(x) ≥_K S(x)` for `x ∈ C`. The Lean statement
    `lamlou_lem_C_1_2` has assertions (3a) and (3b).

14. **LL-E14. Remark C.1.1 and Corollaries C.1.4, C.2.2, pp. 274–275, 277: the derivative at `0`.**
    Since `S` is defined only on `C`, its Fréchet derivative at `0` is determined only on `C − C`;
    if `C` is not total, "`DS(0)`" is not unique and the dichotomy can fail for some choice of it.
    Evidence (as in the errata): `X = ℝ²`, `K = ℝ²_+`, `C = {t(1, 1) : t ≥ 0}`,
    `S(t(1, 1)) = (t/(2(1 + t)))(1, 1)`; `S` satisfies (S1)–(S3), (S5) and `S^n(x) → 0` on `C`,
    while `L_1 = I/2` and `L_2` with `L_2(1, 1) = (1, 1)/2`, `L_2(1, −1) = 2(1, −1)` are both
    derivatives of `S` at `0` within `C`, with `r(L_1) = 1/2` and `r(L_2) = 2`. The compactness of
    `DS(0)` claimed in Remark C.1.1 also uses a decomposition available when `C − C = X`.
    *Correction* (as in the errata): assertion 1 for every derivative `L` within `C`; assertion 2
    for `C` total and `L` compact. The Lean statements `lamlou_cor_C_1_4`, `lamlou_cor_C_2_2` take
    the derivative within `C` and assume `IsTotalCone C` and `IsCompactOperator L` in assertion 2;
    both hold when `C − C = X`, e.g. `C = K`.

### Deviations

1. **LL-D1. Principal eigenvalues as data.** Where a statement is about "the principal eigenvalue"
   (`μ_1` of (1.37), (2.11), (5.8), (5.12); `λ_1` of (2.4); `λ(d, c)`, `λ(τ)`), the Lean statement
   takes it as a hypothesis (`IsObliquePrincipalEigenvalue`, `IsPeriodicParabolicPrincipalEigenvalue`);
   it exists by Theorems 1.3.6 and 2.1.1 and is unique by item 4. A principal eigenvalue "as a
   function of `d`" (resp. `τ`) is any function whose value at each `d > 0` (resp. `τ > 0`) is the
   principal eigenvalue there; `d → 0` is `d → 0+`. "Smooth" in Proposition 1.3.15 (p. 20) is
   `C^∞` on `(0, ∞)`; derivatives `∂_d λ(d_1, c) < 0` (Corollary 2.2.11, p. 44) and `λ'(τ) > 0`
   (Theorem 2.2.13, p. 45) include differentiability at the point. "The smallest eigenvalue of
   (2.11)" (Lemma 2.2.5, p. 39; Remarks 2.2.6, 2.2.15) is its principal eigenvalue (the problem is
   self-adjoint).

2. **LL-D2. Eigenvalue problems (Theorems 1.3.4, 1.3.6, 2.1.1).** Eigenfunctions are strong
   solutions (in `W^{2,p}(Ω)`, resp. `W^{2,1}_p(Ω_T)`, for all `p > 1`, p. 14, p. 33); complex
   eigenvalues and eigenfunctions are encoded through real and imaginary parts. "Simple
   eigenvalue" is read as algebraically simple (Remark B.3.3): every real eigenfunction is a
   multiple of the positive one, and the generalized eigenvalue equation with right side `φ_1` has
   no solution. In item 4, an eigenvalue with a nonnegative, nontrivial eigenfunction is real.
   Theorem 1.3.4 (p. 14): assertion 1 is stated for `X ≠ {0}` (for `X = {0}`, `r(T) = 0`).

3. **LL-D3. Theorem 2.1.1 (p. 33): regularity of `p`, `p^0` in time.** The book assumes the
   coefficients `T`-periodic and continuous. The Lean statement assumes in addition `p`, `p^0`
   Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t` on `∂Ω × ℝ`, the regularity under
   which the parabolic `L^p` theory of oblique problems used in the proof (p. 34) is available in
   this library (`ParabolicOblique.parabolic_obliqueRobin_ivp`). The statements of §§2.2–2.3 take
   the principal eigenvalue as a hypothesis (LL-D1) and do not carry this assumption.

4. **LL-D4. Theorem 1.2.6 (Harnack principle, p. 12).** The Lean statement is the uniform form of
   its source, J. Húska (2006), Theorem 2.5: "`C` depending on `δ_0` among other things, but
   independent of `T`" is encoded with `C` chosen after `δ_0`, an ellipticity constant, a bound of
   `|a^{ij}|, |b|, |c|`, an obliqueness constant `κ` (`p · n ≥ κ|p|`, `|p| ≥ κ`) with
   `p^0 ≤ Λ p · n`, and a modulus of continuity of `p`, `p^0`; `C` is uniform in `T ≥ δ_0`, in the
   operator within these bounds, and in `u`. The condition `B u = 0` is invariant under
   multiplying `(p, p^0)` by a positive function, so the normalisation `|p| ≥ κ` is no loss of
   generality. The solution class `W^{2,1}_{N+1,loc} ∩ C^{0,1}(Ω̄_T)` is read as
   `W^{2,1}_{N+1,loc} ∩ C^{1,0}(Ω̄_T)`, the regularity under which `B u = 0` holds in the classical
   sense (Definition 1.1.1(2); a misprint corrected in the errata).

5. **LL-D5. Statements modelled on Húska (2006), Lemmas 3.1, 3.2, 3.5 and Propositions 3.6, 3.7
   (pp. 548–553).** These are our own statements, in the conventions of the book (`u_t + L u` with
   `L = −a^{ij}D_{ij} − b^i D_i − c`, `B = p · D + p^0`, so Húska's `−u_t + L u` and `M = −B`
   change sign). Differences from the printed statements: `Ω` is a bounded connected domain with
   smooth boundary (the setting of the book) instead of a Lipschitz domain, and is fixed before
   the constants; obliqueness is assumed in the form of LL-D4; the boundary condition is classical
   (spatial gradient continuous up to the boundary) instead of Húska's one-sided difference
   quotient; the coefficients are bounded, measurable and uniformly elliptic, with no continuity;
   `L^∞` norms and suprema are written as pointwise bounds. In Lemma 3.5 the boundary inequality
   is assumed on the open time interval only, the restriction `r < √t_0/4` is dropped, and `C_2`
   is uniform in `r ≤ r_1`. In Proposition 3.7 the restrictions `δ ≤ T`, `δ ≤ r_0/2` are dropped
   and only the interior equation is assumed (no boundary condition). In Lemma 3.2 (p. 548; one
   statement per sentence, `huska_lem_3_2_nonneg`, `huska_lem_3_2_pos`) `B u = 0` holds
   classically with `u ∈ C^{1,0}(Ω̄ × (0, T])`, and `u(·, 0) ≢ 0` is `u(x, 0) ≠ 0` for some
   `x ∈ Ω`. In Proposition 3.6 (p. 552) obliqueness and the boundary inequality are assumed only
   on the local boundary piece over the open time interval, with `p`, `p^0` replaced by their
   products with the indicator function of `∂Ω × ℝ`, and the spatial gradient of `v` continuous up
   to the closure of the local cylinder; `r_1` depends only on `Ω` and the obliqueness data, the
   exponent `q` and `C_3` are uniform in `r ≤ r_1`, the restriction `r < √t_0/4` is dropped, and the
   infimum is written as a bound at every point.

6. **LL-D6. Classical and generalized senses (Definitions 1.1.1, 1.2.2 and Remark 1.1.2,
   pp. 4–5, 10).** In the generalized sense the touching function `ũ ∈ C^{2,1}(Ū)` (resp.
   `θ̃ ∈ C^2`) is a function of class `C^{2,1}` (resp. `C^2`) on an open neighbourhood of the point
   in `ℝ^N × ℝ` (resp. `ℝ^N`), touching on its intersection with `Ω̄_T` (resp. `Ω̄`); the interior
   and boundary halves are separate predicates, the continuity `u ∈ C(Ω̄_T)` is assumed separately
   by each statement, and the elliptic generalized inequality is also defined on a subdomain
   `D ⊆ Ω`, with the boundary condition on `∂D ∩ ∂Ω` (as used in Lemma 1.3.9 and (1.32)).
   Boundary conditions in the classical sense use the continuous extension of the gradient to the
   boundary. Remark 1.2.3 (p. 10) is proved for every open `Ω` and every `T`.

7. **LL-D7. Limits, norms and normalisations.** `max_{Ω̄}`, `min_{Ω̄}` of continuous functions are
   suprema and infima over `Ω` (equal for the continuous extension). Proposition 1.3.19 (p. 26):
   `φ_1` is normalised by `sup_Ω φ_1 = 1` (the normalisation of the proof); "weakly in
   `W^{2,p}(Ω)`" is stated for every `1 < p < ∞` as convergence of `∫ φ_1 g`, `∫ D_iφ_1 g`,
   `∫ D_{ij}φ_1 g` for every `g ∈ L^{p'}(Ω)`, and "strongly in `C^1(Ω̄)`" as uniform convergence of
   `φ_1` and `Dφ_1`. Lemma 2.2.1 (p. 37): each of the two equalities in (2.7) holds if and only if
   `c` is independent of `x`.

8. **LL-D8. Problem (2.4) and §2.2.** In (2.4) (p. 36) `c` is Hölder continuous on `Ω̄ × ℝ` for the
   product metric (equivalent to parabolic Hölder continuity for a bounded periodic function) and
   `1`-periodic in `t`. Corollary 2.2.11 (p. 44) assumes only `c ∈ C(Ω̄ × ℝ)`, as printed before it.
   `λ(τ)` of Theorem 2.2.13 and Remark 2.2.15 (p. 45, p. 50) is the principal eigenvalue of the
   problem on `Ω × [0, 1/τ]` printed before (2.24), equivalent to (2.24) by the change of variable
   `t ↦ τt` stated in the book. Remark 2.2.2 (p. 38) is stated for every operator with continuous
   `1`-periodic coefficients and every oblique `B = p^i D_i`. Remark 2.2.3 (p. 38): the paths of
   `𝒮` take values in `Ω̄`.

9. **LL-D9. The cone `𝕊_+` and Lemma 2.2.14 (p. 46).** `ζ ∈ C^{1,1}(C̄)` is read as: `ζ`, `ζ_t` and
   `D_x ζ` extend continuously to `C̄`, and `D_x ζ(·, t)` is Lipschitz on `Ω̄` with one constant
   for all `t ∈ [0, 1]`; this is implied by every reading of `C^{1,1}(C̄)` with a Lipschitz
   gradient, so `𝕊_+` is at least as large. In Lemma 2.2.14, `u_τ`, `v_τ` are any positive
   eigenfunctions in `𝕊_+` of `L_τ` and `L_τ^*` for one common real eigenvalue (which is then
   `λ(τ)`), and the normalisation `∫ u_τ² = ∫ u_τ v_τ = 1` is not assumed (both sides of (2.27) are
   linear in `u_τ v_τ`): weaker hypotheses.

10. **LL-D10. Remarks formalized in part.** Remark 2.2.6 (p. 40): the comparison of `μ_1` with the
    upper bound of (2.7); the pointer to Hutson et al. has no statement. Remark 2.2.9 (p. 42): the
    two assertions about `c` independent of `t` ((2.19) holds, and `λ_1` is nondecreasing in `d`);
    the conjecture is an open problem and is not stated. Remark 2.2.12 (p. 45): the second
    sentence only (see LL-D11); the expansion of the first sentence and the pointer to [21] are
    not stated. Remark 2.2.15 (p. 50): the Neumann case; the extension to other boundary
    conditions has no statement. Remark 5.2.3 (p. 102): the dichotomy of Theorem 5.2.2 without the
    bound (5.14), which involves `c`.

11. **LL-D11. Remark 2.2.12 (p. 45): time regularity of `c`.** "It is shown in [2] that `λ_1` is
    monotone non-decreasing for a sufficiently large diffusion rate `d`" is stated as: some
    `d_0 > 0` with `λ_1` nondecreasing on `(d_0, ∞)`. The result of [2] (X. Bai, X. He, W.-M. Ni,
    J. Eur. Math. Soc. 25 (2023) 4583–4637, Proposition 3.2) is stated for `h` with
    `h_t ∈ L²((0, T); L²(Ω))`; the Lean statement assumes this of `c` (encoded as
    `c(x, t) = c(x, 0) + ∫_0^t c_t(x, s) ds` with `c_t ∈ L²(Ω × (0, 1))`), in addition to the
    Hölder continuity of (2.4).

12. **LL-D12. §2.3: solutions and stability (pp. 51–53).** Solutions of (2.35) are classical, for
    `t ≥ 0`, with initial data in `C(Ω̄)` (`IsCompetitionNeumannSolution`). "Globally
    asymptotically stable among all solutions with `u_0 ≥, ≢ 0` and `v_0 ≥, ≢ 0`" (not defined in
    the book) is Lyapunov stability together with global attraction, in the sup norm on `Ω̄`
    (`IsCompetitionGloballyAsymptoticallyStable`), as for "locally asymptotically stable" in
    Appendix E.1. The conclusions include the existence of the semi-trivial periodic solution
    (`E_2 = (0, ṽ)`, resp. `E_1 = (ũ, 0)`, positive and `1`-periodic).

13. **LL-D13. Theorems 2.3.1 and 2.3.2 (pp. 51, 53).** Theorem 2.3.1 is stated for `N ≥ 1` (for
    `N = 0` the domain is a point and `u/v` is constant along solutions), and the function `m` it
    produces is in addition Hölder continuous (stronger conclusion; the construction of the proof
    gives it). Theorem 2.3.2: positivity of `m` is not assumed (weaker hypothesis; `∫∫ m > 0`
    gives `E_1`, `E_2`); `m ∈ C^2` is `C^2` on `Ω̄ × ℝ`; in "`∂_{xt} m ≢ φ(x) g(t)`" the function
    `φ` is read as `φ ∈ C(Ω̄; ℝ^N)` (printed `φ ∈ C(ℝ; ℝ)`, a misprint corrected in the errata), as
    `∂_{xt} m = ∇_x ∂_t m` is vector-valued.

14. **LL-D14. §5.1: nonnegative solutions.** Existence and uniqueness in §5.1 concern nonnegative
    solutions: (5.4) is the standing hypothesis on `F` as printed (for `0 ≤ s_i ≤ R`), and the
    solutions in Proposition 5.1.6, Corollary 5.1.9 and Remark 5.1.3 (pp. 97–98) are nonnegative.
    In Corollary 5.1.9, the global existence of a nonnegative solution for every initial datum
    `0 ≤ u_0 ≢ 0` in `C(Ω̄)` is part of the hypothesis (the a priori bounds that §5.1 takes for
    granted). Proposition 5.1.12 (p. 99): `F` is differentiable in `u` with `F_u` continuous (needed
    for (5.8)); the solutions there need not be nonnegative. Remark 5.1.3: "`F(x, u) ≤ C|u|`" as
    printed (one-sided).

15. **LL-D15. §5.2: initial data, convergence and splits.** "`u(x, t) → 0` regardless of the
    initial conditions" (Theorem 5.2.2, part 1, p. 101; Remark 5.2.3) is stated for all nonnegative
    initial data. Convergence as `t → ∞` (Theorems 5.2.2, 5.2.4) and the limits in `d` (Theorem
    5.2.5, p. 104) are uniform on `Ω`, as `sup_{x∈Ω}` in Corollary 5.1.9; "positive equilibrium"
    means `inf_Ω θ > 0`. Theorem 5.2.4 (p. 103) assumes `m ∈ C^α(Ω̄)`, the standing hypothesis of
    (5.11), where the theorem prints `m ∈ C(Ω̄)` (a typo listed in the errata). Split statements: Proposition 5.1.6 (p. 97) is
    split into finite `T` (the first part, in this release) and `T = ∞`; Theorem 5.2.2 into parts
    1 and 2 (`lamlou_thm_5_2_2_i`, `lamlou_thm_5_2_2_ii`).

16. **LL-D16. Misprints in statements.** The following statements are formalized with the
    misprints corrected as listed among the typos of the errata. Remark 1.1.2(2) (p. 5): the
    classical boundary inequality `B u ≤ 0` implies the generalized one for `u` of class `C^{2,1}`
    up to `SΩ_T` (for `u` only in `C^{1,0}(Ω̄_T)` the implication fails: `u = −|t − t_0|^{1/2}`
    with `p^0 = 0`); the statement `lamlou_rem_1_1_2_ii_v2` also assumes `Ω` open, as is the
    domain of §1.1. Lemma 1.1.6 (p. 7): ellipticity `a^{ij} ξ_i ξ_j > 0` for `ξ ≠ 0`. Lemma 1.1.8
    (p. 8): the class of `ũ ≥ 0` in `Q` with `ũ_t + L ũ ≥ 0` (printed `≤ 0`, the sign of the source,
    G. M. Lieberman, *Second Order Parabolic Differential Equations*, 1996, Lemma 2.6, whose
    operator `a^{ij} D_{ij} u + b^i D_i u + c u − u_t` has the opposite sign). Theorem 1.2.5
    (p. 11): "on `Ω_T`" deleted. Theorem 1.3.6, item 4 (p. 15): eigenvalue of (1.23). Definition
    3.1.1 (p. 60), used throughout §§3.1, 3.3: touching from below, `ũ ≤ u` in `U`, as in Chapter
    1. Lemma 3.2.10 (p. 66): one constant `λ̄`. Remark 4.2.3 (p. 84): `H ≡ λ_1` (printed
    `H(t) = e^{−λ_1 t}`) and `X_2 = {v_0 : ∫_Ω ψ_1 v_0 dx = 0}` (printed with `φ_1`), in accordance
    with (4.22). Appendix C (pp. 273–278): (S2) and (S2′) for `x ∈ C`; `C ≠ {0}` in Lemma
    C.1.2(5) and in the positivity of `r̃_C(f)` in Theorems C.1.3, C.2.1 (for `C = {0}`,
    `r̃_C(f) = 0`); "`Φ_t` has a unique equilibrium" in Corollary C.2.3. Appendix E: Corollary
    E.1.8, third condition, "a point `x ∈ C`" (p. 296); `D_2S_2(E_1) : X_2 → X_2` and
    `D_1S_1(E_2) : X_1 → X_1` in Theorem E.1.17 and Corollary E.1.18 (p. 303). Proposition E.1.9
    is cited as "Theorem E.1.9" on p. 51.

17. **LL-D17. Comparison and monotonicity (Corollaries 1.2.1, 1.2.4, pp. 10–11).** Corollary 1.2.1
    (`lamlou_cor_1_2_1_v2`) has two additional hypotheses: `v ∈ C^{1,0}(Ω̄ × (0, T])` (a derivative
    `Dv`, continuous on `Ω̄ × (0, T]`, of `v(·, t)` at every point of `Ω × (0, T]`), and `∂_s f`
    bounded above on `Ω̄_T × [−M, M] × ℝ^N` for every `M`, uniformly in the gradient variable. The
    reduction to `f` decreasing in `u` by the factor `e^{−Kt}` (Problem 1.4.2(a), p. 28) uses this
    bound, since the gradients of the touching functions are not a priori bounded. The printed
    corollary, for a generalized subsolution and a generalized supersolution and `f` only `C^1` in
    `(s, p)`, is not part of this release. The Hölder continuity of `f` in `(x, t)` is not assumed
    (weaker hypothesis); `B(u − v) ≤ 0` in the generalized sense is the boundary part of
    Definition 1.1.1(5) for `w = u − v`. Corollary 1.2.4 (p. 11): the coefficients are independent
    of time (the proof compares `u(·, · + t_0)` with `u`), and both parts assume the same bound of
    `∂_s f`; solutions are classical, with `B u = 0` classically and `u ∈ C^{1,0}(Ω̄ × (0, T])`.
    The first part is stated for finite `T` (the case `T = ∞` follows) and gives monotonicity of
    `t ↦ u(x, t)` on `[0, T]`. In the second part "`limsup < ∞`" is eventual boundedness,
    `u(·, t) → u_∞` uniformly on `Ω̄`, and `u_∞` is differentiable in `Ω` and a strong solution of
    (1.16), in `W^{2,q}(Ω)` for every `1 < q < ∞`, with `B u_∞ = 0` classically. For the
    regularity of `p`, `p^0` in the second part see LL-E5.

18. **LL-D18. §1.1: maximum principles and Remark 1.1.2 (pp. 5–8).** Theorem 1.1.3 (p. 6) and
    Remark 1.1.4: `max_{Ω̄_T} u ≤ max_{PΩ_T} u^+` (resp. with `|u|`) is written without suprema:
    every value `u(X)`, `X ∈ Ω̄_T`, is at most `u^+(Y)` for some `Y ∈ PΩ_T` (equivalent, as
    `PΩ_T` is compact and `u` continuous). Theorems 1.1.3 and 1.1.9 (p. 8) are split into their
    two parts. Lemma 1.1.6 (p. 7): `Ω` may be unbounded, and "interior point" is a point of
    `Ω_T`. Theorem 1.1.7 (p. 7): the coefficients are read on `P_R`; "`liminf_{h→0+}` of the
    difference quotient `> 0`" is a positive lower bound for all small `h > 0`. Lemma 1.1.8
    (p. 8): the coefficients are read on `Q` (for `ε` see LL-E4). Remark 1.1.2 (p. 5), items 3
    and 4: the maximum (resp. minimum) of two classical subsolutions (resp. supersolutions) has
    the touching property of the generalized sense; its continuity on `Ω̄_T` is not asserted, as
    the `u_i` are not assumed continuous there. Item 5 is formalized as four statements (sub- and
    supersolutions, with and without the boundary condition): `A_i` is relatively open in `Ω̄_T`,
    `∂A_i = closure A_i \ A_i`, `u_i` is continuous on `closure A_i ∩ Ω_T`, and `u_i := −∞` (resp.
    `+∞`) outside `A_i`; with the boundary condition, `B u_i ≤ g` (resp. `≥ g`) holds on
    `A_i ∩ SΩ_T` in the generalized sense, the continuity and the comparison on `∂A_i` are required
    on `Ω̄ × (0, T]`, and the conclusion is (1.8) (resp. (1.9)) in the generalized sense for
    `u ∈ C(Ω̄ × (0, T])`.

19. **LL-D19. Harnack and local estimates (Theorems 1.2.5, 1.2.7, Corollary 1.2.8, pp. 11–13).**
    Theorem 1.2.5 is split into (1.17) and (1.18) (`lamlou_thm_1_2_5_i`, `lamlou_thm_1_2_5_ii`). In
    (1.17), `C_1` is chosen after `K` and `δ` and is independent of `u`; `u ∈ C(Ω̄_T)`, `u ≥ 0`, is
    a strong solution in `W^{2,1}_{N+1,loc}`; `sup_K ≤ C_1 inf_K` is `u(x, s) ≤ C_1 u(y, t)` for
    all points of `K`. In (1.18), `C_1` is chosen after `δ`, independent of `K` and `u`; the
    statement assumes in addition `u ∈ C^{1,0}(Ω̄_T)` with `B u = 0` classically on `SΩ_T`, and a
    modulus of continuity of `p`, `p^0` on `∂Ω × [0, T]` (for fixed `T` this is the continuity of
    the standing assumptions), the form in which the source of the boundary Harnack inequality
    (Húska 2006, (1.7)–(1.9)) controls the oscillation of the direction of `p`. Theorem 1.2.7 and
    Corollary 1.2.8: `sup` is the essential supremum and the right side lies in `[0, ∞]`; no
    measurability of `f` is assumed (for a nonmeasurable `f` the right side is infinite).
    Corollary 1.2.8: `C` is chosen after `p`, `t_0` and a bound of `|b|`, `|c|`, uniformly in `b`,
    `c`, `f`, `u` (the printed order already lets `C` depend on `t_0`); the Neumann condition holds
    classically with `u ∈ C^{1,0}(Ω̄_T)`. For the constant of Theorem 1.2.7 see LL-E6.

20. **LL-D20. §1.3: comparison and eigenvalue results (pp. 14–27).** Where a result assumes "the
    hypotheses of Theorem 1.3.6" (Lemmas 1.3.9, 1.3.12, 1.3.13, Corollary 1.3.10, Remark 1.3.11),
    the Lean statement assumes the standing setting without the Lipschitz condition of LL-E1
    (weaker hypothesis), and the principal eigenvalue, where it occurs, is a hypothesis (LL-D1).
    Lemmas 1.3.12, 1.3.13 (pp. 19–20): the assumption "`p^i ∈ C^{1+α}(Ω̄)`" printed before Lemma
    1.3.12 is read for `i = 0, …, N`, so that also `p^0 ∈ C^{1+α}(Ω̄)` (needed for
    `φ ∈ C^{2+α}(Ω̄)` by the Schauder theory, as in Lemma 1.3.14; listed in the errata),
    `0 < α < 1`; "equality holds in (1.35)" (resp. (1.36)) means that `w` is a classical solution
    of `L w = μ w`, `B w = 0`; in Lemma 1.3.13, `w ≥ 0` and `w ≢ 0` on `Ω̄`. Remark 1.3.7 (p. 15):
    the solution is strong and positive in `Ω`. Remark 1.3.8 (p. 16): the weighted problem (1.24),
    `β > 0` on `Ω̄`, is the problem with coefficients `β^{−1} a`, `β^{−1} b`, `β^{−1} c`, and "the
    same conclusion" is items 1–4 of Theorem 1.3.6 for it. Remark 1.3.11 (p. 19): the first sentence
    for a generalized strict supersolution (`L w > 0`); the second and third sentences with
    "supersolution" in the generalized or in the strong sense. Proposition 1.3.17 and Remark
    1.3.18 (p. 24): `c` is `α`-Hölder on `Ω̄` (the set `Ω_0 = {x ∈ Ω̄ : c(x) < sup_Ω c}` uses its
    boundary values); `φ_1(d) > 0` in `Ω` is normalised by `sup_Ω φ_1(d) = 1`; "locally uniformly
    in `Ω_0`" is relative to `Ω_0`, and `d → 0` is `d → 0+`. "Concentrates on the set where `c`
    attains its global maximum value" is stated as: for every `δ > 0`, `φ_1(d) → 0` uniformly on
    `{x ∈ Ω̄ : c(x) ≤ sup_Ω c − δ}` as `d → 0+`. Lemma 1.3.20 (p. 27): `N = 1`, `Ω = (0, L)`,
    diffusion rate `d > 0`, drift `α`; `c` continuous on `[0, L]`, nonincreasing and nonconstant;
    `μ_1(α)` is any function whose value at each `α` is the principal eigenvalue, and
    "`∂μ_1/∂α > 0`" includes differentiability. Theorem 1.3.3 (p. 14) has the content and the Lean
    encoding of Theorem B.3.1 (LL-D24).

21. **LL-D21. Chapter 3: comparison for systems (Theorems 3.1.2, 3.1.4, 3.1.5, 3.3.1, 3.3.4,
    pp. 60–70).** Each `L_k = −a_k^{ij} D_{ij} − b_k^j D_j` (no zero-order term) with its boundary
    operator `B_k` satisfies the standing assumptions of Chapter 1, uniform ellipticity (1.3)
    included; for the non-periodic theorems this asks `p_k · n > 0`, `p_k^0 ≥ 0` on
    `∂Ω × [0, T]` (the book: on `SΩ_T`). Theorem 3.1.2 involves no boundary operator and uses the
    interior part only. The generalized sense for systems (Definition 3.1.1, pp. 59–60) is that of
    Chapter 1 for each component, with the coupling `∑_ℓ c_{kℓ} u_ℓ` evaluated at the touching
    point. `inf_{Ω_T} c_{kℓ} > 0` is `ε ≤ c_{kℓ}` for some `ε > 0`. Split statements: Theorem 3.1.2
    into its two conclusions, Theorem 3.3.1 into the main part with items 1–2 and the last part,
    Theorem 3.3.4 into its two parts. Theorem 3.1.5 (p. 61): the boundary data `g_k` may depend on
    `k`, and "`BΩ_T`" is `Ω × {0}`. Theorem 3.3.4 (p. 70): a sub- and a supersolution of (3.22) are
    taken in the competitive order (`u_1` a subsolution and `v_1` a supersolution of their
    equations, the reverse for `(u_2, v_2)`), the reading under which `v_1 ≥ v_2` can hold;
    "`(u_1, v_1) ≢ (u_2, v_2)` in `Ω × {0}`" is a difference at some `x ∈ Ω`. See also LL-E9
    (Remark 3.1.3), LL-E10 (regularity of `f_k`), LL-E11, LL-E12.

22. **LL-D22. Chapter 3: eigenvalue problems (Theorems 3.2.1–3.2.6, 3.2.8, 3.3.2, 3.3.3, Remarks
    3.2.3, 3.2.7, Lemmas 3.2.9, 3.2.10, Corollary 3.2.11, pp. 62–70).** `K ≥ 1`. The coefficients
    "`a^{ij}, b^i, c, p^i, p^0`" of Theorems 3.2.4, 3.2.5 are read componentwise
    (`a_k^{ij}, b_k^i, c_{kℓ}, p_k^i, p_k^0`); "`T`-periodic and continuous" is continuity on
    `Ω̄_T` and periodicity on `Ω̄ × ℝ`, `∂Ω × ℝ`. Regularity of the boundary coefficients: the
    periodic-parabolic statements (Theorems 3.2.1, 3.2.2, 3.3.2, 3.3.3, Remark 3.2.3) assume
    `p_k`, `p_k^0` Lipschitz in `x` and Hölder of some order `θ ∈ (1/2, 1]` in `t`, as in LL-D3,
    and the elliptic ones (Theorems 3.2.4, 3.2.5, 3.2.8, Lemmas 3.2.9, 3.2.10) Lipschitz on `∂Ω`,
    as in LL-E1; the book states continuity. Corollary 3.2.11 has the Neumann condition. Eigenvalues
    and eigenfunctions are encoded as in LL-D2, per component. Item 3 of Theorem 3.2.5 (printed
    "in `Ω̄_T`") is on `Ω̄`. Theorems 3.3.2, 3.3.3: "`c_{12} ≤ 0` and `c_{21} ≤ 0` in `Ω`" and
    "`max{c_{12}, c_{21}} < 0` in `Ω̄`" are read at every point of `Ω_T`, resp. `Ω̄_T`. Theorem 3.2.6
    (p. 65): `N ≥ 1`; "simple" is algebraic multiplicity one; `Λ_1(C)` is the real eigenvalue with
    `Re λ ≤ Λ_1(C)` for every eigenvalue `λ` (`IsPerronFrobeniusEigenvalue`). Remark 3.2.7: "any
    matrix norm" is any norm on the space of `N × N` matrices, submultiplicative or not. Theorem
    3.2.8 and Corollary 3.2.11 (pp. 65, 68): "the principal eigenvalue" is in the sense of Theorem
    3.2.4, as a function of `d ∈ (0, ∞)^K` (resp. of `n`); `max{d_k} → 0` is `d → 0` within
    `(0, ∞)^K`; `max_{x∈Ω̄} Λ_1(c(x))` is a least upper bound; convergence in `C(Ω̄)` is uniform
    convergence of each `c^n_{kℓ}`. Lemmas 3.2.9, 3.2.10 (pp. 65–66): generalized sub- and
    supersolutions of the elliptic system (not defined in the book) are taken componentwise in the
    sense of Definition 1.2.2, with the coupling at the touching point, as in Definition 3.1.1; in
    Lemma 3.2.10, "nonnegative and nontrivial" is `w_k ≥ 0` for every `k` and `w ≢ 0` (weaker than
    every `w_k ≢ 0`).

23. **LL-D23. Chapter 4 (pp. 75–86).** The coefficients satisfy (4.1)–(4.3) and (4.20):
    `(a^{ij}, b^i, c, p^0) ∈ X_coeff` with time-dependent `a^{ij}(x, t)` (as in (4.15), (4.17); the
    text prints `a^{ij}(x)`), `(a^{ij})` symmetric, and `p^0 ∈ C^{1+β,(1+β)/2}(∂Ω × ℝ)` as the
    restriction of a function on `Ω̄ × ℝ`; the normalisation `|Ω| = 1` (p. 81) is not assumed.
    Theorem 4.2.2 (pp. 81–82): assertions 1, 2, 3 are separate statements
    (`lamlou_thm_4_2_2_harnack`, `lamlou_thm_4_2_2_decomposition`,
    `lamlou_thm_4_2_2_exponential_separation`), each for every triple `(φ, ψ, H)` with
    `φ, ψ ∈ C^{2+β,1+β/2}(Ω̄ × ℝ)` and `H` bounded and `β/2`-Hölder satisfying (4.18)–(4.19); the
    existence and uniqueness of the triple is not part of this release. In (4.19)
    `∫_Ω φψ dx = 1` holds for every `t`. Solutions of (4.23) are classical in `Ω̄ × (t_0, ∞)` with
    the initial value taken in `L²(Ω)`; sup norms are written through bounds (`|u_0| ≤ M` on `Ω̄`
    gives `|u(·, t)| ≤ C_2 e^{−γ(t − t_0)} M`), with `C_2`, `γ` independent of `t_0`, `t`, `u_0`.
    Assertion 2: forward invariance of `X^1(t)`, `X^2(t)` for solutions with initial values in
    `X^1(t_0)`, `X^2(t_0)`, and `L²(Ω) = X^1(t) ⊕ X^2(t)` as the existence of exactly one `k` with
    `f − kφ(·, t) ∈ X^2(t)`. Corollary 4.3.3 (p. 86) has the statement of assertion 3. Lemma 4.3.1
    (p. 85): `G` convex and `C^2`, `u` a positive classical solution, (4.32) as a derivative at
    every `t > t_0`. Remark 4.3.2 (p. 86): `G` convex without differentiability, `G''` the a.e.
    derivative of the right derivative, and (4.32) with `≤` in integrated form over
    `[t_1, t_2] ⊂ (t_0, ∞)`. Remark 4.2.3 (pp. 84–85), time-independent coefficients: first part,
    `H` is a constant `λ_1` and `φ`, `ψ` are independent of `t` (misprints LL-D16); second part,
    decay of `e^{−(L − c)t}` on `X² ∩ C(Ω̄)` at the rate `λ_1 + γ` with `λ_1 = H(0)`, for `t > 0`.
    The sentence on time-periodic coefficients has no precise statement and is not formalized.

24. **LL-D24. Appendix B and Theorem 1.3.3 (pp. 14, 258–259).** `X` is a real Banach space; a
    compact linear operator is a bounded operator mapping bounded sets to relatively compact sets;
    `r(T)` is the limit (B.1); `X^*` is the continuous dual and `T^* f = f ∘ T`. Theorem B.3.2:
    assertion 1 is stated for `X ≠ {0}` (for `X = {0}`, `r(T) = 0`); simplicity is geometric, as
    printed; complex eigenvalues are those of the complexification. Theorem B.3.4: `λ` is real.
    Theorem 1.3.3 is identical to Theorem B.3.1.

25. **LL-D25. Appendix C (pp. 273–278).** `C ⊆ K` is a closed cone; `S` is defined on `X` and only
    its values on `C` are used; a compact map sends bounded subsets of `C` to precompact sets
    (continuity not included); the Fréchet derivative at `0` is taken within `C`; `r̃_C(f)` is the
    Bonsall cone spectral radius, with values in `[0, ∞]`; "exactly one of the alternatives"
    (Corollaries C.1.5, C.2.3) is an exclusive disjunction. Semiflows (§C.2): `(t, x) ↦ Φ_t(x)` is
    continuous on `[0, ∞) × C`, an equilibrium is fixed by every `Φ_t`, and convergence is along
    real `t → ∞`. Continuity of the limit maps: as decided in the errata, the map `f` of (S4) is
    assumed continuous on `C` (Lemma C.1.2, Theorem C.1.3, the (S4) alternative of Corollary
    C.1.5), and in (S4′) every `f_t`, `t > 0`, is continuous (Theorem C.2.1, the (S4′) alternative
    of Corollary C.2.3; continuity of `f_1` would suffice). The proof of Lemma C.1.2(5) uses
    Corollary B.4.4, which is stated for continuous maps, and continuity of the limit map is not
    automatic (example in the errata); whether the printed statements hold without it is open. See
    also LL-E13, LL-E14 and the misprints in LL-D16.

26. **LL-D26. Appendix E, §E.1 (pp. 291–303).** `X = X_1 × X_2` carries the product norm (any
    equivalent norm gives the same statements); `K = X_1^+ × (−X_2^+)`; `S` is defined on `X` and
    only its values on `C = C_1 × C_2` are used; `ω(x)` is the set of limits of subsequences of
    `S^n(x)`; a positive fixed point is a fixed point in `Int C` (p. 293); "continuously
    differentiable near `E_i`" is `C^1` on `U ∩ C` for a neighbourhood `U` of `E_i`, with
    derivatives within `C`; "strongly positive w.r.t. `C_j`" is `T(C_j \ {0}) ⊆ Int C_j`.
    "Locally asymptotically stable relative to `I`" (not defined in the book) is Lyapunov stability
    with local attractivity within `I`; in Theorem E.1.16 and Corollary E.1.18 it is taken relative
    to `C`, equivalent at points of `Int C`. "A unique positive fixed point `E^*` with
    `S^n(x) → E^*`" is: exactly one positive fixed point, and it attracts every `x ∈ C` with
    `x_1, x_2 ≠ 0`. Theorem E.1.7 (p. 294): "exactly one" is an exclusive disjunction; Theorem
    E.1.15 (p. 302): the trichotomy is "at least one of" (what the proof shows). Corollary E.1.8
    (p. 296): "both unstable relative to `I`" (not defined in the book) is stated as "neither is
    locally asymptotically stable relative to `I`", which follows from either reading of
    instability (not Lyapunov stable; repelling, as glossed on p. 296), so the statement contains
    the printed one. Corollary E.1.10 (p. 298): "linearly unstable" is the disjunction of the
    conditions of Proposition E.1.9 (at `E_2`; the symmetric conditions at `E_1`). Proposition
    E.1.9 (p. 297): `B_δ(E_2)` (defined in the book only for `E_0`) is the closed `δ`-ball about
    `E_2` within `{0} × C_2`. Lemma E.1.4 (p. 293) assumes only the setting and (H3), as printed.
    Lemma E.1.5 (p. 294): the first half only (`E_0` is the only fixed point in `B_δ(E_0)`), under
    the setting, (H2) and `x̂_i ∈ Int C_i`; the index assertion `i(S, B_δ(E_0), I) = 0`, which
    needs the index of Appendix A, is not formalized. Lemma E.1.11 (p. 298) assumes (H1)–(H4)
    (added hypothesis): the lemma lists none, but `E_2` is defined through (H3) and the proof uses
    (H1) and (H3). Lemma E.1.14 (p. 300): an isolated fixed point has a neighbourhood containing no
    other fixed point of `C`.

## Proof routes

Where a Lean proof follows a route different from the book's, the statement is unaffected; the
routes that replace a printed argument are K-D5 and K-D6. The parabolic oblique/Robin theorem is
proved by flattening the boundary, straightening the oblique vector field by a time-slice
preserving change of variables, an exponential gauge for the Robin term, and constant-coefficient
half-space models reduced to Krylov's whole-space theory.

## Outside scope

The parts of the Lam–Lou book not listed in `LamLou/README.md` (later releases). Sources consulted only as
references (cited with "See also" in the code, not checked against the original): Evans; Evans–
Gariepy; Adams–Fournier; Ladyzhenskaya–Solonnikov–Ural'tseva; Stein; McShane.
