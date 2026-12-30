# Errata and deviations

This record lists where the Lean statements of the folders `GilbargTrudinger/`, `Krylov/`,
`ParabolicEmbedding/`, `ObliqueProblem/`, `ParabolicOblique/`, `EllipticOblique/`,
`Papers/GirardinLam/`, `Papers/CalvezLam/`, `Papers/LiuLiuLam/` and `Viscosity/` differ from the printed sources, and why. An **erratum** is a printed
statement that is false as written; it is listed only when the evidence is a counterexample.
Everything else, including conventions that the source fixes elsewhere (a standing assumption, a
normalisation stated in a proof) and different proof routes, is a **deviation**. A missing argument
that the formalization supplies for a true step is a deviation (proof supplement), not an erratum.
For Liu–Liu–Lam III the record also lists as errata a wrong constant in a proof and a misprint in
a proposition used in a proof, which the formal proof corrects (LLL-E2, LLL-E3); they affect no
theorem. Locations are printed page numbers of the pinned editions (for Girardin–Lam, of the
journal version; for Calvez–Lam, of arXiv:1809.05317v1; for Liu–Liu–Lam, of the arXiv versions):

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
  271 (2021), 665–718; this version omits Theorem C).

Entries are counted once even when they recur in several statements. Every main theorem of
these folders is proved from Mathlib, PaperLib and Tau Ceti with the axioms `propext`,
`Classical.choice`, `Quot.sound` only; the only erratum that affects a main theorem is LLL-E1,
and the Lean statement includes the corrected hypothesis.

| Source | Errata | Deviations |
| --- | --- | --- |
| Gilbarg–Trudinger | 1 | 8 |
| Krylov | 0 | 7 |
| Chen | 0 | 5 |
| Girardin–Lam | 1 | 7 |
| Calvez–Lam | 1 | 5 |
| Liu–Liu–Lam | 3 | 10 |
| Own statements (`ObliqueProblem/`, `ParabolicOblique/`, `EllipticOblique/`, whole-space embedding) | — | 4 |
| **Total** | **6** | **46** |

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
   Theorem 1.2 uses. An erratum by the authors, with a proof of Theorem 1.2 by comparison with a
   scalar Fisher–KPP equation in a shifting habitat, is in preparation.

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

## Proof routes

Where a Lean proof follows a route different from the book's, the statement is unaffected; the
routes that replace a printed argument are K-D5 and K-D6. The parabolic oblique/Robin theorem is
proved by flattening the boundary, straightening the oblique vector field by a time-slice
preserving change of variables, an exponential gauge for the Robin term, and constant-coefficient
half-space models reduced to Krylov's whole-space theory.

## Outside scope

The Lam–Lou book (a later release). Sources consulted only as
references (cited with "See also" in the code, not checked against the original): Evans; Evans–
Gariepy; Adams–Fournier; Ladyzhenskaya–Solonnikov–Ural'tseva; Stein; McShane.
