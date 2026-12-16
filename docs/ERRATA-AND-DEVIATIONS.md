# Errata and deviations

This record lists where the Lean statements of the folders `GilbargTrudinger/`, `Krylov/`,
`ParabolicEmbedding/`, `ObliqueProblem/`, `ParabolicOblique/` and `EllipticOblique/` differ from
the printed sources,
and why. An **erratum** is a printed statement that is false as written; it is listed only when
the evidence is a counterexample. Everything else, including conventions that the source fixes
elsewhere (a standing assumption, a normalisation stated in a proof) and different proof routes,
is a **deviation**. A missing argument that the formalization supplies for a true step is a
deviation (proof supplement), not an erratum. Locations are printed page numbers of the pinned
editions:

* GT: D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  reprint of the 1998 edition, Classics in Mathematics, Springer, 2001;
* Krylov: N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008;
* Chen: Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese), Peking University Press, 2003.

Entries are counted once even when they recur in several statements. No erratum affects a
main theorem: every main theorem of these folders is proved from Mathlib, PaperLib and Tau Ceti
with the axioms `propext`, `Classical.choice`, `Quot.sound` only.

| Source | Errata | Deviations |
| --- | --- | --- |
| Gilbarg–Trudinger | 1 | 8 |
| Krylov | 0 | 7 |
| Chen | 0 | 5 |
| Own statements (`ObliqueProblem/`, `ParabolicOblique/`, `EllipticOblique/`, whole-space embedding) | — | 4 |
| **Total** | **1** | **24** |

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
