# HeatExpTailAheadOfFront

Exponential tails ahead of the front, for the linear equation `ψ_t − ψ_xx = (1 − a)ψ` and for the
logistic equation `w_t − w_xx = w(1 − a − w)`, `0 < a < 1`, with bounded nonnegative data `ψ₀`
whose right tail is `ψ₀(x) = x^q e^{−λx}`, `0 < λ ≤ √(1 − a)`. With
`c_λ = λ + (1 − a)/λ` (`cLam`), both solutions behave like

    (x − 2λt)^q e^{−λ(x − c_λ t)}

uniformly far ahead of the front. Namespace `ReactionDiffusionLib.LamWu`.

## Sources and credit

* The right-tail asymptotics of the linear equation `ψ_t − ψ_xx = (1 − a)ψ` (modules
  `HeatRightTailAsymp`, `LinearRightTailRepresentation`) is **Lemma B.1** of É. Bouin, K.-Y. Lam,
  C.-H. Wu, *Logarithmic corrections and interacting fronts in shifting environments and
  competition systems*, arXiv:2610.26702. The lemma is due to these authors; it improves
  K.-Y. Lam, C.-H. Wu, Lemma 2.3 (arXiv:2509.11521).
* The logistic tail (module `LamWuLogisticTail`, theorem `logistic_rightTail_asymptotics`) is
  **Lemma B.2(i)** of Bouin–Lam–Wu (arXiv:2610.26702): the normalised quantity
  `(x − 2λt)^{−q} e^{λ(x − c_λ t)} w(t, x)` tends to `1` uniformly on `x ≥ (c_λ + δ)t`. Its proof
  combines Lemma B.1 with **Proposition 3.1** of K.-Y. Lam, C.-H. Wu, *On the logarithmic
  correction of transition fronts in shifting environments*, Indiana Univ. Math. J. (to appear;
  arXiv:2509.11521), here in the case `f(w) = w(1 − a − w)`, `R = 1 − a`. The statements
  (3.1)–(3.3) of Proposition 3.1 (ratio bound `w/ψ ≥ 1 − Ce^{−δ₁t}` beyond `m(t) + 2δt`, limit
  along curves, two-sided bound) are not formalized as such; the identity `w = ψ − I` (Lam–Wu
  (3.5), from the proof of Proposition 3.1) is. In place of Lam–Wu, Lemma 3.3, the proof uses
  the remainder estimate `logisticRemainder_le`, an analogue with different hypotheses (a given
  exponential bound on the solution).

The proofs are written for this library. Everything is proved from Mathlib and the
`Foundations` folders, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Right-tail asymptotics of `e^{(1−a)t} G(t) ∗ ψ₀` on `x ≥ (2λ + δ)t` | `heatConv_rightTail_asymptotics` | `HeatRightTailAsymp` |
| Lemma B.1: representation by completing the square; tail asymptotics and two-sided bounds | `linearHeat_completeSquare_repr`, `linearHeat_rightTail_asymptotics` | `LinearRightTailRepresentation` |
| Bouin–Lam–Wu, Lemma B.2(i) (proof via Lam–Wu, Prop. 3.1, and Lemma B.1): tail of the logistic solution on `x ≥ (c_λ + δ)t` | `logistic_rightTail_asymptotics` | `LamWuLogisticTail` |
| Duhamel formula `w = ψ − I`, `I ≥ 0` (Lam–Wu (3.5)); bound on `I` (an analogue of Lam–Wu, Lemma 3.3) | `logistic_eq_linearHeat_sub_remainder`, `logisticRemainder_le` | `LamWuLogisticTail` |
