# Calvez–Lam: uniqueness for a constrained Hamilton–Jacobi equation

Lean formalization of the main results of

> V. Calvez, K.-Y. Lam, *Uniqueness of the viscosity solution of a constrained Hamilton–Jacobi
> equation*, [arXiv:1809.05317v1](https://arxiv.org/abs/1809.05317v1) (2018); published in
> Calc. Var. Partial Differential Equations **59** (2020), Article 163,
> [doi:10.1007/s00526-020-01819-0](https://doi.org/10.1007/s00526-020-01819-0).

Theorem numbers, page numbers and quotations in this folder refer to arXiv:1809.05317v1. The
published version (Calc. Var. 59 (2020), Art. 163) numbers the results as follows:

| arXiv v1 | Published version |
| --- | --- |
| Theorem 1 (p. 4) | Theorem 1 (p. 4), with the constraint stated as display (1.7) |
| Theorem 2 (p. 5) | Theorem 2 (p. 5) |
| Theorem 9 (p. 13, pessimization principle) | Theorem 5 (p. 7) |
| Lemmas 5–8 | Lemmas 8–11 |
| Proposition 14 (p. 15), Step #6 (p. 19) | Proposition 14 (p. 17), Step #4 (p. 21) |

The Lean name `CalvezLam.thm5` follows the published numbering.

The problem is

$$\partial_t u + H(I(t), x, d_x u) = 0, \qquad \min_{x\in\mathbb R^d} u(t, x) = 0, \qquad u(0, \cdot) = g,$$

for `t ∈ (0, T)`, `x ∈ ℝᵈ`, where the scalar function `I(t)` is an unknown attached to the
constraint `min u(t, ·) = 0`. Namespace `CalvezLam`.

## What is formalized

| Paper | Lean | File |
| --- | --- | --- |
| Theorem 1 (p. 4): two `BV` functions `I₁, I₂` whose variational solutions satisfy the constraint coincide a.e., and so do the variational solutions | `CalvezLam.thm1` | [`Thm1.lean`](Thm1.lean) |
| Theorem 2 (p. 5): the variational solution is a locally Lipschitz viscosity solution and the unique one **among solutions `u ≥ 0`** | `CalvezLam.thm2_v2` | [`Thm2_v2.lean`](Thm2_v2.lean) |
| Theorem 9 (p. 13, pessimization principle): under (L5), `I` is non-decreasing (up to a.e. equality) | `CalvezLam.thm5` | [`Thm5.lean`](Thm5.lean) |

### Theorem 2 and the condition `u ≥ 0`

**The formalized statement.** Theorem 2 is formalized with the additional condition `u ≥ 0` in the
uniqueness clause: the variational solution `V` is the unique locally Lipschitz viscosity solution
among solutions `u ≥ 0`. This is how the paper reads the problem, since "the solution is nonnegative
by definition" (p. 5), and it is the condition under which the comparison `u ≥ V` of Proposition 14
holds (more generally, it suffices that `u` is bounded below on `[0, T'] × ℝᵈ` for every `T' < T`).
The name `thm2_v2` is that of the statement with this condition.

**Why the condition is needed.** The hypothesis `u ≥ 0` (or `u` bounded below) is implicit
throughout the paper and is missing from the printed statement of Proposition 14 (a typo, entry
CL-E1); Theorem 2 is formalized with `u ≥ 0` accordingly (entry CL-D1). It cannot be dropped:
without a lower bound on `u`, uniqueness fails. Take `d = 1`, `H(I, x, p) = p²/2 − x⁴ − I` (so
`L(I, x, v) = v²/2 + x⁴ + I`), `I ≡ 0` and `g(x) = (√2/3)|x|³`. These satisfy (H1), (L1)–(L4) and
(G), and the variational solution is `V = g ≥ 0`, since `g′(x)²/2 = x⁴`. Let `U` solve
`U′ = −ξ − √(ξ² + 6U + 2ξ⁴)`, `U(0) = 10`; it exists on `[0, ∞)` and tends to `−∞`. With
`G(ξ) = (√2/3)ξ³`, the function

$$u(t, x) = t^{-3}\,\min(G, U)(|x|\,t) \quad (t \gt 0), \qquad u(0, \cdot) = g,$$

equals `g` near `t = 0` on every compact set, is locally Lipschitz, and is a viscosity solution (the
minimum of two `C¹` solutions, glued along the curve `|x| t = ξ*`, `ξ* ≈ 1.37`, where the two
branches meet). But `u(t, x) < V(t, x)` wherever `|x| t > ξ*`, and `u(t, x) < 0 ≤ V(t, x)` wherever
`|x| t > ξ₀ ≈ 1.595`: so `u ≠ V`, and `u ≥ 0` fails. In the proof of Proposition 14, the extraction
of a convergent sequence of backward curves (Step #6, p. 19) needs the curves to stay in a compact
set; this holds when `u` is bounded below, and fails here because the backward characteristics of
`ẍ = 4x³` reach infinity in finite time. The example was checked by hand and numerically (its
algebraic identities also in Lean); it is not itself a Lean theorem. Theorems 1 and 9 are not
affected. Details:
[`docs/ERRATA-AND-DEVIATIONS.md`](../../../docs/ERRATA-AND-DEVIATIONS.md#calvezlam), entries CL-E1
and CL-D1.

Definitions (one per file, each quoting the paper):

| Paper | Lean | File |
| --- | --- | --- |
| (H1), p. 3 | `SatisfiesH1` | [`SatisfiesH1.lean`](SatisfiesH1.lean) |
| (L1)–(L4), p. 4; (L5), p. 13 | `SatisfiesL1` … `SatisfiesL5` | `SatisfiesL1.lean` … `SatisfiesL5.lean` |
| (G), p. 4 | `SatisfiesG` | [`SatisfiesG.lean`](SatisfiesG.lean) |
| Lagrangian (1.5), p. 4 | `lagrangian` (via `ReactionDiffusionLib.Viscosity.legendreTransform`) | [`Lagrangian.lean`](Lagrangian.lean) |
| variational solution (1.4), pp. 3–4 | `variationalSolution` (`EReal`-valued infimum) | [`VariationalSolution.lean`](VariationalSolution.lean) |
| solution pair of (1.1) (Theorem 9; Corollaries 3–4) | `IsSolutionPair` | [`IsSolutionPair.lean`](IsSolutionPair.lean) |
| viscosity supersolution, Definition 13 (p. 15), localised in time | `ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution` | [`Viscosity/IsTimeMeasurableHJSupersolution.lean`](../../Viscosity/IsTimeMeasurableHJSupersolution.lean) |
| viscosity subsolution (not printed in the paper; Lions–Perthame (1987), formulation (9), localised in time) | `ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSubsolution` | [`Viscosity/IsTimeMeasurableHJSubsolution.lean`](../../Viscosity/IsTimeMeasurableHJSubsolution.lean) |

## Lean statements

Each statement is quoted from its file up to the proof, which is a one-line call
`by exact ReactionDiffusionLib.Proof.CalvezLam.<name> …` of the proof module
`ReactionDiffusionLib/Proof/CalvezLam_<File>.lean`.

```lean
/-- **Calvez–Lam, Theorem 1.** Under (H1), (L1)–(L4) and (G), if `I₁, I₂` have bounded variation
on `(0, T)` and their variational solutions satisfy the constraint
`min_x Vⱼ(t, x) = 0` for `t ∈ (0, T)`, then `I₁ = I₂` a.e. on `(0, T)` and `V₁ = V₂` on
`(0, T) × ℝᵈ`. -/
theorem thm1 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I₁ I₂ : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI₁ : BoundedVariationOn I₁ (Set.Ioo 0 T)) (hI₂ : BoundedVariationOn I₂ (Set.Ioo 0 T))
    (hV₁ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₁ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₁ g t x = 0)
    (hV₂ : ∀ t ∈ Set.Ioo 0 T, (∀ x, 0 ≤ variationalSolution (lagrangian H) I₂ g t x) ∧
      ∃ x, variationalSolution (lagrangian H) I₂ g t x = 0) :
    I₁ =ᵐ[volume.restrict (Set.Ioo 0 T)] I₂ ∧
      ∀ t ∈ Set.Ioo 0 T, ∀ x,
        variationalSolution (lagrangian H) I₁ g t x =
          variationalSolution (lagrangian H) I₂ g t x :=
```

```lean
/-- **Calvez–Lam, Theorem 2.** Under (H1), (L1)–(L4), for `g` satisfying (G) and `I` of bounded
variation on `(0, T)`, the variational solution `V` is a locally Lipschitz viscosity solution of
`∂ₜu + H(I(t), x, dₓu) = 0`, `u(0, ·) = g` on `[0, T) × ℝᵈ`, and every non-negative locally
Lipschitz viscosity solution of this problem equals `V` there (non-negativity as in (1.1): "the
solution is nonnegative by definition", p. 5). -/
theorem thm2_v2 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hg : SatisfiesG g)
    (hI : BoundedVariationOn I (Set.Ioo 0 T)) :
    (∃ v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = v t x) ∧
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => v z.1 z.2) ∧
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T v ∧
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T v ∧
      ∀ x, v 0 x = g x) ∧
    ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Ico 0 T, ∀ x, 0 ≤ u t x) →
      LocallyLipschitzOn (Set.Ico 0 T ×ˢ Set.univ)
        (fun z : ℝ × EuclideanSpace ℝ (Fin d) => u z.1 z.2) →
      IsTimeMeasurableHJSubsolution (fun t x p => H (I t) x p) T u →
      IsTimeMeasurableHJSupersolution (fun t x p => H (I t) x p) T u →
      (∀ x, u 0 x = g x) →
      ∀ t ∈ Set.Ico 0 T, ∀ x, variationalSolution (lagrangian H) I g t x = u t x :=
```

```lean
/-- **Calvez–Lam, Theorem 9 (pessimization principle).** Under (H1), (L1)–(L5) and (G), for every
solution pair `(u, I)` of (1.1), `I` coincides a.e. on `(0, T)` with a non-decreasing function. -/
theorem thm5 {d : ℕ} (H : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (T : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : ℝ → ℝ)
    (hH : ContDiff ℝ 2
      (fun z : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => H z.1 z.2.1 z.2.2))
    (hH1 : SatisfiesH1 H)
    (hL1 : SatisfiesL1 (lagrangian H)) (hL2 : SatisfiesL2 (lagrangian H))
    (hL3 : SatisfiesL3 (lagrangian H)) (hL4 : SatisfiesL4 (lagrangian H))
    (hL5 : SatisfiesL5 (lagrangian H))
    (hg : SatisfiesG g)
    (h : IsSolutionPair H g T u I) :
    ∃ J : ℝ → ℝ, MonotoneOn J (Set.Ioo 0 T) ∧ I =ᵐ[volume.restrict (Set.Ioo 0 T)] J :=
```

## Dependency graph

[![Dependency graph of the Calvez–Lam formalization](figures/dependency_graph.png)](figures/dependency_graph.svg)

Source: [`figures/dependency_graph.tex`](figures/dependency_graph.tex) (TikZ; a PNG copy is
[`figures/dependency_graph.png`](figures/dependency_graph.png)). The arrows show the main
dependencies between groups of modules; the complete graph is the import graph of
`Internal/`.

## Proof routes

The statements are those of the paper (with the readings listed in each docstring); some proofs
follow a different route. The routes are recorded in
[`docs/ERRATA-AND-DEVIATIONS.md`](../../../docs/ERRATA-AND-DEVIATIONS.md#calvezlam):

* **CL-R1 (minimising curves).** Minimising curves of (1.4) are obtained from minimisers of
  Lipschitz-constrained problems, with a velocity bound independent of the constraint from
  dynamic programming and (L3), (L4); Lemma 6 is proved for one minimising curve at each point,
  which is what Theorem 1 uses.
* **CL-R2 (Theorem 9).** Steps #1 and #2 of the proof are derived directly from the two viscosity
  inequalities satisfied by the solution pair (with quadratic test functions), without
  identifying `u` with the variational solution; Step #3 is a real-analysis lemma on the
  right-continuous representative of `I`.
* **CL-R3 (Theorem 2).** That `V` is a viscosity solution is proved by dynamic programming. The
  comparison `u ≤ V` follows Proposition 12. The comparison `V ≤ u` for `u ≥ 0` uses a spatial
  inf-convolution of `u` and a continuation argument along Lipschitz curves, in place of the
  viability argument of Proposition 14.

Hypotheses (L1), (L2) are not used in the proof of Theorem 2, and (L1), (L3), (L4), (G) are not
used in the proof of Theorem 9; they are kept in the statements as printed.

## Checking

From the repository root, after `lake exe cache get`:

```sh
lake build ReactionDiffusionLib.Papers.CalvezLam.Thm1 ReactionDiffusionLib.Papers.CalvezLam.Thm2_v2 \
  ReactionDiffusionLib.Papers.CalvezLam.Thm5
python3 scripts/axiom_audit.py
```

The axiom audit checks that every declaration depends only on `propext`, `Classical.choice` and
`Quot.sound`. The Palomar entry [`Palomar/CalvezLam`](../../../Palomar/CalvezLam) restates the
three theorems with the definitions they use for Comparator.

The hypotheses of each theorem are satisfiable: for `H(I, x, p) = |p|² − I`, `g(x) = |x|²` and
`I ≡ 0` (any `d`, any `T`), all hypotheses of Theorems 1 and 2 hold, and
`V(t, x) = |x|²/(1 + 4t)` with `I ≡ 0` is a solution pair satisfying the hypotheses of Theorem 9;
Theorem 2 applied to this model shows that its uniqueness clause has solutions and forces
`u(t, 0) = 0`. The witnesses are proved in [`NonVacuity.lean`](NonVacuity.lean).

## Dependencies

Mathlib; Tau Ceti (absolutely continuous functions, the du Bois-Reymond lemma, Arzelà–Ascoli);
the PaperLib modules `Dynamics.AubryMather.Legendre` (Legendre transform of a superlinear convex
function) and `Analysis.Viscosity.NonautonomousHamiltonJacobi` (viscosity solutions for
continuous Hamiltonians); `ReactionDiffusionLib.Viscosity` (the two viscosity notions and the
Legendre transform).
