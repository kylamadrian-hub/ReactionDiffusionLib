# Foundations/CauchyProblemRegularity

The Cauchy problem for the scalar equation in a shifting environment

    n_t − n_xx = n (g(x − s(t)) − n),   t > 0, x ∈ ℝ,   n(0, ·) = n₀,

with `g` bounded and measurable (no continuity), and the parabolic tools used to study it: weak
and strong sub/supersolutions, energy maximum principles, comparison principles in
`W^{2,1}_{p,loc}` and on moving domains, existence by Picard iteration, regularity of mild
solutions, and time-Lipschitz bounds. Namespace `ReactionDiffusionLib.Cauchy`.

Solution classes:

- `IsShiftSolution g s n₀ n` (in `Foundations/SharedDefs`): measurable, nonnegative, bounded
  for `t > 0`, and the Duhamel formula `n(t) = G_t ∗ n₀ + ∫₀ᵗ G_{t−τ} ∗ [n(g(· − s) − n)](τ) dτ`;
- `IsMildSolBounded g s n₀ n m`, `IsMildSolution`: in addition continuous for `t > 0`, `0 ≤ n ≤ m`;
- `IsCauchySol g s n₀ n`: the strong class, `W^{2,1}_{p,loc}` on every quadrant with the
  equation almost everywhere, `0 ≤ n ≤ 1`, and the Duhamel formula.

These are classical results (see K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion
Equations: Theory and Applications to Spatial Ecology and Evolutionary Biology*, Lecture Notes on
Mathematical Modelling in the Life Sciences, Springer, Cham, 2022; Ladyzhenskaya–Solonnikov–Ural'tseva, *Linear and Quasi-linear Equations of
Parabolic Type*, AMS 1968); the proofs are written for this library. Everything is proved from
Mathlib, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Strong class `W^{2,1}_{p,loc}` on quadrants | `quadrant`, `HasW21pDerivs` | `StrongSolutionDefs` |
| Weak (`W^{2,1}_{∞,loc}`) and strong sub/supersolutions | `HasAEDerivs`, `IsAESub`, `IsAESuper`, `IsW21pSuper` | `WeakStrongSuperSubDefs` |
| Calculus for weak derivatives (slices, FTC, absolute continuity) | `hasAEDerivs_of_ftc`, `ftc_of_ac_ae`, … | `AEDerivsCalculus` |
| Weak derivatives of `β(t) v(t, y)` | `hasAEDerivs_timeMul` | `AEDerivsTimeProduct` |
| Chain rule, bounded supersolutions, gluing in `HasAEDerivs` | `HasAEDerivs.comp`, `HasAEDerivs.one_sub_exp_neg`, `HasAEDerivs.glue`, `HasAEDerivs.mul_time` | `AEDerivsChainRuleGlue` |
| Weak maximum principle on a rectangle (energy argument) | `rect_weak_max_of_bdd`, `rect_weak_max` | `WeakMaxPrinRectangle` |
| The same in `W^{2,1}_{p,loc}` | `rect_weak_max_of_bdd_w21p` | `WeakMaxPrinRectangleW21p` |
| Comparison of weak sub/supersolutions on the quadrant | `aeComparison_of_bdd`, `aeComparison` | `WeakComPrinQuadrant` |
| Comparison principle in `W^{2,1}_{p,loc}` | `w21Comparison_of_bdd`, `cauchy_w21Sub_and_w21Super` | `ComPrinW21p` |
| Weak maximum principle on moving strips; fixed-frame classes | `movingStrip_weak_max`, `IsFixedFrameSub`, `IsFixedFrameSuper`, `cauchy_isFixedFrameSub_and_super` | `WeakMaxPrinMovingStrip` |
| Comparison on moving half-lines and moving strips | `comparison_movingLeftHalf`, `comparison_movingRightHalf`, `comparison_movingStrip`, `cauchy_le_of_super_movingLeftHalf`, … | `ComPrinMovingHalfLines` |
| Heat semigroup, restart, comparison from `t = 0` via Duhamel | `heatKernel_semigroup`, `heatConv_restart`, `mild_comparison_from_zero` | `DuhamelComPrinFromZero` |
| Picard existence for the clipped Duhamel equation | `picardIter`, `picardLim`, `picardLim_duhamel` | `PicardClippedDuhamel` |
| Comparison, uniqueness, bounds for `IsShiftSolution` | `shift_comparison`, `shift_unique`, `shift_le_of_le` | `ShiftSolutionComPrinUniqueness` |
| Continuity of Duhamel solutions for `t > 0` | `duhamelForm_continuousOn`, `shift_continuousOn` | `ShiftSolutionContinuity` |
| Shift solutions are mild | `IsMildSolBounded`, `isMildSolBounded_of_shift` | `ShiftSolutionMildClass` |
| `IsMildSolBounded … 1` is `IsMildSolution` | `isMildSolution_of_isMildSolBounded_one` | `MildClassToIsMildSolution` |
| Heat-kernel gradient, convolutions, drifting potentials | `eqK`, `hasDerivAt_heatConv_drift`, `hasDerivAt_heatPotential_drift` | `HeatKernelGradientPotential` |
| Two derivatives of a heat convolution; heat equation for `G_s ∗ w` | `hasDerivAt_conv_heatKernelDeriv`, `hasDerivAt_heatConv_time` | `HeatConvSecondDeriv` |
| Kernel estimates for time-Lipschitz bounds | `heatConv_shift_lipschitz`, `heatConv_time_le` | `TimeLipKernelEstimates` |
| One-step time-increment estimate in the moving frame | `mild_movingFrame_timeLip_step` | `MovingFrameTimeLipStep` |
| Mild solutions are Lipschitz in time (moving frame) | `mild_movingFrame_timeLip` | `MovingFrameTimeLip` |
| Smoothing by the heat semigroup | `heatConv_heatEquation`, `hasDerivAt_heatConv_of_lipschitz`, `lipschitz_of_heatConv_incr` | `HeatSemigroupRegularity` |
| Space regularity of mild solutions with bounded source | `wholeLineMild_hasDerivAt_space`, `wholeLineMild_deriv_lipschitz` | `MildSpaceRegularity` |
| Time-Lipschitz mild solutions solve the equation a.e. | `wholeLineMild_ae_equation` | `MildSolvesEquationAE` |
| Mild solutions: source form, time-Lipschitz in the fixed frame | `cauchy_isWholeLineMild`, `cauchy_timeLipschitz` | `MildSolutionTimeLip` |
| Mild ⇒ strong: `W^{2,1}` derivatives, equation a.e. | `cauchy_hasW21pDerivs` | `MildSolutionIsStrongW21` |
| The strong class; shift solutions with `0 ≤ g, n₀ ≤ 1` are strong | `IsCauchySol`, `cauchy_continuousOn`, `isCauchySol_of_unit` | `CauchySolutionStrongClass` |
| Comparison of mild sub/supersolutions; positivity | `mild_comparison`, `cauchy_pos`, `cauchy_ge_of_mildSub` | `MildComPrinPositivity` |
| Moving-frame Dirichlet subsolution: rectangle inequality | `dirichletSub_rect_ineq`, `dirichletSub_weighted_rect_ineq` | `MovingFrameMildSub` |
| … the limits: it is a mild subsolution | `movingDirichletSub_isMildSub` | `MildSubLimits` |
| Moving-frame whole-line supersolution is a mild supersolution | `movingSuper_isMildSuper`, `cauchy_le_of_mildSuper` | `MovingFrameMildSuper` |
| Heat upper bound, exponential/Gaussian decay, far-left lower bound | `cauchy_le_exp_heatConv`, `cauchy_le_exp_linear`, `cauchy_le_gaussian`, `cauchy_ge_logistic_farLeft`, `cauchy_levelSet_nonempty` | `HeatUpperBoundDecay` |
