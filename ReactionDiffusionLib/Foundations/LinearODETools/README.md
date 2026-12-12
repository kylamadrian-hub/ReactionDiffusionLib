# Foundations/LinearODETools

Tools for ordinary differential equations on the line and on half-lines, as used for travelling
waves of reaction-diffusion equations and systems: global existence for linear systems,
variation of constants and Green kernels of constant-coefficient second-order operators,
minimum principles, monotone iteration between ordered sub- and supersolutions (with kinks),
and decay estimates for first-order factors. Namespace `ReactionDiffusionLib.ODE`;
the three sub/supersolution-scheme files use `ReactionDiffusionLib.ODE.SubSuper`.

These are classical results; the proofs are written for this library. Everything is proved
from Mathlib, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Linear ODE systems `x' = A(t) x + b(t)` with continuous coefficients: global existence and uniqueness on `ℝ` | `linear_exists`, `linear_unique` | `LinearODEGlobalExistence` |
| Variation of constants for `D y'' + c y' + κ y = f` | `variation_of_constants` | `VariationOfConstants` |
| Bounds for `∫_{ξ₀}^{ξ} e^{−m(ξ−s)} h(s) ds` with `|h| ≤ H(1+s)^k e^{−σs}`, three regimes | `abs_expConv_le_of_lt`, `abs_expConv_le_of_eq`, `abs_expConv_le_of_gt`, `abs_expTail_le` | `HalfLineExpConvBounds` |
| Green operator of `D y'' + c y' − σ y` on `ℝ`: order, translation, `C²`, solves the equation | `greenOp_mono`, `greenOp_antitone`, `greenOp_ode` | `GreenKernelSecondOrder` |
| Minimum principle on `ℝ` for functions with downward kinks | `kink_min_principle` | `MinPrinWithKinks` |
| Monotone iteration: a nonincreasing `C²` solution of a two-component wave system between kink super/subsolutions | `IsKinkSuper`, `IsKinkSub`, `monotone_iteration` | `MonotoneIterationWaves` |
| Gluing two smooth pieces at one kink | `glue`, `isKinkSuper_glue`, `isKinkSub_glue` | `GlueKinkSuperSub` |
| Antitone gluing, gluing points, small constants, exponential limits | `antitone_glue`, `exists_glue_point`, `eventually_mul_le`, `tendsto_expNeg_atTop` | `AntitoneGlueChoices` |
| Positivity for `U'' + cU' + qU = 0`; minimal speed `c ≥ 2√κ`; Riccati blow-up | `pos_of_linear_ode`, `speed_ge`, `riccati_blowup` | `WavePositivitySpeedBound` |
| Limits of bounded monotone waves are equilibria | `reaction_limit_eq_zero`, `wave_limits` | `MonotoneWaveLimits` |
| Decay for `Y' + ΛY = f`; limits with exponential rate | `first_order_decay`, `exists_limit_rate` | `FirstOrderTailDecay` |
| Bounded solutions of the backward equation `Z' = ρZ + f`, `ρ > 0` | `backward_decay`, `nonneg_of_backward` | `BackwardFirstOrderDecay` |
| Small calculus lemmas: `e^{−sξ}`, `C²` via `HasDerivAt`, second-derivative test, eventual smallness | `hasDerivAt_expNeg`, `contDiff_two_of_hasDerivAt`, `deriv2_nonneg_of_isLocalMin`, `eventually_small` | `ExpC2SecondDerivTest` |
| Explicit logistic solution `ρ' = ρ(k − ρ)`, `ρ(0) = c`, `ρ → k` | `logisticSol`, `hasDerivAt_logisticSol`, `tendsto_logisticSol` | `LogisticODESolution` |
| Abstract monotone scheme: minimal and maximal fixed points between ordered sub/supersolutions | `SubSuper.MonotoneScheme`, `MonotoneScheme.exists_minimal`, `MonotoneScheme.exists_maximal` | `MonotoneSchemeSubSuper` |
| Sub/supersolution method for integral-kernel operators on a measure space | `SubSuper.KernelData`, `SubSuper.exists_minimal_maximal_of_kernel` | `SubSuperIntegralKernel` |
| Green's kernels of `−w'' − bw' + Kw` on the line and on a half-line (Dirichlet), with regularity | `SubSuper.greenLine`, `SubSuper.greenHalf`, `kernelData_greenLine`, `kernelData_greenHalf` | `SubSuperGreenKernelLine` |
