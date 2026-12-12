# Foundations/HeatKernelDuhamel

The heat kernel `G(t, x) = (4πt)^{−1/2} e^{−x²/(4t)}`, the Duhamel formula for

    w_t = D w_xx + c w_x + g(t, x)

on the whole line, and the resulting uniform estimates and compactness for bounded classical
solutions of weakly coupled systems `w_t = d_i w_yy + c w_y + H(w)_i`. Namespace
`ReactionDiffusionLib.Heat`.

These are classical results (see Friedman, *Partial Differential Equations of Parabolic Type*,
Prentice-Hall 1964; K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations:
Theory and Applications to Spatial Ecology and Evolutionary Biology*, Lecture Notes on
Mathematical Modelling in the Life Sciences, Springer, Cham, 2022); the proofs are written for this library. Everything is proved from Mathlib,
with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Unit mass, space derivative and `L¹` bounds of the heat kernel | `integral_heatKernel_sub`, `hasDerivAt_heatKernel`, `integral_abs_hkD` | `HeatKernelMassL1` |
| Gaussian moments against exponentials, `∫ G(t, z − b) e^{c(z−b)} dz = e^{c²t}` | `integral_heatKernel_sub_mul_exp`, `integral_heatKernel_sub_mul_exp_abs_le` | `GaussianExpMoments` |
| `L¹` translation; heat convolutions of bounded functions are bounded and Lipschitz | `integral_abs_heatKernel_sub_sub_le`, `abs_heatConv_le`, `abs_conv_sub_conv_le` | `HeatConvTranslation` |
| The Duhamel term is uniformly Lipschitz in space | `duhamelStep_lipschitz` | `DuhamelSpaceLipschitz` |
| `|h| + √|h|` time modulus of a Duhamel representation | `conv_sub_self_le`, `abs_duhamelStep_le` | `DuhamelTimeModulus` |
| Heat-kernel bounds with weights `e^{−λx}(1+|x|)^r` | `exists_hk_growthWeight_moments`, `abs_conv_decayWeight_le`, `abs_hk_sub_le` | `ExpWeightedHeatBounds` |
| The heat kernel solves `G_T = G_yy`; two integrations by parts | `hasDerivAt_heatKernel_time`, `integral_heatKernel_mul_deriv2` | `HeatKernelHeatEquation` |
| The heat kernel is an approximate identity | `tendsto_conv_left` | `HeatApproxIdentity` |
| Duhamel formula for compactly supported `C^{1,2}` solutions, without and with drift | `duhamel_isUnitStepRep`, `duhamel_isUnitStepRep_drift` | `DuhamelRepresentation`, `DuhamelDriftRepresentation` |
| A smooth `C²` cutoff and its rescalings | `exists_cutoff`, `hasDerivAt_cutoff_scale` | `SmoothCutoff` |
| Localized Duhamel identity and the estimates for removing the cutoff | `localized_duhamel`, `abs_cutoffTail_le`, `abs_cutoffError_le` | `LocalizedDuhamel`, `CutoffRemovalBounds` |
| Bounded classical solutions satisfy the Duhamel formula | `mild_of_classical` | `BoundedClassicalIsMild` |
| Weighted space and characteristic equicontinuity of Duhamel representations | `weighted_equicontinuous_space`, `weighted_equicontinuous_char` | `WeightedEquicontinuity` |
| Uniform Lipschitz bound in space and `½`-Hölder modulus in time | `classical_lipschitz`, `classical_time_modulus` | `ClassicalLipschitzBound`, `ClassicalTimeModulus` |
| Uniform bounds: `w_x` bounded, `w_x` and `w_xx` Lipschitz in space | `classical_wx_bound`, `classical_wx_lipschitz`, `classical_wxx_lipschitz` | `ClassicalGradientBound`, `ClassicalGradientLipschitz`, `ClassicalSecondDerivLipschitz` |
| Systems: componentwise Duhamel formula and estimates | `system_component_estimates`, `system_wy_bound`, `system_wy_lipschitz`, `system_wyy_lipschitz` | `ClassicalC12SystemEstimates`, `ClassicalGradientBound`, `SystemGradientLipschitz`, `SystemSecondDerivLipschitz` |
| `w`, `w_x`, `w_xx` uniformly continuous | `classical_uniformContinuous` | `ClassicalUniformContinuity` |
| Diagonal Arzelà–Ascoli for translates on boxes | `diag_subseq`, `translates_converge` | `DiagonalArzelaAscoli` |
| Box limits keep derivatives; the limit is `IsClassicalC12` | `isClassicalC12_of_box_limit` | `BoxLimitClassicalC12` |
| Compactness of translates of bounded classical solutions of systems | `system_compactness` | `SystemTranslatesCompact` |
