# Foundations/SharedDefs

Definitions used by several folders of the library. Namespace `ReactionDiffusionLib`.

| Definition | Meaning | Module |
| --- | --- | --- |
| `heatKernel` | the heat kernel `G(t, x) = (4πt)^{−1/2} e^{−x²/(4t)}` of `∂_t − ∂_xx` | `HeatKernel` |
| `IsClassicalC12` | `w`, `w_t`, `w_y`, `w_yy` exist and are continuous on `ℝ²` | `IsClassicalC12` |
| `IsMetzler`, `IsIrreducible`, `jacobian` | Metzler and irreducible matrices; the Jacobian matrix of `H : ℝ^ι → ℝ^ι` | `MetzlerIrreducibleJacobian` |
| `shiftS`, `IsShiftSolution` | the shift `s(t) = 𝔰t − η ln(1 + t)`; Duhamel solutions of `n_t − n_xx = n(g(x − s(t)) − n)` | `ShiftSolutionDuhamel` |
