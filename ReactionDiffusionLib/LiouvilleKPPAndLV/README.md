# LiouvilleKPPAndLV

Liouville-type results for entire solutions (defined for all `t ∈ ℝ`) of the Lotka–Volterra
competition system in a moving frame,

    u_t = u_yy + c u_y + u(1 − u − av),   v_t = d v_yy + c v_y + r v(1 − v − bu),   (t, y) ∈ ℝ²,

(`IsLVEntire`, defined in `LVTravelingWaves/LVWaveEntireDefs`), and logistic bounds for entire
scalar sub- and supersolutions. Namespace `ReactionDiffusionLib.Liouville`.

* **Logistic bounds.** If `0 ≤ w ≤ M` and `w_t − D w_yy − c w_y ≤ ρ w(θ − w)` on `ℝ²`, then
  `w ≤ max θ 0`; if `w ≥ m > 0` and `w_t − D w_yy − c w_y ≥ ρ w(θ − w)`, then `w ≥ θ`
  (comparison with spatially homogeneous solutions, letting the initial time go to `−∞`).
* **Entire LV solutions with positive infima are constant.** For `0 < a < 1`, `b > 0`, `b ≠ 1`,
  a bounded nonnegative entire `C^{2,1}` solution with `inf u > 0` (and `inf v > 0` when
  `b < 1`) is identically `(u⋆, v⋆)`.
* **Cooperative form and translates.** Entire solutions in the cooperative variables
  `(u, 1 − v)`; a subsequence of the translates of a bounded entire solution converges to an
  entire `C^{2,1}` solution.

For `b > 1` this Liouville theorem is used in L. Girardin, K.-Y. Lam, *Invasion of open space
by two competitors: spreading properties of monostable two-species competition-diffusion
systems*, Proc. Lond. Math. Soc. 119 (2019), 1279–1335, and in Q. Liu, S. Liu, K.-Y. Lam,
*Asymptotic spreading of interacting species with multiple fronts I: A geometric optics
approach*, Discrete Contin. Dyn. Syst. 40 (2020), 3683–3714; the
proof here is written for this library and covers `b < 1` as well, by the classical
sup/inf iteration on the logistic bounds. Everything is proved from Mathlib and the
`Foundations` folders (comparison principle, strong maximum principle, compactness of
translates) and `LVTravelingWaves/LVAsCoopSys`, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Comparison for the logistic operator; logistic upper and lower bounds | `logistic_comparison`, `le_of_logistic_sub`, `ge_of_logistic_super` | `LogisticBoundsEntire` |
| Cooperative form; limits of translates | `IsLVEntire.isLVC21`, `lvCoopSol_eq`, `isLVC21_of_coopSol`, `exists_tendsto_translates_entire` | `LVEntireCoopFormTranslates` |
| `u, v ≤ 1`; entire solutions with positive infima are `(u⋆, v⋆)` | `IsLVC21.le_one`, `eq_lvUStar_lvVStar_of_entire` | `LVEntirePositiveInfConstant` |
