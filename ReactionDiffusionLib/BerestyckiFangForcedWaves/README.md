# BerestyckiFangForcedWaves

Forced waves of speed `2` of the Fisher–KPP equation in a shifting environment,

    u_t = u_xx + u(g(x − 2t) − u):

in the moving frame, a *forced profile* is a positive bounded solution `U` of
`U'' + 2U' + U(g − U) = 0` on `ℝ` with `U(−∞) = 1 − a` (`IsForcedProfile`), stated in integral form
for `U'`; a *forced wave* is a forced profile with `U(+∞) = 0` (`IsForcedWave`). Namespace
`ReactionDiffusionLib.ForcedWave`.

## Source and scope

H. Berestycki, J. Fang, *Forced waves of the Fisher–KPP equation in a shifting environment*,
J. Differential Equations 264 (2018), 2157–2183, Theorems 1.1 and 1.4 (with Lemma 5.2(i)): the
forced profiles form an ordered one-parameter family. This folder proves this result for the case
used here, with its own proofs (sub/supersolutions with Green's kernels, a Dirichlet problem on a
half-line, the causal kernel of `(d/dx + 1)²`, Wronskian and phase-plane arguments). The
hypotheses of the Lean statement `forcedProfile_orderedContinuum` are exactly:

* speed `c = 2`, reaction term `u(g(x) − u)`;
* `IsEnvironment a g`: `0 < a < 1`, `g` nondecreasing, `g(−∞) = 1 − a`, `g(+∞) = 1`;
* `ContDiff ℝ 1 g` (the proof uses only the continuity of `g`).

Conclusion: there is a forced profile `Umax` with `Umax(+∞) = 1`; every forced profile lies below
`Umax`; every forced profile other than `Umax` tends to `0` at `+∞` (it is a forced wave); every
`θ ∈ (0, Umax(0))` is the value `U(0)` of some forced profile; any two forced profiles are
ordered.

Everything is proved from Mathlib and the `Foundations` folders, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Definitions: environment, forced profiles, forced waves | `IsEnvironment`, `IsForcedProfile`, `IsForcedWave` | `ForcedProfileDefs` |
| ODE uniqueness, limits of solutions, the family `θ ↦ U_θ` | `IsForcedSol.unique`, `IsForcedSol.eq_of_le`, `IsForcedSol.of_tendsto` | `ProfileUniquenessFamily` |
| Profile calculus: `V = e^y U`, bounds, limits at `−∞` | `IsForcedProfile.bounds`, `IsForcedProfile.exp_mul_add_deriv_pos`, `exp_mul_sub_deriv_pos_of_lt` | `ProfileCalculusBounds` |
| Causal kernel of `(d/dx + 1)²`; bounded solutions on left half-lines | `causalConv`, `eq_causalConv_of_ode` | `CausalKernelLeftHalfLine` |
| Any two profiles are ordered; ratios; limits at `±∞` | `IsForcedProfile.le_or_le`, `IsForcedProfile.le_of_tendsto_one`, `IsForcedProfile.tendsto_zero_of_ne` | `ProfileOrderingLimits` |
| The maximal profile `Umax`, `Umax(+∞) = 1` | `exists_maximal_forcedProfile` | `MaximalProfileExistence` |
| A profile with `U(0) = θ` for every `θ ∈ (0, Umax(0))` | `exists_forcedProfile_apply_zero_eq` | `ProfileContinuum` |
| The ordered continuum of forced profiles (Berestycki–Fang, Theorems 1.1 and 1.4) | `forcedProfile_orderedContinuum` | `BerestyckiFangProfiles` |
