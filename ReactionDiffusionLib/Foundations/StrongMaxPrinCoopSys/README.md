# Foundations/StrongMaxPrinCoopSys

Strong maximum principles on `ℝ²` for scalar parabolic inequalities

    w_t − d w_yy − c w_y − b(t, y) w ≥ 0

and for weakly coupled cooperative systems `Z_{k,t} − d_k Z_{k,yy} − c Z_{k,y} − Σ_j B_{kj} Z_j ≥ 0`
with `B` Metzler, together with positivity on rectangles and left half-lines. Namespace
`ReactionDiffusionLib.MaxPrin`. The proofs use the comparison principles of
`Foundations/ComPrinSuperSub` and an explicit Gaussian barrier.

These are classical results (see Protter–Weinberger, *Maximum Principles in Differential
Equations*, Springer 1984; Smith, *Monotone Dynamical Systems*, AMS 1995); the proofs are
written for this library. Everything is proved from Mathlib, with no assumed results.

## Main results

| Result | Declaration(s) | Module |
| --- | --- | --- |
| Strong maximum principle, scalar: `w ≥ 0`, `w(t₀, y₀) = 0 ⇒ w ≡ 0` on `(−∞, t₀] × ℝ` | `smp_scalar` | `StrongMaxPrinScalar` |
| Strong maximum principle for cooperative systems; irreducibility at the touching point forces `Z ≡ 0` | `smp_system` | `StrongMaxPrinCoopSys` |
| Strict positivity on a left half-line, scalar and cooperative | `pos_of_leftHalfLine`, `coop_halfline_pos` | `StrongMaxPrinLeftHalfLine` |
| Nonnegativity on a left half-line for cooperative systems | `coop_halfline_nonneg` | `CoopSysLeftHalfNonneg` |
| First-touching positivity for cooperative systems on a rectangle | `coop_pos_rect` | `CoopSysFirstTouchingRect` |
| Gaussian solution of `z_t = z_xx + βz_x − Kz` and its derivatives | `gaussBarrier`, `gaussBarrier_eq` | `GaussianBarrierSolution` |
| `max(gaussBarrier, 0)` is a generalized subsolution | `isGenSub_max_gaussBarrier_zero` | `GaussianBarrierGenSub` |
| Classical (`IsClassicalC12`) functions, their translates and differences are `HasC21` | `hasC21_of_classical`, `hasC21_shift`, `hasC21_sub` | `ClassicalTranslateDiffHasC21` |
