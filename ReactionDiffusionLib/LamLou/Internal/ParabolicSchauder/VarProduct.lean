/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarCutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Derivatives of `ψ(x) ζ(t) u(x, t)` for `u ∈ C^{2,1}` (internal)

Time derivative, spatial gradient and spatial Hessian of the cut-off product
`w(x, t) = ψ(x) ζ(t) u(x, t)` at a point of `U` where `u ∈ C^{2,1}(U)`, and `C²` regularity of
its time slices there.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.deriv_cutoff_mul`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.fderiv_cutoff_mul_apply`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.fderiv_fderiv_cutoff_mul_apply`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.contDiffAt_cutoff_mul`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Metric Filter Topology

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Second derivative of a product.** -/
theorem fderiv_fderiv_mul_apply' {w v : E → ℝ} {x : E}
    (hw : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ w y) (hv : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y)
    (hw2 : DifferentiableAt ℝ (fderiv ℝ w) x) (hv2 : DifferentiableAt ℝ (fderiv ℝ v) x)
    (p q : E) :
    fderiv ℝ (fderiv ℝ (fun y ↦ w y * v y)) x p q =
      w x * fderiv ℝ (fderiv ℝ v) x p q + fderiv ℝ w x p * fderiv ℝ v x q +
        fderiv ℝ w x q * fderiv ℝ v x p + v x * fderiv ℝ (fderiv ℝ w) x p q := by
  have heq : fderiv ℝ (fun y ↦ w y * v y) =ᶠ[𝓝 x]
      fun y ↦ w y • fderiv ℝ v y + v y • fderiv ℝ w y := by
    filter_upwards [hw, hv] with y hwy hvy
    exact fderiv_fun_mul hwy hvy
  have hwx : DifferentiableAt ℝ w x := hw.self_of_nhds
  have hvx : DifferentiableAt ℝ v x := hv.self_of_nhds
  have hD : HasFDerivAt (fun y ↦ w y • fderiv ℝ v y + v y • fderiv ℝ w y)
      ((w x • fderiv ℝ (fderiv ℝ v) x + (fderiv ℝ w x).smulRight (fderiv ℝ v x)) +
        (v x • fderiv ℝ (fderiv ℝ w) x + (fderiv ℝ v x).smulRight (fderiv ℝ w x))) x :=
    (hwx.hasFDerivAt.smul hv2.hasFDerivAt).add (hvx.hasFDerivAt.smul hw2.hasFDerivAt)
  rw [heq.fderiv_eq, hD.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    smul_eq_mul]
  ring

variable {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → ℝ} {ζ : ℝ → ℝ}

theorem eventually_differentiableAt_slice (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U) :
    ∀ᶠ y in 𝓝 X.1, DifferentiableAt ℝ (fun z ↦ u (z, X.2)) y := by
  have hev : ∀ᶠ y in 𝓝 X.1, (y, X.2) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds (hu.1.mem_nhds hX)
  filter_upwards [hev] with y hy
  exact differentiableAt_slice hu (X := (y, X.2)) hy

/-- Time derivative of `ψ(x) ζ(t) u(x, t)`. -/
theorem deriv_cutoff_mul (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U)
    (hζ : DifferentiableAt ℝ ζ X.2) :
    DifferentiableAt ℝ (fun s ↦ ψ X.1 * ζ s * u (X.1, s)) X.2 ∧
      deriv (fun s ↦ ψ X.1 * ζ s * u (X.1, s)) X.2 =
        ψ X.1 * deriv ζ X.2 * u X + ψ X.1 * ζ X.2 * deriv (fun s ↦ u (X.1, s)) X.2 := by
  have h1 : DifferentiableAt ℝ (fun s ↦ ψ X.1 * ζ s) X.2 :=
    (differentiableAt_const _).mul hζ
  have h2 := differentiableAt_time hu hX
  refine ⟨h1.mul h2, ?_⟩
  rw [deriv_fun_mul h1 h2, deriv_const_mul _ hζ]

/-- Spatial gradient of `ψ(x) ζ(t) u(x, t)`. -/
theorem fderiv_cutoff_mul_apply (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U)
    (hψ : DifferentiableAt ℝ ψ X.1) (v : E) :
    fderiv ℝ (fun y ↦ ψ y * ζ X.2 * u (y, X.2)) X.1 v =
      ζ X.2 * (fderiv ℝ ψ X.1 v * u X + ψ X.1 * fderiv ℝ (fun y ↦ u (y, X.2)) X.1 v) := by
  have h1 : DifferentiableAt ℝ (fun y ↦ ψ y * ζ X.2) X.1 := hψ.mul (differentiableAt_const _)
  rw [fderiv_fun_mul h1 (differentiableAt_slice hu hX), fderiv_mul_const hψ]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

/-- Spatial Hessian of `ψ(x) ζ(t) u(x, t)`. -/
theorem fderiv_fderiv_cutoff_mul_apply (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U)
    (hψ : ContDiff ℝ 2 ψ) (v v' : E) :
    fderiv ℝ (fderiv ℝ fun y ↦ ψ y * ζ X.2 * u (y, X.2)) X.1 v v' =
      ζ X.2 * (ψ X.1 * fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1 v v' +
        fderiv ℝ ψ X.1 v * fderiv ℝ (fun y ↦ u (y, X.2)) X.1 v' +
        fderiv ℝ ψ X.1 v' * fderiv ℝ (fun y ↦ u (y, X.2)) X.1 v +
        u X * fderiv ℝ (fderiv ℝ ψ) X.1 v v') := by
  have hψd : ∀ y, DifferentiableAt ℝ ψ y := fun y ↦ (hψ.differentiable (by simp)) y
  have hψ2 : Differentiable ℝ (fderiv ℝ ψ) :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hw1 : fderiv ℝ (fun y ↦ ψ y * ζ X.2) = fun y ↦ ζ X.2 • fderiv ℝ ψ y :=
    funext fun y ↦ fderiv_mul_const (hψd y) (ζ X.2)
  have hw2 : fderiv ℝ (fderiv ℝ fun y ↦ ψ y * ζ X.2) X.1 = ζ X.2 • fderiv ℝ (fderiv ℝ ψ) X.1 := by
    rw [hw1]
    exact fderiv_fun_const_smul (hψ2 X.1) _
  have key := fderiv_fderiv_mul_apply' (w := fun y ↦ ψ y * ζ X.2) (v := fun y ↦ u (y, X.2))
    (x := X.1) (Eventually.of_forall fun y ↦ (hψd y).mul (differentiableAt_const _))
    (eventually_differentiableAt_slice hu hX)
    (by rw [hw1]; exact (differentiableAt_const (ζ X.2)).smul (hψ2 X.1)) (hu.2.2.1 X hX) v v'
  rw [key, hw2, hw1]
  simp only [_root_.smul_apply, smul_eq_mul]
  ring

/-- The time slices of `ψ(x) ζ(t) u(x, t)` are `C²` at points of `U`. -/
theorem contDiffAt_cutoff_mul (hu : IsC21On U u) {X : E × ℝ} (hX : X ∈ U)
    (hψ : ContDiff ℝ 2 ψ) :
    ContDiffAt ℝ 2 (fun y ↦ ψ y * ζ X.2 * u (y, X.2)) X.1 :=
  ((hψ.mul contDiff_const).contDiffAt).mul (contDiffAt_slice_two hu hX)

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
