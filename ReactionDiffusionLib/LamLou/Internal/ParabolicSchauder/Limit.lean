/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform limits of `C²` functions are `C^{2,1}` (internal)

A calculus lemma for the interior parabolic Schauder estimates: if `C²` functions `θ n` on
`ℝ^N × ℝ` converge pointwise on an open set `V`, and their time derivatives, spatial gradients
and spatial Hessians converge uniformly on `V`, then the limit `u` is `C^{2,1}` on `V`
(`ReactionDiffusionLib.LamLou.IsC21On`, Lam–Lou Definition 1.1.1) and its derivatives are the
limits of the derivatives.

The joint derivative of `θ n` is assembled from the spatial and time parts
(`fderiv_eq_assembleDeriv`), so it converges uniformly; Mathlib's
`hasFDerivAt_of_tendstoUniformlyOn` then gives the joint derivative of `u`. The spatial Hessian
is obtained from the same theorem applied on the slices `{y | (y, t) ∈ V}`.

## Main statements

In the namespace `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder`:

* `isC21On_of_tendstoUniformlyOn`: uniform limits of `C²` functions are `C^{2,1}`;
* `exists_tendstoUniformlyOn_of_uniformCauchySeqOn`: uniformly Cauchy sequences with values in a
  complete space converge uniformly.
-/

public section

noncomputable section

open Filter Topology

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

/-- A uniformly Cauchy sequence of functions with values in a complete space converges
uniformly on the same set. -/
theorem exists_tendstoUniformlyOn_of_uniformCauchySeqOn {α β : Type*} [UniformSpace β]
    [CompleteSpace β] {F : ℕ → α → β} {s : Set α} (hF : UniformCauchySeqOn F atTop s) :
    ∃ g : α → β, TendstoUniformlyOn F g atTop s := by
  choose g hg using fun x (hx : x ∈ s) => cauchySeq_tendsto_of_complete (hF.cauchySeq hx)
  classical
  refine ⟨fun x => if hx : x ∈ s then g x hx else F 0 x, hF.tendstoUniformlyOn_of_tendsto ?_⟩
  intro x hx
  simpa [hx] using hg x hx

variable {N : ℕ}
set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The linear form `v ↦ g v.1 + a * v.2` on `E × ℝ` assembled from a spatial part `g` and a
time part `a`. -/
def assembleDeriv : (E →L[ℝ] ℝ) × ℝ →L[ℝ] (E × ℝ →L[ℝ] ℝ) :=
  ((ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)).coprod
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ E ℝ))

/-- Evaluation of `assembleDeriv`. -/
theorem assembleDeriv_apply (g : E →L[ℝ] ℝ) (a : ℝ) (v : E × ℝ) :
    assembleDeriv (g, a) v = g v.1 + a * v.2 := by
  simp [assembleDeriv]

/-- Every linear form on `E × ℝ` is assembled from its spatial part and its value at
`(0, 1)`. -/
theorem eq_assembleDeriv (L : E × ℝ →L[ℝ] ℝ) :
    L = assembleDeriv (L.comp (ContinuousLinearMap.inl ℝ E ℝ), L (0, 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [assembleDeriv_apply]
  have hv : v = (v.1, 0) + v.2 • ((0 : E), (1 : ℝ)) := by ext <;> simp
  calc L v = L ((v.1, 0) + v.2 • ((0 : E), (1 : ℝ))) := congrArg L hv
    _ = _ := by rw [map_add, map_smul]; simp [mul_comm]

/-- Derivative of the spatial slice `y ↦ f (y, t)` from the joint derivative. -/
theorem hasFDerivAt_spaceSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E × ℝ → F} {L : E × ℝ →L[ℝ] F} {X : E × ℝ}
    (h : HasFDerivAt f L X) :
    HasFDerivAt (fun y => f (y, X.2)) (L.comp (ContinuousLinearMap.inl ℝ E ℝ)) X.1 :=
  h.comp X.1 (hasFDerivAt_prodMk_left X.1 X.2)

/-- Derivative of the time slice `s ↦ f (x, s)` from the joint derivative. -/
theorem hasDerivAt_timeSlice {f : E × ℝ → ℝ} {L : E × ℝ →L[ℝ] ℝ} {X : E × ℝ}
    (h : HasFDerivAt f L X) :
    HasDerivAt (fun s => f (X.1, s)) (L (0, 1)) X.2 := by
  have h2 : HasDerivAt (fun s : ℝ => (X.1, s)) ((0 : E), (1 : ℝ)) X.2 :=
    (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
  exact h.comp_hasDerivAt X.2 h2

/-- The joint derivative is assembled from the spatial derivative and the time derivative. -/
theorem fderiv_eq_assembleDeriv {f : E × ℝ → ℝ} {X : E × ℝ} (h : DifferentiableAt ℝ f X) :
    fderiv ℝ f X = assembleDeriv (fderiv ℝ (fun y => f (y, X.2)) X.1,
      deriv (fun s => f (X.1, s)) X.2) := by
  rw [(hasFDerivAt_spaceSlice h.hasFDerivAt).fderiv, (hasDerivAt_timeSlice h.hasFDerivAt).deriv]
  exact eq_assembleDeriv _

/-- The spatial Hessian of a `C²` function, expressed through its second joint derivative. -/
theorem fderiv_fderiv_spaceSlice_eq {f : E × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (X : E × ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1 =
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)).comp
        ((fderiv ℝ (fderiv ℝ f) X).comp (ContinuousLinearMap.inl ℝ E ℝ)) := by
  set B := (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun y => f (y, X.2)) = fun y => B (fderiv ℝ f (y, X.2)) := by
    funext y
    rw [(hasFDerivAt_spaceSlice (X := (y, X.2)) (hd _).hasFDerivAt).fderiv]
    rfl
  rw [h1]
  have := B.hasFDerivAt.comp X.1 (hasFDerivAt_spaceSlice (X := X) (hd2 X).hasFDerivAt)
  exact this.fderiv

/-- The spatial Hessian `(x, t) ↦ D_x² f(x, t)` of a `C²` function is continuous. -/
theorem continuous_fderiv_fderiv_spaceSlice {f : E × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous fun X : E × ℝ => fderiv ℝ (fderiv ℝ (fun y => f (y, X.2))) X.1 := by
  simp_rw [fderiv_fderiv_spaceSlice_eq hf]
  have hc : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  fun_prop

/-- Uniform convergence of the spatial and time derivatives gives uniform convergence of the
joint derivatives. -/
theorem tendstoUniformlyOn_fderiv_of_slices {V : Set (E × ℝ)} {θ : ℕ → E × ℝ → ℝ}
    (hθ : ∀ n, ContDiff ℝ 2 (θ n)) {gt : E × ℝ → ℝ} {G : E × ℝ → E →L[ℝ] ℝ}
    (hgt : TendstoUniformlyOn (fun n X => deriv (fun s => θ n (X.1, s)) X.2) gt atTop V)
    (hG : TendstoUniformlyOn (fun n X => fderiv ℝ (fun y => θ n (y, X.2)) X.1) G atTop V) :
    TendstoUniformlyOn (fun n => fderiv ℝ (θ n)) (fun X => assembleDeriv (G X, gt X)) atTop V := by
  set A := (ContinuousLinearMap.compL ℝ (E × ℝ) E ℝ).flip (ContinuousLinearMap.fst ℝ E ℝ)
  set B := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.snd ℝ E ℝ)
  have h := (A.uniformContinuous.comp_tendstoUniformlyOn hG).add
    (B.uniformContinuous.comp_tendstoUniformlyOn hgt)
  have e1 : (fun X => assembleDeriv (G X, gt X)) = (A ∘ G) + (B ∘ gt) := rfl
  rw [e1]
  refine h.congr (Eventually.of_forall fun n X _ => ?_)
  rw [fderiv_eq_assembleDeriv ((hθ n).differentiable (by norm_num) X)]
  rfl

/-- **Uniform limits in `C^{2,1}`.** Let `θ n` be `C²` functions on `E × ℝ` converging pointwise
to `u` on an open set `V`, with the time derivatives `∂ₜθ n`, the spatial gradients `D_x θ n` and
the spatial Hessians `D_x² θ n` converging uniformly on `V` to `gt`, `G` and `H`. Then `u` is
`C^{2,1}` on `V` (Lam–Lou, Definition 1.1.1) with `∂ₜu = gt`, `D_x u = G` and `D_x² u = H`
on `V`. -/
theorem isC21On_of_tendstoUniformlyOn {V : Set (E × ℝ)} (hV : IsOpen V)
    {θ : ℕ → E × ℝ → ℝ} (hθ : ∀ n, ContDiff ℝ 2 (θ n)) {u : E × ℝ → ℝ}
    (hu : ∀ X ∈ V, Tendsto (fun n => θ n X) atTop (𝓝 (u X)))
    {gt : E × ℝ → ℝ} {G : E × ℝ → E →L[ℝ] ℝ} {H : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hgt : TendstoUniformlyOn (fun n X => deriv (fun s => θ n (X.1, s)) X.2) gt atTop V)
    (hG : TendstoUniformlyOn (fun n X => fderiv ℝ (fun y => θ n (y, X.2)) X.1) G atTop V)
    (hH : TendstoUniformlyOn (fun n X => fderiv ℝ (fderiv ℝ (fun y => θ n (y, X.2))) X.1) H
      atTop V) :
    ReactionDiffusionLib.LamLou.IsC21On V u ∧ ∀ X ∈ V,
      deriv (fun s => u (X.1, s)) X.2 = gt X ∧ fderiv ℝ (fun y => u (y, X.2)) X.1 = G X ∧
        fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 = H X := by
  have hL := tendstoUniformlyOn_fderiv_of_slices hθ hgt hG
  have hfd : ∀ X ∈ V, HasFDerivAt u (assembleDeriv (G X, gt X)) X := fun X hX =>
    hasFDerivAt_of_tendstoUniformlyOn hV hL
      (fun n Y _ => ((hθ n).differentiable (by norm_num) Y).hasFDerivAt) hu hX
  have hLc : ContinuousOn (fun X => assembleDeriv (G X, gt X)) V :=
    hL.continuousOn (Frequently.of_forall fun n =>
      ((hθ n).continuous_fderiv (by norm_num)).continuousOn)
  have hC1 : ContDiffOn ℝ 1 u V := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hV]
    refine ⟨fun X hX => (hfd X hX).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hLc.congr fun X hX => (hfd X hX).fderiv
  have hGeq : ∀ X ∈ V, fderiv ℝ (fun y => u (y, X.2)) X.1 = G X := by
    intro X hX
    rw [(hasFDerivAt_spaceSlice (hfd X hX)).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [assembleDeriv_apply]
  have hH2 : ∀ X ∈ V, HasFDerivAt (fderiv ℝ (fun y => u (y, X.2))) (H X) X.1 := by
    intro X hX
    set t := X.2
    have hS : IsOpen {y : E | (y, t) ∈ V} :=
      hV.preimage (continuous_id.prodMk continuous_const)
    have hGt : TendstoUniformlyOn (fun n y => fderiv ℝ (fun y' => θ n (y', t)) y)
        (fun y => G (y, t)) atTop {y : E | (y, t) ∈ V} := hG.comp (fun y => (y, t))
    have hHt : TendstoUniformlyOn
        (fun n y => fderiv ℝ (fderiv ℝ (fun y' => θ n (y', t))) y)
        (fun y => H (y, t)) atTop {y : E | (y, t) ∈ V} := hH.comp (fun y => (y, t))
    have hdn : ∀ n, ∀ y ∈ {y : E | (y, t) ∈ V}, HasFDerivAt
        (fun y => fderiv ℝ (fun y' => θ n (y', t)) y)
        (fderiv ℝ (fderiv ℝ (fun y' => θ n (y', t))) y) y := by
      intro n y _
      have hs : ContDiff ℝ 2 (fun y' => θ n (y', t)) :=
        (hθ n).comp (contDiff_id.prodMk contDiff_const)
      exact ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y).hasFDerivAt
    have hX' : X.1 ∈ {y : E | (y, t) ∈ V} := hX
    have hlim := hasFDerivAt_of_tendstoUniformlyOn hS hHt hdn
      (fun y hy => hGt.tendsto_at hy) hX'
    refine hlim.congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hX'] with y hy
    exact hGeq (y, t) hy
  refine ⟨⟨hV, hC1, fun X hX => (hH2 X hX).differentiableAt, ?_⟩, fun X hX =>
    ⟨?_, hGeq X hX, (hH2 X hX).fderiv⟩⟩
  · have hHc : ContinuousOn H V :=
      hH.continuousOn (Frequently.of_forall fun n =>
        (continuous_fderiv_fderiv_spaceSlice (hθ n)).continuousOn)
    exact hHc.congr fun X hX => (hH2 X hX).fderiv
  · rw [(hasDerivAt_timeSlice (hfd X hX)).deriv]
    simp [assembleDeriv_apply]

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end

end
