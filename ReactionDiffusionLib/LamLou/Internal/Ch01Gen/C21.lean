/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Calculus of the class `C^{2,1}` (`IsC21On`)

Basic closure properties of the class `C^{2,1}(V)` of Lam–Lou, Definition 1.1.1 (encoded as
`ReactionDiffusionLib.LamLou.IsC21On`) on an open set `V ⊆ ℝ^N × ℝ`:

* access lemmas: joint differentiability, the time slice `s ↦ θ(x, s)` and the space slice
  `y ↦ θ(y, t)` are differentiable, and the space slice is `C²` at every point of `V`
  (`IsC21On.contDiffAt_slice`);
* `IsC21On.mono`, `IsC21On.congr`: restriction to an open subset, change on `V`;
* `IsC21On.neg`, `IsC21On.add`, `IsC21On.sub`, `IsC21On.const_mul`, `IsC21On.time_mul`
  (multiplication by a `C¹` function of `t`, e.g. `e^{λ t}`);
* `isC21On_of_contDiffOn`: a jointly `C²` function is `C^{2,1}`; special cases
  `isC21On_comp_fst` (time-independent functions) and `isC21On_comp_snd` (functions of `t`).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Gen

open Filter Set Topology

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The space slice through `t`, as a map `y ↦ (y, t)`. -/
theorem hasFDerivAt_slice (t : ℝ) (y : E) :
    HasFDerivAt (fun z : E => (z, t)) (ContinuousLinearMap.inl ℝ E ℝ) y :=
  (hasFDerivAt_id y).prodMk (hasFDerivAt_const t y)

/-- The set `{y | (y, t) ∈ V}` is open when `V` is. -/
theorem isOpen_slice {V : Set (E × ℝ)} (hV : IsOpen V) (t : ℝ) : IsOpen {y : E | (y, t) ∈ V} :=
  hV.preimage (continuous_id.prodMk continuous_const)

/-- The set `{y | (y, t) ∈ V}` is a neighbourhood of `x` when `V` is open and `(x, t) ∈ V`. -/
theorem slice_mem_nhds {V : Set (E × ℝ)} (hV : IsOpen V) {x : E} {t : ℝ} (hx : (x, t) ∈ V) :
    {y : E | (y, t) ∈ V} ∈ 𝓝 x :=
  (isOpen_slice hV t).mem_nhds hx

namespace IsC21On

variable {V W : Set (E × ℝ)} {θ ψ : E × ℝ → ℝ}

theorem isOpen (h : IsC21On V θ) : IsOpen V := h.1

theorem contDiffOn (h : IsC21On V θ) : ContDiffOn ℝ 1 θ V := h.2.1

/-- A `C^{2,1}` function is (jointly) differentiable at every point of `V`. -/
theorem differentiableAt (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ θ X :=
  (h.2.1.differentiableOn (by norm_num) X hX).differentiableAt (h.1.mem_nhds hX)

/-- The time slice `s ↦ θ(x, s)` is differentiable at `t` for `(x, t) ∈ V`. -/
theorem differentiableAt_time (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ (fun s => θ (X.1, s)) X.2 :=
  (IsC21On.differentiableAt h hX).comp X.2
    ((differentiableAt_const X.1).prodMk differentiableAt_id)

theorem hasDerivAt_time (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    HasDerivAt (fun s => θ (X.1, s)) (deriv (fun s => θ (X.1, s)) X.2) X.2 :=
  (IsC21On.differentiableAt_time h hX).hasDerivAt

/-- The space slice `y ↦ θ(y, t)` is differentiable at `x` for `(x, t) ∈ V`. -/
theorem differentiableAt_slice (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ (fun y => θ (y, X.2)) X.1 :=
  (IsC21On.differentiableAt h hX).comp X.1 (hasFDerivAt_slice X.2 X.1).differentiableAt

/-- The derivative of the space slice is differentiable at `x` for `(x, t) ∈ V`. -/
theorem differentiableAt_fderiv_slice (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 :=
  h.2.2.1 X hX

/-- The space slice of a `C^{2,1}` function is `C²` at every point of `V`. -/
theorem contDiffAt_slice (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    ContDiffAt ℝ 2 (fun y => θ (y, X.2)) X.1 := by
  obtain ⟨x, t⟩ := X
  have hW := slice_mem_nhds h.1 hX
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiffAt_succ_iff_hasFDerivAt]
  refine ⟨fderiv ℝ (fun y => θ (y, t)), ⟨_, hW, fun y hy =>
    (IsC21On.differentiableAt_slice h (X := (y, t)) hy).hasFDerivAt⟩, ?_⟩
  rw [Nat.cast_one, contDiffAt_one_iff]
  refine ⟨fun y => fderiv ℝ (fderiv ℝ (fun z => θ (z, t))) y, _, hW, ?_, fun y hy =>
    (IsC21On.differentiableAt_fderiv_slice h (X := (y, t)) hy).hasFDerivAt⟩
  exact h.2.2.2.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => hy

/-- The space slice of a `C^{2,1}` function is `C²` on the open slice `{y | (y, t) ∈ V}`. -/
theorem contDiffOn_slice (h : IsC21On V θ) (t : ℝ) :
    ContDiffOn ℝ 2 (fun y => θ (y, t)) {y | (y, t) ∈ V} := fun y hy =>
  (IsC21On.contDiffAt_slice h (X := (y, t)) hy).contDiffWithinAt

/-- Restriction to an open subset. -/
theorem mono (h : IsC21On V θ) (hW : IsOpen W) (hWV : W ⊆ V) : IsC21On W θ :=
  ⟨hW, h.2.1.mono hWV, fun X hX => h.2.2.1 X (hWV hX), h.2.2.2.mono hWV⟩

/-- Restriction to `V ∩ W` with `W` open. -/
theorem inter (h : IsC21On V θ) (hW : IsOpen W) : IsC21On (V ∩ W) θ :=
  IsC21On.mono h (h.1.inter hW) inter_subset_left

/-- The space-slice derivatives of two functions agreeing on the open set `V` agree on `V`. -/
theorem fderiv_slice_congr (hV : IsOpen V) (heq : EqOn θ ψ V) {X : E × ℝ} (hX : X ∈ V) :
    fderiv ℝ (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fderiv ℝ (fun y => ψ (y, X.2)) := by
  filter_upwards [slice_mem_nhds hV hX] with y hy
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [slice_mem_nhds hV hy] with z hz
  exact heq hz

/-- A function equal on `V` to a `C^{2,1}` function is `C^{2,1}` on `V`. -/
theorem congr (h : IsC21On V θ) (heq : EqOn θ ψ V) : IsC21On V ψ := by
  refine ⟨h.1, h.2.1.congr fun X hX => (heq hX).symm, fun X hX => ?_, ?_⟩
  · exact (h.2.2.1 X hX).congr_of_eventuallyEq (fderiv_slice_congr h.1 heq hX).symm
  · refine h.2.2.2.congr fun X hX => ?_
    exact ((fderiv_slice_congr h.1 heq hX).fderiv_eq).symm

/-- Negation. -/
theorem neg (h : IsC21On V θ) : IsC21On V (fun X => -θ X) := by
  have h1 : ∀ t : ℝ, fderiv ℝ (fun y => -θ (y, t)) = -fderiv ℝ (fun y => θ (y, t)) :=
    fun t => funext fun y => fderiv_neg (f := fun y => θ (y, t))
  refine ⟨h.1, h.2.1.neg, fun X hX => ?_, ?_⟩
  · rw [h1]
    exact (h.2.2.1 X hX).neg
  · simp_rw [h1, fderiv_neg]
    exact h.2.2.2.neg

/-- The space-slice derivative of a sum, near a point of `V`. -/
theorem fderiv_slice_add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) {X : E × ℝ} (hX : X ∈ V) :
    fderiv ℝ (fun y => θ (y, X.2) + ψ (y, X.2)) =ᶠ[𝓝 X.1]
      fderiv ℝ (fun y => θ (y, X.2)) + fderiv ℝ (fun y => ψ (y, X.2)) := by
  filter_upwards [slice_mem_nhds hθ.1 hX] with y hy
  exact fderiv_add (IsC21On.differentiableAt_slice hθ (X := (y, X.2)) hy)
    (IsC21On.differentiableAt_slice hψ (X := (y, X.2)) hy)

/-- The space-slice Hessian of a sum, at a point of `V`. -/
theorem fderiv_fderiv_slice_add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) {X : E × ℝ}
    (hX : X ∈ V) :
    fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2) + ψ (y, X.2))) X.1 =
      fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 +
        fderiv ℝ (fderiv ℝ (fun y => ψ (y, X.2))) X.1 := by
  rw [(fderiv_slice_add hθ hψ hX).fderiv_eq]
  exact fderiv_add (hθ.2.2.1 X hX) (hψ.2.2.1 X hX)

/-- Sum. -/
theorem add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) : IsC21On V (fun X => θ X + ψ X) := by
  refine ⟨hθ.1, hθ.2.1.add hψ.2.1, fun X hX => ?_, ?_⟩
  · exact ((hθ.2.2.1 X hX).add (hψ.2.2.1 X hX)).congr_of_eventuallyEq
      (fderiv_slice_add hθ hψ hX)
  · exact (hθ.2.2.2.add hψ.2.2.2).congr fun X hX => fderiv_fderiv_slice_add hθ hψ hX

/-- Difference. -/
theorem sub (hθ : IsC21On V θ) (hψ : IsC21On V ψ) : IsC21On V (fun X => θ X - ψ X) := by
  simpa [sub_eq_add_neg] using IsC21On.add hθ (IsC21On.neg hψ)

/-- Multiplication by a `C¹` function of time `g(t)` (e.g. `e^{λ t}`). -/
theorem time_mul (h : IsC21On V θ) {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) :
    IsC21On V (fun X => g X.2 * θ X) := by
  have h1 : ∀ t : ℝ, fderiv ℝ (fun y => g t * θ (y, t)) = g t • fderiv ℝ (fun y => θ (y, t)) :=
    fun t => fderiv_const_smul_field (f := fun y => θ (y, t)) (g t)
  have hg' : ContDiffOn ℝ 1 (fun X : E × ℝ => g X.2) V :=
    (hg.comp contDiff_snd).contDiffOn
  refine ⟨h.1, hg'.mul h.2.1, fun X hX => ?_, ?_⟩
  · rw [h1]
    exact (h.2.2.1 X hX).const_smul (g X.2)
  · have h2 : ∀ X : E × ℝ, fderiv ℝ (fderiv ℝ (fun y => g X.2 * θ (y, X.2))) X.1 =
        g X.2 • fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 := fun X => by
      rw [h1]
      exact congrFun (fderiv_const_smul_field (R := ℝ)
        (f := fderiv ℝ (fun y => θ (y, X.2))) (g X.2)) X.1
    simp_rw [h2]
    exact (hg.continuous.comp continuous_snd).continuousOn.smul h.2.2.2

/-- Multiplication by a constant. -/
theorem const_mul (h : IsC21On V θ) (r : ℝ) : IsC21On V (fun X => r * θ X) :=
  IsC21On.time_mul h (g := fun _ => r) contDiff_const

end IsC21On

/-- **A jointly `C²` function is `C^{2,1}`.** -/
theorem isC21On_of_contDiffOn {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hV : IsOpen V)
    (hθ : ContDiffOn ℝ 2 θ V) : IsC21On V θ := by
  -- the map `L ↦ L ∘ inl`
  set P : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ) with hP
  have hd : DifferentiableOn ℝ θ V := hθ.differentiableOn (by norm_num)
  have hd1 : ContDiffOn ℝ 1 (fderiv ℝ θ) V := hθ.fderiv_of_isOpen hV (by norm_num)
  have hdd : DifferentiableOn ℝ (fderiv ℝ θ) V := hd1.differentiableOn (by norm_num)
  have hcont2 : ContinuousOn (fderiv ℝ (fderiv ℝ θ)) V :=
    (hd1.continuousOn_fderiv_of_isOpen hV (by norm_num))
  -- the slice derivative is `P (Dθ (y, t))` on the slice
  have hslice : ∀ X ∈ V, fderiv ℝ (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1]
      fun y => P (fderiv ℝ θ (y, X.2)) := fun X hX => by
    filter_upwards [slice_mem_nhds hV hX] with y hy
    have := ((hd _ hy).differentiableAt (hV.mem_nhds hy)).hasFDerivAt.comp y
      (hasFDerivAt_slice X.2 y)
    exact this.fderiv
  have hsd : ∀ X ∈ V, HasFDerivAt (fun y => P (fderiv ℝ θ (y, X.2)))
      (P.comp ((fderiv ℝ (fderiv ℝ θ) X).comp (ContinuousLinearMap.inl ℝ E ℝ))) X.1 :=
    fun X hX => by
      have h0 := ((hdd _ hX).differentiableAt (hV.mem_nhds hX)).hasFDerivAt
      exact P.hasFDerivAt.comp X.1 (h0.comp X.1 (hasFDerivAt_slice X.2 X.1))
  refine ⟨hV, hθ.of_le (by norm_num), fun X hX => ?_, ?_⟩
  · exact (hsd X hX).differentiableAt.congr_of_eventuallyEq (hslice X hX)
  · have heq : EqOn (fun X : E × ℝ => fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1)
        (fun X => P.comp ((fderiv ℝ (fderiv ℝ θ) X).comp (ContinuousLinearMap.inl ℝ E ℝ)))
        V := fun X hX => by
      simp only
      rw [(hslice X hX).fderiv_eq]
      exact (hsd X hX).fderiv
    refine ContinuousOn.congr ?_ heq
    have hQ : Continuous fun M : E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ =>
        P.comp (M.comp (ContinuousLinearMap.inl ℝ E ℝ)) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    exact hQ.comp_continuousOn hcont2

/-- A time-independent function `(x, t) ↦ φ(x)` with `φ ∈ C²(W)`, `W` open, is `C^{2,1}` on
`W × ℝ`. -/
theorem isC21On_comp_fst {W : Set E} {φ : E → ℝ} (hW : IsOpen W) (hφ : ContDiffOn ℝ 2 φ W) :
    IsC21On (W ×ˢ (univ : Set ℝ)) (fun X => φ X.1) :=
  isC21On_of_contDiffOn (hW.prod isOpen_univ)
    (hφ.comp contDiff_fst.contDiffOn fun _ hX => hX.1)

/-- A function of time only, `(x, t) ↦ g(t)` with `g ∈ C²`, is `C^{2,1}` on every open set. -/
theorem isC21On_comp_snd {V : Set (E × ℝ)} (hV : IsOpen V) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    IsC21On V (fun X => g X.2) :=
  isC21On_of_contDiffOn hV (hg.comp contDiff_snd).contDiffOn

end ReactionDiffusionLib.LamLou.Internal.Ch01Gen

end
