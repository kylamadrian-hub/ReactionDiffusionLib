/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ApproxC21
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Products of `C^{2,1}` functions with cut-offs in space and in time

For `θ ∈ C^{2,1}(V)` (Lam–Lou, Definition 1.1.1, encoded as `ReactionDiffusionLib.LamLou.IsC21On`):

* `isC21On_of_local`: `C^{2,1}` is a local property on an open set;
* `IsC21On.space_mul`: `ζ(x) θ(x, t)` is `C^{2,1}(V)` for `ζ ∈ C²(ℝ^N)`;
* the Leibniz formulas for the classical derivatives `cT`, `cX`, `cXX` of `ζ(x) θ` and of
  `g(t) θ` (the latter is `C^{2,1}` by `Ch01Gen.IsC21On.time_mul`).

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `C^{2,1}` is a local property on an open set `W`. -/
theorem isC21On_of_local {W : Set (E × ℝ)} (hW : IsOpen W) {u : E × ℝ → ℝ}
    (h : ∀ X ∈ W, ∃ V : Set (E × ℝ), X ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
      EqOn θ u (V ∩ W)) : IsC21On W u := by
  choose! V hXV θ hθ heq using h
  have hopen : ∀ X ∈ W, IsOpen (V X ∩ W) := fun X hX => (IsC21On.isOpen (hθ X hX)).inter hW
  have hmem : ∀ X ∈ W, V X ∩ W ∈ 𝓝 X := fun X hX => (hopen X hX).mem_nhds ⟨hXV X hX, hX⟩
  have hsl : ∀ X ∈ W, ∀ Y ∈ V X ∩ W,
      fderiv ℝ (fun y => θ X (y, Y.2)) =ᶠ[𝓝 Y.1] fderiv ℝ (fun y => u (y, Y.2)) :=
    fun X hX Y hY => IsC21On.fderiv_slice_congr (hopen X hX) (heq X hX) hY
  refine ⟨hW, fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩
  · have h1 : ContDiffAt ℝ 1 (θ X) X := (IsC21On.contDiffOn (hθ X hX)).contDiffAt
      ((IsC21On.isOpen (hθ X hX)).mem_nhds (hXV X hX))
    exact (h1.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hmem X hX)
      fun Y hY => (heq X hX hY).symm)).contDiffWithinAt
  · exact (IsC21On.differentiableAt_fderiv_slice (IsC21On.inter (hθ X hX) hW)
      ⟨hXV X hX, hX⟩).congr_of_eventuallyEq (hsl X hX X ⟨hXV X hX, hX⟩).symm
  · have hc : ContinuousAt (fun Y => fderiv ℝ (fderiv ℝ (fun y => θ X (y, Y.2))) Y.1) X :=
      (hθ X hX).2.2.2.continuousAt ((IsC21On.isOpen (hθ X hX)).mem_nhds (hXV X hX))
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hmem X hX] with Y hY
    exact (hsl X hX Y hY).fderiv_eq

section Defs

/-- The classical time derivative `θ_t(x, t)` (exposed copy of `c21T`). -/
@[expose] noncomputable def cT (θ : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  deriv (fun s => θ (X.1, s)) X.2

/-- The classical spatial derivative `D_i θ(x, t)` (exposed copy of `c21X`). -/
@[expose] noncomputable def cX (θ : E × ℝ → ℝ) (i : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (fun y => θ (y, X.2)) X.1 (EuclideanSpace.single i 1)

/-- The classical second spatial derivative `D_j D_i θ(x, t)` (exposed copy of `c21XX`). -/
@[expose] noncomputable def cXX (θ : E × ℝ → ℝ) (i j : Fin N) (X : E × ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)

variable {θ : E × ℝ → ℝ}

theorem c21T_eq_cT (h : IsC21On univ θ) (X : E × ℝ) : c21T θ X = cT θ X := by
  rw [c21T_eq h X]
  have hd := (IsC21On.differentiableAt h (mem_univ X)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => ((X.1, s) : E × ℝ)) (0, 1) X.2 :=
    (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
  exact (hd.comp_hasDerivAt X.2 hl).deriv.symm

theorem c21X_eq_cX (h : IsC21On univ θ) (i : Fin N) (X : E × ℝ) : c21X θ i X = cX θ i X := by
  rw [c21X_eq h i X]
  have hd := (IsC21On.differentiableAt h (mem_univ X)).hasFDerivAt
  have := (hd.comp X.1 (hasFDerivAt_slice X.2 X.1)).fderiv
  rw [cX, show (fun y => θ (y, X.2)) = θ ∘ fun z => (z, X.2) from rfl, this]
  rfl

theorem hasDerivAt_cX_line (h : IsC21On univ θ) (i j : Fin N) (X : E × ℝ) :
    HasDerivAt (fun s : ℝ => cX θ i (X.1 + s • EuclideanSpace.single j 1, X.2))
      (cXX θ i j X) 0 := by
  set F : E → E →L[ℝ] ℝ := fderiv ℝ (fun y => θ (y, X.2)) with hF
  set v : E := EuclideanSpace.single j 1
  set w : E := EuclideanSpace.single i 1
  have hd : HasFDerivAt F (fderiv ℝ F (X.1 + (0 : ℝ) • v)) (X.1 + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact (IsC21On.differentiableAt_fderiv_slice h (X := X) (mem_univ _)).hasFDerivAt
  have h1 : HasDerivAt (fun s : ℝ => F (X.1 + s • v)) (fderiv ℝ F (X.1 + (0 : ℝ) • v) v) 0 :=
    hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line X.1 v 0)
  have h2 : HasDerivAt (fun s : ℝ => F (X.1 + s • v) w)
      (fderiv ℝ F (X.1 + (0 : ℝ) • v) v w) 0 := by
    have h3 := h1.clm_apply (hasDerivAt_const (0 : ℝ) w)
    rwa [map_zero, add_zero] at h3
  rw [zero_smul, add_zero] at h2
  exact h2

theorem c21XX_eq_cXX (h : IsC21On univ θ) (i j : Fin N) (X : E × ℝ) :
    c21XX θ i j X = cXX θ i j X := by
  have h1 := hasDerivAt_c21XX h i j X.1 X.2 0
  simp only [zero_smul, add_zero] at h1
  have e : (fun s : ℝ => c21X θ i (X.1 + s • EuclideanSpace.single j 1, X.2)) =
      fun s => cX θ i (X.1 + s • EuclideanSpace.single j 1, X.2) :=
    funext fun s => c21X_eq_cX h i _
  rw [e] at h1
  exact h1.unique (hasDerivAt_cX_line h i j X)

end Defs

section Slice

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ}

/-- The space-slice derivative is the restriction of the full derivative. -/
theorem fderiv_slice_eq_comp (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V) :
    fderiv ℝ (fun y => θ (y, X.2)) X.1 = (fderiv ℝ θ X).comp (ContinuousLinearMap.inl ℝ E ℝ) :=
  ((IsC21On.differentiableAt h hX).hasFDerivAt.comp X.1 (hasFDerivAt_slice X.2 X.1)).fderiv

/-- The space-slice derivative is continuous on `V`. -/
theorem continuousOn_fderiv_slice (h : IsC21On V θ) :
    ContinuousOn (fun X : E × ℝ => fderiv ℝ (fun y => θ (y, X.2)) X.1) V := by
  have hc : ContinuousOn (fderiv ℝ θ) V := h.2.1.continuousOn_fderiv_of_isOpen h.1 le_rfl
  exact (hc.clm_comp continuousOn_const).congr fun X hX => fderiv_slice_eq_comp h hX

theorem continuousOn_smulRight {α F : Type*} [TopologicalSpace α] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {A : α → E →L[ℝ] ℝ} {B : α → F} {s : Set α} (hA : ContinuousOn A s)
    (hB : ContinuousOn B s) : ContinuousOn (fun x => (A x).smulRight (B x)) s :=
  isBoundedBilinearMap_smulRight.continuous.comp_continuousOn (hA.prodMk hB)

end Slice

section SpaceMul

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} {ζ : E → ℝ}

theorem fderiv_slice_space_mul (h : IsC21On V θ) (hζ : Differentiable ℝ ζ) {X : E × ℝ}
    (hX : X ∈ V) :
    fderiv ℝ (fun y => ζ y * θ (y, X.2)) =ᶠ[𝓝 X.1]
      fun y => ζ y • fderiv ℝ (fun z => θ (z, X.2)) y + θ (y, X.2) • fderiv ℝ ζ y := by
  filter_upwards [slice_mem_nhds h.1 hX] with y hy
  exact fderiv_fun_mul (hζ y) (IsC21On.differentiableAt_slice h (X := (y, X.2)) hy)

/-- The space-slice Hessian of `ζ(x) θ(x, t)` (Leibniz rule). -/
theorem hasFDerivAt_fderiv_slice_space_mul (h : IsC21On V θ) (hζ : ContDiff ℝ 2 ζ)
    {X : E × ℝ} (hX : X ∈ V) :
    HasFDerivAt (fderiv ℝ (fun y => ζ y * θ (y, X.2)))
      (ζ X.1 • fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 +
        (fderiv ℝ ζ X.1).smulRight (fderiv ℝ (fun y => θ (y, X.2)) X.1) +
        (θ X • fderiv ℝ (fderiv ℝ ζ) X.1 +
          (fderiv ℝ (fun y => θ (y, X.2)) X.1).smulRight (fderiv ℝ ζ X.1))) X.1 := by
  have hd : Differentiable ℝ ζ := hζ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ ζ) :=
    (hζ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 := (hd X.1).hasFDerivAt.fun_smul
    (IsC21On.differentiableAt_fderiv_slice h hX).hasFDerivAt
  have h2 := (IsC21On.differentiableAt_slice h hX).hasFDerivAt.fun_smul (hd2 X.1).hasFDerivAt
  exact (h1.add h2).congr_of_eventuallyEq (fderiv_slice_space_mul h hd hX)

/-- **Multiplication by a `C²` function of space** preserves `C^{2,1}(V)`. -/
theorem IsC21On.space_mul (h : IsC21On V θ) (hζ : ContDiff ℝ 2 ζ) :
    IsC21On V (fun X => ζ X.1 * θ X) := by
  refine ⟨h.1, ((hζ.of_le (by norm_num)).comp contDiff_fst).contDiffOn.mul h.2.1,
    fun X hX => (hasFDerivAt_fderiv_slice_space_mul h hζ hX).differentiableAt, ?_⟩
  have hDζ : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by norm_num)
  have hD2ζ : Continuous (fderiv ℝ (fderiv ℝ ζ)) :=
    (hζ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have hDθ := continuousOn_fderiv_slice h
  have hθc : ContinuousOn θ V := h.2.1.continuousOn
  have hζc : ContinuousOn (fun X : E × ℝ => ζ X.1) V :=
    (hζ.continuous.comp continuous_fst).continuousOn
  have hDζc : ContinuousOn (fun X : E × ℝ => fderiv ℝ ζ X.1) V :=
    (hDζ.comp continuous_fst).continuousOn
  have hc : ContinuousOn (fun X : E × ℝ =>
      ζ X.1 • fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 +
        (fderiv ℝ ζ X.1).smulRight (fderiv ℝ (fun y => θ (y, X.2)) X.1) +
        (θ X • fderiv ℝ (fderiv ℝ ζ) X.1 +
          (fderiv ℝ (fun y => θ (y, X.2)) X.1).smulRight (fderiv ℝ ζ X.1))) V :=
    ((hζc.smul h.2.2.2).add (continuousOn_smulRight hDζc hDθ)).add
      ((hθc.smul (hD2ζ.comp continuous_fst).continuousOn).add
        (continuousOn_smulRight hDθ hDζc))
  exact hc.congr fun X hX => (hasFDerivAt_fderiv_slice_space_mul h hζ hX).fderiv

theorem cT_space_mul (ζ : E → ℝ) (θ : E × ℝ → ℝ) (X : E × ℝ) :
    cT (fun X => ζ X.1 * θ X) X = ζ X.1 * cT θ X :=
  deriv_const_mul_field (ζ X.1)

theorem cX_space_mul (h : IsC21On V θ) (hζ : Differentiable ℝ ζ) {X : E × ℝ} (hX : X ∈ V)
    (i : Fin N) :
    cX (fun X => ζ X.1 * θ X) i X =
      fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * θ X + ζ X.1 * cX θ i X := by
  have e := (fderiv_slice_space_mul h hζ hX).self_of_nhds
  simp only [cX]
  rw [e]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem cXX_space_mul (h : IsC21On V θ) (hζ : ContDiff ℝ 2 ζ) {X : E × ℝ} (hX : X ∈ V)
    (i j : Fin N) :
    cXX (fun X => ζ X.1 * θ X) i j X =
      fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
          θ X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * cX θ j X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single j 1) * cX θ i X +
        ζ X.1 * cXX θ i j X := by
  have e := (hasFDerivAt_fderiv_slice_space_mul h hζ hX).fderiv
  simp only [cXX, cX]
  rw [e]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply]
  ring

end SpaceMul

section TimeMul

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} {g : ℝ → ℝ}

theorem cT_time_mul (h : IsC21On V θ) {X : E × ℝ} (hX : X ∈ V)
    (hg : DifferentiableAt ℝ g X.2) :
    cT (fun X => g X.2 * θ X) X = deriv g X.2 * θ X + g X.2 * cT θ X := by
  simp only [cT]
  exact deriv_fun_mul hg (IsC21On.differentiableAt_time h hX)

theorem cX_time_mul (g : ℝ → ℝ) (θ : E × ℝ → ℝ) (i : Fin N) (X : E × ℝ) :
    cX (fun X => g X.2 * θ X) i X = g X.2 * cX θ i X := by
  have h1 : fderiv ℝ (fun y => g X.2 * θ (y, X.2)) = g X.2 • fderiv ℝ (fun y => θ (y, X.2)) :=
    fderiv_const_smul_field (f := fun y => θ (y, X.2)) (g X.2)
  simp only [cX]
  rw [h1]
  rfl

theorem cXX_time_mul (g : ℝ → ℝ) (θ : E × ℝ → ℝ) (i j : Fin N) (X : E × ℝ) :
    cXX (fun X => g X.2 * θ X) i j X = g X.2 * cXX θ i j X := by
  have h1 : fderiv ℝ (fun y => g X.2 * θ (y, X.2)) = g X.2 • fderiv ℝ (fun y => θ (y, X.2)) :=
    fderiv_const_smul_field (f := fun y => θ (y, X.2)) (g X.2)
  have h2 : fderiv ℝ (g X.2 • fderiv ℝ (fun y => θ (y, X.2))) X.1 =
      g X.2 • fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 :=
    congrFun (fderiv_const_smul_field (R := ℝ) (f := fderiv ℝ (fun y => θ (y, X.2))) (g X.2))
      X.1
  simp only [cXX]
  rw [h1, h2]
  rfl

end TimeMul

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
