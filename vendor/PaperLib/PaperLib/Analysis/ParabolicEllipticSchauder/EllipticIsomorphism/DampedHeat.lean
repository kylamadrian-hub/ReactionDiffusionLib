module

public import PaperLib.Analysis.EllipticPDE.Schauder
public import PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift
public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.PDE.Parabolic.Holder.HeatEquation

import PaperLib.Analysis.ParabolicEllipticSchauder.Stationary

/-!
# Damped Heat Contraction and Screened Poisson Surjectivity

Building on `TauCeti.heatSolutionL`, `TauCeti.heatCauchyPotentialL`, the temporal exponential gauge
theory in `PaperLib.Analysis.ParabolicEllipticSchauder.TimeShift`, and the stationary splitting
in `PaperLib.Analysis.ParabolicEllipticSchauder.Stationary`, this module passes from parabolic
Cauchy solvability to global surjectivity of the screened Poisson operator on `ℝ^{n+1}` (`n : ℕ`,
`0 < α < 1`):

1. **Damped heat step contraction and autonomous semigroup commutation**: for any forcing
   `f ∈ HolderSpace α (ℝ^{n+1}) ℝ`, horizon `T > 0`, and initial datum `g ∈ CkHolderSpace 2 α`,
   temporal exponential gauge conjugation of `heatSolutionL` furnishes the unique solution
   `dampedHeatSolution` of `(∂ₜ - Δ + γ₀) w = -compSlabSpaceL f` on `ℝ^{n+1} × [0, T]` with initial
   trace `g`. Its terminal spatial trace `dampedHeatStep` satisfies a horizon-uniform Lipschitz
   bound with constant `C₀ * exp (-γ₀ * T)` (independent of `γ₀`, `T`, and `f`), becomes a
   `1 / 2`-contraction for `T` sufficiently large (`γ₀ > 0`), and obeys the autonomous semigroup law
   `S_τ (S_T g) = S_{T + τ} g = S_T (S_τ g)`.
2. **Global surjectivity of the screened Poisson operator**: for `γ₀ > 0`, the unique fixed point
   `g_star` of a contracting step `S_{T₀}` commutes with `S_τ` for every `τ > 0`, hence is fixed by
   all `S_τ`, making the unit-slab damped heat solution stationary and proving surjectivity of
   `Δ - γ₀` (`c2HolderEllipticOperatorL` with `(I, 0, -γ₀)`).

## Main declarations

* `TauCeti.PDE.dampedHeatSolution`, `TauCeti.PDE.eq_dampedHeatSolution_iff`: unique parabolic
  `C_b^{2+α,1+α/2}` solution of `(∂ₜ - Δ + γ₀) w = -compSlabSpaceL f` with initial trace `g`.
* `TauCeti.PDE.dampedHeatStep`, `TauCeti.PDE.dampedHeatStepC2`: time-`T` damped heat step on
  `CkHolderSpace 2 α` and its `C2HolderSpace` conjugate.
* `TauCeti.PDE.exists_lipschitz_dampedHeatStep`, `TauCeti.PDE.contractingWith_dampedHeatStep`,
  `TauCeti.PDE.dampedHeatStep_comp`, `TauCeti.PDE.dampedHeatStep_comm`: horizon-uniform contraction
  and autonomous semigroup commutation.
* `TauCeti.PDE.surjective_c2HolderEllipticOperatorL_screenedPoisson`: global surjectivity of
  `Δ - γ₀` on `C2HolderSpace` for `γ₀ > 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Metric Set ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

/-! ### Damped Heat Time-Step Contraction and Autonomous Semigroup Commutation -/

section DampedHeat

variable {n : ℕ} {α T τ : ℝ≥0}

private theorem spatialTrace_restrictL_eq {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    {hab : a < b} (hab' : a' < b')
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ hab) (t : Icc a' b') :
    (restrictL ha hb hab' u).spatialTrace t =
      u.spatialTrace ⟨t, Icc_subset_Icc ha hb t.2⟩ := by
  ext x
  rw [spatialTrace_apply, restrictL_apply, inclusion_slabMk, spatialTrace_apply]

/-- Unique solution `w ∈ ParabolicC2HolderSpace α (ℝ^{n+1}) ℝ hT` (`0 < α < 1`, `T > 0`) of the
inhomogeneously forced damped heat Cauchy problem
`(∂ₜ - Δ + γ₀) w = -HolderSpace.compSlabSpaceL f` on `ℝ^{n+1} × [0, T]` with initial trace
`w(·, 0) = g`, constructed via temporal exponential gauge conjugation of `heatSolutionL`. -/
def dampedHeatSolution (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ hT :=
  ParabolicC2HolderSpace.expTimeGaugeCLE hα1.le (-γ₀)
    (heatSolutionL hα hα1 hT
      (-HolderSpace.expTimeGaugeCLE hα1.le γ₀ (HolderSpace.compSlabSpaceL f), g))

/-- Definitional unfolding of `dampedHeatSolution` via `expTimeGaugeCLE` and `heatSolutionL`. -/
theorem dampedHeatSolution_def (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatSolution hα hα1 hT γ₀ f g =
      ParabolicC2HolderSpace.expTimeGaugeCLE hα1.le (-γ₀)
        (heatSolutionL hα hα1 hT
          (-HolderSpace.expTimeGaugeCLE hα1.le γ₀ (HolderSpace.compSlabSpaceL f), g)) := by
  rfl

/-- Pointwise evaluation of `dampedHeatSolution` at a slab point `p`. -/
@[simp, grind =]
theorem dampedHeatSolution_apply (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (p : slab (E := EuclideanSpace ℝ (Fin (n + 1))) 0 T) :
    dampedHeatSolution hα hα1 hT γ₀ f g p =
      Real.exp (-(γ₀ * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).time)) *
        heatSolutionL hα hα1 hT
          (-HolderSpace.expTimeGaugeCLE hα1.le γ₀ (HolderSpace.compSlabSpaceL f), g) p := by
  simp [dampedHeatSolution_def]

/-- `dampedHeatSolution` solves `(∂ₜ - Δ + γ₀) w = -HolderSpace.compSlabSpaceL f` on the closed
slab `ℝ^{n+1} × [0, T]`. -/
theorem euclideanParabolicOperatorL_dampedHeatSolution
    (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    euclideanParabolicOperatorL hα1.le
        (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
        0 (HolderSpace.const (-γ₀))
        (dampedHeatSolution hα hα1 hT γ₀ f g) =
      -HolderSpace.compSlabSpaceL f := by
  rw [dampedHeatSolution_def, euclideanParabolicOperatorL_expTimeGaugeCLE, sub_self,
    ← heatInitialDataL_fst_eq_euclideanParabolicOperatorL, heatInitialDataL_heatSolutionL]
  ext p
  simp only [HolderSpace.expTimeGaugeCLE_apply, HolderSpace.neg_apply,
    HolderSpace.compSlabSpaceL_apply, sub_zero, smul_eq_mul, mul_neg, ← mul_assoc,
    ← Real.exp_add]
  have hexp : -γ₀ * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).time +
      γ₀ * (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).time = 0 := by ring
  rw [hexp, Real.exp_zero, one_mul]

/-- `dampedHeatSolution` attains the prescribed initial spatial trace `g` at `t = 0`. -/
@[simp]
theorem spatialTrace_dampedHeatSolution_left
    (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    (dampedHeatSolution hα hα1 hT γ₀ f g).spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = g := by
  rw [dampedHeatSolution_def, spatialTrace_expTimeGaugeCLE_left, ← heatInitialDataL_snd hα1.le,
    heatInitialDataL_heatSolutionL]

/-- Existence and uniqueness characterization of `dampedHeatSolution`: an element
`w ∈ ParabolicC2HolderSpace α (ℝ^{n+1}) ℝ hT` equals `dampedHeatSolution hα hα1 hT γ₀ f g` if and
only if it solves `(∂ₜ - Δ + γ₀) w = -HolderSpace.compSlabSpaceL f` with initial trace `g`. -/
theorem eq_dampedHeatSolution_iff
    (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (w : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ hT) :
    w = dampedHeatSolution hα hα1 hT γ₀ f g ↔
      euclideanParabolicOperatorL hα1.le
          (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
          0 (HolderSpace.const (-γ₀)) w = -HolderSpace.compSlabSpaceL f ∧
        w.spatialTrace ⟨0, left_mem_Icc.2 hT.le⟩ = g := by
  constructor
  · rintro rfl
    exact ⟨euclideanParabolicOperatorL_dampedHeatSolution hα hα1 hT γ₀ f g,
      spatialTrace_dampedHeatSolution_left hα hα1 hT γ₀ f g⟩
  · rintro ⟨hP, htr⟩
    refine eq_of_euclideanParabolicOperatorL_eq hα1.le
      (fun p ξ ↦ by
        have hI : (Matrix.of fun i j ↦ HolderSpace.const (α := α)
            ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j) p) = 1 := by ext i j; simp
        rw [hI, toQuadraticForm'_one]; exact sq_nonneg _)
      (hP.trans (euclideanParabolicOperatorL_dampedHeatSolution hα hα1 hT γ₀ f g).symm)
      fun x ↦ ?_
    simpa only [spatialTrace_apply] using congrArg (fun h ↦ h x)
      (htr.trans (spatialTrace_dampedHeatSolution_left hα hα1 hT γ₀ f g).symm)

/-- Restricting `dampedHeatSolution` from `[0, T₂]` to `[0, T₁]` (`0 < T₁ ≤ T₂`) yields the
`[0, T₁]` damped heat solution with the same forcing and initial datum. -/
theorem restrictL_dampedHeatSolution_left
    (hα : 0 < α) (hα1 : α < 1) {T₁ T₂ : ℝ≥0} (hT₁ : (0 : ℝ) < T₁) (hT₂ : (0 : ℝ) < T₂)
    (h12 : (T₁ : ℝ) ≤ T₂) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    restrictL le_rfl h12 hT₁ (dampedHeatSolution hα hα1 hT₂ γ₀ f g) =
      dampedHeatSolution hα hα1 hT₁ γ₀ f g := by
  rw [eq_dampedHeatSolution_iff]
  refine ⟨?_, ?_⟩
  · have hP := euclideanParabolicOperatorL_dampedHeatSolution hα hα1 hT₂ γ₀ f g
    ext p
    have hp := congrArg (fun h ↦ h (inclusion (slab_subset_slab le_rfl h12) p)) hP
    have hsp : ((inclusion (slab_subset_slab le_rfl h12) p :
        slab (E := EuclideanSpace ℝ (Fin (n + 1))) 0 T₂) :
        ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).space =
        (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).space := rfl
    simpa only [euclideanParabolicOperatorL_apply, timeDerivL_restrictL,
      spatialSecondFDerivL_restrictL, spatialFDerivL_restrictL, restrictL_apply,
      HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
      Finset.sum_const_zero, add_zero, HolderSpace.neg_apply, HolderSpace.compSlabSpaceL_apply,
      hsp] using hp
  · rw [spatialTrace_restrictL_eq]
    exact spatialTrace_dampedHeatSolution_left hα hα1 hT₂ γ₀ f g

/-- Time-`T` damped heat evolution step `S_T(g) := w(·, T)` on `CkHolderSpace 2 α (ℝ^{n+1}) ℝ`,
where `w = dampedHeatSolution hα hα1 hT γ₀ f g`. -/
def dampedHeatStep (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
  (dampedHeatSolution hα hα1 hT γ₀ f g).spatialTrace ⟨T, right_mem_Icc.2 hT.le⟩

/-- Definitional unfolding of `dampedHeatStep` as the terminal spatial trace at `T` of
`dampedHeatSolution`. -/
theorem dampedHeatStep_def (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStep hα hα1 hT γ₀ f g =
      (dampedHeatSolution hα hα1 hT γ₀ f g).spatialTrace ⟨T, right_mem_Icc.2 hT.le⟩ := by
  rfl

/-- Pointwise evaluation of `dampedHeatStep` at `x ∈ ℝ^{n+1}`. -/
@[simp, grind =]
theorem dampedHeatStep_apply (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dampedHeatStep hα hα1 hT γ₀ f g x =
      dampedHeatSolution hα hα1 hT γ₀ f g (slabMk x ⟨T, right_mem_Icc.2 hT.le⟩) := by
  rw [dampedHeatStep_def, spatialTrace_apply]

/-- Conjugate time-`T` damped heat evolution step on the max-normed space
`C2HolderSpace α (ℝ^{n+1}) ℝ` via `CkHolderSpace.equivC2HolderSpaceCLE`. -/
def dampedHeatStepC2 (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
  CkHolderSpace.equivC2HolderSpaceCLE
    (dampedHeatStep hα hα1 hT γ₀ f (CkHolderSpace.equivC2HolderSpaceCLE.symm v))

/-- Definitional unfolding of `dampedHeatStepC2` as `dampedHeatStep` conjugated by
`CkHolderSpace.equivC2HolderSpaceCLE`. -/
theorem dampedHeatStepC2_def (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStepC2 hα hα1 hT γ₀ f v =
      CkHolderSpace.equivC2HolderSpaceCLE
        (dampedHeatStep hα hα1 hT γ₀ f (CkHolderSpace.equivC2HolderSpaceCLE.symm v)) := by
  rfl

/-- Pointwise evaluation of `dampedHeatStepC2` at `x ∈ ℝ^{n+1}`. -/
@[simp, grind =]
theorem dampedHeatStepC2_apply (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dampedHeatStepC2 hα hα1 hT γ₀ f v x =
      dampedHeatStep hα hα1 hT γ₀ f (CkHolderSpace.equivC2HolderSpaceCLE.symm v) x := by
  rw [dampedHeatStepC2_def, CkHolderSpace.equivC2HolderSpaceCLE_apply]

/-- Subtracting two damped heat solutions with identical forcing cancels the Duhamel potential and
leaves the exponentially damped Cauchy heat potential of `g₁ - g₂`. -/
theorem dampedHeatSolution_sub (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g₁ g₂ : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatSolution hα hα1 hT γ₀ f g₁ - dampedHeatSolution hα hα1 hT γ₀ f g₂ =
      ParabolicC2HolderSpace.expTimeGaugeCLE hα1.le (-γ₀)
        (heatCauchyPotentialL hT le_rfl (g₁ - g₂)) := by
  rw [dampedHeatSolution_def, dampedHeatSolution_def, ← map_sub,
    heatSolutionL_apply, heatSolutionL_apply, add_sub_add_left_eq_sub, ← map_sub]

/-- Subtracting two damped heat steps cancels the forcing term and scales the terminal trace of the
Cauchy potential of `g₁ - g₂` by `exp (-γ₀ * T)`. -/
theorem dampedHeatStep_sub (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g₁ g₂ : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStep hα hα1 hT γ₀ f g₁ - dampedHeatStep hα hα1 hT γ₀ f g₂ =
      Real.exp (-γ₀ * T) •
        (heatCauchyPotentialL hT le_rfl (g₁ - g₂)).spatialTrace ⟨T, right_mem_Icc.2 hT.le⟩ := by
  rw [dampedHeatStep_def, dampedHeatStep_def, ← spatialTrace_sub, dampedHeatSolution_sub]
  simpa only [sub_zero] using spatialTrace_expTimeGaugeCLE_right hα1.le (-γ₀)
    (heatCauchyPotentialL hT le_rfl (g₁ - g₂))

/-- Explicit horizon-independent constant bounding the spatial trace of `heatCauchyPotentialL` on
`CkHolderSpace 2 α (ℝ^{n+1}) ℝ`, depending only on `n` and `α`. -/
private def dampedHeatBaseConst (n : ℕ) (α : ℝ≥0) : ℝ :=
  max 1 ((1 + (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) : ℝ)) *
    (1 + (heatKernelMoment (EuclideanSpace ℝ (Fin (n + 1))) α : ℝ)))

private theorem one_le_dampedHeatBaseConst (n : ℕ) (α : ℝ≥0) :
    1 ≤ dampedHeatBaseConst n α :=
  le_max_left _ _

private theorem clm_norm_apply_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) {C : ℝ} (hL : ‖L‖ ≤ C) (x : X) :
    ‖L x‖ ≤ C * ‖x‖ :=
  L.le_of_opNorm_le hL x

private theorem norm_dampedHeatStep_sub_le_baseConst
    (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (γ₀ : ℝ)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g₁ g₂ : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ‖dampedHeatStep hα hα1 hT γ₀ f g₁ - dampedHeatStep hα hα1 hT γ₀ f g₂‖ ≤
      dampedHeatBaseConst n α * Real.exp (-γ₀ * T) * ‖g₁ - g₂‖ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  rw [dampedHeatStep_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htr : ‖(heatCauchyPotentialL hT le_rfl (g₁ - g₂)).spatialTrace
      ⟨T, right_mem_Icc.2 hT.le⟩‖ ≤
      (1 + (Module.finrank ℝ E : ℝ)) * (1 + (heatKernelMoment E α : ℝ)) * ‖g₁ - g₂‖ :=
    (norm_spatialTrace_le (heatCauchyPotentialL hT le_rfl (g₁ - g₂)) _).trans
      (clm_norm_apply_le (heatCauchyPotentialL hT le_rfl)
        (norm_heatCauchyPotentialL_le hT le_rfl) (g₁ - g₂))
  have hc : (1 + (Module.finrank ℝ E : ℝ)) * (1 + (heatKernelMoment E α : ℝ)) ≤
      dampedHeatBaseConst n α := le_max_right _ _
  calc Real.exp (-γ₀ * T) * ‖(heatCauchyPotentialL hT le_rfl (g₁ - g₂)).spatialTrace
          ⟨T, right_mem_Icc.2 hT.le⟩‖
      ≤ Real.exp (-γ₀ * T) *
          ((1 + (Module.finrank ℝ E : ℝ)) * (1 + (heatKernelMoment E α : ℝ)) * ‖g₁ - g₂‖) :=
        mul_le_mul_of_nonneg_left htr (Real.exp_pos _).le
    _ ≤ Real.exp (-γ₀ * T) * (dampedHeatBaseConst n α * ‖g₁ - g₂‖) := by gcongr
    _ = dampedHeatBaseConst n α * Real.exp (-γ₀ * T) * ‖g₁ - g₂‖ := by ring

/-- Horizon-uniform Lipschitz bound for `dampedHeatStep` (and `dampedHeatStepC2`): there exists
`C₀ ≥ 1` depending only on `n` and `α` (independent of `γ₀`, `T`, and `f`) such that
`‖S_T(g₁) - S_T(g₂)‖ ≤ C₀ * exp (-γ₀ * T) * ‖g₁ - g₂‖` on `CkHolderSpace 2 α` and
`‖S_T^{C2}(v₁) - S_T^{C2}(v₂)‖ ≤ 3 * C₀ * exp (-γ₀ * T) * ‖v₁ - v₂‖` on `C2HolderSpace`. -/
theorem exists_lipschitz_dampedHeatStep (n : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {T : ℝ≥0} (hT : (0 : ℝ) < T) (γ₀ : ℝ)
        (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ),
        (∀ g₁ g₂ : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ‖dampedHeatStep hα hα1 hT γ₀ f g₁ - dampedHeatStep hα hα1 hT γ₀ f g₂‖ ≤
            C₀ * Real.exp (-γ₀ * T) * ‖g₁ - g₂‖) ∧
        (∀ v₁ v₂ : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ‖dampedHeatStepC2 hα hα1 hT γ₀ f v₁ - dampedHeatStepC2 hα hα1 hT γ₀ f v₂‖ ≤
            3 * C₀ * Real.exp (-γ₀ * T) * ‖v₁ - v₂‖) := by
  refine ⟨dampedHeatBaseConst n α, one_le_dampedHeatBaseConst n α, fun {T} hT γ₀ f ↦ ⟨?_, ?_⟩⟩
  · exact norm_dampedHeatStep_sub_le_baseConst hα hα1 hT γ₀ f
  · intro v₁ v₂
    have h1 := norm_dampedHeatStep_sub_le_baseConst hα hα1 hT γ₀ f
      (CkHolderSpace.equivC2HolderSpaceCLE.symm v₁)
      (CkHolderSpace.equivC2HolderSpaceCLE.symm v₂)
    have h2 : ‖CkHolderSpace.equivC2HolderSpaceCLE.symm v₁ -
        CkHolderSpace.equivC2HolderSpaceCLE.symm v₂‖ ≤ 3 * ‖v₁ - v₂‖ := by
      rw [← map_sub]
      exact CkHolderSpace.norm_equivC2HolderSpaceCLE_symm_le (v₁ - v₂)
    have hC0_pos : 0 ≤ dampedHeatBaseConst n α :=
      zero_le_one.trans (one_le_dampedHeatBaseConst n α)
    rw [dampedHeatStepC2_def, dampedHeatStepC2_def, ← map_sub]
    calc ‖CkHolderSpace.equivC2HolderSpaceCLE _‖
        ≤ ‖dampedHeatStep hα hα1 hT γ₀ f (CkHolderSpace.equivC2HolderSpaceCLE.symm v₁) -
            dampedHeatStep hα hα1 hT γ₀ f (CkHolderSpace.equivC2HolderSpaceCLE.symm v₂)‖ :=
          CkHolderSpace.norm_equivC2HolderSpaceCLE_le _
      _ ≤ dampedHeatBaseConst n α * Real.exp (-γ₀ * T) *
            ‖CkHolderSpace.equivC2HolderSpaceCLE.symm v₁ -
              CkHolderSpace.equivC2HolderSpaceCLE.symm v₂‖ := h1
      _ ≤ dampedHeatBaseConst n α * Real.exp (-γ₀ * T) * (3 * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hC0_pos (Real.exp_pos _).le)
      _ = 3 * dampedHeatBaseConst n α * Real.exp (-γ₀ * T) * ‖v₁ - v₂‖ := by ring

/-- When `γ₀ > 0` and `T > γ₀⁻¹ * log (2 * C₀)`, the damped heat step `dampedHeatStep` is a
`1 / 2`-contraction (`ContractingWith (1 / 2)`) on `CkHolderSpace 2 α (ℝ^{n+1}) ℝ`. -/
theorem contractingWith_dampedHeatStep (n : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {γ₀ : ℝ}, 0 < γ₀ → ∀ {T : ℝ≥0} (hT : (0 : ℝ) < T),
        γ₀⁻¹ * Real.log (2 * C₀) < T →
        ∀ f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ContractingWith (1 / 2 : ℝ≥0) (dampedHeatStep hα hα1 hT γ₀ f) := by
  refine ⟨dampedHeatBaseConst n α, one_le_dampedHeatBaseConst n α,
    fun {γ₀} hγ₀ {T} hT hT_large f ↦ ?_⟩
  set C₀ := dampedHeatBaseConst n α
  have hC₀1 : 1 ≤ C₀ := one_le_dampedHeatBaseConst n α
  have h2C₀_pos : 0 < 2 * C₀ := by linarith
  have hlog : Real.log (2 * C₀) < γ₀ * T := by
    have hmul := mul_lt_mul_of_pos_left hT_large hγ₀
    rwa [← mul_assoc, mul_inv_cancel₀ hγ₀.ne', one_mul] at hmul
  have hexp_lt : 2 * C₀ < Real.exp (γ₀ * T) := by
    rw [← Real.log_lt_iff_lt_exp h2C₀_pos]
    exact hlog
  have hhalf : C₀ * Real.exp (-γ₀ * T) ≤ (1 / 2 : ℝ) := by
    have hprod : C₀ * Real.exp (-γ₀ * T) * Real.exp (γ₀ * T) = C₀ := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : -γ₀ * (T : ℝ) + γ₀ * T = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    have hle : C₀ * Real.exp (-γ₀ * T) * Real.exp (γ₀ * T) ≤ (1 / 2 : ℝ) * Real.exp (γ₀ * T) := by
      rw [hprod]
      linarith
    exact le_of_mul_le_mul_right hle (Real.exp_pos _)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖dampedHeatStep hα hα1 hT γ₀ f g₁ - dampedHeatStep hα hα1 hT γ₀ f g₂‖
      ≤ C₀ * Real.exp (-γ₀ * T) * ‖g₁ - g₂‖ :=
        norm_dampedHeatStep_sub_le_baseConst hα hα1 hT γ₀ f g₁ g₂
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖g₁ - g₂‖ := by
        simpa using mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)

/-- When `γ₀ > 0` and `T > γ₀⁻¹ * log (2 * C₀)`, the `C2HolderSpace`-conjugated damped heat step
`dampedHeatStepC2` is also a `1 / 2`-contraction (`ContractingWith (1 / 2)`). -/
theorem contractingWith_dampedHeatStepC2 (n : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧
      ∀ {γ₀ : ℝ}, 0 < γ₀ → ∀ {T : ℝ≥0} (hT : (0 : ℝ) < T),
        γ₀⁻¹ * Real.log (2 * C₀) < T →
        ∀ f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
          ContractingWith (1 / 2 : ℝ≥0) (dampedHeatStepC2 hα hα1 hT γ₀ f) := by
  obtain ⟨C₁, hC₁1, hLip⟩ := exists_lipschitz_dampedHeatStep n hα hα1
  refine ⟨3 * C₁, by linarith, fun {γ₀} hγ₀ {T} hT hT_large f ↦ ?_⟩
  set C₀ := 3 * C₁
  have h2C₀_pos : 0 < 2 * C₀ := by linarith
  have hlog : Real.log (2 * C₀) < γ₀ * T := by
    have hmul := mul_lt_mul_of_pos_left hT_large hγ₀
    rwa [← mul_assoc, mul_inv_cancel₀ hγ₀.ne', one_mul] at hmul
  have hexp_lt : 2 * C₀ < Real.exp (γ₀ * T) := (Real.log_lt_iff_lt_exp h2C₀_pos).mp hlog
  have hhalf : C₀ * Real.exp (-γ₀ * T) ≤ (1 / 2 : ℝ) := by
    have hprod : C₀ * Real.exp (-γ₀ * T) * Real.exp (γ₀ * T) = C₀ := by
      rw [mul_assoc, ← Real.exp_add]
      have hz : -γ₀ * (T : ℝ) + γ₀ * T = 0 := by ring
      rw [hz, Real.exp_zero, mul_one]
    have hle : C₀ * Real.exp (-γ₀ * T) * Real.exp (γ₀ * T) ≤ (1 / 2 : ℝ) * Real.exp (γ₀ * T) := by
      rw [hprod]; linarith
    exact le_of_mul_le_mul_right hle (Real.exp_pos _)
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact ((hLip hT γ₀ f).2 v₁ v₂).trans (by
    simpa using mul_le_mul_of_nonneg_right hhalf (norm_nonneg _))

/-- Autonomous semigroup composition law for `dampedHeatStep`: evolving for time `T > 0` and then
for time `τ > 0` equals evolving directly for time `T + τ`. -/
theorem dampedHeatStep_comp (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (hτ : (0 : ℝ) < τ)
    (γ₀ : ℝ) (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStep hα hα1 hτ γ₀ f (dampedHeatStep hα hα1 hT γ₀ f g) =
      dampedHeatStep hα hα1 (show (0 : ℝ) < (T + τ : ℝ≥0) by push_cast; positivity) γ₀ f g := by
  have hTτ : (0 : ℝ) < (T + τ : ℝ≥0) := by push_cast; positivity
  set W := dampedHeatSolution hα hα1 hTτ γ₀ f g
  have hle₁ : (T : ℝ) ≤ (T + τ : ℝ≥0) := by push_cast; linarith
  have hW_T : W.spatialTrace ⟨T, ⟨hT.le, hle₁⟩⟩ = dampedHeatStep hα hα1 hT γ₀ f g := by
    have hres := restrictL_dampedHeatSolution_left hα hα1 hT hTτ hle₁ γ₀ f g
    rw [dampedHeatStep_def, ← hres, spatialTrace_restrictL_eq]
  have hlt_mid : (T : ℝ) < (T + τ : ℝ≥0) := by push_cast; linarith
  set W_tail := restrictL hT.le le_rfl hlt_mid W
  have ha_shift : (0 : ℝ) = (T : ℝ) - T := (sub_self _).symm
  have hb_shift : (τ : ℝ) = ((T + τ : ℝ≥0) : ℝ) - T := by push_cast; ring
  set w_tilde := timeShiftLIE (T : ℝ) ha_shift hb_shift hτ W_tail
  have hw_eq : w_tilde = dampedHeatSolution hα hα1 hτ γ₀ f (dampedHeatStep hα hα1 hT γ₀ f g) := by
    rw [eq_dampedHeatSolution_iff]
    refine ⟨?_, ?_⟩
    · have hP := euclideanParabolicOperatorL_dampedHeatSolution hα hα1 hTτ γ₀ f g
      ext p
      set q := slabTimeShift (T : ℝ) ha_shift hb_shift p
      set r := inclusion (slab_subset_slab hT.le le_rfl) q
      have hr := congrArg (fun h ↦ h r) hP
      have hsp : (r : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).space =
          (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))).space := by
        have h1 : (r : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))) =
            timeShift (T : ℝ) (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin (n + 1)))) :=
          coe_slabTimeShift (T : ℝ) ha_shift hb_shift p
        rw [h1, space_timeShift]
      simpa only [w_tilde, W_tail, W, euclideanParabolicOperatorL_apply, timeDerivL_timeShiftLIE,
        HolderSpace.slabTimeShiftLIE_apply, timeDerivL_restrictL,
        spatialSecondFDerivL_timeShiftLIE, spatialSecondFDerivL_restrictL,
        spatialFDerivL_timeShiftLIE, spatialFDerivL_restrictL,
        timeShiftLIE_apply, restrictL_apply, HolderSpace.const_apply, Pi.zero_apply,
        HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        HolderSpace.neg_apply, HolderSpace.compSlabSpaceL_apply, q, r, hsp] using hr
    · rw [← hW_T]
      dsimp only [w_tilde, W_tail]
      rw [spatialTrace_timeShiftLIE_left _ _ _ hτ, spatialTrace_restrictL_eq]
  rw [dampedHeatStep_def, ← hw_eq, dampedHeatStep_def]
  dsimp only [w_tilde, W_tail, W]
  rw [spatialTrace_timeShiftLIE_right _ _ _ hτ, spatialTrace_restrictL_eq]

/-- Autonomous commutation of damped heat steps: `S_τ(S_T(g)) = S_T(S_τ(g))` for all `T, τ > 0`. -/
theorem dampedHeatStep_comm (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (hτ : (0 : ℝ) < τ)
    (γ₀ : ℝ) (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStep hα hα1 hτ γ₀ f (dampedHeatStep hα hα1 hT γ₀ f g) =
      dampedHeatStep hα hα1 hT γ₀ f (dampedHeatStep hα hα1 hτ γ₀ f g) := by
  rw [dampedHeatStep_comp hα hα1 hT hτ, dampedHeatStep_comp hα hα1 hτ hT]
  have hcomm : T + τ = τ + T := add_comm T τ
  congr! 1

/-- Semigroup composition law for the `C2HolderSpace`-conjugated damped heat step. -/
theorem dampedHeatStepC2_comp (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (hτ : (0 : ℝ) < τ)
    (γ₀ : ℝ) (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStepC2 hα hα1 hτ γ₀ f (dampedHeatStepC2 hα hα1 hT γ₀ f v) =
      dampedHeatStepC2 hα hα1 (show (0 : ℝ) < (T + τ : ℝ≥0) by push_cast; positivity) γ₀ f v := by
  simp only [dampedHeatStepC2_def, ContinuousLinearEquiv.symm_apply_apply,
    dampedHeatStep_comp hα hα1 hT hτ]

/-- Autonomous commutation for the `C2HolderSpace`-conjugated damped heat step. -/
theorem dampedHeatStepC2_comm (hα : 0 < α) (hα1 : α < 1) (hT : (0 : ℝ) < T) (hτ : (0 : ℝ) < τ)
    (γ₀ : ℝ) (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (v : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    dampedHeatStepC2 hα hα1 hτ γ₀ f (dampedHeatStepC2 hα hα1 hT γ₀ f v) =
      dampedHeatStepC2 hα hα1 hT γ₀ f (dampedHeatStepC2 hα hα1 hτ γ₀ f v) := by
  simp only [dampedHeatStepC2_def, ContinuousLinearEquiv.symm_apply_apply,
    dampedHeatStep_comm hα hα1 hT hτ]

end DampedHeat

/-! ### Global Surjectivity of the Screened Poisson Operator `Δ - γ₀` -/

section ScreenedPoisson

variable {n : ℕ} {α : ℝ≥0}

/-- Global surjectivity of the screened Poisson operator `Δ - γ₀` on
`C2HolderSpace α (ℝ^{n+1}) ℝ` (`0 < α < 1`, `γ₀ > 0`): for every `f ∈ HolderSpace α (ℝ^{n+1}) ℝ`,
the unique fixed point `g_star` of a contracting damped heat step `S_{T₀}` is fixed by `S_τ` for
all `τ > 0`, making the unit-slab damped heat solution stationary and solving `(Δ - γ₀) v = f`. -/
theorem surjective_c2HolderEllipticOperatorL_screenedPoisson
    (hα : 0 < α) (hα1 : α < 1) {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    Function.Surjective (c2HolderEllipticOperatorL hα1.le
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
      0 (HolderSpace.const (-γ₀))) := by
  intro f
  obtain ⟨C₀, hC₀1, hContr⟩ := contractingWith_dampedHeatStep n hα hα1
  set R : ℝ := max 1 (γ₀⁻¹ * Real.log (2 * C₀) + 1)
  have hR_pos : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  set T₀ : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hT₀ : (0 : ℝ) < T₀ := hR_pos
  have hT₀_large : γ₀⁻¹ * Real.log (2 * C₀) < T₀ := by
    change γ₀⁻¹ * Real.log (2 * C₀) < R
    linarith [le_max_right 1 (γ₀⁻¹ * Real.log (2 * C₀) + 1)]
  have hST₀ : ContractingWith (1 / 2 : ℝ≥0) (dampedHeatStep hα hα1 hT₀ γ₀ f) :=
    hContr hγ₀ hT₀ hT₀_large f
  set g_star := ContractingWith.fixedPoint (dampedHeatStep hα hα1 hT₀ γ₀ f) hST₀
  have hfix_T₀ : dampedHeatStep hα hα1 hT₀ γ₀ f g_star = g_star := hST₀.fixedPoint_isFixedPt
  have hfix_all : ∀ {τ : ℝ≥0} (hτ : (0 : ℝ) < τ),
      dampedHeatStep hα hα1 hτ γ₀ f g_star = g_star := fun {τ} hτ ↦ by
    refine hST₀.fixedPoint_unique ?_
    change dampedHeatStep hα hα1 hT₀ γ₀ f (dampedHeatStep hα hα1 hτ γ₀ f g_star) = _
    rw [dampedHeatStep_comm hα hα1 hτ hT₀, hfix_T₀]
  have h1 : (0 : ℝ) < (1 : ℝ≥0) := by norm_num
  set w := dampedHeatSolution hα hα1 h1 γ₀ f g_star
  have hw_traces : ∀ t : Icc (0 : ℝ) (1 : ℝ≥0), w.spatialTrace t = g_star := fun t ↦ by
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht_pos
    · have ht_eq : t = ⟨0, left_mem_Icc.2 h1.le⟩ := Subtype.ext ht0.symm
      rw [ht_eq]
      exact spatialTrace_dampedHeatSolution_left hα hα1 h1 γ₀ f g_star
    · set τ : ℝ≥0 := ⟨(t : ℝ), ht_pos.le⟩
      have hτ : (0 : ℝ) < τ := ht_pos
      have hτ_le : (τ : ℝ) ≤ (1 : ℝ≥0) := t.2.2
      have hres := restrictL_dampedHeatSolution_left hα hα1 hτ h1 hτ_le γ₀ f g_star
      have htr : w.spatialTrace t = dampedHeatStep hα hα1 hτ γ₀ f g_star := by
        rw [dampedHeatStep_def, ← hres, spatialTrace_restrictL_eq]
        congr 1
      rw [htr, hfix_all hτ]
  set v_star := CkHolderSpace.equivC2HolderSpaceCLE g_star
  have hw_stat : w = ofC2HolderSpaceL (hab := h1) v_star := by
    ext p
    obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
    have htr := congrArg (fun h ↦ h x) (hw_traces t)
    simpa only [spatialTrace_apply, ofC2HolderSpaceL_apply, space_slabMk, v_star,
      CkHolderSpace.equivC2HolderSpaceCLE_apply] using htr
  refine ⟨v_star, ?_⟩
  have hP := euclideanParabolicOperatorL_dampedHeatSolution hα hα1 h1 γ₀ f g_star
  change euclideanParabolicOperatorL hα1.le _ 0 _ w = _ at hP
  rw [hw_stat, ← map_neg HolderSpace.compSlabSpaceL] at hP
  have ha_eq : (fun i j : Fin (n + 1) ↦
      HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin (n + 1))) 0 (1 : ℝ≥0))
        ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)) =
      fun i j ↦ HolderSpace.compSlabSpaceL
        (HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)) := by
    funext i j; apply HolderSpace.ext; intro p
    rw [HolderSpace.const_apply, HolderSpace.compSlabSpaceL_apply, HolderSpace.const_apply]
  have hb_eq : (0 : Fin (n + 1) →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin (n + 1))) 0 (1 : ℝ≥0)) ℝ) =
      fun _ ↦ HolderSpace.compSlabSpaceL 0 := by
    funext i; apply HolderSpace.ext; intro p
    rw [Pi.zero_apply, HolderSpace.zero_apply, HolderSpace.compSlabSpaceL_apply,
      HolderSpace.zero_apply]
  have hc_eq : (HolderSpace.const (-γ₀) :
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin (n + 1))) 0 (1 : ℝ≥0)) ℝ) =
      HolderSpace.compSlabSpaceL (HolderSpace.const (-γ₀)) := by
    apply HolderSpace.ext; intro p
    rw [HolderSpace.const_apply, HolderSpace.compSlabSpaceL_apply, HolderSpace.const_apply]
  rw [ha_eq, hb_eq, hc_eq, euclideanParabolicOperatorL_ofC2HolderSpaceL_eq_iff, neg_neg] at hP
  have hb0 : (fun _ : Fin (n + 1) ↦
      (0 : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)) = 0 := rfl
  rwa [hb0] at hP

end ScreenedPoisson

end TauCeti.PDE

end
