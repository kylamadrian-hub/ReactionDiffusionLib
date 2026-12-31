/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.GradBound
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothBound

/-!
# Sup bound of a Krylov solution by its `W^{1,2}_q` norm (internal)

For `q > N + 2`, a Krylov tuple
`u ∈ W^{1,2}_q((0, T) × Ω)` with a representative `U` continuous on `Ω̄ × [0, T]` satisfies
`‖U‖ ≤ C (‖u_t‖_q + ‖D²u‖_q + ‖Du‖_q + ‖u‖_q)` on `Ω̄ × [0, T]`, `C` independent of `u`
(`exists_sup_bound_krylov`). This is `Ch02Eig.bc_sup_bound` for the boundary expression with
`β = 0`, `γ = 1` (so that the boundary expression is `u` itself), with Chen's norm compared to
Krylov's (`w21Norm_le_of_le`, `eLpNorm_comp_toTimeFirst_Ioc`) and extended to `t = 0, T` by
continuity (`enorm_le_of_mem_closure`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_sup_bound_krylov`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ}

/-- **Sup bound of a Krylov solution by its `W^{1,2}_q` norm.** See the module docstring. -/
theorem exists_sup_bound_krylov (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ2 : EllipticPDE.IsC2Domain hN Ω) (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ} (hq : (N : ℝ) + 2 < q) {T : ℝ} (hT : 0 < T) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx →
      ContinuousOn U (closure Ω ×ˢ Icc 0 T) →
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst →
      ∀ X ∈ closure Ω ×ˢ Icc 0 T, ‖U X‖ₑ ≤ C *
        (eLpNorm ut (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm (hessNorm uxx) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm (gradNorm ux) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) := by
  have hq0 : 0 < q := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  obtain ⟨C, hC, hbd⟩ := bc_sup_bound hN hΩ2 hΩ hΩb hq hT (β := fun _ _ => 0) (γ := fun _ => 1)
    (p := fun _ => 0) (p0 := fun _ => 1) (fun _ _ i => rfl) (fun _ _ => rfl) continuousOn_const
    continuousOn_const
  set KN : ℝ≥0∞ := ((2 + N + N * N : ℕ) : ℝ≥0∞) ^ (1 / q) with hKN
  have hKN' : KN ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  refine ⟨C * KN, ENNReal.mul_ne_top hC hKN', fun u ut ux uxx U hu hUc hUae X hX => ?_⟩
  set μK := volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T})
  set s := eLpNorm ut (ENNReal.ofReal q) μK + eLpNorm (hessNorm uxx) (ENNReal.ofReal q) μK +
    eLpNorm (gradNorm ux) (ENNReal.ofReal q) μK + eLpNorm u (ENNReal.ofReal q) μK with hs
  have hu1 := hu.1
  have hu2 := hu.2.1
  have hu3 := hu.2.2.1
  have hu4 := hu.2.2.2.1
  have hmono : ∀ {f : ℝ × (Fin N → ℝ) → ℂ}, AEStronglyMeasurable f μK →
      eLpNorm f (ENNReal.ofReal q) μK ≤ s →
      eLpNorm (f ∘ toTimeFirst) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤ s :=
    fun hf h => by rw [eLpNorm_comp_toTimeFirst_Ioc hΩ hf]; exact h
  have hw := w21Norm_le_of_le hq0 (μ := volume.restrict (Ω ×ˢ Ioc 0 T)) (s := s)
    (hmono hu1.aestronglyMeasurable (le_add_self))
    (hmono hu2.aestronglyMeasurable (le_self_add.trans (le_self_add.trans le_self_add)))
    (fun i => hmono (hu3 i).aestronglyMeasurable (by
      refine le_trans ?_ (le_add_right (le_add_self))
      exact eLpNorm_mono_real (hu3 i).aestronglyMeasurable fun z => norm_le_gradNorm ux i z))
    (fun i j => hmono (hu4 i j).aestronglyMeasurable (by
      refine le_trans ?_ (le_add_right (le_add_right le_add_self))
      exact eLpNorm_mono_real (hu4 i j).aestronglyMeasurable fun z => norm_le_hessNorm uxx i j z))
  have hae : (fun z => ∑ i, (((fun _ _ => (0 : ℝ)) : Fin N → ℝ × (Fin N → ℝ) → ℝ) i z : ℂ) *
      ux i z + (((fun _ => (1 : ℝ)) : ℝ × (Fin N → ℝ) → ℝ) z : ℂ) * u z) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] U := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl
      Ioo_subset_Ioc_self) hUae] with Y hY
    simp [hY]
  have hcl : closure Ω ×ˢ Icc 0 T = closure (closure Ω ×ˢ Ioo 0 T) := by
    rw [closure_prod_eq, closure_closure, closure_Ioo hT.ne]
  refine enorm_le_of_mem_closure (S := closure Ω ×ˢ Ioo 0 T) (by rw [← hcl]; exact hUc)
    (fun Y hY => ?_) (by rw [← hcl]; exact hX)
  refine (hbd u ut ux uxx U hu (hUc.mono (prod_mono subset_rfl
    Ioo_subset_Icc_self)) hae Y hY).trans ?_
  rw [mul_assoc]
  gcongr

end ReactionDiffusionLib.LamLou.Internal.Ch02Param
