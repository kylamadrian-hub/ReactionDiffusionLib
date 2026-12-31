/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# The Green identities for two periodic Neumann solutions (internal)

Lam–Lou, §2.2 (adjoint problem, derivative of the principal eigenvalue). For `u`, `v` with
`PerData` on `Ω × (0, 1)`:

* `∫∫ (v u_t + u v_t) = 0` (`PerData.integral_time_pair`): the product `u v` is periodic with
  the weak time derivative `u_t v + u v_t`, whose time average vanishes
  (`Ch02Reg.ae_integral_timeDeriv_eq_zero`);
* `∫∫ v Δu = −∫∫ ∇v · ∇u = ∫∫ u Δv` (`PerData.integral_mul_lap_eq`,
  `PerData.integral_mul_lap_symm`), from `integral_green_space`.

Together: `∫∫ v (u_t − d Δu − c u) = ∫∫ u (−v_t − d Δv − c v)` for the periodic Neumann problem.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.integral_time_pair`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.integral_mul_lap_eq`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.integral_mul_lap_symm`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ}
  {uxx vxx : Fin N → Fin N → E × ℝ → ℝ} {ut vt : E × ℝ → ℝ}

theorem O_subset (h : PerData Ω O u Du uxx ut) :
    (O : Set (E × ℝ)) ⊆ closure Ω ×ˢ Icc 0 1 := by
  rw [h.hO]; exact prod_mono subset_closure Ioo_subset_Icc_self

theorem memLp_K (h : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
  fun _ hK hKO => memLp_of_continuousOn_compact hK (hf.mono (hKO.trans h.O_subset)) 2

theorem memLp_K' (h : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    ∀ K, IsCompact K → K ⊆ (O : Set (E × ℝ)) → MemLp f 2 (volume.restrict K) :=
  fun _ _ hKO => hf.mono_measure (Measure.restrict_mono (hKO.trans h.hO.le) le_rfl)

/-- `f u_t ∈ L¹(Ω × (0, 1))` for `f` continuous on `Ω̄ × [0, 1]`. -/
theorem integrableOn_mul_t (h : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    IntegrableOn (fun X => f X * ut X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
  have := h.isFiniteMeasure
  exact memLp_one_iff_integrable.1
    ((memLp_contOn_mul h.isOpen h.bdd hf h.memLp_t).mono_exponent (by norm_num))

/-- **The time identity** `∫∫ (v u_t + u v_t) = 0`. -/
theorem integral_time_pair (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (v X * ut X + u X * vt X) = 0 := by
  have h1 := hu.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hv.weak_t (hu.memLp_K hu.cont)
    (hu.memLp_K' hu.memLp_t) (hu.memLp_K hv.cont) (hu.memLp_K' hv.memLp_t)
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have hint : IntegrableOn (fun X => v X * ut X + u X * vt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hu.integrableOn_mul_t hv.cont).add (hv.integrableOn_mul_t hu.cont)
  have hL : HasWeakLineDerivOn volume O (fun X => u X * v X)
      (fun X => v X * ut X + u X * vt X) (0, 1) :=
    h1.congr_ae_deriv (Eventually.of_forall fun X => by ring)
  have huvc : ContinuousOn (fun X => u X * v X) (closure Ω ×ˢ Icc 0 1) := hu.cont.mul hv.cont
  have hae := ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, hu.isOpen⟩) hu.hO.ge hL
    (fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn hu.bdd huvc).mono_set
      (prod_mono hKΩ subset_rfl))
    (fun _ _ hKΩ => hint.mono_set (prod_mono hKΩ subset_rfl))
    (huvc.mono (prod_mono subset_closure subset_rfl))
    (fun x hx => by simp only [hu.per x hx, hv.per x hx])
  rw [integral_cyl_space hint]
  refine integral_eq_zero_of_ae ?_
  rw [EventuallyEq, ae_restrict_iff' hu.isOpen.measurableSet]
  exact hae

/-- `∫∫ v Δu = −∫∫ ∇v · ∇u`. -/
theorem integral_mul_lap_eq (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    {Dv : E × ℝ → E →L[ℝ] ℝ} (hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 1))
    (hDvc : ContinuousOn Dv (closure Ω ×ˢ Icc 0 1))
    (hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ∑ i, uxx i i X =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1) := by
  have h0 := hu.integral_green_space hΩ hvc hDvc hvF
  have hi : IntegrableOn (fun X => ∑ i, Dv X (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd
      (continuousOn_finsetSum _ fun i _ => (hDvc.clm_apply continuousOn_const).mul
        (hu.contDi i))
  rw [integral_add (hu.integrableOn_mul_lap hvc) hi] at h0
  linarith

/-- **Symmetry of the Neumann Laplacian on the cylinder**: `∫∫ v Δu = ∫∫ u Δv`. -/
theorem integral_mul_lap_symm (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hv : PerData Ω O v Dv vxx vt) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ∑ i, uxx i i X =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X * ∑ i, vxx i i X := by
  rw [hu.integral_mul_lap_eq hΩ hv.cont hv.contD hv.hasFDeriv,
    hv.integral_mul_lap_eq hΩ hu.cont hu.contD hu.hasFDeriv]
  congr 2
  funext X
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
