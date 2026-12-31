/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.TimePartition
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Energy
public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2214Spatial
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# The spatial Green identity on the cylinder (internal)

Lam–Lou, §2.2 (the identities behind the adjoint problem and the derivative formulas). For `u`
with `PerData` (in particular the Neumann condition) and a multiplier `v` continuous with its
classical spatial gradient `Dv` on `Ω̄ × [0, 1]`,
`∫_{Ω × (0, 1)} (v Δu + ∇v · ∇u) = 0` (`integral_green_space`).

* Tensor multipliers `v = a(x) χ(t)` (`integral_tensor`): the time average
  `W_χ = ∫_0^1 χ u dt` lies in `W^{2,q}(Ω)` with the Neumann condition (`Ch02Reg.wChi`), and
  Green's identity `NeumannGreenC1` on `Ω` plus Fubini give the claim.
* General `v`: `v` and `Dv` are approximated uniformly on `Ω̄ × [0, 1]` by
  `∑_k β_k(t) v(·, t_k)` (`exists_tensor_approx`), and both integrals depend continuously on
  `(v, Dv)` in the uniform norm (`Δu ∈ L¹`, `∇u` bounded).

No slicing of `u` in time is needed.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.integral_tensor`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.integral_green_space`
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

theorem mapsTo_fst_cyl {Ω : Set E} :
    MapsTo Prod.fst (closure Ω ×ˢ Icc (0 : ℝ) 1) (closure Ω) := fun _ hX => hX.1

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem neumann_Ioc (h : PerData Ω O u Du uxx ut) :
    ∀ x ∈ frontier Ω, ∀ t ∈ Ioc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0 :=
  fun x hx t ht => h.neumann x hx t (Ioc_subset_Icc_self ht)

theorem integrableOn_mul_xx (h : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) (i j : Fin N) :
    IntegrableOn (fun X => f X * uxx i j X) (Ω ×ˢ Ioo 0 1) :=
  memLp_one_iff_integrable.1
    (memLp_contOn_mul h.isOpen h.bdd hf (h.memLp_xx 1 le_rfl ENNReal.one_ne_top i j))

theorem integrableOn_mul_lap (h : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    IntegrableOn (fun X => f X * ∑ i, uxx i i X) (Ω ×ˢ Ioo 0 1) := by
  simp only [Finset.mul_sum]
  exact integrable_finsetSum _ fun i _ => h.integrableOn_mul_xx hf i i

theorem integrableOn_lap (h : PerData Ω O u Du uxx ut) :
    IntegrableOn (fun X => ∑ i, uxx i i X) (Ω ×ˢ Ioo 0 1) := by
  simpa using h.integrableOn_mul_lap (f := fun _ => 1) continuousOn_const

/-- Fubini for the second-derivative term of a tensor multiplier. -/
theorem integral_tensor_xx (h : PerData Ω O u Du uxx ut) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {a : E → ℝ} (ha : ContinuousOn a (closure Ω)) (i : Fin N) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * (a X.1 * uxx i i X) =
      ∫ x in Ω, a x * d2wChi χ uxx i i x := by
  have hf : ContinuousOn (fun X : E × ℝ => χ X.2 * a X.1) (closure Ω ×ˢ Icc 0 1) :=
    (hχ.comp continuous_snd).continuousOn.mul (ha.comp continuousOn_fst mapsTo_fst_cyl)
  have hi : IntegrableOn (fun X => χ X.2 * (a X.1 * uxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (h.integrableOn_mul_xx hf i i).congr_fun (fun X _ => by ring) h.measurableSet
  rw [integral_cyl_space hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [d2wChi]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- Fubini for the gradient term of a tensor multiplier. -/
theorem integral_tensor_D (h : PerData Ω O u Du uxx ut) {χ : ℝ → ℝ} (hχ : Continuous χ)
    {A : E → E →L[ℝ] ℝ} (hA : ContinuousOn A (closure Ω)) (i : Fin N) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * (A X.1 (EuclideanSpace.single i 1) *
        Du X (EuclideanSpace.single i 1)) =
      ∫ x in Ω, A x (EuclideanSpace.single i 1) * dwChi χ Du i x := by
  have hi : IntegrableOn (fun X => χ X.2 * (A X.1 (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1))) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn h.bdd ((hχ.comp continuous_snd).continuousOn.mul
      (((hA.comp continuousOn_fst mapsTo_fst_cyl).clm_apply continuousOn_const).mul
        (h.contDi i)))
  rw [integral_cyl_space hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [dwChi]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext t
  ring

/-- **Green's identity for a tensor multiplier** `a(x) χ(t)`, `a ∈ C¹(Ω̄)`, `χ` smooth:
`∫_{Ω × (0, 1)} χ (a Δu + ∇a · ∇u) = 0`. -/
theorem integral_tensor (hΩ : IsSmoothConnectedDomain Ω) (h : PerData Ω O u Du uxx ut)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {a : E → ℝ} {A : E → E →L[ℝ] ℝ} (ha : C1Data Ω a A) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, χ X.2 * (a X.1 * ∑ i, uxx i i X +
      ∑ i, A X.1 (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) = 0 := by
  obtain ⟨M, hL⟩ := h.logAvgHyp_add
  have hcχ : Continuous χ := hχ.continuous
  have hG := neumannGreenC1_of_isSmoothConnectedDomain hΩ (wChi χ (fun X => u X + M)) a
    (dwChi χ Du) (fun i x => A x (EuclideanSpace.single i 1)) (d2wChi χ uxx)
    (fun q hq hq' => hL.hasW2pWeakDerivs_wChi hχ hq.le hq'.ne) (hL.contOn_wChi hcχ)
    (fun i => hL.contOn_dwChi hcχ i) (hL.neumann_wChi hcχ h.neumann_Ioc) ha.cont
    (ha.contDiffOn hΩ.isOpen) (fun x hx i => by rw [(ha.der x hx).fderiv])
    (fun i => ha.contD.clm_apply continuousOn_const)
  have J1 : ∀ i, IntegrableOn (fun x => a x * d2wChi χ uxx i i x) Ω := fun i =>
    memLp_one_iff_integrable.1 (PrincipalEigen.memLp_mul_of_continuousOn h.isOpen h.bdd
      (hL.memLp_d2wChi hcχ le_rfl ENNReal.one_ne_top i i) ha.cont)
  have J2 : ∀ i, IntegrableOn (fun x => A x (EuclideanSpace.single i 1) * dwChi χ Du i x) Ω :=
    fun i => ParamDependence.integrableOn_of_continuousOn_closure h.bdd
      ((ha.contD.clm_apply continuousOn_const).mul (hL.contOn_dwChi hcχ i))
  have e1 : (fun x => a x * ∑ i, d2wChi χ uxx i i x) =
      fun x => ∑ i, a x * d2wChi χ uxx i i x := funext fun x => Finset.mul_sum _ _ _
  rw [e1, integral_finsetSum _ fun i _ => J1 i, integral_finsetSum _ fun i _ => J2 i] at hG
  have hf : ContinuousOn (fun X : E × ℝ => χ X.2 * a X.1) (closure Ω ×ˢ Icc 0 1) :=
    (hcχ.comp continuous_snd).continuousOn.mul (ha.cont.comp continuousOn_fst mapsTo_fst_cyl)
  have I1 : ∀ i, IntegrableOn (fun X => χ X.2 * (a X.1 * uxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    fun i => (h.integrableOn_mul_xx hf i i).congr_fun (fun X _ => by ring) h.measurableSet
  have I2 : ∀ i, IntegrableOn (fun X => χ X.2 * (A X.1 (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1))) (Ω ×ˢ Ioo (0 : ℝ) 1) := fun i =>
    integrableOn_cyl_of_continuousOn h.bdd ((hcχ.comp continuous_snd).continuousOn.mul
      (((ha.contD.comp continuousOn_fst mapsTo_fst_cyl).clm_apply continuousOn_const).mul
        (h.contDi i)))
  have e2 : (fun X : E × ℝ => χ X.2 * (a X.1 * ∑ i, uxx i i X +
      ∑ i, A X.1 (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1))) =
      fun X => ∑ i, χ X.2 * (a X.1 * uxx i i X) +
        ∑ i, χ X.2 * (A X.1 (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) := by
    funext X
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  rw [e2, integral_add (integrable_finsetSum _ fun i _ => I1 i)
    (integrable_finsetSum _ fun i _ => I2 i), integral_finsetSum _ fun i _ => I1 i,
    integral_finsetSum _ fun i _ => I2 i]
  simp only [h.integral_tensor_xx hcχ ha.cont, h.integral_tensor_D hcχ ha.contD]
  linarith

/-- The pointwise algebra of the tensor approximation. -/
theorem sum_tensor_eq (n : ℕ) (t : ℝ) (a : ℕ → ℝ) (A : ℕ → E →L[ℝ] ℝ) (S : ℝ)
    (D : Fin N → ℝ) :
    ∑ k ∈ Finset.range (n + 2), tbump n k t * (a k * S +
      ∑ i, A k (EuclideanSpace.single i 1) * D i) =
      (∑ k ∈ Finset.range (n + 2), tbump n k t * a k) * S +
        ∑ i, (∑ k ∈ Finset.range (n + 2), tbump n k t • A k) (EuclideanSpace.single i 1) *
          D i := by
  simp only [sum_apply, smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range (n + 2))]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

/-- **The spatial Green identity**: `∫_{Ω × (0, 1)} (v Δu + ∇v · ∇u) = 0` for `u` with
`PerData` and `v`, `Dv` continuous on `Ω̄ × [0, 1]`, `Dv` the spatial derivative of `v` on
`Ω × [0, 1]`. -/
theorem integral_green_space (hΩ : IsSmoothConnectedDomain Ω) (h : PerData Ω O u Du uxx ut)
    {v : E × ℝ → ℝ} {Dv : E × ℝ → E →L[ℝ] ℝ} (hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 1))
    (hDvc : ContinuousOn Dv (closure Ω ×ˢ Icc 0 1))
    (hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (v X * ∑ i, uxx i i X +
      ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) = 0 := by
  set I := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (v X * ∑ i, uxx i i X +
      ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) with hI
  set Gb : E × ℝ → ℝ := fun X => |∑ i, uxx i i X| + ∑ i, |Du X (EuclideanSpace.single i 1)|
  have hGi : IntegrableOn Gb (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    h.integrableOn_lap.abs.add (integrableOn_cyl_of_continuousOn h.bdd
      (continuousOn_finsetSum _ fun i _ => (h.contDi i).abs))
  have hDvi : ∀ i, ContinuousOn (fun X => Dv X (EuclideanSpace.single i 1) *
      Du X (EuclideanSpace.single i 1)) (closure Ω ×ˢ Icc 0 1) := fun i =>
    (hDvc.clm_apply continuousOn_const).mul (h.contDi i)
  have hfi : IntegrableOn (fun X => v X * ∑ i, uxx i i X +
      ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (h.integrableOn_mul_lap hvc).add (integrableOn_cyl_of_continuousOn h.bdd
      (continuousOn_finsetSum _ fun i _ => hDvi i))
  have key : ∀ ε > 0, |I| ≤ ε * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, Gb X := by
    intro ε hε
    obtain ⟨n, -, happ⟩ := exists_tensor_approx h.bdd.isCompact_closure
      (F := fun X => (v X, Dv X)) (hvc.prodMk hDvc) hε
    have hC1 : ∀ k, C1Data Ω (fun y => v (y, tnode n k)) (fun y => Dv (y, tnode n k)) :=
      fun k => ⟨hvc.comp (continuousOn_id.prodMk continuousOn_const)
          fun y hy => ⟨hy, tnode_mem n k⟩,
        hDvc.comp (continuousOn_id.prodMk continuousOn_const) fun y hy => ⟨hy, tnode_mem n k⟩,
        fun x hx => hvF (x, tnode n k) ⟨hx, tnode_mem n k⟩⟩
    set g : ℕ → E × ℝ → ℝ := fun k X => tbump n k X.2 * (v (X.1, tnode n k) *
      ∑ i, uxx i i X + ∑ i, Dv (X.1, tnode n k) (EuclideanSpace.single i 1) *
        Du X (EuclideanSpace.single i 1)) with hg
    have hT : ∀ k, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g k X = 0 := fun k =>
      h.integral_tensor hΩ (contDiff_tbump n k) (hC1 k)
    have hgi : ∀ k, IntegrableOn (g k) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
      intro k
      have hb : Continuous (tbump n k) := (contDiff_tbump n k).continuous
      have hf : ContinuousOn (fun X : E × ℝ => tbump n k X.2 * v (X.1, tnode n k))
          (closure Ω ×ˢ Icc 0 1) :=
        (hb.comp continuous_snd).continuousOn.mul ((hC1 k).cont.comp continuousOn_fst
          mapsTo_fst_cyl)
      have hc : ContinuousOn (fun X : E × ℝ => tbump n k X.2 *
          ∑ i, Dv (X.1, tnode n k) (EuclideanSpace.single i 1) *
            Du X (EuclideanSpace.single i 1)) (closure Ω ×ˢ Icc 0 1) :=
        (hb.comp continuous_snd).continuousOn.mul (continuousOn_finsetSum _ fun i _ =>
          (((hC1 k).contD.comp continuousOn_fst mapsTo_fst_cyl).clm_apply
            continuousOn_const).mul (h.contDi i))
      exact ((h.integrableOn_mul_lap hf).add (integrableOn_cyl_of_continuousOn h.bdd hc)).congr_fun
        (fun X _ => by simp only [hg, Pi.add_apply]; ring) h.measurableSet
    have hdiff : I = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ((v X * ∑ i, uxx i i X +
        ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) -
        ∑ k ∈ Finset.range (n + 2), g k X) := by
      rw [integral_sub hfi (integrable_finsetSum _ fun k _ => hgi k),
        integral_finsetSum _ fun k _ => hgi k, Finset.sum_eq_zero fun k _ => hT k, sub_zero]
    rw [hdiff, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hGi.const_mul ε) ?_
    filter_upwards [ae_restrict_mem h.measurableSet] with X hX
    have hXc : X.1 ∈ closure Ω := subset_closure hX.1
    have hXt : X.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hX.2
    have h1 := happ X.1 hXc X.2 hXt
    set V := ∑ k ∈ Finset.range (n + 2), tbump n k X.2 * v (X.1, tnode n k)
    set DV := ∑ k ∈ Finset.range (n + 2), tbump n k X.2 • Dv (X.1, tnode n k)
    have hpair : (v (X.1, X.2), Dv (X.1, X.2)) - ∑ k ∈ Finset.range (n + 2),
        tbump n k X.2 • (v (X.1, tnode n k), Dv (X.1, tnode n k)) = (v X - V, Dv X - DV) := by
      ext
      · simp [V, Prod.fst_sum]
      · simp [DV, Prod.snd_sum]
    rw [hpair] at h1
    have hv1 : |v X - V| ≤ ε := (norm_fst_le _).trans h1
    have hD1 : ‖Dv X - DV‖ ≤ ε := (norm_snd_le _).trans h1
    have hsum := sum_tensor_eq n X.2 (fun k => v (X.1, tnode n k))
      (fun k => Dv (X.1, tnode n k)) (∑ i, uxx i i X) (fun i => Du X (EuclideanSpace.single i 1))
    have hexp : (v X * ∑ i, uxx i i X +
        ∑ i, Dv X (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)) -
        ∑ k ∈ Finset.range (n + 2), g k X = (v X - V) * ∑ i, uxx i i X +
          ∑ i, (Dv X - DV) (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1) := by
      simp only [hg]
      rw [hsum]
      simp only [sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [hexp, Real.norm_eq_abs]
    calc |(v X - V) * ∑ i, uxx i i X +
          ∑ i, (Dv X - DV) (EuclideanSpace.single i 1) * Du X (EuclideanSpace.single i 1)|
        ≤ |v X - V| * |∑ i, uxx i i X| +
          ∑ i, ‖Dv X - DV‖ * |Du X (EuclideanSpace.single i 1)| := by
          refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := (Dv X - DV).le_opNorm (EuclideanSpace.single i 1)
          simpa using this
      _ ≤ ε * |∑ i, uxx i i X| + ∑ i, ε * |Du X (EuclideanSpace.single i 1)| :=
          add_le_add (mul_le_mul_of_nonneg_right hv1 (abs_nonneg _))
            (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right hD1 (abs_nonneg _))
      _ = ε * Gb X := by simp only [Gb, mul_add, Finset.mul_sum]
  by_contra hne
  have hpos : 0 < |I| := abs_pos.2 hne
  set C := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, Gb X
  have hC : 0 ≤ C := setIntegral_nonneg h.measurableSet fun X _ =>
    add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have h1 := key (|I| / (C + 1)) (div_pos hpos (by linarith))
  have h2 : |I| / (C + 1) * C < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
