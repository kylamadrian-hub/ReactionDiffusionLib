/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgOf
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# Regularity data of a periodic strong solution, without a sign (internal)

Lam–Lou, §2.2 (Theorem 2.2.13 and the derivative formulas for the principal eigenvalue). The
Green identities for two periodic strong solutions `u`, `v` of Neumann problems
(`∫∫ v Δu = ∫∫ u Δv`, `∫∫ (v u_t + u v_t) = 0`) only use the regularity recorded in `PerData`:
continuity of `u` and of its classical spatial gradient on `Ω̄ × [0, 1]`, second spatial weak
derivatives in every `L^q`, a time weak derivative in `L²`, periodicity and the Neumann condition
on `∂Ω × [0, 1]`. Unlike `Ch02Reg.LogAvgHyp`, no positivity is assumed; `PerData.logAvgHyp_add`
gives `LogAvgHyp` for `u + M` with a large constant `M`, which has the same derivatives.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.PerData.logAvgHyp_add`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.perData_of_strong`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Regularity data of a `1`-periodic Neumann strong solution on `Ω × (0, 1)` (no sign). -/
structure PerData (Ω : Set E) (O : Opens (E × ℝ)) (u : E × ℝ → ℝ)
    (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ) : Prop where
  isOpen : IsOpen Ω
  bdd : Bornology.IsBounded Ω
  hO : (O : Set (E × ℝ)) = Ω ×ˢ Ioo 0 1
  cont : ContinuousOn u (closure Ω ×ˢ Icc 0 1)
  contD : ContinuousOn Du (closure Ω ×ˢ Icc 0 1)
  hasFDeriv : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1
  weak_xx : ∀ i j, HasWeakLineDerivOn volume O (fun X => Du X (EuclideanSpace.single i 1))
    (uxx i j) (EuclideanSpace.single j 1, 0)
  memLp_xx : ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ∞ → ∀ i j,
    MemLp (uxx i j) q (volume.restrict (Ω ×ˢ Ioo 0 1))
  weak_t : HasWeakLineDerivOn volume O u ut (0, 1)
  memLp_t : MemLp ut 2 (volume.restrict (Ω ×ˢ Ioo 0 1))
  per : ∀ x ∈ Ω, u (x, 0) = u (x, 1)
  neumann : ∀ x ∈ frontier Ω, ∀ t ∈ Icc (0 : ℝ) 1, Du (x, t) (inwardUnitNormal Ω x) = 0

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem isFiniteMeasure (h : PerData Ω O u Du uxx ut) :
    IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (h.bdd.prod (Metric.isBounded_Ioo 0 1)).measure_lt_top.ne

theorem measurableSet (h : PerData Ω O u Du uxx ut) : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) :=
  h.isOpen.measurableSet.prod measurableSet_Ioo

theorem contDi (h : PerData Ω O u Du uxx ut) (i : Fin N) :
    ContinuousOn (fun X => Du X (EuclideanSpace.single i 1)) (closure Ω ×ˢ Icc 0 1) :=
  h.contD.clm_apply continuousOn_const

/-- `LogAvgHyp` for `u + M`, for a large constant `M` (same derivatives). -/
theorem logAvgHyp_add (h : PerData Ω O u Du uxx ut) :
    ∃ M : ℝ, LogAvgHyp Ω O (fun X => u X + M) Du uxx ut := by
  obtain ⟨C, hC⟩ := (h.bdd.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    h.cont
  have := h.isFiniteMeasure
  refine ⟨C + 1, ⟨h.isOpen, h.bdd, h.hO, h.cont.add continuousOn_const, fun X hX => ?_,
    h.contD, fun X hX => (h.hasFDeriv X hX).add_const _, h.weak_xx, h.memLp_xx, ?_,
    h.memLp_t.mono_exponent (by norm_num), fun x hx => by rw [h.per x hx]⟩⟩
  · have h1 := hC X hX
    rw [Real.norm_eq_abs] at h1
    linarith [neg_abs_le (u X)]
  · have h1 := h.weak_t.add (hasWeakLineDerivOn_const (C + 1))
    convert h1 using 1
    funext X
    simp

end PerData

/-- **`PerData` for a periodic strong solution** of `u_t − d Δu − c u = f`, Neumann, together
with the equation a.e. on `Ω × (0, 1)` (any sign, any continuous `c`, any right side `f`). -/
theorem perData_of_strong {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {d : ℝ} {c f u : E × ℝ → ℝ}
    (hu : IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      c (fun X => -inwardUnitNormal Ω X.1) 0 u f) :
    ∃ (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ),
      PerData Ω (cyl Ω hΩo) u Du uxx ut ∧
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * u X = f X := by
  obtain ⟨hstr, ⟨hc, Du, hDuc, hDuF, hsub⟩, ⟨-, Du', hDu'c, hDu'F, hsup⟩, hper⟩ := hu
  have := isFiniteMeasure_Ioc (N := N) hΩb
  have hsubIoo : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ Ω ×ˢ Ioc 0 1 := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hDx := weak_Du hΩo hc hDuc hDuF
  have hwit : ∀ r : ℝ, 1 < r → ∃ (ut : E × ℝ → ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ),
      (∀ i j, MemLp (uxx i j) (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1))) ∧
      MemLp ut (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1)) ∧
      (∀ i j, HasWeakLineDerivOn volume (cyl Ω hΩo) (fun X => Du X (EuclideanSpace.single i 1))
        (uxx i j) (EuclideanSpace.single j 1, 0)) ∧
      HasWeakLineDerivOn volume (cyl Ω hΩo) u ut (0, 1) ∧
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * u X = f X := by
    intro r hr
    obtain ⟨ut, ux, uxx, hW, heq⟩ := hstr r hr
    obtain ⟨-, -, hxx, ht, hdx, hdxx, hdt⟩ := Ch01KS.isW21pSobolev_re hW
    rw [opens_eq_cyl hΩo] at hdx hdxx hdt
    have hxeq : ∀ i, ux i =ᵐ[volume.restrict (cyl Ω hΩo)]
        fun X => Du X (EuclideanSpace.single i 1) := fun i => (hdx i).ae_eq (hDx _)
    refine ⟨ut, uxx, hxx, ht, fun i j => (hdxx i j).congr_ae (hxeq i), hdt, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubIoo heq] with X hX
    have e : ∀ i, ∑ j, (d • (1 : Matrix (Fin N) (Fin N) ℝ)) i j * uxx i j X = d * uxx i i X :=
      fun i => by simp [Matrix.smul_apply, Matrix.one_apply]
    simp only [e, Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero,
      sub_zero] at hX
    exact hX
  obtain ⟨ut, uxx, -, ht2, hdxx, hdt, heq⟩ := hwit 2 one_lt_two
  -- the Neumann condition on `∂Ω × (0, 1]`
  have hN1 : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1, Du X (inwardUnitNormal Ω X.1) = 0 := by
    intro X hX
    have hcl : closure (Ω ×ˢ Icc (0 : ℝ) 1) = closure Ω ×ˢ Icc 0 1 := by
      rw [closure_prod_eq, closure_Icc]
    have hEq : EqOn Du Du' (closure Ω ×ˢ Icc 0 1) :=
      EqOn.of_subset_closure (fun Y hY => (hDuF Y hY).unique (hDu'F Y hY)) hDuc hDu'c
        (prod_mono subset_closure subset_rfl) hcl.ge
    have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
      ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    have h1 := hsub X hX
    have h2 := hsup X hX
    rw [← hEq hXc] at h2
    simp only [Pi.zero_apply, zero_mul, add_zero, map_neg] at h1 h2
    linarith
  refine ⟨Du, uxx, ut, ⟨hΩo, hΩb, rfl, hc, hDuc, hDuF, hdxx, ?_, hdt, ?_, hper, ?_⟩, heq⟩
  · intro q hq1 hq i j
    have hq1' : 1 ≤ q.toReal := by
      simpa using ENNReal.toReal_mono hq hq1
    obtain ⟨-, uxx', hxx', -, hdxx', -, -⟩ := hwit (q.toReal + 1) (by linarith)
    have hle : q ≤ ENNReal.ofReal (q.toReal + 1) := by
      rw [← ENNReal.ofReal_toReal hq]
      exact ENNReal.ofReal_le_ofReal (by
        rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
    have h1 := (((hxx' i j).mono_exponent hle).mono_measure
      (Measure.restrict_mono hsubIoo le_rfl))
    exact h1.ae_eq ((hdxx' i j).ae_eq (hdxx i j))
  · have h2 : ENNReal.ofReal 2 = 2 := by simp
    rw [h2] at ht2
    exact ht2.mono_measure (Measure.restrict_mono hsubIoo le_rfl)
  · -- extend the Neumann condition to `t = 0` by continuity
    intro x hx t ht
    have hxc : x ∈ closure Ω := frontier_subset_closure hx
    have hcont : ContinuousOn (fun s => Du (x, s) (inwardUnitNormal Ω x)) (Icc 0 1) :=
      (hDuc.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hxc, hs⟩).clm_apply
        continuousOn_const
    have hcl : Icc (0 : ℝ) 1 ⊆ closure (Ioc 0 1) := by rw [closure_Ioc zero_ne_one]
    exact EqOn.of_subset_closure (fun s hs => hN1 (x, s) ⟨hx, hs⟩) hcont continuousOn_const
      Ioc_subset_Icc_self hcl ht

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
