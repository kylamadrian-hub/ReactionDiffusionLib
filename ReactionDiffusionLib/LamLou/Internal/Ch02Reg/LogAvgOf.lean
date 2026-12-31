/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvgIneq
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# The hypotheses `LogAvgHyp` for a periodic strong solution (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39). A positive strong `1`-periodic solution `φ` of
`φ_t − d Δφ − c φ = λ φ` in `Ω × (0, 1]`, `p · ∇φ = 0` on `∂Ω × (0, 1]`
(`IsPeriodicParabolicStrongSolution`) satisfies `LogAvgHyp` on the open cylinder `Ω × (0, 1)`,
the equation almost everywhere with the real weak derivatives, and `Du(X) p(X) = 0` at every
`X ∈ ∂Ω × (0, 1]` for the continuous spatial gradient `Du` (`logAvgHyp_of_strong`).

The real weak derivatives are the real parts of the complex ones (`isW21pSobolev_re`); the first
spatial weak derivatives agree a.e. with the classical gradient `Du`, and the witnesses for
different exponents `q` agree a.e. (uniqueness of weak derivatives).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TopologicalSpace
  ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The open cylinder `Ω × (0, 1)`. -/
@[expose] def cyl (Ω : Set E) (hΩ : IsOpen Ω) : Opens (E × ℝ) :=
  ⟨Ω ×ˢ Ioo 0 1, hΩ.prod isOpen_Ioo⟩

theorem interior_cyl {Ω : Set E} (hΩ : IsOpen Ω) :
    interior (Ω ×ˢ Ioc (0 : ℝ) 1) = Ω ×ˢ Ioo 0 1 := by
  rw [interior_prod_eq, hΩ.interior_eq, interior_Ioc]

theorem opens_eq_cyl {Ω : Set E} (hΩ : IsOpen Ω) :
    (⟨interior (Ω ×ˢ Ioc (0 : ℝ) 1), isOpen_interior⟩ : Opens (E × ℝ)) = cyl Ω hΩ :=
  Opens.ext (interior_cyl hΩ)

theorem isFiniteMeasure_Ioc {Ω : Set E} (hΩb : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
  isFiniteMeasure_restrict.2 (hΩb.prod (Metric.isBounded_Ioc 0 1)).measure_lt_top.ne

/-- The classical spatial gradient is a space-time weak derivative on the cylinder. -/
theorem weak_Du {Ω : Set E} (hΩo : IsOpen Ω) {φ : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
    (hc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1)) (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 1))
    (hF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => φ (y, X.2)) (Du X) X.1) (v : E) :
    HasWeakLineDerivOn volume (cyl Ω hΩo) φ (fun X => Du X v) (v, 0) := by
  have hOc : (cyl Ω hΩo : Set (E × ℝ)) ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  refine hasWeakLineDerivOn_of_hasLineDerivAt
    ((hc.mono hOc).locallyIntegrableOn (cyl Ω hΩo).isOpen.measurableSet)
    (((hDc.clm_apply continuousOn_const).mono hOc).locallyIntegrableOn
      (cyl Ω hΩo).isOpen.measurableSet) fun X hX => ?_
  have h1 := (hF X (prod_mono subset_rfl Ioo_subset_Icc_self hX)).hasLineDerivAt v
  unfold HasLineDerivAt at h1 ⊢
  convert h1 using 2 with s
  simp only
  congr 1
  ext <;> simp

/-- **`LogAvgHyp` for a positive periodic strong solution.** -/
theorem logAvgHyp_of_strong {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {d lam : ℝ} {c φ : E × ℝ → ℝ} {p : E × ℝ → E}
    (hφ : IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      c p 0 φ (fun X => lam * φ X))
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) :
    ∃ (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ),
      LogAvgHyp Ω (cyl Ω hΩo) φ Du uxx ut ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1, Du X (p X) = 0 := by
  obtain ⟨hstr, ⟨hc, Du, hDuc, hDuF, hsub⟩, ⟨-, Du', hDu'c, hDu'F, hsup⟩, hper⟩ := hφ
  have := isFiniteMeasure_Ioc hΩb
  have hsubIoo : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ Ω ×ˢ Ioc 0 1 := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hDx := weak_Du hΩo hc hDuc hDuF
  -- the witnesses for an exponent `r > 1`, in real form, with `uxx` a weak derivative of `Du`
  have hwit : ∀ r : ℝ, 1 < r → ∃ (ut : E × ℝ → ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ),
      (∀ i j, MemLp (uxx i j) (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1))) ∧
      MemLp ut (ENNReal.ofReal r) (volume.restrict (Ω ×ˢ Ioc 0 1)) ∧
      (∀ i j, HasWeakLineDerivOn volume (cyl Ω hΩo) (fun X => Du X (EuclideanSpace.single i 1))
        (uxx i j) (EuclideanSpace.single j 1, 0)) ∧
      HasWeakLineDerivOn volume (cyl Ω hΩo) φ ut (0, 1) ∧
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * φ X = lam * φ X := by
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
  refine ⟨Du, uxx, ut, ⟨hΩo, hΩb, rfl, hc, hpos, hDuc, hDuF, hdxx, ?_, hdt, ?_, hper⟩, heq, ?_⟩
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
  · exact ((ht2.mono_exponent (by simp)).mono_measure (Measure.restrict_mono hsubIoo le_rfl))
  · intro X hX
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
    simp only [Pi.zero_apply, zero_mul, add_zero] at h1 h2
    exact le_antisymm h1 h2

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
