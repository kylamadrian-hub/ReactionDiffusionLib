/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage

/-!
# Lam–Lou, Lemma 2.2.1: the parts available without Lemma 2.2.5 (internal)

For the Neumann problem (2.4) `φ_t − dΔφ − c φ = λ φ` (`T = 1`):

* `neumann_setting`: the standing setting `IsParabolicObliqueSetting` of (2.4);
* `lem_2_2_1_lower`: the lower bound `−∫_0^1 max c(·, t) dt ≤ λ₁` (Remark 2.2.2);
* `strongSol_timeOnly`: a `C¹` function of `t` alone is a strong solution (any `N`);
* `lam1_eq_of_indep`: if `c(x, t) = c(y, t)` for `x, y ∈ Ω`, the spatially constant
  `φ = e^{∫_0^t c(x₀, ·) + λ t}` is a positive periodic eigenfunction, so
  `λ₁ = −∫_0^1 c(x₀, t) dt` (item 4); this gives the "if" directions of both equality cases.

The upper bound `λ₁ ≤ −⨍ ĉ` is `Ch02Reg.lem_2_2_1_upper`; the "only if" directions of the
equality cases are `Ch02Reg.lem_2_2_1_max_only_if` and `Ch02Reg.lem_2_2_1_avg_only_if`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.LamLou
  ReactionDiffusionLib.ParabolicEmbedding
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The standing setting of (2.4): `a = d I`, `b = 0`, Neumann boundary operator, `T = 1`. -/
theorem neumann_setting {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ} (hd : 0 < d)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) :
    IsParabolicObliqueSetting Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 := by
  obtain ⟨l, hl, hell⟩ := SmallDiffusion.ell_smul_one (Ω := Ω) hd
  exact ⟨⟨hΩ, one_pos, continuousOn_const, continuousOn_const, hc, l, hl,
    fun X hX ξ => hell X.1 hX.1 ξ⟩,
    fun X hX => SmallDiffusion.inner_normal_pos hΩ X.1 hX.1, fun _ _ => le_rfl⟩

/-- Hölder continuity on `Ω̄ × ℝ` gives the periodicity hypotheses of Remark 2.2.2. -/
theorem lem_2_2_1_lower {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 := by
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    (hK.continuousOn hα).mono (prod_mono subset_rfl (subset_univ _))
  exact (rem_2_2_2 (neumann_setting hΩ hd hcc)
    (fun x hx t => ⟨rfl, rfl, hcper x hx t⟩) hlam1).1

/-- **A function of time alone is a strong solution** (any `N`): if `g` has the continuous
derivative `g'` and `f = g' − c g` on `Q`, then `g(t)` solves `u_t + L u = f` in `Q`. -/
theorem strongSol_timeOnly {Q : Set (E × ℝ)} (hQ : MeasurableSet Q) (hQf : volume Q ≠ ⊤)
    {s₀ s₁ : ℝ} (hQt : Q ⊆ univ ×ˢ Icc s₀ s₁) {q : ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {c f : E × ℝ → ℝ} {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (hf : ∀ X ∈ Q, f X = g' X.2 - c X * g X.2) :
    IsParabolicStrongSolution q Q a b c f (fun X => g X.2) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQf
  have hb : ∀ {h : ℝ → ℝ}, Continuous h → MemLp (fun X : E × ℝ =>
      ((h X.2 : ℝ) : ℂ)) (ENNReal.ofReal q) (volume.restrict Q) := fun {h} hh => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc s₀ s₁)
      hh.continuousOn
    refine MemLp.of_bound ((Complex.continuous_ofReal.comp (hh.comp
      continuous_snd)).aestronglyMeasurable) M ?_
    filter_upwards [ae_restrict_mem hQ] with X hX
    rw [Complex.norm_real]
    exact hM _ (hQt hX).2
  have hli : ∀ {h : ℝ → ℝ}, Continuous h → ∀ (U : TopologicalSpace.Opens (E × ℝ)),
      LocallyIntegrableOn (fun X : E × ℝ => ((h X.2 : ℝ) : ℂ)) U volume := fun {h} hh U =>
    (Complex.continuous_ofReal.comp (hh.comp continuous_snd)).locallyIntegrable
      |>.locallyIntegrableOn _
  have hli0 : ∀ (U : TopologicalSpace.Opens (E × ℝ)),
      LocallyIntegrableOn (fun _ : E × ℝ => ((0 : ℝ) : ℂ)) U volume := fun U =>
    (continuous_const.locallyIntegrable).locallyIntegrableOn _
  refine ⟨fun X => g' X.2, fun _ _ => 0, fun _ _ _ => 0, ⟨hb hgc, fun i => ?_, fun i j => ?_,
    hb hg', fun i => ?_, fun i j => ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · refine hasWeakLineDerivOn_of_hasLineDerivAt (hli hgc _) (hli0 _) fun X _ => ?_
    unfold HasLineDerivAt
    simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero]
    exact hasDerivAt_const _ _
  · refine hasWeakLineDerivOn_of_hasLineDerivAt (hli0 _) (hli0 _) fun X _ => ?_
    unfold HasLineDerivAt
    exact hasDerivAt_const _ _
  · refine hasWeakLineDerivOn_of_hasLineDerivAt (hli hgc _) (hli hg' _) fun X _ => ?_
    unfold HasLineDerivAt
    have h1 := (HasDerivAt.comp_const_add X.2 0
      (by simpa using hg X.2 : HasDerivAt g (g' X.2) (X.2 + 0))).ofReal_comp
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [add_comm]
  · filter_upwards [ae_restrict_mem hQ] with X hX
    rw [hf X hX]
    simp

/-- **Spatially independent potentials.** If `c(x, t) = c(y, t)` for `x, y ∈ Ω`, then
`λ₁ = −∫_0^1 c(x₀, t) dt` for every `x₀ ∈ Ω`. -/
theorem lam1_eq_of_indep {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    {d : ℝ} {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hind : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    lam1 = -∫ t in (0 : ℝ)..1, c (x₀, t) := by
  obtain ⟨K, hK⟩ := hc
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  set C : ℝ → ℝ := fun t => c (x₀, t) with hC
  have hCc : Continuous C := continuous_slice hα hK (subset_closure hx₀)
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, C s with hI
  have hId : ∀ t, HasDerivAt I (C t) t := fun t =>
    (hCc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hId t).continuousAt
  have hI0 : I 0 = 0 := by simp [hI]
  set lam : ℝ := -I 1 with hlam
  set g : ℝ → ℝ := fun t => Real.exp (I t + lam * t) with hg
  have hgd : ∀ t, HasDerivAt g ((C t + lam) * g t) t := fun t => by
    have h2 : HasDerivAt (fun t => lam * t) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    exact ((hId t).add h2).exp.congr_deriv (by simp only [hg, Pi.add_apply]; ring)
  have hg'c : Continuous fun t => (C t + lam) * g t := by
    simp only [hg]; fun_prop
  set φ : E × ℝ → ℝ := fun X => g X.2 with hφ
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := by
    simp only [hφ, hg]
    exact (by fun_prop : Continuous fun X : E × ℝ => Real.exp (I X.2 + lam * X.2)).continuousOn
  have hvol : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hBC : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      (0 : E →L[ℝ] ℝ) (-inwardUnitNormal Ω X.1) + (0 : E × ℝ → ℝ) X * φ X = 0 := fun X _ => by
    simp
  have hφ1 : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 φ
      (fun X => lam * φ X) := by
    refine ⟨fun q _ => strongSol_timeOnly (hΩ.isOpen.measurableSet.prod measurableSet_Ioc) hvol
      (fun X hX => ⟨mem_univ _, Ioc_subset_Icc_self hX.2⟩) hgd hg'c fun X hX => ?_,
      ⟨hφc, fun _ => 0, continuousOn_const, fun X _ =>
        show HasFDerivAt (fun _ => g X.2) (0 : E →L[ℝ] ℝ) X.1 from hasFDerivAt_const _ _,
        fun X hX => (hBC X hX).le⟩,
      ⟨hφc, fun _ => 0, continuousOn_const, fun X _ =>
        show HasFDerivAt (fun _ => g X.2) (0 : E →L[ℝ] ℝ) X.1 from hasFDerivAt_const _ _,
        fun X hX => (hBC X hX).ge⟩, fun x _ => ?_⟩
    · rw [show c X = C X.2 from hind X.1 hX.1 x₀ hx₀ X.2]
      simp only [hφ]
      ring
    · simp only [hφ, hg, hI0, hlam, mul_zero, add_zero, mul_one, add_neg_cancel]
  obtain ⟨-, -, -, -, -, -, h4⟩ := hlam1
  exact (h4 lam φ hφ1 (fun X _ => (Real.exp_pos _).le)
    ⟨(x₀, 1), ⟨hx₀, one_pos, le_rfl⟩, (Real.exp_pos _).ne'⟩).symm

/-- **The "if" directions of the equality cases of Lemma 2.2.1**: for `c(x, t) = c(y, t)`
(`x, y ∈ Ω`), `λ₁` equals both bounds of (2.7). -/
theorem lem_2_2_1_if {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ))
    {d : ℝ} {lam1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hind : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ, c (x, t) = c (y, t)) :
    lam1 = -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ∧
      lam1 = -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) := by
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hl := lam1_eq_of_indep hΩ hα hc hlam1 hind hx₀
  have himg : ∀ t, (fun x => c (x, t)) '' Ω = {c (x₀, t)} := fun t => by
    ext r
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hr⟩ => hr ▸ hind x hx x₀ hx₀ t, fun hr => ⟨x₀, hx₀, hr.symm⟩⟩
  have hint : ∀ x ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (x₀, t) :=
    fun x hx => intervalIntegral.integral_congr fun t _ => hind x hx x₀ hx₀ t
  have hμ0 : volume Ω ≠ 0 := (hΩ.isOpen.measure_pos volume hΩ.nonempty).ne'
  have hμt : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hav : (⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (x₀, t) := by
    rw [setAverage_congr_fun hΩ.isOpen.measurableSet (Eventually.of_forall fun x hx => hint x hx)]
    exact setAverage_const hμ0 hμt _
  refine ⟨?_, ?_⟩
  · simp only [himg, csSup_singleton]
    exact hl
  · rw [hav]
    exact hl

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
