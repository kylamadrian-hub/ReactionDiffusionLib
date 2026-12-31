/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Stationary
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.WeakMax
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21

/-!
# Lam–Lou, Remark 5.1.3 (internal proof in the form of the statement)

"A sufficient condition for (5.5) is `F(x, 0) = 0`, and `F(x, u) ≤ C|u|` for some constant
`C > 0` independent of `x` and `u`."

`lamlou_rem_5_1_3_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_rem_5_1_3` (not imported). Route: `w(x, t) = M e^{Kt}`,
`K = C + max(sup_Ω̄ |c|, 0)`, is a classical supersolution (`w_t + ℒw = (K − c)w ≥ Cw ≥ F(x, w)`,
`ℬw = p^0 w ≥ 0`); a solution in the class of Theorem 5.1.2 on `[0, T')` is a classical
subsolution on `Ω × (0, T'']` for every `T'' < T'`, and the comparison core of `Ch05b.Compare`
(truncated nonlinearity, `u ≥ 0`) gives `u ≤ M e^{Kt} ≤ M e^{KT}`. `F(x, 0) = 0` is not used.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_rem_5_1_3_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Cmp
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem isParabolicClassicalBoundarySubsolution_mono' {Ω : Set E} {I J I' J' : Set ℝ}
    {pp : E × ℝ → E} {pp0 g' u : E × ℝ → ℝ} (hI : I' ⊆ I) (hJ : J' ⊆ J)
    (h : IsParabolicClassicalBoundarySubsolution Ω I J pp pp0 g' u) :
    IsParabolicClassicalBoundarySubsolution Ω I' J' pp pp0 g' u := by
  obtain ⟨h1, Du, h2, h3, h4⟩ := h
  exact ⟨h1.mono (prod_mono subset_rfl hI), Du, h2.mono (prod_mono subset_rfl hI),
    fun X hX => h3 X ⟨hX.1, hI hX.2⟩, fun X hX => h4 X ⟨hX.1, hJ hX.2⟩⟩

/-- **Lam–Lou, Remark 5.1.3** (p. 97), in the form of the statement `lamlou_rem_5_1_3`. -/
theorem lamlou_rem_5_1_3_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {α : ℝ≥0} (_hα : 0 < α) (_hα1 : α < 1)
    (_ha : ∀ i j, ∃ K : ℝ≥0, HolderOnWith K α (fun x => a x i j) Ω)
    (_hb : ∃ K : ℝ≥0, HolderOnWith K α b Ω) (_hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (_hp : ContinuousOn p (closure Ω) ∧ ContDiffOn ℝ 1 p Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p) Ω)
    (_hp0 : ContinuousOn p0 (closure Ω) ∧ ContDiffOn ℝ 1 p0 Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ p0 x‖ ≤ K) ∧ HolderOnWith K α (fderiv ℝ p0) Ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (_hF0 : ∀ x ∈ Ω, F x 0 = 0) {β : ℝ} (hβ : 0 < β ∧ β < 1)
    (hF : ∀ R : ℝ, ∃ C₁ : ℝ, ∀ x₁ ∈ Ω, ∀ x₂ ∈ Ω, ∀ s₁ ∈ Icc 0 R, ∀ s₂ ∈ Icc 0 R,
      |F x₁ s₁ - F x₂ s₂| ≤ C₁ * (‖x₁ - x₂‖ ^ β + |s₁ - s₂|))
    (hlin : ∃ C : ℝ, 0 < C ∧ ∀ x ∈ Ω, ∀ s : ℝ, F x s ≤ C * |s|) :
    ∀ M T : ℝ, 0 < M → 0 < T → ∃ C : ℝ, ∀ T' : ℝ, 0 < T' → T' ≤ T →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        ((∀ X ∈ closure Ω ×ˢ Ico 0 T', 0 ≤ u X) ∧
          ContinuousOn u (closure Ω ×ˢ Ico 0 T') ∧ IsC21UpToBoundary Ω (Ioo 0 T') u ∧
          (∀ X ∈ Ω ×ˢ Ioo 0 T', parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) u X =
              F X.1 (u X)) ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioo 0 T') (Ioo 0 T') (fun X => p X.1) (fun X =>
              p0 X.1) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioo 0 T') (Ioo 0 T') (fun X => p X.1) (fun X
              => p0 X.1) (fun _ => 0) u) →
        (∀ x ∈ Ω, 0 ≤ u (x, 0) ∧ u (x, 0) ≤ M) →
        ∀ X ∈ Ω ×ˢ Ico 0 T', 0 ≤ u X ∧ u X ≤ C := by
  intro M T hM hT
  obtain ⟨Cl, hCl, hlin'⟩ := hlin
  have hΩ := hset.1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hcpt : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  obtain ⟨Kc, hKc⟩ := hcpt.exists_bound_of_continuousOn hset.2.2.2.1
  set K : ℝ := Cl + max Kc 0 with hKdef
  have hK0 : 0 ≤ K := by positivity
  set g : ℝ → ℝ := fun t => M * Real.exp (K * t) with hgdef
  have hg_pos : ∀ t, 0 < g t := fun t => mul_pos hM (Real.exp_pos _)
  refine ⟨M * Real.exp (K * T), fun T' hT' hT'T u hu hu0 X hX => ?_⟩
  obtain ⟨hnn, hcont, hC21, heq, hBsub, -⟩ := hu
  refine ⟨hnn X ⟨subset_closure hX.1, hX.2⟩, ?_⟩
  set T'' : ℝ := (X.2 + T') / 2 with hT''def
  have hXT'' : X.2 < T'' := by linarith [hX.2.2]
  have hT''T' : T'' < T' := by linarith [hX.2.2]
  have hT''0 : 0 < T'' := by linarith [hX.2.1]
  have hIoc : Ioc 0 T'' ⊆ Ioo 0 T' := fun t ht => ⟨ht.1, ht.2.trans_lt hT''T'⟩
  -- `u` is a classical subsolution on `Ω × (0, T'']` for the truncated nonlinearity
  have hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T'') (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => truncF Ω F X.1 s q) u := by
    intro X₀ hX₀
    have hX₀' : X₀ ∈ Ω ×ˢ Ioo 0 T' := ⟨hX₀.1, hIoc hX₀.2⟩
    refine ⟨Ω ×ˢ Ioo 0 T', hX₀', u, hC21.1, fun _ _ => rfl, ?_⟩
    dsimp only
    rw [truncF_of_mem hX₀.1 (hnn X₀ ⟨subset_closure hX₀.1, hX₀.2.1.le, hX₀'.2.2⟩)]
    exact (heq X₀ hX₀').le
  have hBsub' := isParabolicClassicalBoundarySubsolution_mono' hIoc hIoc hBsub
  obtain ⟨-, Du, -, hDu, -⟩ := id hBsub'
  -- the barrier `w = M e^{Kt}`
  have hwsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T'') (fun X => a X.1)
      (fun X => b X.1) (fun X => c X.1) (fun X s q => truncF Ω F X.1 s q)
      (fun X => g X.2) := by
    intro X₀ hX₀
    refine ⟨univ, mem_univ _, fun X => g X.2,
      Ch01Gen.isC21On_comp_snd isOpen_univ (Ch03Max.contDiff_expBarrier M K), fun _ _ => rfl, ?_⟩
    dsimp only
    rw [truncF_of_mem hX₀.1 (hg_pos X₀.2).le, Ch03Max.parabolicOp_time_fn,
      Ch03Max.deriv_expBarrier]
    have h1 := hlin' X₀.1 hX₀.1 (g X₀.2)
    rw [abs_of_pos (hg_pos X₀.2)] at h1
    have h2 : c X₀.1 ≤ max Kc 0 := by
      have := hKc X₀.1 (subset_closure hX₀.1)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have h3 : 0 ≤ (max Kc 0 - c X₀.1) * g X₀.2 :=
      mul_nonneg (sub_nonneg.2 h2) (hg_pos X₀.2).le
    simp only [hgdef, hKdef] at h1 h3 ⊢
    nlinarith
  have hwB : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T'') (Ioc 0 T'')
      (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) (fun X => g X.2) :=
    ⟨(Continuous.continuousOn (by fun_prop)), fun _ => 0, continuousOn_const,
      fun X _ => hasFDerivAt_const (g X.2) X.1, fun X hX => by
        simp only [zero_apply, zero_add]
        exact mul_nonneg (hset.2.2.2.2.2.2 X.1 hX.1) (hg_pos X.2).le⟩
  have hcont'' : ContinuousOn u (closure Ω ×ˢ Icc 0 T'') :=
    hcont.mono (prod_mono subset_rfl fun t ht => ⟨ht.1, ht.2.trans_lt hT''T'⟩)
  have key := le_of_data_autonomous_indep hset (truncF_indep Ω F) (truncF_lip hβ.1 hF)
    hT''0.le (w₁ := fun X => u (X.1, X.2 + 0)) (w₂ := fun X => g (X.2 + 0))
    (continuousOn_shift hcont'' le_rfl (by simp)) (Continuous.continuousOn (by fun_prop))
    (fun x hx => by simpa [hgdef] using (hu0 x hx).2)
    (fun t₁ _ => ⟨0, fun X₀ hX₀ _ => ⟨False, True, Or.inr trivial,
      isIntSub_of_classical hΩo le_rfl (by simp) hsub hDu hX₀ False False.elim,
      isIntSuper_of_classical (Du := fun _ => 0) hΩo le_rfl (by simp) hwsup
        (fun X _ => hasFDerivAt_const (g X.2) X.1) hX₀ True (fun _ => by simp)⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub' hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2),
      isBdrySuper_of_classical hwB hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2)⟩)
  have h1 := key X ⟨subset_closure hX.1, hX.2.1, hXT''.le⟩
  simp only [add_zero, Prod.mk.eta] at h1
  calc u X ≤ g X.2 := h1
    _ ≤ M * Real.exp (K * T) := by
      simp only [hgdef]
      gcongr
      exact hX.2.2.le.trans hT'T

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
