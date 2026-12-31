/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Refl.RfCoeff
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# The reflected function is a strong subsolution across the boundary (internal)

Let `u ∈ W^{2,1}_{n+1}(Ω × (0, T])` satisfy `u_t − Δu + bⁱ D_i u + c u ≤ f` and the classical
Neumann condition (`u`, `Du` continuous on `Ω̄ × [0, T]`, `Du · ν = 0` on `∂Ω × (0, T]`). For a
Neumann chart `F` on `B_ρ` and `ρ₁ < ρ`, the even reflection `rfU = u ∘ F ∘ fold` is a strong
subsolution on `B_{ρ₁} × (0, T)` of the reflected equation with coefficients `cA`, `cB`, `cC`
and right side `cf` (`rf_strongSub`). The Neumann condition makes the reflected normal derivative
continuous across `{z₀ = 0}`, which is what the gluing of the second derivatives needs.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.rf_strongSub`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace Metric TauCeti.PDE
open ReactionDiffusionLib.ParabolicEmbedding ReactionDiffusionLib.ParabolicEmbedding.Bounded
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Bounded measurable factor times an `L^q` function. -/
theorem memLp_mul_bdd {μ : Measure 𝕏} {q : ℝ≥0∞} {a g : 𝕏 → ℝ} (hg : MemLp g q μ)
    (ha : AEStronglyMeasurable a μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, |a x| ≤ C) :
    MemLp (fun x => a x * g x) q μ := by
  refine MemLp.of_nnNorm_le_mul (c := C.toNNReal) hg (ha.mul (MemLp.aestronglyMeasurable hg)) ?_
  filter_upwards [hC] with x hx
  rw [nnNorm_mul, ← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm,
    Real.coe_toNNReal _ ((abs_nonneg _).trans hx), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- **The reflected function is a strong subsolution.** -/
theorem rf_strongSub (hn : 0 < n) {Ω : Set 𝔼} (hΩo : IsOpen Ω) {x₀ : 𝔼} {ρ ρ₁ : ℝ}
    {F : 𝔼 → 𝔼} (hF : IsNeumannChart hn Ω x₀ ρ F) (hρ₁ : ρ₁ < ρ) {T : ℝ}
    {b : 𝕏 → 𝔼} {c f u : 𝕏 → ℝ}
    (hsub : LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) (Ω ×ˢ Ioc 0 T) (fun _ => 1)
      (fun X => -b X) (fun X => -c X) f u)
    (huc : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) {Du : 𝕏 → 𝔼 →L[ℝ] ℝ}
    (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 T))
    (hDu : ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (hneu : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Du X (inwardUnitNormal Ω X.1) = 0) :
    LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) (ball 0 ρ₁ ×ˢ Ioo 0 T) (cA hn F)
      (cB hn F b) (cC hn F c) (cf hn F f) (rfU hn F u) := by
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := hsub
  obtain ⟨K, cdet, hK0, hc, hbdK⟩ := exists_chart_bounds hn hF hρ₁
  obtain ⟨hWx, hae⟩ := isW21Weak_classical hΩo hW huc hDc hDu
  obtain ⟨-, -, huxx, hut, -, -, -⟩ := isW21pSobolev_re hW
  set Dx : Fin n → 𝕏 → ℝ := fun i X => Du X (EuclideanSpace.single i 1) with hDx
  set Q : Set 𝕏 := ball (0 : 𝔼) ρ₁ ×ˢ Ioo 0 T with hQ
  set Kc : Set 𝕏 := closedBall (0 : 𝔼) ρ₁ ×ˢ Icc 0 T with hKc
  have hQo : IsOpen Q := isOpen_ball.prod isOpen_Ioo
  have hQm : MeasurableSet Q := hQo.measurableSet
  have hQK : Q ⊆ Kc := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hKcc : IsCompact Kc := (isCompact_closedBall _ _).prod isCompact_Icc
  have hfin : IsFiniteMeasure (volume.restrict Q) := by
    refine isFiniteMeasure_restrict.2 ?_
    exact ((measure_mono hQK).trans_lt hKcc.measure_lt_top).ne
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hcb : closedBall (0 : 𝔼) ρ₁ ⊆ ball 0 ρ := closedBall_subset_ball hρ₁
  have hfoldK : ∀ Z ∈ Kc, fold hn Z.1 ∈ ball (0 : 𝔼) ρ := fun Z hZ =>
    hcb (by simpa [mem_closedBall, dist_zero_right, norm_fold] using hZ.1)
  -- continuity on the compact `Kc`
  have hmapc : ContinuousOn (fun Z : 𝕏 => (F (fold hn Z.1), Z.2)) Kc :=
    (hF.contDiffOn.continuousOn.comp ((continuous_fold hn).comp continuous_fst).continuousOn
      fun Z hZ => hfoldK Z hZ).prodMk continuous_snd.continuousOn
  have hmaps : MapsTo (fun Z : 𝕏 => (F (fold hn Z.1), Z.2)) Kc (closure Ω ×ˢ Icc 0 T) :=
    fun Z hZ => ⟨mem_closure_F_fold hn hF (hfoldK Z hZ |> fun h => by
      simpa [mem_ball, dist_zero_right, norm_fold] using h), hZ.2⟩
  have hcU : ContinuousOn (rfU hn F u) Kc := huc.comp hmapc hmaps
  have hDxc : ∀ i, ContinuousOn (fun Z : 𝕏 => Dx i (F (fold hn Z.1), Z.2)) Kc := fun i =>
    (hDc.clm_apply continuousOn_const).comp hmapc hmaps
  have hjacc : ∀ k i, ContinuousOn (fun Z : 𝕏 => jac F k i (fold hn Z.1)) Kc := fun k i =>
    (contDiffOn_sd isOpen_ball (contDiffOn_component hF.contDiffOn i) k).continuousOn.comp
      ((continuous_fold hn).comp continuous_fst).continuousOn fun Z hZ => hfoldK Z hZ
  have hgc : ∀ k, ContinuousOn (fun Z : 𝕏 => pbX F Dx k (fold hn Z.1, Z.2)) Kc := fun k =>
    continuousOn_finsetSum _ fun i _ => (hjacc k i).mul (hDxc i)
  -- the Neumann condition
  have hneu0 : ∀ Z ∈ Q, Z.1 ⟨0, hn⟩ = 0 → pbX F Dx ⟨0, hn⟩ (fold hn Z.1, Z.2) = 0 := by
    intro Z hZ hZ0
    have hz : Z.1 ∈ ball (0 : 𝔼) ρ := ball_subset_ball hρ₁.le hZ.1
    have hf : fold hn Z.1 = Z.1 := fold_of_nonneg hn hZ0.ge
    have hFd : DifferentiableAt ℝ F Z.1 :=
      (hF.contDiffOn.differentiableOn (by norm_num) _ hz).differentiableAt
        (isOpen_ball.mem_nhds hz)
    obtain ⟨κ, hκ⟩ := hF.normal _ hz hZ0
    have hsum : pbX F Dx ⟨0, hn⟩ (Z.1, Z.2) = Du (F Z.1, Z.2) (fderiv ℝ F Z.1 (e0 hn)) := by
      rw [e0, fderiv_apply_single_eq_sum hFd, map_sum]
      simp [pbX, hDx, map_smul, smul_eq_mul]
    rw [hf, hsum, hκ, map_smul, hneu (F Z.1, Z.2) ⟨hF.frontier_of_zero _ hz hZ0,
      Ioo_subset_Ioc_self hZ.2⟩, smul_zero]
  have hcX : ∀ k, ContinuousOn (rfX hn F Dx k) Q := by
    intro k Z hZ
    by_cases hk : k = ⟨0, hn⟩
    · subst hk
      exact continuousWithinAt_sg_mul hn (((hgc _).mono hQK) Z hZ) (hneu0 Z hZ) _
    · have : rfX hn F Dx k = fun Z => pbX F Dx k (fold hn Z.1, Z.2) := by
        funext Z; simp [rfX, sg_of_ne hn hk]
      rw [this]; exact ((hgc k).mono hQK) Z hZ
  -- integrability
  obtain ⟨MU, hMU⟩ := hKcc.exists_bound_of_continuousOn hcU
  have hgb : ∀ k, ∃ M, ∀ Z ∈ Kc, ‖pbX F Dx k (fold hn Z.1, Z.2)‖ ≤ M := fun k =>
    hKcc.exists_bound_of_continuousOn (hgc k)
  have hDb : ∀ i, ∃ M, ∀ Z ∈ Kc, ‖Dx i (F (fold hn Z.1), Z.2)‖ ≤ M := fun i =>
    hKcc.exists_bound_of_continuousOn (hDxc i)
  have hsgm : ∀ k, AEStronglyMeasurable (fun Z : 𝕏 => sg hn k Z.1) (volume.restrict Q) :=
    fun k => ((measurable_sg hn k).comp measurable_fst).aestronglyMeasurable
  have hmU : MemLp (rfU hn F u) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) :=
    MemLp.of_bound ((hcU.mono hQK).aestronglyMeasurable hQm) MU
      ((ae_restrict_mem hQm).mono fun Z hZ => hMU Z (hQK hZ))
  have hmX : ∀ k, MemLp (rfX hn F Dx k) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) := by
    intro k
    obtain ⟨M, hM⟩ := hgb k
    refine MemLp.of_bound ((hsgm k).mul (((hgc k).mono hQK).aestronglyMeasurable hQm)) M
      ((ae_restrict_mem hQm).mono fun Z hZ => ?_)
    rw [rfX, norm_mul, Real.norm_eq_abs, abs_sg, one_mul]
    exact hM Z (hQK hZ)
  have hmT : MemLp (rfT hn F ut) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) :=
    memLp_comp_fold hn hF hρ₁ hc (fun z hz => (hbdK z hz).2.2.2.1) (by positivity) hut
  have hjb : ∀ k i, ∀ᵐ Z ∂(volume.restrict Q), |jac F k i (fold hn Z.1)| ≤ K := fun k i =>
    (ae_restrict_mem hQm).mono fun Z hZ => (hbdK _ (ball_subset_closedBall
      (mem_ball_fold hn hZ.1))).1 k i
  have hHb : ∀ k l i, ∀ᵐ Z ∂(volume.restrict Q), |Hf F (fold hn Z.1) k l i| ≤ K :=
    fun k l i => (ae_restrict_mem hQm).mono fun Z hZ => (hbdK _ (ball_subset_closedBall
      (mem_ball_fold hn hZ.1))).2.1 k l i
  have hjm : ∀ k i, AEStronglyMeasurable (fun Z : 𝕏 => jac F k i (fold hn Z.1))
      (volume.restrict Q) := fun k i => ((hjacc k i).mono hQK).aestronglyMeasurable hQm
  have hHm : ∀ k l i, AEStronglyMeasurable (fun Z : 𝕏 => Hf F (fold hn Z.1) k l i)
      (volume.restrict Q) := fun k l i =>
    ((continuousOn_fold_comp hn hρ₁.le (continuousOn_Hf hn hF k l i))).aestronglyMeasurable hQm
  have hmDx : ∀ i, MemLp (fun Z : 𝕏 => Dx i (F (fold hn Z.1), Z.2))
      (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) := by
    intro i
    obtain ⟨M, hM⟩ := hDb i
    exact MemLp.of_bound (((hDxc i).mono hQK).aestronglyMeasurable hQm) M
      ((ae_restrict_mem hQm).mono fun Z hZ => hM Z (hQK hZ))
  have hmUxx : ∀ i j, MemLp (fun Z : 𝕏 => uxx i j (F (fold hn Z.1), Z.2))
      (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) := fun i j =>
    memLp_comp_fold hn hF hρ₁ hc (fun z hz => (hbdK z hz).2.2.2.1) (by positivity) (huxx i j)
  have hmXX : ∀ k l, MemLp (rfXX hn F Dx uxx k l) (ENNReal.ofReal ((n : ℝ) + 1))
      (volume.restrict Q) := by
    intro k l
    have hinner : MemLp (fun Z : 𝕏 => pbXX F Dx uxx k l (fold hn Z.1, Z.2))
        (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) := by
      unfold pbXX
      refine memLp_finsetSum _ fun i _ => ?_
      exact MemLp.add (memLp_mul_bdd (memLp_finsetSum _ fun j _ =>
          memLp_mul_bdd (hmUxx i j) (hjm l j) (hjb l j)) (hjm k i) (hjb k i))
          (memLp_mul_bdd (hmDx i) (hHm k l i) (hHb k l i))
    have h2 := memLp_mul_bdd (memLp_mul_bdd hinner (hsgm l) (C := 1)
      (Eventually.of_forall fun Z => (abs_sg hn l Z.1).le)) (hsgm k) (C := 1)
      (Eventually.of_forall fun Z => (abs_sg hn k Z.1).le)
    convert h2 using 1
    funext Z; simp only [rfXX]; ring
  have hli : ∀ {g : 𝕏 → ℝ}, MemLp g (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) →
      LocallyIntegrableOn (fun Z => (g Z : ℂ)) Q volume := fun hg =>
    IntegrableOn.locallyIntegrableOn (MemLp.integrable hq1 (MemLp.ofReal hg))
  have hWrf := isW21Weak_rf hn hΩo hF hρ₁.le hWx (hcU.mono hQK) hcX (hli hmT)
    (fun k l => hli (hmXX k l))
  have hint : (⟨interior Q, isOpen_interior⟩ : Opens 𝕏) = ⟨Q, hQo⟩ := by
    ext1; exact hQo.interior_eq
  refine ⟨rfT hn F ut, rfX hn F Dx, rfXX hn F Dx uxx, ⟨MemLp.ofReal hmU,
    fun i => MemLp.ofReal (hmX i), fun i j => MemLp.ofReal (hmXX i j), MemLp.ofReal hmT, ?_, ?_,
    ?_⟩, ?_⟩
  · rw [hint]; exact hWrf.1
  · rw [hint]; exact hWrf.2.1
  · rw [hint]; exact hWrf.2.2
  · refine rf_ineq hn hF hρ₁ ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl Ioo_subset_Ioc_self : Ω ×ˢ Ioo 0 T ⊆ Ω ×ˢ Ioc 0 T) hineq
    filter_upwards [h1, ae_all_iff.2 hae] with X hX hXe
    simp only [hXe, PiLp.neg_apply] at hX
    simpa [hDx, neg_mul] using hX

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
