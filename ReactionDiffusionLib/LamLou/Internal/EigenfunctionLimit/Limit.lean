/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.GradBound
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.NeumannEstimate
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.Norms
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main

/-!
# `φ_1 → 1` as `d → ∞` (Lam–Lou, Proposition 1.3.19, last assertion)

Lam–Lou, Proposition 1.3.19 (p. 26): "as `d → ∞`, `φ_1 → 1` weakly in `W^{2,p}(Ω)` and strongly
in `C^1(Ω̄)`", with the normalization `sup_Ω φ_1 = 1` of the proof. From the `W^{2,q}` decay of
`u_d = φ_1 − ⨍φ_1` (`tendsto_eLpNorm_of_witness`):
* the Sobolev imbedding `W^{2,q} ⊂ C¹(Ω̄)`, `q > N + 2` (`exists_sup_bound`), gives
  `sup_Ω |u_d| + sup_Ω |∇φ_1| → 0`; with `sup_Ω φ_1 = 1` this gives `⨍φ_1 → 1` and `φ_1 → 1`
  uniformly on `Ω̄`, and `Dφ_1 → 0` uniformly in `Ω`;
* the weak `W^{2,p}` convergence follows by Hölder's inequality, for every choice of the weak
  derivatives (they agree a.e. with those of the strong solution).

## Main statements

* `third_conjunct`
-/

public section

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

open ReactionDiffusionLib.GilbargTrudinger

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Hölder**: `‖F_k‖_{L^p(Ω)} → 0` and `g ∈ L^{p'}(Ω)`, `1/p + 1/p' = 1`, give
`∫_Ω F_k g → 0`. -/
theorem tendsto_setIntegral_mul_zero {ι : Type*} {l : Filter ι} {Ω : Set E} {p p' : ℝ≥0∞}
    (hpp : p⁻¹ + p'⁻¹ = 1) {F : ι → E → ℝ} {g : E → ℝ} (hg : MemLp g p' (volume.restrict Ω))
    (hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) (volume.restrict Ω))
    (hF : Tendsto (fun k => eLpNorm (F k) p (volume.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun k => ∫ x in Ω, F k x * g x) l (𝓝 0) := by
  have : ENNReal.HolderTriple p p' 1 := ⟨by rw [inv_one]; exact hpp⟩
  have hgt : eLpNorm g p' (volume.restrict Ω) ≠ ∞ := hg.eLpNorm_lt_top.ne
  have hb : ∀ᶠ k in l, ‖∫ x in Ω, F k x * g x‖ ≤
      (eLpNorm (F k) p (volume.restrict Ω) * eLpNorm g p' (volume.restrict Ω)).toReal := by
    filter_upwards [hFm, hF.eventually (Iio_mem_nhds one_pos)] with k hk hk1
    have hne : eLpNorm (F k) p (volume.restrict Ω) * eLpNorm g p' (volume.restrict Ω) ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_lt hk1) hgt
    have h1 : ‖∫ x in Ω, F k x * g x‖ₑ ≤
        eLpNorm (F k) p (volume.restrict Ω) * eLpNorm g p' (volume.restrict Ω) := by
      calc ‖∫ x in Ω, F k x * g x‖ₑ ≤ ∫⁻ x in Ω, ‖F k x * g x‖ₑ :=
            eNorm_integral_le_lintegral_eNorm _
        _ = eLpNorm (F k • g) 1 (volume.restrict Ω) := by
            rw [eLpNorm_one_eq_lintegral_eNorm (hk.smul hg.aestronglyMeasurable)]
            rfl
        _ ≤ _ := eLpNorm_smul_le_mul_eLpNorm hk hg.aestronglyMeasurable
    rw [← toReal_eNorm]
    exact ENNReal.toReal_mono hne h1
  have ht : Tendsto (fun k => (eLpNorm (F k) p (volume.restrict Ω) *
      eLpNorm g p' (volume.restrict Ω)).toReal) l (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const hF (Or.inr hgt)
    rw [zero_mul] at h
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h2
    exact h2
  exact squeeze_zero_norm' hb ht

/-- `L^{p'}` convergence to `0` gives `L^p` convergence to `0` for `1 ≤ p ≤ p' < ∞` on a
bounded set. -/
theorem tendsto_eLpNorm_of_le_exponent {ι : Type*} {l : Filter ι} {Ω : Set E}
    (hΩb : Bornology.IsBounded Ω) {p p' : ℝ≥0∞} (hpp : p ≤ p') (hp : 1 ≤ p) (hp' : p' < ∞)
    {F : ι → E → ℝ} (hFm : ∀ᶠ k in l, AEStronglyMeasurable (F k) (volume.restrict Ω))
    (hF : Tendsto (fun k => eLpNorm (F k) p' (volume.restrict Ω)) l (𝓝 0)) :
    Tendsto (fun k => eLpNorm (F k) p (volume.restrict Ω)) l (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hp'.ne hpp
  have h1 : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have h2 : p.toReal ≤ p'.toReal := ENNReal.toReal_mono hp'.ne hpp
  have hA : volume.restrict Ω univ ^ (1 / p.toReal - 1 / p'.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le (by linarith) h2))
      (measure_ne_top _ _)
  have h := ENNReal.Tendsto.mul_const hF (Or.inr hA)
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hFm] with k hk
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpp hk

/-- The `L^p` norm of a real function equals that of its complexification. -/
theorem eLpNorm_ofReal_eq {μ : Measure E} {p : ℝ≥0∞} {f : E → ℝ}
    (hf : AEStronglyMeasurable f μ) : eLpNorm (fun x => (f x : ℂ)) p μ = eLpNorm f p μ :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun _ => Complex.norm_real _)

/-- **Lam–Lou, Proposition 1.3.19, last assertion, `N ≥ 1`** (conditional on the convergence of
`μ_1(d)` as `d → ∞`, which is (1.51)). -/
theorem third_conjunct_of_pos (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) {c : E → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → E → ℝ} {L : ℝ} (hlim : Tendsto μ1 atTop (𝓝 L))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hpos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hsup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ →
        ∀ (Dφ : ℝ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2φ : ℝ → Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω q (φ1 d) (Dφ d) (D2φ d)) →
          ∀ q' : ℝ≥0∞, q⁻¹ + q'⁻¹ = 1 → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
            MemLp g q' (volume.restrict Ω) →
            Tendsto (fun d => ∫ x in Ω, φ1 d x * g x) atTop (𝓝 (∫ x in Ω, g x)) ∧
              (∀ i, Tendsto (fun d => ∫ x in Ω, Dφ d i x * g x) atTop (𝓝 0)) ∧
              ∀ i j, Tendsto (fun d => ∫ x in Ω, D2φ d i j x * g x) atTop (𝓝 0)) ∧
      TendstoUniformlyOn φ1 (fun _ => 1) atTop (closure Ω) ∧
      (∀ d : ℝ, 0 < d → ContDiffOn ℝ 1 (φ1 d) Ω) ∧
      TendstoUniformlyOn (fun d => fderiv ℝ (φ1 d)) (fun _ => 0) atTop Ω := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hne : Ω.Nonempty := hΩc.nonempty
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hset := neumann_setting (N := N) hΩ
  have hΩ2 := PrincipalEigen.setting_isC2Domain hset hN
  -- the weak derivatives of the strong solutions
  have hdata : ∀ d : ℝ, ∃ (Ds : Fin N → E → ℝ) (D2s : Fin N → Fin N → E → ℝ), 0 < d →
      ContinuousOn (φ1 d) (closure Ω) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q (φ1 d) Ds D2s) ∧
      ∀ i, ContinuousOn (Ds i) (closure Ω) := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨hφc, Ds, D2s, hWs, hDc, -, -⟩ := hφ1 d hd
      exact ⟨Ds, D2s, fun _ => ⟨hφc, hWs, hDc⟩⟩
    · exact ⟨0, 0, fun h => absurd h hd⟩
  choose Ds D2s hDs using hdata
  set r0 : ℝ := N + 3 with hr0
  have hq0 : 1 < ENNReal.ofReal r0 := ENNReal.one_lt_ofReal.2 (by linarith)
  have hW0 : ∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω (ENNReal.ofReal r0) (φ1 d) (Ds d) (D2s d) :=
    fun d hd => (hDs d hd).2.1 _ hq0 ENNReal.ofReal_lt_top
  obtain ⟨hu0, hD0, hD20⟩ := tendsto_eLpNorm_of_witness hN hΩ hα hc hlim hφ1 hpos hsup
    (r := r0) le_rfl hW0
  obtain ⟨Cg, hCg⟩ := exists_sup_bound hN hΩ2 hΩo hΩb (q := r0) (by linarith)
  -- `W^{2,r₀}` norm of `u_d = φ_1(d) − ⨍φ_1(d)` tends to `0`
  have hWt : Tendsto (fun d => ParabolicEmbedding.w21Norm (volume.restrict Ω) r0
      (fun x => ((φ1 d x - ⨍ y in Ω, φ1 d y : ℝ) : ℂ)) 0 (fun i x => (Ds d i x : ℂ))
      (fun i j x => (D2s d i j x : ℂ))) atTop (𝓝 0) := by
    refine tendsto_w21Norm_zero (u := fun d x => ((φ1 d x - ⨍ y in Ω, φ1 d y : ℝ) : ℂ))
      (Du := fun d i x => (Ds d i x : ℂ)) (D2u := fun d i j x => (D2s d i j x : ℂ))
      (by linarith) ?_ (fun i => ?_) (fun i j => ?_)
    · refine hu0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      exact (eLpNorm_ofReal_eq ((((hDs d hd).1.sub continuousOn_const).mono
        subset_closure).aestronglyMeasurable hΩo.measurableSet)).symm
    · refine (hD0 i).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      exact (eLpNorm_ofReal_eq ((((hDs d hd).2.2 i).mono
        subset_closure).aestronglyMeasurable hΩo.measurableSet)).symm
    · refine (hD20 i j).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      exact (eLpNorm_ofReal_eq ((hW0 d hd).2.2.2.1 i j).aestronglyMeasurable).symm
  set s : ℝ → ℝ := fun d => Cg * (ParabolicEmbedding.w21Norm (volume.restrict Ω) r0
      (fun x => ((φ1 d x - ⨍ y in Ω, φ1 d y : ℝ) : ℂ)) 0 (fun i x => (Ds d i x : ℂ))
      (fun i j x => (D2s d i j x : ℂ))).toReal with hsdef
  have hs : Tendsto s atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hWt
    have h2 := (tendsto_const_nhds (x := (Cg : ℝ))).mul h
    rw [ENNReal.toReal_zero, mul_zero] at h2
    exact h2
  have hbound : ∀ d : ℝ, 0 < d → (∀ x ∈ Ω, |φ1 d x - ⨍ y in Ω, φ1 d y| ≤ s d) ∧
      ∀ i, ∀ x ∈ Ω, |Ds d i x| ≤ s d := fun d hd =>
    hCg (fun x => φ1 d x - ⨍ y in Ω, φ1 d y) (Ds d) (D2s d)
      (hasW2pWeakDerivs_sub_const hΩb (hW0 d hd) _)
      (((hDs d hd).1.sub continuousOn_const).mono subset_closure)
      (fun i => ((hDs d hd).2.2 i).mono subset_closure)
  have hs0 : ∀ d : ℝ, 0 < d → 0 ≤ s d := fun d hd =>
    (abs_nonneg _).trans ((hbound d hd).1 _ hne.some_mem)
  have hφle : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, φ1 d x ≤ 1 := fun d hd =>
    le_one_of_sSup hΩb (hDs d hd).1 (hsup d hd)
  have hm1 : ∀ d : ℝ, 0 < d → |(⨍ y in Ω, φ1 d y) - 1| ≤ s d := by
    intro d hd
    have hmle := (setAverage_mem_unit hΩo hΩb hne (fun x hx => (hpos d hd x hx).le)
      (hφle d hd)).2
    have h1 : 1 ≤ (⨍ y in Ω, φ1 d y) + s d := by
      rw [← hsup d hd]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have := (abs_le.1 ((hbound d hd).1 x hx)).2
      linarith
    rw [abs_le]
    constructor <;> linarith [hs0 d hd]
  have hunif : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, |φ1 d x - 1| ≤ 2 * s d := by
    intro d hd
    refine PrincipalEigen.abs_le_on_closure ((hDs d hd).1.sub continuousOn_const)
      fun x hx => ?_
    calc |φ1 d x - 1| = |(φ1 d x - ⨍ y in Ω, φ1 d y) + ((⨍ y in Ω, φ1 d y) - 1)| := by
          congr 1; ring
      _ ≤ |φ1 d x - ⨍ y in Ω, φ1 d y| + |(⨍ y in Ω, φ1 d y) - 1| := abs_add_le _ _
      _ ≤ s d + s d := add_le_add ((hbound d hd).1 x hx) (hm1 d hd)
      _ = 2 * s d := by ring
  have hfd : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, ‖fderiv ℝ (φ1 d) x‖ ≤ N * s d := by
    intro d hd x hx
    have hF := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo (hW0 d hd)
      ((hDs d hd).1.mono subset_closure) (fun i => ((hDs d hd).2.2 i).mono subset_closure) x hx
    rw [hF.fderiv]
    refine (norm_sum_le _ _).trans ?_
    have hp : ∀ i : Fin N, ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i‖ ≤ 1 := fun i =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        rw [one_mul]
        simpa using PiLp.norm_apply_le v i
    calc ∑ i, ‖Ds d i x • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i‖ ≤
          ∑ _i : Fin N, s d := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |Ds d i x| * ‖EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i‖ ≤ s d * 1 :=
                mul_le_mul ((hbound d hd).2 i x hx) (hp i) (norm_nonneg _) (hs0 d hd)
            _ = s d := mul_one _
      _ = N * s d := by simp
  refine ⟨?_, ?_, fun d hd => ?_, ?_⟩
  · -- weak convergence in `W^{2,q}`
    intro q hq hqt Dφ D2φ hW' q' hqq' g hg
    set r : ℝ := max q.toReal (N + 3) with hrdef
    have hr : (N : ℝ) + 3 ≤ r := le_max_right _ _
    have hr1 : 1 < ENNReal.ofReal r := ENNReal.one_lt_ofReal.2 (by linarith)
    have hqr : q ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_toReal hqt.ne]
      exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hWr : ∀ d : ℝ, 0 < d →
        HasW2pWeakDerivs Ω (ENNReal.ofReal r) (φ1 d) (Dφ d) (D2φ d) := by
      intro d hd
      have h1 := (hDs d hd).2.1 _ hr1 ENNReal.ofReal_lt_top
      exact PrincipalEigen.HasW2pWeakDerivs.congr_ae h1 (ae_eq_refl _)
        (fun i => PrincipalEigen.HasW2pWeakDerivs.ae_eq_grad hΩo (hW' d hd) h1
          (ae_eq_refl _) i)
        (fun i j => PrincipalEigen.HasW2pWeakDerivs.ae_eq_hess hΩo (hW' d hd) h1
          (ae_eq_refl _) i j)
    obtain ⟨-, hDr, hD2r⟩ := tendsto_eLpNorm_of_witness hN hΩ hα hc hlim hφ1 hpos hsup hr hWr
    have hq1 : 1 ≤ q := hq.le
    have hq'1 : 1 ≤ q' := by
      have h : q'⁻¹ ≤ 1 := hqq' ▸ le_add_self
      exact ENNReal.inv_le_one.1 h
    refine ⟨?_, fun i => ?_, fun i j => ?_⟩
    · have hF : Tendsto (fun d => eLpNorm (fun x => φ1 d x - 1) q (volume.restrict Ω)) atTop
          (𝓝 0) := by
        set A : ℝ≥0∞ := volume.restrict Ω univ ^ q.toReal⁻¹ with hA
        have hAt : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
        have hup : Tendsto (fun d => A * ENNReal.ofReal (2 * s d)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun d => 2 * s d) atTop (𝓝 0) := by
            simpa using hs.const_mul 2
          have h2 := ENNReal.tendsto_ofReal h1
          rw [ENNReal.ofReal_zero] at h2
          simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hAt)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Eventually.of_forall fun _ => zero_le) ?_
        filter_upwards [eventually_gt_atTop 0] with d hd
        refine eLpNorm_le_of_ae_bound ((((hDs d hd).1.sub continuousOn_const).mono
          subset_closure).aestronglyMeasurable hΩo.measurableSet) ?_
        filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
        rw [Real.norm_eq_abs]
        exact hunif d hd x (subset_closure hx)
      have hFm : ∀ᶠ d in atTop, AEStronglyMeasurable (fun x => φ1 d x - 1)
          (volume.restrict Ω) := by
        filter_upwards [eventually_gt_atTop 0] with d hd
        exact (((hDs d hd).1.sub continuousOn_const).mono subset_closure).aestronglyMeasurable
          hΩo.measurableSet
      have h0 := tendsto_setIntegral_mul_zero hqq' hg hFm hF
      have hgi : Integrable g (volume.restrict Ω) := hg.integrable hq'1
      rw [← tendsto_sub_nhds_zero_iff]
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with d hd
      have hφm : AEStronglyMeasurable (φ1 d) (volume.restrict Ω) :=
        ((hDs d hd).1.mono subset_closure).aestronglyMeasurable hΩo.measurableSet
      have hφg : Integrable (fun x => φ1 d x * g x) (volume.restrict Ω) :=
        hgi.bdd_mul hφm ((ae_restrict_mem hΩo.measurableSet).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_of_pos (hpos d hd x hx)]
          exact hφle d hd x hx)
      rw [← integral_sub hφg hgi]
      congr 1
      funext x
      ring
    · refine tendsto_setIntegral_mul_zero hqq' hg ?_
        (tendsto_eLpNorm_of_le_exponent hΩb hqr hq1 ENNReal.ofReal_lt_top ?_ (hDr i))
      all_goals
        filter_upwards [eventually_gt_atTop 0] with d hd
        exact ((hW' d hd).2.2.1 i).aestronglyMeasurable
    · refine tendsto_setIntegral_mul_zero hqq' hg ?_
        (tendsto_eLpNorm_of_le_exponent hΩb hqr hq1 ENNReal.ofReal_lt_top ?_ (hD2r i j))
      all_goals
        filter_upwards [eventually_gt_atTop 0] with d hd
        exact ((hW' d hd).2.2.2.1 i j).aestronglyMeasurable
  · -- uniform convergence on `Ω̄`
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hs.eventually (Iio_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with
      d hsd hd x hx
    simp only [Real.dist_eq]
    rw [abs_sub_comm]
    linarith [hunif d hd x hx]
  · exact (PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩo (hW0 d hd)
      ((hDs d hd).1.mono subset_closure) fun i => ((hDs d hd).2.2 i).mono subset_closure).1
  · -- uniform convergence of the derivatives in `Ω`
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    filter_upwards [hs.eventually (Iio_mem_nhds (div_pos hε hN1)), eventually_gt_atTop 0] with
      d hsd hd x hx
    simp only [dist_zero_left]
    calc ‖fderiv ℝ (φ1 d) x‖ ≤ N * s d := hfd d hd x hx
      _ ≤ (N + 1) * s d := by nlinarith [hs0 d hd]
      _ < (N + 1) * (ε / (N + 1)) := by gcongr
      _ = ε := by field_simp

/-- **Lam–Lou, Proposition 1.3.19, last assertion, `N = 0`**: `Ω` is the one-point space and
the normalization `sup_Ω φ_1 = 1` gives `φ_1 = 1`. -/
theorem third_conjunct_dim_zero {Ω : Set (EuclideanSpace ℝ (Fin 0))} (hne : Ω.Nonempty)
    {φ1 : ℝ → EuclideanSpace ℝ (Fin 0) → ℝ} (hsup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ →
        ∀ (Dφ : ℝ → Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ)
          (D2φ : ℝ → Fin 0 → Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ),
          (∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω q (φ1 d) (Dφ d) (D2φ d)) →
          ∀ q' : ℝ≥0∞, q⁻¹ + q'⁻¹ = 1 → ∀ g : EuclideanSpace ℝ (Fin 0) → ℝ,
            MemLp g q' (volume.restrict Ω) →
            Tendsto (fun d => ∫ x in Ω, φ1 d x * g x) atTop (𝓝 (∫ x in Ω, g x)) ∧
              (∀ i, Tendsto (fun d => ∫ x in Ω, Dφ d i x * g x) atTop (𝓝 0)) ∧
              ∀ i j, Tendsto (fun d => ∫ x in Ω, D2φ d i j x * g x) atTop (𝓝 0)) ∧
      TendstoUniformlyOn φ1 (fun _ => 1) atTop (closure Ω) ∧
      (∀ d : ℝ, 0 < d → ContDiffOn ℝ 1 (φ1 d) Ω) ∧
      TendstoUniformlyOn (fun d => fderiv ℝ (φ1 d)) (fun _ => 0) atTop Ω := by
  have hΩ : Ω = univ := PrincipalEigen.eq_univ_dim_zero hne
  have hconst : ∀ d x, φ1 d x = φ1 d 0 := fun d x => by
    rw [PrincipalEigen.eq_zero_dim_zero x]
  have hone : ∀ d : ℝ, 0 < d → ∀ x, φ1 d x = 1 := by
    intro d hd x
    have him : φ1 d '' Ω = {φ1 d 0} := by
      ext y
      constructor
      · rintro ⟨z, -, rfl⟩
        exact hconst d z
      · rintro rfl
        exact ⟨0, hΩ ▸ mem_univ _, rfl⟩
    have h := hsup d hd
    rw [him, csSup_singleton] at h
    rw [hconst d x, h]
  have hfd : ∀ d (x : EuclideanSpace ℝ (Fin 0)), fderiv ℝ (φ1 d) x = 0 := fun d x =>
    ContinuousLinearMap.ext fun v => by
      rw [PrincipalEigen.eq_zero_dim_zero v, map_zero, zero_apply]
  refine ⟨fun q _ _ Dφ D2φ _ q' _ g _ => ⟨?_, fun i => i.elim0, fun i => i.elim0⟩, ?_,
    fun d _ => ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with d hd
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hone d hd x, one_mul]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop 0] with d hd x _
    simp only [hone d hd x, dist_self]
    exact hε
  · have h : φ1 d = fun _ => φ1 d 0 := funext (hconst d)
    rw [h]
    exact contDiffOn_const
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [eventually_gt_atTop 0] with d _ x _
    simp only [hfd d x, dist_self]
    exact hε

/-- **Lam–Lou, Proposition 1.3.19, last assertion** ("as `d → ∞`, `φ_1 → 1` weakly in
`W^{2,p}(Ω)` and strongly in `C^1(Ω̄)`"), conditional on the convergence of `μ_1(d)` as
`d → ∞` (which is (1.51), `ParamDependence.tendsto_atTop_1_51`). -/
theorem third_conjunct {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) {c : E → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → E → ℝ} {L : ℝ} (hlim : Tendsto μ1 atTop (𝓝 L))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hpos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hsup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1) :
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ →
        ∀ (Dφ : ℝ → Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
          (D2φ : ℝ → Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
          (∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω q (φ1 d) (Dφ d) (D2φ d)) →
          ∀ q' : ℝ≥0∞, q⁻¹ + q'⁻¹ = 1 → ∀ g : EuclideanSpace ℝ (Fin N) → ℝ,
            MemLp g q' (volume.restrict Ω) →
            Tendsto (fun d => ∫ x in Ω, φ1 d x * g x) atTop (𝓝 (∫ x in Ω, g x)) ∧
              (∀ i, Tendsto (fun d => ∫ x in Ω, Dφ d i x * g x) atTop (𝓝 0)) ∧
              ∀ i j, Tendsto (fun d => ∫ x in Ω, D2φ d i j x * g x) atTop (𝓝 0)) ∧
      TendstoUniformlyOn φ1 (fun _ => 1) atTop (closure Ω) ∧
      (∀ d : ℝ, 0 < d → ContDiffOn ℝ 1 (φ1 d) Ω) ∧
      TendstoUniformlyOn (fun d => fderiv ℝ (φ1 d)) (fun _ => 0) atTop Ω := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact third_conjunct_dim_zero (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty hsup
  · exact third_conjunct_of_pos hN hΩ hα hc hlim hφ1 hpos hsup

end ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

end
