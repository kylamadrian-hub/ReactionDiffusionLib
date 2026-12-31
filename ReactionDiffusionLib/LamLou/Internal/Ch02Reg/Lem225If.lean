/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.TimeConst
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.LogAvg

/-!
# Lam–Lou, Lemma 2.2.5, equality case: the "if" direction (internal)

Lam–Lou, proof of Lemma 2.2.5 (p. 39): if `c(x, t) − ĉ(x) = b(t)` does not depend on `x`, then
`φ(x, t) = e^{∫_0^t b} ψ₁(x)` (`ψ₁` the principal eigenfunction of (2.11)) is a positive
periodic eigenfunction of (2.4) for the eigenvalue `μ₁` (`∫_0^1 b = 0`), so `λ₁ = μ₁` by
Theorem 2.1.1, item 4 (`lem_2_2_5_if`).

The strong regularity of `g(t) ψ(x)` for `g ∈ C¹` (`isW21pSobolev_timeMul_const`) is obtained
by slicing in time (`hasWeakLineDerivOn_prod_space_mul`, the spatial weak derivatives) and from
the classical time derivative; no smoothness of `g` beyond `C¹` is needed.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal Distributions

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- A real weak line derivative on `Ω` gives the weak line derivative of `m(t) f(x)` on
`Ω × (0, 1)` in the direction `(e, 0)`, for continuous `m`. -/
theorem hasWeakLineDerivOn_prod_space_mul {Ω : Set E} (hΩ : IsOpen Ω) {f g : E → ℝ} {e : E}
    {m : ℝ → ℝ} (hm : Continuous m) (h : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ f g e)
    (hf : IntegrableOn f Ω) (hg : IntegrableOn g Ω) :
    HasWeakLineDerivOn volume ⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩
      (fun X : E × ℝ => ((m X.2 * f X.1 : ℝ) : ℂ)) (fun X => ((m X.2 * g X.1 : ℝ) : ℂ))
      (e, 0) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hm.continuousOn
  have hint : ∀ {k : E → ℝ}, IntegrableOn k Ω →
      IntegrableOn (fun X : E × ℝ => m X.2 * k X.1) (Ω ×ˢ Ioo (0 : ℝ) 1) := fun {k} hk =>
    Integrable.bdd_mul (c := M) (PrincipalEigen.integrableOn_comp_fst hk)
      (hm.comp continuous_snd).aestronglyMeasurable
      (ae_restrict_of_forall_mem (hΩ.measurableSet.prod measurableSet_Ioo) fun X hX =>
        hM X.2 (Ioo_subset_Icc_self hX.2))
  have hfl := (hint hf).locallyIntegrableOn
  have hgl := (hint hg).locallyIntegrableOn
  obtain ⟨-, -, -, hweak⟩ := hasWeakLineDerivOn_iff_testFunction.1 h
  refine hasWeakLineDerivOn_iff_testFunction.2 ⟨inferInstance,
    (hint hf).ofReal.locallyIntegrableOn, (hint hg).ofReal.locallyIntegrableOn, fun φ => ?_⟩
  simp only [Complex.real_smul, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal, ← Complex.ofReal_neg]
  congr 1
  set ψ : 𝓓(⟨Ω ×ˢ Ioo (0 : ℝ) 1, hΩ.prod isOpen_Ioo⟩, ℝ) :=
    TestFunction.lineDerivCLM ℝ (e, 0) φ with hψ
  have hψx : ∀ X, ψ X = lineDeriv ℝ (φ : E × ℝ → ℝ) X (e, 0) := fun X =>
    TestFunction.lineDerivCLM_apply_of_le (by simp)
  have hi1 : Integrable (fun X : E × ℝ =>
      lineDeriv ℝ (φ : E × ℝ → ℝ) X (e, 0) * (m X.2 * f X.1)) :=
    (ψ.integrable_smul hfl).congr (Eventually.of_forall fun X => by simp [hψx, smul_eq_mul])
  have hi2 : Integrable (fun X : E × ℝ => φ X * (m X.2 * g X.1)) :=
    (φ.integrable_smul hgl).congr (Eventually.of_forall fun X => by simp [smul_eq_mul])
  rw [Measure.volume_eq_prod] at hi1 hi2 ⊢
  rw [integral_prod_symm _ hi1, integral_prod_symm _ hi2, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have := hweak (PrincipalEigen.sliceTest hΩ φ t)
  simp only [smul_eq_mul] at this
  calc ∫ x, lineDeriv ℝ (φ : E × ℝ → ℝ) (x, t) (e, 0) * (m t * f x)
      = m t * ∫ x, lineDeriv ℝ (PrincipalEigen.sliceTest hΩ φ t : E → ℝ) x e * f x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [PrincipalEigen.lineDeriv_prod_space hΩ φ e x t]
        ring
    _ = m t * -∫ x, φ (x, t) * g x := by rw [this]; rfl
    _ = -∫ x, φ (x, t) * (m t * g x) := by
        rw [mul_neg, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        ring

/-- A bounded continuous time factor preserves `L^p` on `Q ⊆ ℝᴺ × [0, 1]`. -/
theorem memLp_timeMul {p : ℝ≥0∞} {Q : Set (E × ℝ)} (hQ : Q ⊆ univ ×ˢ Icc 0 1) {m : ℝ → ℝ}
    (hm : Continuous m) {F : E × ℝ → ℝ}
    (hF : MemLp (fun X => (F X : ℂ)) p (volume.restrict Q)) :
    MemLp (fun X => ((m X.2 * F X : ℝ) : ℂ)) p (volume.restrict Q) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hm.continuousOn
  refine hF.of_le_mul (c := M) ?_ ?_
  · have hψm : AEStronglyMeasurable (fun X : E × ℝ => ((m X.2 : ℝ) : ℂ)) (volume.restrict Q) :=
      (Complex.continuous_ofReal.comp (hm.comp continuous_snd)).aestronglyMeasurable
    refine (hψm.mul hF.aestronglyMeasurable).congr (Eventually.of_forall fun X => ?_)
    simp
  · refine ae_restrict_of_ae_restrict_of_subset hQ ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with X hX
    rw [Complex.ofReal_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hM _ hX.2) (norm_nonneg _)

/-- **`g(t) u(x)` is in `W^{2,1}_p(Ω × (0, 1])`** for `u ∈ W^{2,p}(Ω)` continuous on `Ω̄` and
`g ∈ C¹`, with derivatives `g' u`, `g Dᵢu`, `g Dᵢⱼu`. -/
theorem isW21pSobolev_timeMul_const {Ω : Set E} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} {Du : Fin N → E → ℝ} {D2u : Fin N → Fin N → E → ℝ}
    (h : GilbargTrudinger.HasW2pWeakDerivs Ω (ENNReal.ofReal p) u Du D2u)
    (hu : ContinuousOn u (closure Ω)) {g g' : ℝ → ℝ} (hgd : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') :
    IsW21pSobolev p (Ω ×ˢ Ioc (0 : ℝ) 1) (fun X => ((g X.2 * u X.1 : ℝ) : ℂ))
      (fun X => ((g' X.2 * u X.1 : ℝ) : ℂ)) (fun i X => ((g X.2 * Du i X.1 : ℝ) : ℂ))
      (fun i j X => ((g X.2 * D2u i j X.1 : ℝ) : ℂ)) := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have h' := h
  obtain ⟨-, hu', hDu, hD2u, -, -⟩ := h'
  have hQ : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 :=
    fun X hX => ⟨mem_univ _, Ioc_subset_Icc_self hX.2⟩
  have hO : (⟨interior (Ω ×ˢ Ioc (0 : ℝ) 1), isOpen_interior⟩ : Opens (E × ℝ)) =
      ⟨Ω ×ˢ Ioo 0 1, hΩ.prod isOpen_Ioo⟩ := Opens.ext (PrincipalEigen.interior_prod_Ioc hΩ)
  have hm : ∀ {k : E → ℝ}, MemLp k (ENNReal.ofReal p) (volume.restrict Ω) → ∀ {m : ℝ → ℝ},
      Continuous m → MemLp (fun X : E × ℝ => ((m X.2 * k X.1 : ℝ) : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) := fun {k} hk {m} hmc =>
    memLp_timeMul hQ hmc (F := fun X => k X.1) (PrincipalEigen.memLp_comp_fst hk.ofReal)
  unfold IsW21pSobolev
  rw [hO]
  refine ⟨hm hu' hgc, fun i => hm (hDu i) hgc, fun i j => hm (hD2u i j) hgc, hm hu' hg',
    fun i => ?_, fun i j => ?_, ?_⟩
  · exact hasWeakLineDerivOn_prod_space_mul hΩ hgc
      (GilbargTrudinger.hasWeakLineDerivOn_Du (Ω := ⟨Ω, hΩ⟩) h i) (hu'.integrable hp1)
      ((hDu i).integrable hp1)
  · exact hasWeakLineDerivOn_prod_space_mul hΩ hgc
      (GilbargTrudinger.hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩ⟩) h i j)
      ((hDu i).integrable hp1) ((hD2u i j).integrable hp1)
  · have hloc : ∀ {m : ℝ → ℝ}, Continuous m → LocallyIntegrableOn
        (fun X : E × ℝ => ((m X.2 * u X.1 : ℝ) : ℂ)) (Ω ×ˢ Ioo (0 : ℝ) 1) volume :=
      fun {m} hmc => (Complex.continuous_ofReal.comp_continuousOn
        ((hmc.comp continuous_snd).continuousOn.mul (hu.comp continuousOn_fst
          fun X (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) => subset_closure hX.1))).locallyIntegrableOn
        (hΩ.measurableSet.prod measurableSet_Ioo)
    refine hasWeakLineDerivOn_of_hasLineDerivAt (hloc hgc) (hloc hg') fun X _ => ?_
    unfold HasLineDerivAt
    have h1 := ((HasDerivAt.comp_const_add X.2 0
      (by simpa using hgd X.2 : HasDerivAt g (g' X.2) (X.2 + 0))).mul_const (u X.1)).ofReal_comp
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [add_comm]

/-- **`g(t) ψ(x)` is a periodic strong solution.** If `ψ` is a strong solution of
`−dΔψ − c' ψ = μ ψ`, `n · ∇ψ = 0`, `g' = b g` with `b` continuous, `g(0) = g(1)`, and
`c(x, t) = c'(x) + b(t)` in `Ω × (0, 1]`, then `g(t) ψ(x)` is a periodic strong solution of
`φ_t − dΔφ − cφ = μφ`, `n · ∇φ = 0` with `T = 1`. -/
theorem isPeriodicParabolicStrongSolution_timeMul {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {d μ : ℝ} {c' : E → ℝ} {c : E × ℝ → ℝ} {b g : ℝ → ℝ}
    (hgd : ∀ t, HasDerivAt g (b t * g t) t) (hb : Continuous b)
    (hcc : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1, c X = c' X.1 + b X.2) (hper : g 0 = g 1) {ψ : E → ℝ}
    (hψ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun x => -inwardUnitNormal Ω x) 0 ψ (fun x => μ * ψ x)) :
    IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 (fun X => g X.2 * ψ X.1)
      (fun X => μ * (g X.2 * ψ X.1)) := by
  obtain ⟨hψc, Du, D2u, hW, hDc, hL, hB⟩ := hψ
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t => (hgd t).continuousAt
  set G : E × ℝ → E →L[ℝ] ℝ := fun X =>
    g X.2 • ∑ i, Du i X.1 • EuclideanSpace.proj (𝕜 := ℝ) i with hG
  have hGapply : ∀ X v, G X v = g X.2 * ∑ i, Du i X.1 * v i := fun X v => by
    simp [hG, smul_eq_mul]
  have hGc : ContinuousOn G (closure Ω ×ˢ Icc 0 1) := by
    refine (hgc.comp continuous_snd).continuousOn.smul (continuousOn_finsetSum _ fun i _ => ?_)
    exact ((hDc i).comp continuousOn_fst
      fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.1).smul continuousOn_const
  have hφc : ContinuousOn (fun X : E × ℝ => g X.2 * ψ X.1) (closure Ω ×ˢ Icc 0 1) :=
    (hgc.comp continuous_snd).continuousOn.mul
      (hψc.comp continuousOn_fst fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.1)
  have hW2 := hW 2 (by norm_num) (by simp)
  have hGd : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => g X.2 * ψ y) (G X) X.1 :=
    fun X hX => (Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩ hW2 (hψc.mono subset_closure)
      (fun i => (hDc i).mono subset_closure) X.1 hX.1).const_mul (g X.2)
  have hGB : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      G X (-inwardUnitNormal Ω X.1) + (0 : E × ℝ → ℝ) X * (g X.2 * ψ X.1) = 0 := by
    intro X hX
    have h := hB X.1 hX.1
    rw [hGapply]
    simp only [Pi.zero_apply, zero_mul, add_zero] at h ⊢
    have h' : ∑ i, Du i X.1 * (-inwardUnitNormal Ω X.1) i = 0 := by
      rw [← h]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h', mul_zero]
  refine ⟨fun q hq => ?_, ⟨hφc, G, hGc, hGd, fun X hX => (hGB X hX).le⟩,
    ⟨hφc, G, hGc, hGd, fun X hX => (hGB X hX).ge⟩, fun x _ => by simp only [hper]⟩
  have hq' : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hWq := hW (ENNReal.ofReal q) (by simpa using hq) (lt_top_iff_ne_top.2 hq')
  refine ⟨fun X => (b X.2 * g X.2) * ψ X.1, fun i X => g X.2 * Du i X.1,
    fun i j X => g X.2 * D2u i j X.1,
    isW21pSobolev_timeMul_const hΩ hΩb hq.le hWq hψc hgd (hb.mul hgc), ?_⟩
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      -GilbargTrudinger.strongOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c' ψ Du D2u
        X.1 = μ * ψ X.1 :=
    (PrincipalEigen.measurePreserving_fst_restrict (Ω := Ω)
      (I := Ioc (0 : ℝ) 1)).quasiMeasurePreserving.ae hL
  have hmem : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)), X ∈ Ω ×ˢ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioc)
  have e1 : ∀ k : Fin N → Fin N → ℝ,
      ∑ i, ∑ j, (d • (1 : Matrix (Fin N) (Fin N) ℝ)) i j * k i j = d * ∑ i, k i i := fun k => by
    simp [Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum]
  filter_upwards [hae, hmem] with X hX hXm
  simp only [GilbargTrudinger.strongOp] at hX
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    sub_zero] at hX ⊢
  rw [e1] at hX
  rw [e1 fun i j => g X.2 * D2u i j X.1, hcc X hXm, ← Finset.mul_sum]
  linear_combination (g X.2) * hX

/-- **Lemma 2.2.5, "if" direction of the equality case.** -/
theorem lem_2_2_5_if {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ univ)) {d : ℝ}
    {lam1 mu1 : ℝ}
    (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam1)
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1)
    (hind : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
      c (x, t) - (∫ s in (0 : ℝ)..1, c (x, s)) = c (y, t) - ∫ s in (0 : ℝ)..1, c (y, s)) :
    lam1 = mu1 := by
  obtain ⟨K, hK⟩ := hc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  set ĉ : E → ℝ := fun x => ∫ s in (0 : ℝ)..1, c (x, s) with hĉ
  set b : ℝ → ℝ := fun t => c (x₀, t) - ĉ x₀ with hbdef
  have hbc : Continuous b :=
    (Ch02Qual.continuous_slice hα hK (subset_closure hx₀)).sub continuous_const
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, b s with hI
  have hId : ∀ t, HasDerivAt I (b t) t := fun t =>
    (hbc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hI0 : I 0 = 0 := by simp [hI]
  have hI1 : I 1 = 0 := by
    simp only [hI, hbdef]
    rw [intervalIntegral.integral_sub
      ((Ch02Qual.continuous_slice hα hK (subset_closure hx₀)).intervalIntegrable 0 1)
      intervalIntegrable_const]
    simp [hĉ]
  set g : ℝ → ℝ := fun t => Real.exp (I t) with hg
  have hgd : ∀ t, HasDerivAt g (b t * g t) t := fun t =>
    (hId t).exp.congr_deriv (by simp only [hg]; ring)
  have hper : g 0 = g 1 := by simp only [hg, hI0, hI1]
  have hcc : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 1, c X = ĉ X.1 + b X.2 := fun X hX => by
    have := hind X.1 hX.1 x₀ hx₀ X.2
    simp only [hbdef, hĉ]
    linarith
  obtain ⟨ψ, hψ, hψpos, -⟩ := hmu1
  have hφ := isPeriodicParabolicStrongSolution_timeMul hΩ.isOpen hΩ.isBounded hgd hbc hcc hper
    hψ
  obtain ⟨-, -, -, -, -, -, h4⟩ := hlam1
  exact (h4 mu1 _ hφ (fun X hX => (mul_pos (Real.exp_pos _)
    (hψpos X.1 hX.1)).le) ⟨(x₀, 1), ⟨hx₀, one_pos, le_rfl⟩,
      (mul_pos (Real.exp_pos _) (hψpos x₀ (subset_closure hx₀))).ne'⟩).symm

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
