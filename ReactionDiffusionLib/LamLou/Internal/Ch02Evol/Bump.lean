/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Compactly supported smooth functions are liftable (internal)

For `φ ∈ C²(ℝ^N)` with compact support in `Ω`, the time-independent function `v(t, x) = φ(x)` is
a lift (`IsLift`; its boundary expression vanishes near `∂Ω`), so `φ|_{Ω̄} ∈ liftSet`
(`mem_liftSet_of_compactSupport`). In particular the space `X = closure (liftSet …)` contains
nonzero nonnegative functions.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The derivative along `Function.update` of a function on `EuclideanSpace`. -/
theorem hasDerivAt_comp_update {f : EuclideanSpace ℝ (Fin N) → ℂ}
    {f' : EuclideanSpace ℝ (Fin N) →L[ℝ] ℂ} {x : Fin N → ℝ}
    (hf : HasFDerivAt f f' (WithLp.toLp 2 x)) (i : Fin N) :
    HasDerivAt (fun s : ℝ => f (WithLp.toLp 2 (Function.update x i s)))
      (f' (EuclideanSpace.single i 1)) (x i) := by
  set L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N => ℝ)).symm with hL
  have h1 : HasDerivAt (fun s : ℝ => L (Function.update x i s)) (L (Pi.single i 1)) (x i) :=
    L.hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
  have hx : L (Function.update x i (x i)) = WithLp.toLp 2 x := by
    simp [hL]
  rw [← hx] at hf
  have h2 := hf.comp_hasDerivAt (x i) h1
  have hs : L (Pi.single i 1) = EuclideanSpace.single i 1 := by
    simp [hL, EuclideanSpace.single]
  rw [hs] at h2
  exact h2

/-- A continuous function with compact support is in `IsBddContExtendsToClosure` on any set,
after composition with `z ↦ toLp z.2`. -/
theorem isBddContExtendsToClosure_of_compactSupport {Q : Set (ℝ × (Fin N → ℝ))}
    {f : EuclideanSpace ℝ (Fin N) → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) :
    IsBddContExtendsToClosure Q (fun z => f (WithLp.toLp 2 z.2)) := by
  have hc : Continuous fun z : ℝ × (Fin N → ℝ) => f (WithLp.toLp 2 z.2) :=
    hf.comp ((PiLp.continuous_toLp 2 _).comp continuous_snd)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  exact ⟨⟨C, fun z _ => hC _⟩, hc.continuousOn, _, hc.continuousOn, fun _ _ => rfl⟩

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **`C²` functions with compact support in `Ω` are liftable.** -/
theorem mem_liftSet_of_compactSupport
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : ContDiff ℝ 2 φ) (hs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Ω) :
    (⟨fun x : closure Ω => φ x, hφ.continuous.comp continuous_subtype_val⟩ :
      C(closure Ω, ℝ)) ∈ liftSet Ω β γ q T := by
  set e : Fin N → EuclideanSpace ℝ (Fin N) := fun i => EuclideanSpace.single i 1 with he
  set g : Fin N → EuclideanSpace ℝ (Fin N) → ℝ := fun i y => fderiv ℝ φ y (e i) with hg
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (m := 1) (by norm_num)
  have hg1 : ∀ i, ContDiff ℝ 1 (g i) := fun i => hφ1.clm_apply contDiff_const
  have hgs : ∀ i, HasCompactSupport (g i) := fun i => hs.fderiv_apply ℝ (e i)
  have hg2c : ∀ i j, Continuous fun y => fderiv ℝ (g i) y (e j) := fun i j =>
    ((hg1 i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hg2s : ∀ i j, HasCompactSupport fun y => fderiv ℝ (g i) y (e j) := fun i j =>
    (hgs i).fderiv_apply ℝ (e j)
  set F : EuclideanSpace ℝ (Fin N) → ℂ := fun y => (φ y : ℂ) with hF
  set D : Fin N → EuclideanSpace ℝ (Fin N) → ℂ := fun i y => (g i y : ℂ) with hD
  set D2 : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℂ :=
    fun i j y => (fderiv ℝ (g i) y (e j) : ℂ) with hD2
  have hFd : ∀ y, HasFDerivAt F (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y := fun y =>
    Complex.ofRealCLM.hasFDerivAt.comp y ((hφ.differentiable (by norm_num)) y).hasFDerivAt
  have hDd : ∀ i y, HasFDerivAt (D i) (Complex.ofRealCLM.comp (fderiv ℝ (g i) y)) y :=
    fun i y => Complex.ofRealCLM.hasFDerivAt.comp y
      (((hg1 i).differentiable (by norm_num)) y).hasFDerivAt
  have hFc : Continuous F := Complex.continuous_ofReal.comp hφ.continuous
  have hDc : ∀ i, Continuous (D i) := fun i =>
    Complex.continuous_ofReal.comp (hg1 i).continuous
  have hD2c : ∀ i j, Continuous (D2 i j) := fun i j =>
    Complex.continuous_ofReal.comp (hg2c i j)
  have hFs : HasCompactSupport F := hs.comp_left Complex.ofReal_zero
  have hDs : ∀ i, HasCompactSupport (D i) := fun i => (hgs i).comp_left Complex.ofReal_zero
  have hD2s : ∀ i j, HasCompactSupport (D2 i j) := fun i j =>
    (hg2s i j).comp_left Complex.ofReal_zero
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  have hQm : MeasurableSet Q := measurableSet_cyl S.hΩ T
  have hQfin : volume Q ≠ ∞ := by
    have h1 : volume (toTimeFirst ⁻¹' Q) = volume Q :=
      measurePreserving_toTimeFirst.measure_preimage hQm.nullMeasurableSet
    rw [← h1, preimage_toTimeFirst_cyl, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top S.hΩb.measure_lt_top.ne (by simp)
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQfin
  have hML : ∀ {f : EuclideanSpace ℝ (Fin N) → ℂ}, Continuous f → HasCompactSupport f →
      MemLp (fun z : ℝ × (Fin N → ℝ) => f (WithLp.toLp 2 z.2)) (ENNReal.ofReal q)
        (volume.restrict Q) := fun hf hfs => by
    obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf
    exact MemLp.of_bound ((hf.comp ((PiLp.continuous_toLp 2 _).comp
      continuous_snd)).aestronglyMeasurable) C (ae_of_all _ fun z => hC _)
  have hW : IsC12BarWitness Q (fun z => F (WithLp.toLp 2 z.2)) (fun _ => 0)
      (fun i z => D i (WithLp.toLp 2 z.2)) (fun i j z => D2 i j (WithLp.toLp 2 z.2)) := by
    refine ⟨fun z _ => by simpa using hasDerivAt_const z.1 (F (WithLp.toLp 2 z.2)),
      fun i z _ => ?_, fun i j z _ => ?_,
      isBddContExtendsToClosure_of_compactSupport hFc hFs, ?_,
      fun i => isBddContExtendsToClosure_of_compactSupport (hDc i) (hDs i),
      fun i j => isBddContExtendsToClosure_of_compactSupport (hD2c i j) (hD2s i j)⟩
    · have h := hasDerivAt_comp_update (hFd (WithLp.toLp 2 z.2)) i
      simpa [hD, hg, he] using h
    · have h := hasDerivAt_comp_update (hDd i (WithLp.toLp 2 z.2)) j
      simpa [hD2, he] using h
    · exact ⟨⟨0, fun _ _ => by simp⟩, continuousOn_const, _, continuousOn_const,
        fun _ _ => rfl⟩
  have hsob : IsW12pSobolev (ENNReal.ofReal q) Q (fun z => F (WithLp.toLp 2 z.2)) (fun _ => 0)
      (fun i z => D i (WithLp.toLp 2 z.2)) (fun i j z => D2 i j (WithLp.toLp 2 z.2)) :=
    ⟨hML hFc hFs, MemLp.zero', fun i => hML (hDc i) (hDs i),
      fun i j => hML (hD2c i j) (hD2s i j), fun _ => _, fun _ => _, fun _ => _, fun _ => _,
      fun _ => hW, fun _ => ⟨hML hFc hFs, MemLp.zero', fun i => hML (hDc i) (hDs i),
        fun i j => hML (hD2c i j) (hD2s i j)⟩, by simp, by simp, fun i => by simp,
      fun i j => by simp⟩
  -- vanishing near the boundary
  have hfr : ∀ x ∈ frontier Ω, x ∉ tsupport φ := fun x hx h =>
    (S.hΩ.frontier_eq ▸ hx : x ∈ closure Ω \ Ω).2 (hsupp h)
  refine mem_liftSet.2 ⟨_, _, _, _, fun X => F X.1, ⟨hsob,
    (hFc.comp continuous_fst).continuousOn, ae_of_all _ fun X => ?_,
    fun X => ∑ i, ((p X i : ℝ) : ℂ) * D i X.1 + (p0 X : ℂ) * F X.1, ?_, fun X hX => ?_,
    ?_⟩, fun x => rfl⟩
  · simp [toTimeFirst]
  · refine ContinuousOn.add (continuousOn_finsetSum _ fun i _ => ContinuousOn.mul ?_
      ((hDc i).comp continuous_fst).continuousOn) ?_
    · exact (Complex.continuous_ofReal.comp_continuousOn ((EuclideanSpace.proj i :
        EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.comp_continuousOn S.hpc)).mono
        (prod_mono subset_rfl Ioo_subset_Icc_self)
    · exact ((Complex.continuous_ofReal.comp_continuousOn S.hp0c).mono
        (prod_mono subset_rfl Ioo_subset_Icc_self)).mul (hFc.comp continuous_fst).continuousOn
  · have h1 : φ X.1 = 0 := image_eq_zero_of_notMem_tsupport (hfr X.1 hX.1)
    have h2 : fderiv ℝ φ X.1 = 0 := fderiv_of_notMem_tsupport ℝ (hfr X.1 hX.1)
    simp [hF, hD, hg, h1, h2]
  · filter_upwards [ae_restrict_mem (S.hΩ.measurableSet.prod measurableSet_Ioo)] with X hX
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    simp only [Function.comp_apply, toTimeFirst, WithLp.toLp_ofLp]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [show ((X.2, WithLp.ofLp X.1) : ℝ × (Fin N → ℝ)) = toTimeFirst X from rfl,
        S.hβ X hXc i]
    · rw [show ((X.2, WithLp.ofLp X.1) : ℝ × (Fin N → ℝ)) = toTimeFirst X from rfl,
        S.hγ X hXc]

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
