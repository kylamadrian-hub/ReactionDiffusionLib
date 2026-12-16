/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Estimate

/-!
# The half-space lift of smooth data lies in `W^{1,2}_p`

For a smooth lift kernel `ψ`, `λ ≥ 1` and `g` of class `C²` with compact support, the lift
`w = x_k χ(√λ x_k) P_ψ g` and the functions `liftW k ψ λ (∂_t g)`, `liftWx`, `liftWxx` are
continuous on `ℝ^{d+1}` and vanish outside a ball (`continuous_lift`, `exists_lift_eq_zero_of_far`
and the analogues). On `Q = {t > T, x_k > 0}` they are the classical derivatives of `w`, so the
constant sequence `w` is a defining sequence and (`isW12pSobolev_liftW`)
`w ∈ W^{1,2}_p(Q)` with `∂_t w = liftW k ψ λ (∂_t g)`, `D_i w = liftWx`, `D_j D_i w = liftWxx`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Definition 2.2.1).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- A common radius outside which all kernels of the family vanish. -/
theorem exists_liftKernels_radius {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) :
    ∃ R : ℝ, ∀ φ ∈ liftKernels ψ, ∀ q, R < ‖q‖ → φ q = 0 := by
  have hc : IsCompact (⋃ φ ∈ liftKernels ψ, tsupport φ) :=
    (finite_liftKernels ψ).isCompact_biUnion fun φ hφ =>
      (isLiftKernel_of_mem_liftKernels hψ hψk hφ).hasCompactSupport
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall 0
  refine ⟨R, fun φ hφ q hq => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR (mem_biUnion hφ h)
  rw [mem_closedBall, dist_zero_right] at this
  linarith

/-- A radius outside which `g` and its first derivatives vanish. -/
theorem exists_radius_of_hasCompactSupport {g : ℝ × (Fin d → ℝ) → ℂ} (hgc : HasCompactSupport g) :
    ∃ R : ℝ, ∀ z, R < ‖z‖ → g z = 0 ∧ dTc g z = 0 ∧ ∀ l, dXc g l z = 0 := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine ⟨R, fun z hz => ?_⟩
  have hz' : z ∉ tsupport g := fun h => by
    have := hR h
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hf : fderiv ℝ g z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz'
  exact ⟨image_eq_zero_of_notMem_tsupport hz', by simp [dTc, hf], fun l => by simp [dXc, hf]⟩

section Multipliers

variable {lam : ℝ} (hlam : 1 ≤ lam) (k : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : 1 < |z.2 k|)
include hlam hz

theorem one_lt_abs_sqrt_mul : 1 < |Real.sqrt lam * z.2 k| := by
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have := Real.one_le_sqrt.2 hlam
  nlinarith [abs_nonneg (z.2 k)]

theorem liftCut_sqrt_mul_eq_zero : liftCut (Real.sqrt lam * z.2 k) = 0 :=
  liftCut_of_one_le_abs (one_lt_abs_sqrt_mul hlam k hz).le

theorem liftMult_eq_zero_of_one_lt : liftMult k lam z = 0 := by
  rw [liftMult, liftCut_sqrt_mul_eq_zero hlam k hz, mul_zero]

theorem liftMult1_eq_zero_of_one_lt : liftMult1 k lam z = 0 := by
  rw [liftMult1, liftCut_sqrt_mul_eq_zero hlam k hz,
    liftCut1_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hz)]
  ring

theorem liftMult2_eq_zero_of_one_lt : liftMult2 k lam z = 0 := by
  rw [liftMult2, liftCut1_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hz),
    liftCut2_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hz)]
  ring

end Multipliers

section Smooth

variable {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  (hψk : IsLiftKernel k ψ) {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ}
  (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
include hψ hψk hlam hg hgc

omit hg in
/-- All four lift functions vanish outside a ball. -/
theorem exists_lift_eq_zero_of_far : ∃ R : ℝ, ∀ z, R < ‖z‖ →
    liftW k ψ lam g z = 0 ∧ liftW k ψ lam (dTc g) z = 0 ∧ (∀ j, liftWx k ψ lam g j z = 0) ∧
      ∀ j i, liftWxx k ψ lam g j i z = 0 := by
  obtain ⟨Rk, hRk⟩ := exists_liftKernels_radius hψ hψk
  obtain ⟨Rg, hRg⟩ := exists_radius_of_hasCompactSupport hgc
  refine ⟨Rg + Rk, fun z hz => ?_⟩
  by_cases hk : 1 < |z.2 k|
  · have h0 := liftMult_eq_zero_of_one_lt hlam k hk
    have h1 := liftMult1_eq_zero_of_one_lt hlam k hk
    have h2 := liftMult2_eq_zero_of_one_lt hlam k hk
    have hc := liftCut_sqrt_mul_eq_zero hlam k hk
    refine ⟨by simp [liftW, h0], by simp [liftW, h0], fun j => ?_, fun j i => ?_⟩
    · rw [liftWx_eq]; simp [h0, h1]
    · rw [liftWxx_eq]; simp [h0, h1, h2, hc]
  push Not at hk
  have hP : ∀ φ ∈ liftKernels ψ, ∀ h : ℝ × (Fin d → ℝ) → ℂ, (∀ p, Rg < ‖p‖ → h p = 0) →
      liftMollify k φ h z = 0 := fun φ hφ h hh =>
    liftMollify_eq_zero_of_far k (hRk φ hφ) hh hk hz
  have hb := mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)
  have hs := mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)
  have hzk := fun l => mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)
  have e0 := hP ψ hb g fun p hp => (hRg p hp).1
  have eT := fun {φ} (hφ : φ ∈ liftKernels ψ) => hP φ hφ (dTc g) fun p hp => (hRg p hp).2.1
  have eX := fun {φ} (hφ : φ ∈ liftKernels ψ) (l : Fin d) =>
    hP φ hφ (dXc g l) fun p hp => (hRg p hp).2.2 l
  refine ⟨by simp [liftW, e0], by simp [liftW, eT hb], fun j => ?_, fun j i => ?_⟩
  · rw [liftWx_eq]
    simp [e0, eX hb, eT hs, fun l => eX (hzk l) l]
  · rw [liftWxx_eq]
    simp [e0, eX hb, eT hs, fun l => eX (hzk l) l,
      eX (spaceKernel_mem_liftKernels (self_mem_liftBase ψ) i),
      eX (scaleKernel_mem_liftKernels (self_mem_liftBase ψ)),
      eT (spaceKernel_mem_liftKernels (sKer_mem_liftBase ψ) i),
      eT (scaleKernel_mem_liftKernels (sKer_mem_liftBase ψ)),
      fun l => eX (spaceKernel_mem_liftKernels (zKer_mem_liftBase ψ l) i) l,
      fun l => eX (scaleKernel_mem_liftKernels (zKer_mem_liftBase ψ l)) l]

omit hlam hg hgc in
theorem continuous_liftMollify_family {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : φ ∈ liftKernels ψ)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 1 h) (hhc : HasCompactSupport h) :
    Continuous (liftMollify k φ h) := by
  have hφk := isLiftKernel_of_mem_liftKernels hψ hψk hφ
  exact continuous_liftMollify k hφk.continuous hφk.hasCompactSupport hh hhc

omit hlam in
/-- Continuity of the four lift functions on `ℝ^{d+1}`. -/
theorem continuous_lift :
    Continuous (liftW k ψ lam g) ∧ Continuous (liftW k ψ lam (dTc g)) ∧
      (∀ j, Continuous (liftWx k ψ lam g j)) ∧ ∀ j i, Continuous (liftWxx k ψ lam g j i) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hT := contDiff_dTc hg
  have hTc := hasCompactSupport_dTc hgc
  have hX := contDiff_dXc hg
  have hXc := hasCompactSupport_dXc hgc
  have cP := fun {φ} (hφ : φ ∈ liftKernels ψ) =>
    continuous_liftMollify_family hψ hψk (k := k) hφ hg1 hgc
  have cT := fun {φ} (hφ : φ ∈ liftKernels ψ) =>
    continuous_liftMollify_family hψ hψk (k := k) hφ hT hTc
  have cX := fun {φ} (hφ : φ ∈ liftKernels ψ) (l : Fin d) =>
    continuous_liftMollify_family hψ hψk (k := k) hφ (hX l) (hXc l)
  have hb := mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ)
  have hs := mem_liftKernels_of_mem_liftBase (sKer_mem_liftBase ψ)
  have hzk := fun l => mem_liftKernels_of_mem_liftBase (zKer_mem_liftBase ψ l)
  have hm := continuous_liftMult k lam
  have hm1 := continuous_liftMult1 k lam
  have hm2 := continuous_liftMult2 k lam
  have hc := continuous_liftCut_comp k lam
  have hx := continuous_coord k
  have c0 := cP hb
  have cT0 := cT hb
  have cTs := cT hs
  have cXb := cX hb
  have cXz := fun l => cX (hzk l) l
  refine ⟨by unfold liftW; fun_prop, by unfold liftW; fun_prop, fun j => ?_, fun j i => ?_⟩
  · rw [liftWx_eq]; fun_prop
  · have c1 := cX (spaceKernel_mem_liftKernels (self_mem_liftBase ψ) i) j
    have c2 := cX (scaleKernel_mem_liftKernels (self_mem_liftBase ψ)) j
    have c3 := cT (spaceKernel_mem_liftKernels (sKer_mem_liftBase ψ) i)
    have c4 := cT (scaleKernel_mem_liftKernels (sKer_mem_liftBase ψ))
    have c5 := fun l => cX (spaceKernel_mem_liftKernels (zKer_mem_liftBase ψ l) i) l
    have c6 := fun l => cX (scaleKernel_mem_liftKernels (zKer_mem_liftBase ψ l)) l
    have cXi := cXb i
    have cXj := cXb j
    rw [liftWxx_eq]; fun_prop

/-- **The lift of smooth data is in `W^{1,2}_p(Q)`**, `Q = {t > T, x_k > 0}`, with derivatives
`∂_t w = liftW k ψ λ (∂_t g)`, `D_i w = liftWx k ψ λ g i`, `D_j D_i w = liftWxx k ψ λ g i j`. -/
theorem isW12pSobolev_liftW {p : ℝ≥0∞} (T : WithBot ℝ) :
    IsW12pSobolev p (neumannCyl k T) (liftW k ψ lam g) (liftW k ψ lam (dTc g))
      (liftWx k ψ lam g) (liftWxx k ψ lam g) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨c0, cT, cX, cXX⟩ := continuous_lift hψ hψk (lam := lam) hg hgc
  obtain ⟨R, hR⟩ := exists_lift_eq_zero_of_far hψ hψk hlam hgc
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, R < ‖z‖ → f z = 0) → HasCompactSupport f :=
    fun hf => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have mem : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      MemLp f p (volume.restrict (neumannCyl k T)) := fun hf h0 =>
    (hf.memLp_of_hasCompactSupport (hcs h0)).restrict _
  have bdd : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      IsBddContExtendsToClosure (neumannCyl k T) f := fun hf h0 => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs h0)
    exact ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, _, hf.continuousOn, fun _ _ => rfl⟩
  have hW : IsC12BarWitness (neumannCyl k T) (liftW k ψ lam g) (liftW k ψ lam (dTc g))
      (liftWx k ψ lam g) (liftWxx k ψ lam g) :=
    ⟨fun z _ => hasDerivAt_liftW_time k lam hψk.continuous hψk.hasCompactSupport hg1 hgc z.1 z.2,
      fun i z _ => hasDerivAt_liftW_line k i lam hψk.continuous hψk.hasCompactSupport hg1 hgc z,
      fun i j z hz => hasDerivAt_liftWx_line k i j lam hψ1 hψk.hasCompactSupport hg hgc hz.2,
      bdd c0 fun z hz => (hR z hz).1, bdd cT fun z hz => (hR z hz).2.1,
      fun i => bdd (cX i) fun z hz => (hR z hz).2.2.1 i,
      fun i j => bdd (cXX i j) fun z hz => (hR z hz).2.2.2 i j⟩
  have m0 := mem c0 fun z hz => (hR z hz).1
  have mT := mem cT fun z hz => (hR z hz).2.1
  have mX := fun i => mem (cX i) fun z hz => (hR z hz).2.2.1 i
  have mXX := fun i j => mem (cXX i j) fun z hz => (hR z hz).2.2.2 i j
  exact ⟨m0, mT, mX, mXX, fun _ => _, fun _ => _, fun _ => _, fun _ => _, fun _ => hW,
    fun _ => ⟨m0, mT, mX, mXX⟩, by simp, by simp, fun i => by simp, fun i j => by simp⟩

end Smooth

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
