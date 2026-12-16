/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.BoundsFirst

/-!
# The half-space lift: `L_p` bound of the second spatial derivatives

On `Q = {t > T, x_k > 0}`, with `s = √λ`, `λ ≥ 1`, the kernel constant `K` and the cut-off
constant `B`, the function `liftWxx k ψ λ g j i` (equal to `D_i D_j w` on `Q`) is a sum of
fourteen terms `a(z) P_φ h(z)` (`liftWxx_eq`), with `h ∈ {g, ∂_t g, ∂_l g}`, `φ` in the kernel
family and `|a| ≤ 3Bs` (for `h = g`), `|a| ≤ 4B s⁻¹` (for `h = ∂_t g`), `|a| ≤ 2B` (for
`h = ∂_l g`). Hence (`eLpNorm_liftWxx_le`) each term is bounded by
`K (Σ_l ‖∂_l g‖ + s ‖g‖ + s⁻¹ ‖∂_t g‖)` times a constant depending only on `B`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- `D_i D_j w` (on `Q`) as a sum of fourteen multiplier terms. -/
theorem liftWxx_eq (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j i : Fin d) :
    liftWxx k ψ lam g j i = fun z =>
      ((kr j k * kr i k * liftMult2 k lam z : ℝ) : ℂ) * liftMollify k ψ g z +
      ((kr j k * liftMult1 k lam z : ℝ) : ℂ) * liftMollify k ψ (dXc g i) z +
      ((-2 * kr j k * kr i k * (z.2 k * liftMult1 k lam z) : ℝ) : ℂ) *
        liftMollify k (sKer ψ) (dTc g) z +
      ((-(kr j k * kr i k) * liftMult1 k lam z : ℝ) : ℂ) *
        ∑ l, liftMollify k (zKer ψ l) (dXc g l) z +
      ((kr i k * liftMult1 k lam z : ℝ) : ℂ) * liftMollify k ψ (dXc g j) z +
      ((-2 * kr i k * kr j k * (z.2 k * liftMult1 k lam z) : ℝ) : ℂ) *
        liftMollify k (sKer ψ) (dTc g) z +
      ((-(kr i k * kr j k) * liftMult1 k lam z : ℝ) : ℂ) *
        ∑ l, liftMollify k (zKer ψ l) (dXc g l) z +
      ((1 * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
        liftMollify k (spaceKernel ψ (Pi.single i 1)) (dXc g j) z +
      ((kr i k * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
        liftMollify k (scaleKernel ψ) (dXc g j) z +
      ((-2 * kr j k * kr i k * liftMult k lam z : ℝ) : ℂ) * liftMollify k (sKer ψ) (dTc g) z +
      ((-2 * kr j k * liftMult k lam z : ℝ) : ℂ) *
        liftMollify k (spaceKernel (sKer ψ) (Pi.single i 1)) (dTc g) z +
      ((-2 * kr j k * kr i k * liftMult k lam z : ℝ) : ℂ) *
        liftMollify k (scaleKernel (sKer ψ)) (dTc g) z +
      ((-kr j k * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
        ∑ l, liftMollify k (spaceKernel (zKer ψ l) (Pi.single i 1)) (dXc g l) z +
      ((-(kr j k * kr i k) * liftCut (Real.sqrt lam * z.2 k) : ℝ) : ℂ) *
        ∑ l, liftMollify k (scaleKernel (zKer ψ l)) (dXc g l) z := by
  funext z
  simp only [liftWxx, liftDP, liftD2P, liftKP, liftMult, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  push_cast
  ring

/-- The weighted data norm `Σ_l ‖∂_l g‖ + √λ ‖g‖ + λ^{-1/2} ‖∂_t g‖` on `Q`. -/
noncomputable def liftGNorm (p : ℝ≥0∞) (k : Fin d) (T : WithBot ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  ∑ l, eLpNorm (dXc g l) p (volume.restrict (neumannCyl k T)) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict (neumannCyl k T)) +
    ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm (dTc g) p (volume.restrict (neumannCyl k T))

section Bounds

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} (T : WithBot ℝ)
  {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ)
  {K : ℝ≥0∞} (hK : ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K)
  {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ r, |liftCut1 r| ≤ B ∧ |liftCut2 r| ≤ B)
  {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 1 g)
include hp1 hpt hψ hψk hK hB1 hB hlam hg

/-- **Second derivatives of the lift.** `‖D_i D_j w‖_{L_p(Q)} ≤ 30 B K ‖g‖_{G,λ}`. -/
theorem eLpNorm_liftWxx_le (j i : Fin d) :
    eLpNorm (liftWxx k ψ lam g j i) p (volume.restrict (neumannCyl k T)) ≤
      30 * ENNReal.ofReal B * K * liftGNorm p k T lam g := by
  set μ := volume.restrict (neumannCyl k T)
  set gN := liftGNorm p k T lam g with hgN
  set b := ENNReal.ofReal B
  set s := Real.sqrt lam
  have hQ := measurableSet_neumannCyl k T
  have hlam0 : 0 < lam := by linarith
  have hs0 : 0 < s := Real.sqrt_pos.2 hlam0
  have hB0 : 0 ≤ B := by linarith
  have hKm : ∀ {φ}, φ ∈ liftKernels ψ → Measurable φ := fun hφ =>
    (isLiftKernel_of_mem_liftKernels hψ hψk hφ).measurable
  have hP := fun {φ} (hφ : φ ∈ liftKernels ψ) {h} (hh : Measurable h) =>
    eLpNorm_liftMollify_le_K hp1 hpt T hψ hψk hK hφ (h := h) hh
  have hgm : Measurable g := hg.continuous.measurable
  have hG : ENNReal.ofReal s * eLpNorm g p μ ≤ gN :=
    (le_add_self).trans (le_add_right le_rfl)
  have hA : ENNReal.ofReal s⁻¹ * eLpNorm (dTc g) p μ ≤ gN := le_add_self
  have hDs : ∑ l, eLpNorm (dXc g l) p μ ≤ gN := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hD : ∀ l, eLpNorm (dXc g l) p μ ≤ gN := fun l =>
    (Finset.single_le_sum (f := fun l => eLpNorm (dXc g l) p μ) (fun _ _ => zero_le)
      (Finset.mem_univ l)).trans hDs
  have leafG : ∀ (c : ℝ), 0 ≤ c → ∀ {a : ℝ × (Fin d → ℝ) → ℝ}, Continuous a →
      (∀ z ∈ neumannCyl k T, |a z| ≤ c * B * s) → ∀ {φ}, φ ∈ liftKernels ψ →
      eLpNorm (fun z => (a z : ℂ) * liftMollify k φ g z) p μ ≤ ENNReal.ofReal c * b * K * gN :=
    fun c hc0 a ha hb φ hφ => calc
      _ ≤ ENNReal.ofReal (c * B * s) * eLpNorm (liftMollify k φ g) p μ :=
          eLpNorm_mul_le_of_abs_le hQ ha
            (measurable_liftMollify k (hKm hφ) hgm).aestronglyMeasurable hb
      _ ≤ ENNReal.ofReal (c * B * s) * (K * eLpNorm g p μ) := by gcongr; exact hP hφ hgm
      _ = ENNReal.ofReal c * b * K * (ENNReal.ofReal s * eLpNorm g p μ) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hc0 hB0), ENNReal.ofReal_mul hc0]; ring
      _ ≤ ENNReal.ofReal c * b * K * gN := by gcongr
  have leafA : ∀ (c : ℝ), 0 ≤ c → ∀ {a : ℝ × (Fin d → ℝ) → ℝ}, Continuous a →
      (∀ z ∈ neumannCyl k T, |a z| ≤ c * B * s⁻¹) → ∀ {φ}, φ ∈ liftKernels ψ →
      eLpNorm (fun z => (a z : ℂ) * liftMollify k φ (dTc g) z) p μ ≤
        ENNReal.ofReal c * b * K * gN :=
    fun c hc0 a ha hb φ hφ => calc
      _ ≤ ENNReal.ofReal (c * B * s⁻¹) * eLpNorm (liftMollify k φ (dTc g)) p μ :=
          eLpNorm_mul_le_of_abs_le hQ ha
            (measurable_liftMollify k (hKm hφ) (measurable_dTc hg)).aestronglyMeasurable hb
      _ ≤ ENNReal.ofReal (c * B * s⁻¹) * (K * eLpNorm (dTc g) p μ) := by
          gcongr; exact hP hφ (measurable_dTc hg)
      _ = ENNReal.ofReal c * b * K * (ENNReal.ofReal s⁻¹ * eLpNorm (dTc g) p μ) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hc0 hB0), ENNReal.ofReal_mul hc0]; ring
      _ ≤ ENNReal.ofReal c * b * K * gN := by gcongr
  have leafD : ∀ (c : ℝ), 0 ≤ c → ∀ {a : ℝ × (Fin d → ℝ) → ℝ}, Continuous a →
      (∀ z ∈ neumannCyl k T, |a z| ≤ c * B) → ∀ {φ}, φ ∈ liftKernels ψ → ∀ m : Fin d,
      eLpNorm (fun z => (a z : ℂ) * liftMollify k φ (dXc g m) z) p μ ≤
        ENNReal.ofReal c * b * K * gN :=
    fun c hc0 a ha hb φ hφ m => calc
      _ ≤ ENNReal.ofReal (c * B) * eLpNorm (liftMollify k φ (dXc g m)) p μ :=
          eLpNorm_mul_le_of_abs_le hQ ha
            (measurable_liftMollify k (hKm hφ) (measurable_dXc hg m)).aestronglyMeasurable hb
      _ ≤ ENNReal.ofReal (c * B) * (K * eLpNorm (dXc g m) p μ) := by
          gcongr; exact hP hφ (measurable_dXc hg m)
      _ = ENNReal.ofReal c * b * K * eLpNorm (dXc g m) p μ := by
          rw [ENNReal.ofReal_mul hc0]; ring
      _ ≤ ENNReal.ofReal c * b * K * gN := by gcongr; exact hD m
  have leafS : ∀ (c : ℝ), 0 ≤ c → ∀ {a : ℝ × (Fin d → ℝ) → ℝ}, Continuous a →
      (∀ z ∈ neumannCyl k T, |a z| ≤ c * B) → ∀ {φ : Fin d → ℝ × (Fin d → ℝ) → ℝ},
      (∀ l, φ l ∈ liftKernels ψ) →
      eLpNorm (fun z => (a z : ℂ) * ∑ l, liftMollify k (φ l) (dXc g l) z) p μ ≤
        ENNReal.ofReal c * b * K * gN :=
    fun c hc0 a ha hb φ hφ => calc
      _ ≤ ENNReal.ofReal (c * B) * eLpNorm (fun z => ∑ l, liftMollify k (φ l) (dXc g l) z) p μ :=
          eLpNorm_mul_le_of_abs_le hQ ha (measurable_sum_liftMollify k (fun l => hKm (hφ l))
            (fun l => measurable_dXc hg l)).aestronglyMeasurable hb
      _ ≤ ENNReal.ofReal (c * B) * ∑ l, K * eLpNorm (dXc g l) p μ := by
          gcongr
          exact (eLpNorm_sum_liftMollify_le hp1 k).trans
            (Finset.sum_le_sum fun l _ => hP (hφ l) (measurable_dXc hg l))
      _ = ENNReal.ofReal c * b * K * ∑ l, eLpNorm (dXc g l) p μ := by
          rw [ENNReal.ofReal_mul hc0, ← Finset.mul_sum]; ring
      _ ≤ ENNReal.ofReal c * b * K * gN := by gcongr
  have hψb := self_mem_liftBase ψ
  have hsb := sKer_mem_liftBase ψ
  have hzb := zKer_mem_liftBase ψ
  have kj := abs_kr_le j k
  have ki := abs_kr_le i k
  have hm1 := continuous_liftMult1 k lam
  have hm2 := continuous_liftMult2 k lam
  have hm := continuous_liftMult k lam
  have hc := continuous_liftCut_comp k lam
  have hx := continuous_coord k
  have bm : ∀ z ∈ neumannCyl k T, |liftMult k lam z| ≤ s⁻¹ := fun z hz =>
    abs_liftMult_le k hlam0 hz.2.le
  have bm1 : ∀ z ∈ neumannCyl k T, |liftMult1 k lam z| ≤ 2 * B := fun z hz =>
    abs_liftMult1_le hB1 hB hlam k hz.2.le
  have bxm1 : ∀ z ∈ neumannCyl k T, |z.2 k * liftMult1 k lam z| ≤ 2 * B * s⁻¹ := fun z hz =>
    abs_mul_liftMult1_le hB1 hB hlam k hz.2.le
  have bm2 : ∀ z ∈ neumannCyl k T, |liftMult2 k lam z| ≤ 3 * B * s := fun z hz =>
    abs_liftMult2_le hB1 hB hlam k hz.2.le
  have bc : ∀ z ∈ neumannCyl k T, |liftCut (s * z.2 k)| ≤ 1 := fun z _ => by
    rw [abs_of_nonneg (liftCut_nonneg _)]; exact liftCut_le_one _
  have hsinv : 0 ≤ s⁻¹ := by positivity
  have hsinv1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hlam)
  have nk := abs_nonneg (kr j k)
  have ni := abs_nonneg (kr i k)
  rw [liftWxx_eq]
  refine le_trans (b := ENNReal.ofReal 3 * b * K * gN + ENNReal.ofReal 2 * b * K * gN +
    ENNReal.ofReal 4 * b * K * gN + ENNReal.ofReal 2 * b * K * gN +
    ENNReal.ofReal 2 * b * K * gN + ENNReal.ofReal 4 * b * K * gN +
    ENNReal.ofReal 2 * b * K * gN + ENNReal.ofReal 1 * b * K * gN +
    ENNReal.ofReal 1 * b * K * gN + ENNReal.ofReal 2 * b * K * gN +
    ENNReal.ofReal 2 * b * K * gN + ENNReal.ofReal 2 * b * K * gN +
    ENNReal.ofReal 1 * b * K * gN + ENNReal.ofReal 1 * b * K * gN) ?_ ?_
  · repeat' refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · refine leafG 3 (by norm_num) (continuous_const.mul hm2) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hψb)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul]
      have := bm2 z hz
      have := abs_nonneg (liftMult2 k lam z)
      calc |kr j k| * |kr i k| * |liftMult2 k lam z| ≤ 1 * 1 * (3 * B * s) := by gcongr
        _ = 3 * B * s := by ring
    · refine leafD 2 (by norm_num) (continuous_const.mul hm1) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hψb) i
      simp only [Pi.mul_apply]
      rw [abs_mul]
      calc |kr j k| * |liftMult1 k lam z| ≤ 1 * (2 * B) := by gcongr; exact bm1 z hz
        _ = 2 * B := by ring
    · refine leafA 4 (by norm_num) (continuous_const.mul (hx.mul hm1)) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hsb)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      calc 2 * |kr j k| * |kr i k| * |z.2 k * liftMult1 k lam z| ≤ 2 * 1 * 1 * (2 * B * s⁻¹) := by
            gcongr; exact bxm1 z hz
        _ = 4 * B * s⁻¹ := by ring
    · refine leafS 2 (by norm_num) (continuous_const.mul hm1) (fun z hz => ?_)
        (fun l => mem_liftKernels_of_mem_liftBase (hzb l))
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_neg, abs_mul]
      calc |kr j k| * |kr i k| * |liftMult1 k lam z| ≤ 1 * 1 * (2 * B) := by
            gcongr; exact bm1 z hz
        _ = 2 * B := by ring
    · refine leafD 2 (by norm_num) (continuous_const.mul hm1) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hψb) j
      simp only [Pi.mul_apply]
      rw [abs_mul]
      calc |kr i k| * |liftMult1 k lam z| ≤ 1 * (2 * B) := by gcongr; exact bm1 z hz
        _ = 2 * B := by ring
    · refine leafA 4 (by norm_num) (continuous_const.mul (hx.mul hm1)) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hsb)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      calc 2 * |kr i k| * |kr j k| * |z.2 k * liftMult1 k lam z| ≤ 2 * 1 * 1 * (2 * B * s⁻¹) := by
            gcongr; exact bxm1 z hz
        _ = 4 * B * s⁻¹ := by ring
    · refine leafS 2 (by norm_num) (continuous_const.mul hm1) (fun z hz => ?_)
        (fun l => mem_liftKernels_of_mem_liftBase (hzb l))
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_neg, abs_mul]
      calc |kr i k| * |kr j k| * |liftMult1 k lam z| ≤ 1 * 1 * (2 * B) := by
            gcongr; exact bm1 z hz
        _ = 2 * B := by ring
    · refine leafD 1 (by norm_num) (continuous_const.mul hc) (fun z hz => ?_)
        (spaceKernel_mem_liftKernels hψb i) j
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_one, one_mul]
      exact (bc z hz).trans (by linarith)
    · refine leafD 1 (by norm_num) (continuous_const.mul hc) (fun z hz => ?_)
        (scaleKernel_mem_liftKernels hψb) j
      simp only [Pi.mul_apply]
      rw [abs_mul]
      calc |kr i k| * |liftCut (s * z.2 k)| ≤ 1 * 1 := by gcongr; exact bc z hz
        _ ≤ 1 * B := by linarith
    · refine leafA 2 (by norm_num) (continuous_const.mul hm) (fun z hz => ?_)
        (mem_liftKernels_of_mem_liftBase hsb)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      calc 2 * |kr j k| * |kr i k| * |liftMult k lam z| ≤ 2 * 1 * 1 * (1 * s⁻¹) := by
            gcongr; simpa using bm z hz
        _ ≤ 2 * B * s⁻¹ := by nlinarith
    · refine leafA 2 (by norm_num) (continuous_const.mul hm) (fun z hz => ?_)
        (spaceKernel_mem_liftKernels hsb i)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_neg, abs_two]
      calc 2 * |kr j k| * |liftMult k lam z| ≤ 2 * 1 * (1 * s⁻¹) := by
            gcongr; simpa using bm z hz
        _ ≤ 2 * B * s⁻¹ := by nlinarith
    · refine leafA 2 (by norm_num) (continuous_const.mul hm) (fun z hz => ?_)
        (scaleKernel_mem_liftKernels hsb)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_two]
      calc 2 * |kr j k| * |kr i k| * |liftMult k lam z| ≤ 2 * 1 * 1 * (1 * s⁻¹) := by
            gcongr; simpa using bm z hz
        _ ≤ 2 * B * s⁻¹ := by nlinarith
    · refine leafS 1 (by norm_num) (continuous_const.mul hc) (fun z hz => ?_)
        (fun l => spaceKernel_mem_liftKernels (hzb l) i)
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_neg]
      calc |kr j k| * |liftCut (s * z.2 k)| ≤ 1 * 1 := by gcongr; exact bc z hz
        _ ≤ 1 * B := by linarith
    · refine leafS 1 (by norm_num) (continuous_const.mul hc) (fun z hz => ?_)
        (fun l => scaleKernel_mem_liftKernels (hzb l))
      simp only [Pi.mul_apply]
      rw [abs_mul, abs_neg, abs_mul]
      calc |kr j k| * |kr i k| * |liftCut (s * z.2 k)| ≤ 1 * 1 * 1 := by
            gcongr; exact bc z hz
        _ ≤ 1 * B := by linarith
  · simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    calc _ = 29 * (b * K * gN) := by ring
      _ ≤ 30 * (b * K * gN) := by gcongr; norm_num
      _ = 30 * b * K * gN := by ring

end Bounds

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
