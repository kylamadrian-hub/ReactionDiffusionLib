/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.BoundsSecond
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCNorm

/-!
# The half-space lift: the weighted `W^{1,2}_p` estimate for smooth data

For `g` of class `C¹`, `λ ≥ 1` and `Q = {t > T, x_k > 0}`, the lift `w = x_k χ(√λ x_k) P_ψ g`
with the derivative functions `liftW k ψ λ (∂_t g)`, `liftWx`, `liftWxx` satisfies
(`wNormLam_liftW_le`)
`‖w_t‖ + Σ_{i,j} ‖D_i D_j w‖ + √λ Σ_i ‖D_i w‖ + λ ‖w‖ ≤ N (Σ_l ‖∂_l g‖ + √λ ‖g‖ + λ^{-1/2} ‖∂_t g‖)`
in `L_p(Q)`, with `N = 2K + d² · 30 B K + d · 6 B K` depending only on the kernel constant `K`,
the cut-off constant `B` and `d`: not on `λ`, `T` or `g` (`exists_wNormLam_liftW_le`).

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

theorem ofReal_sqrt_mul_inv {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal (Real.sqrt lam) * ENNReal.ofReal (Real.sqrt lam)⁻¹ = 1 := by
  rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_inv_cancel₀ (Real.sqrt_pos.2 hlam).ne',
    ENNReal.ofReal_one]

theorem ofReal_mul_sqrt_inv {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * ENNReal.ofReal (Real.sqrt lam)⁻¹ = ENNReal.ofReal (Real.sqrt lam) := by
  rw [← ENNReal.ofReal_mul hlam.le]
  congr 1
  have hs := Real.sqrt_pos.2 hlam
  nth_rewrite 1 [← Real.mul_self_sqrt hlam.le]
  field_simp

section Bounds

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} (T : WithBot ℝ)
  {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ)
  {K : ℝ≥0∞} (hK : ∀ φ ∈ liftKernels ψ, 2 * ∫⁻ q, ‖φ q‖ₑ ≤ K)
  {B : ℝ} (hB1 : 1 ≤ B) (hB : ∀ r, |liftCut1 r| ≤ B ∧ |liftCut2 r| ≤ B)
  {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 1 g)
include hp1 hpt hψ hψk hK hB1 hB hlam hg

/-- **The weighted estimate of the lift for smooth data.** -/
theorem wNormLam_liftW_le :
    wNormLam p (neumannCyl k T) lam (liftW k ψ lam g) (liftW k ψ lam (dTc g))
        (liftWx k ψ lam g) (liftWxx k ψ lam g) ≤
      (K + (d : ℝ≥0∞) * (d * (30 * ENNReal.ofReal B * K)) +
        d * (6 * ENNReal.ofReal B * K) + K) * liftGNorm p k T lam g := by
  set μ := volume.restrict (neumannCyl k T)
  set gN := liftGNorm p k T lam g
  set b := ENNReal.ofReal B
  set s := Real.sqrt lam
  have hlam0 : 0 < lam := by linarith
  have hb1 : 1 ≤ b := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hB1
  have hKψ := hK ψ (mem_liftKernels_of_mem_liftBase (self_mem_liftBase ψ))
  have hG : ENNReal.ofReal s * eLpNorm g p μ ≤ gN :=
    (le_add_self).trans (le_add_right le_rfl)
  have hA : ENNReal.ofReal s⁻¹ * eLpNorm (dTc g) p μ ≤ gN := le_add_self
  have hDs : ∑ l, eLpNorm (dXc g l) p μ ≤ gN := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hD : ∀ l, eLpNorm (dXc g l) p μ ≤ gN := fun l =>
    (Finset.single_le_sum (f := fun l => eLpNorm (dXc g l) p μ) (fun _ _ => zero_le)
      (Finset.mem_univ l)).trans hDs
  have hss := ofReal_sqrt_mul_inv hlam0
  -- time derivative
  have h1 : eLpNorm (liftW k ψ lam (dTc g)) p μ ≤ K * gN := calc
    _ ≤ ENNReal.ofReal s⁻¹ * (2 * (∫⁻ q, ‖ψ q‖ₑ) * eLpNorm (dTc g) p μ) :=
        eLpNorm_liftW_le hp1 hpt k T hlam0 hψk.measurable hψk.supp (measurable_dTc hg)
    _ ≤ ENNReal.ofReal s⁻¹ * (K * eLpNorm (dTc g) p μ) := by gcongr
    _ = K * (ENNReal.ofReal s⁻¹ * eLpNorm (dTc g) p μ) := by ring
    _ ≤ K * gN := by gcongr
  -- zeroth order
  have h4 : ENNReal.ofReal lam * eLpNorm (liftW k ψ lam g) p μ ≤ K * gN := calc
    _ ≤ ENNReal.ofReal lam * (ENNReal.ofReal s⁻¹ * (2 * (∫⁻ q, ‖ψ q‖ₑ) * eLpNorm g p μ)) := by
        gcongr
        exact eLpNorm_liftW_le hp1 hpt k T hlam0 hψk.measurable hψk.supp hg.continuous.measurable
    _ ≤ ENNReal.ofReal lam * (ENNReal.ofReal s⁻¹ * (K * eLpNorm g p μ)) := by gcongr
    _ = K * ((ENNReal.ofReal lam * ENNReal.ofReal s⁻¹) * eLpNorm g p μ) := by ring
    _ = K * (ENNReal.ofReal s * eLpNorm g p μ) := by rw [ofReal_mul_sqrt_inv hlam0]
    _ ≤ K * gN := by gcongr
  -- first order
  have h3 : ∀ j, ENNReal.ofReal s * eLpNorm (liftWx k ψ lam g j) p μ ≤ 6 * b * K * gN := by
    intro j
    calc _ ≤ ENNReal.ofReal s * (ENNReal.ofReal (2 * B) * (K * eLpNorm g p μ) +
          ENNReal.ofReal s⁻¹ * (K * eLpNorm (dXc g j) p μ) +
          ENNReal.ofReal (2 * (s⁻¹ * s⁻¹)) * (K * eLpNorm (dTc g) p μ) +
          ENNReal.ofReal s⁻¹ * ∑ l, K * eLpNorm (dXc g l) p μ) := by
          gcongr; exact eLpNorm_liftWx_le hp1 hpt T hψ hψk hK hB1 hB hlam hg j
      _ = 2 * b * K * (ENNReal.ofReal s * eLpNorm g p μ) +
          (ENNReal.ofReal s * ENNReal.ofReal s⁻¹) * K * eLpNorm (dXc g j) p μ +
          2 * (ENNReal.ofReal s * ENNReal.ofReal s⁻¹) * K *
            (ENNReal.ofReal s⁻¹ * eLpNorm (dTc g) p μ) +
          (ENNReal.ofReal s * ENNReal.ofReal s⁻¹) * K * ∑ l, eLpNorm (dXc g l) p μ := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Finset.mul_sum]
          simp only [ENNReal.ofReal_ofNat]
          ring
      _ ≤ 2 * b * K * gN + 1 * K * gN + 2 * 1 * K * gN + 1 * K * gN := by
          rw [hss]; gcongr
          · exact hD j
      _ ≤ 2 * b * K * gN + b * K * gN + 2 * b * K * gN + b * K * gN := by
          gcongr
      _ = 6 * b * K * gN := by ring
  -- second order
  have h2 : ∀ i j, eLpNorm (liftWxx k ψ lam g i j) p μ ≤ 30 * b * K * gN := fun i j =>
    eLpNorm_liftWxx_le hp1 hpt T hψ hψk hK hB1 hB hlam hg i j
  unfold wNormLam
  calc _ ≤ K * gN + ∑ _i : Fin d, ∑ _j : Fin d, 30 * b * K * gN +
        ∑ _i : Fin d, 6 * b * K * gN + K * gN := by
        gcongr with i _ j _
        · exact h2 i j
        · rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j _ => h3 j
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Bounds

/-- The weighted estimate with one constant `N < ∞`, uniform in `λ ≥ 1`, `T` and smooth `g`. -/
theorem exists_wNormLam_liftW_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ) :
    ∃ N : ℝ≥0∞, N ≠ ∞ ∧ ∀ (T : WithBot ℝ) {lam : ℝ}, 1 ≤ lam → ∀ {g : ℝ × (Fin d → ℝ) → ℂ},
      ContDiff ℝ 1 g →
      wNormLam p (neumannCyl k T) lam (liftW k ψ lam g) (liftW k ψ lam (dTc g))
        (liftWx k ψ lam g) (liftWxx k ψ lam g) ≤ N * liftGNorm p k T lam g := by
  obtain ⟨K, hKt, hK⟩ := exists_liftKernels_bound hψ hψk
  obtain ⟨B, hB1, hB⟩ := exists_liftCut_bound
  refine ⟨_, ?_, fun T lam hlam g hg =>
    wNormLam_liftW_le hp1 hpt T hψ hψk hK hB1 hB hlam hg⟩
  have hb : ENNReal.ofReal B ≠ ∞ := ENNReal.ofReal_ne_top
  have hd : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hKt, ?_⟩, ?_⟩, hKt⟩
  · exact ENNReal.mul_ne_top hd (ENNReal.mul_ne_top hd
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hb) hKt))
  · exact ENNReal.mul_ne_top hd
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hb) hKt)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
