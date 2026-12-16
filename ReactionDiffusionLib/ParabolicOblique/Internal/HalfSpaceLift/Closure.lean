/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Cutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tools for the passage from smooth data to the class `G`

* `exists_tendsto_of_eLpNorm_sub_le`: a sequence in `L_p` with
  `‖f_n − f_m‖ ≤ C (2^{-n} + 2^{-m})`, `C < ∞`, converges in `L_p` (completeness,
  `MeasureTheory.Lp.cauchy_complete_eLpNorm`);
* `exists_fast_smooth_data`: data in `IsLiftClassG` are approximated by smooth compactly supported
  `g_n` with `‖g_n − g‖_{G,λ} ≤ 2^{-n}` (`Assembly.gNormLam`);
* `wNormLam_lift_sub_le`: the weighted norm of the difference of two lifts is bounded by
  `N (‖g_n − g‖_{G,λ} + ‖g_m − g‖_{G,λ})`;
* components of `BoundaryStraightening.wNormLam` are bounded by it (`eLpNorm_le_wNormLam_*`), for
  `λ ≥ 1`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open ReactionDiffusionLib.ParabolicOblique.Assembly
open scoped ENNReal

variable {d : ℕ}

/-- A sequence with `‖f_n − f_m‖ ≤ C (2^{-n} + 2^{-m})` converges in `L_p`. -/
theorem exists_tendsto_of_eLpNorm_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {f : ℕ → α → ℂ} (hf : ∀ n, MemLp (f n) p μ) {C : ℝ≥0∞}
    (hC : C ≠ ∞) (hc : ∀ n m, eLpNorm (f n - f m) p μ ≤ C * ((1 / 2) ^ n + (1 / 2) ^ m)) :
    ∃ F, MemLp F p μ ∧ Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0) := by
  refine Lp.cauchy_complete_eLpNorm hp1 hf (B := fun N => 4 * (C + 1) * (1 / 2) ^ N) ?_ ?_
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (by simpa using hC)) ?_
    norm_num
  · intro N n m hn hm
    have hx : ((1 : ℝ≥0∞) / 2) ^ N ≠ 0 := by simp
    have hxt : ((1 : ℝ≥0∞) / 2) ^ N ≠ ∞ := by simp
    have h1 : ((1 : ℝ≥0∞) / 2) ^ n ≤ (1 / 2) ^ N :=
      pow_le_pow_right_of_le_one' (by norm_num) hn
    have h2 : ((1 : ℝ≥0∞) / 2) ^ m ≤ (1 / 2) ^ N :=
      pow_le_pow_right_of_le_one' (by norm_num) hm
    calc eLpNorm (f n - f m) p μ ≤ C * ((1 / 2) ^ n + (1 / 2) ^ m) := hc n m
      _ ≤ C * ((1 / 2) ^ N + (1 / 2) ^ N) := by gcongr
      _ = (2 * C) * (1 / 2) ^ N := by ring
      _ < 4 * (C + 1) * (1 / 2) ^ N := by
          rw [mul_comm (2 * C), mul_comm (4 * (C + 1))]
          refine ENNReal.mul_lt_mul_right hx hxt ?_
          calc 2 * C < 2 * (2 * (C + 1)) := by
                refine ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) ?_
                calc C < C + 1 := ENNReal.lt_add_right hC one_ne_zero
                  _ ≤ 2 * (C + 1) := by
                      rw [two_mul]; exact le_add_self
            _ = 4 * (C + 1) := by ring

section Components

variable {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ} (hlam : 1 ≤ lam)
  (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
  (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)

theorem eLpNorm_le_wNormLam_t : eLpNorm ut p (volume.restrict Ω) ≤ wNormLam p Ω lam u ut ux uxx :=
  le_add_right (le_add_right (le_add_right le_rfl))

theorem eLpNorm_le_wNormLam_xx (i j : Fin d) :
    eLpNorm (uxx i j) p (volume.restrict Ω) ≤ wNormLam p Ω lam u ut ux uxx := by
  refine le_trans ?_ (le_add_right (le_add_right (le_add_self)))
  exact (Finset.single_le_sum (f := fun j => eLpNorm (uxx i j) p (volume.restrict Ω))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω))
      (fun _ _ => zero_le) (Finset.mem_univ i))

include hlam in
theorem eLpNorm_le_wNormLam_x (i : Fin d) :
    eLpNorm (ux i) p (volume.restrict Ω) ≤ wNormLam p Ω lam u ut ux uxx := by
  have hs : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  refine le_trans ?_ (le_add_right le_add_self)
  calc eLpNorm (ux i) p (volume.restrict Ω) ≤ ∑ i, eLpNorm (ux i) p (volume.restrict Ω) :=
        Finset.single_le_sum (f := fun i => eLpNorm (ux i) p (volume.restrict Ω))
          (fun _ _ => zero_le) (Finset.mem_univ i)
    _ ≤ ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (ux i) p (volume.restrict Ω) :=
        le_mul_of_one_le_left zero_le hs

include hlam in
theorem eLpNorm_le_wNormLam_0 :
    eLpNorm u p (volume.restrict Ω) ≤ wNormLam p Ω lam u ut ux uxx := by
  have hs : 1 ≤ ENNReal.ofReal lam := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hlam
  exact (le_mul_of_one_le_left zero_le hs).trans le_add_self

end Components

/-- Smooth compactly supported data with `‖g_n − g‖_{G,λ} ≤ 2^{-n}`. -/
theorem exists_fast_smooth_data {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} (lam : ℝ) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hG : IsLiftClassG p Q g gt gx) :
    ∃ gs : ℕ → ℝ × (Fin d → ℝ) → ℂ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (gs n) ∧ HasCompactSupport (gs n)) ∧
      ∀ n, gNormLam p Q lam (gs n - g) (dTc (gs n) - gt) (fun i => dXc (gs n) i - gx i) ≤
        (1 / 2) ^ n := by
  obtain ⟨gs, hgs, h0, hT, hX⟩ := IsLiftClassG.exists_smooth_compact hp1 hpt hG
  have hlim : Tendsto (fun n => gNormLam p Q lam (gs n - g) (dTc (gs n) - gt)
      (fun i => dXc (gs n) i - gx i)) atTop (𝓝 0) := by
    have hX' : Tendsto (fun n => ∑ i, eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q))
        atTop (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun i _ => hX i
    have h1 := ENNReal.Tendsto.const_mul h0 (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Real.sqrt lam))
    have h2 := ENNReal.Tendsto.const_mul hT (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal (Real.sqrt lam)⁻¹)
    simpa [gNormLam] using (hX'.add h1).add h2
  have hsel : ∀ n, ∃ m, gNormLam p Q lam (gs m - g) (dTc (gs m) - gt)
      (fun i => dXc (gs m) i - gx i) ≤ (1 / 2) ^ n := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 hlim) _ (ENNReal.pow_pos (by norm_num) n)).exists
  choose m hm using hsel
  exact ⟨fun n => gs (m n), fun n => hgs (m n), hm⟩

section Lift

variable {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) {k : Fin d} (T : WithBot ℝ)
  {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψk : IsLiftKernel k ψ)
  {N : ℝ≥0∞} (hN : ∀ (T : WithBot ℝ) {lam : ℝ}, 1 ≤ lam → ∀ {g : ℝ × (Fin d → ℝ) → ℂ},
      ContDiff ℝ 1 g →
      wNormLam p (neumannCyl k T) lam (liftW k ψ lam g) (liftW k ψ lam (dTc g))
        (liftWx k ψ lam g) (liftWxx k ψ lam g) ≤ N * liftGNorm p k T lam g)
  {lam : ℝ} (hlam : 1 ≤ lam)
include hp1 hψ hψk hN hlam

/-- The weighted norm of the difference of two lifts. -/
theorem wNormLam_lift_sub_le {a b g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b) :
    wNormLam p (neumannCyl k T) lam (liftW k ψ lam a - liftW k ψ lam b)
        (liftW k ψ lam (dTc a) - liftW k ψ lam (dTc b))
        (liftWx k ψ lam a - liftWx k ψ lam b) (liftWxx k ψ lam a - liftWxx k ψ lam b) ≤
      N * (gNormLam p (neumannCyl k T) lam (a - g) (dTc a - gt) (fun i => dXc a i - gx i) +
        gNormLam p (neumannCyl k T) lam (b - g) (dTc b - gt) (fun i => dXc b i - gx i)) := by
  have da := ha.differentiable (by norm_num)
  have db := hb.differentiable (by norm_num)
  have e1 := liftW_sub hψk lam ha hb
  have e2 := liftW_dTc_sub hψk lam ha hb
  have e3 : liftWx k ψ lam (a - b) = liftWx k ψ lam a - liftWx k ψ lam b :=
    funext fun j => liftWx_sub hψ hψk lam ha hb j
  have e4 : liftWxx k ψ lam (a - b) = liftWxx k ψ lam a - liftWxx k ψ lam b :=
    funext fun j => funext fun i => liftWxx_sub hψ hψk lam ha hb j i
  rw [← e1, ← e2, ← e3, ← e4]
  have hab : ContDiff ℝ 1 (a - b) := (ha.sub hb).of_le (by norm_num)
  refine (hN T hlam hab).trans (mul_le_mul' le_rfl ?_)
  unfold liftGNorm gNormLam
  set μ := volume.restrict (neumannCyl k T)
  have hs : ∀ (f₁ f₂ F : ℝ × (Fin d → ℝ) → ℂ),
      eLpNorm (f₁ - f₂) p μ ≤ eLpNorm (f₁ - F) p μ + eLpNorm (f₂ - F) p μ := fun f₁ f₂ F => by
    rw [← sub_sub_sub_cancel_right f₁ f₂ F]; exact eLpNorm_sub_le hp1
  have hX : ∑ l, eLpNorm (dXc (a - b) l) p μ ≤ ∑ l, eLpNorm (dXc a l - gx l) p μ +
      ∑ l, eLpNorm (dXc b l - gx l) p μ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => by rw [dXc_sub da db]; exact hs _ _ _
  have hT : eLpNorm (dTc (a - b)) p μ ≤ eLpNorm (dTc a - gt) p μ + eLpNorm (dTc b - gt) p μ := by
    rw [dTc_sub da db]; exact hs _ _ _
  have h0 := hs a b g
  calc _ ≤ (∑ l, eLpNorm (dXc a l - gx l) p μ + ∑ l, eLpNorm (dXc b l - gx l) p μ) +
        ENNReal.ofReal (Real.sqrt lam) * (eLpNorm (a - g) p μ + eLpNorm (b - g) p μ) +
        ENNReal.ofReal (Real.sqrt lam)⁻¹ * (eLpNorm (dTc a - gt) p μ +
          eLpNorm (dTc b - gt) p μ) := by gcongr
    _ = _ := by ring

end Lift

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
