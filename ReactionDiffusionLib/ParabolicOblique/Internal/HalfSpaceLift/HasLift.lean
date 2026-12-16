/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Closure
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceModel

/-!
# The lift of boundary data on the half-space cylinder

**Theorem** (`exists_hasHalfSpaceLift`). For `1 ≤ p < ∞` and `k : Fin d` there is `N` such
that for every `T ∈ [−∞, ∞)`, every `λ ≥ 1` and every `g ∈ G(Q_T)` (`IsLiftClassG`),
`Q_T = {t > T, x_k > 0}`, there is `w ∈ W^{1,2}_p(Q_T)` with `D_k w − g ∈ W̊^{0,1}_p(Q_T)` and
`‖∂_t w‖ + ‖D²w‖ + √λ ‖Dw‖ + λ ‖w‖ ≤ N (‖Dg‖ + √λ ‖g‖ + λ^{-1/2} ‖∂_t g‖)` in `L_p(Q_T)`
(`HalfSpaceTrace.HasHalfSpaceLift p k T N`).

Construction: `w = lim w_n`, `w_n = x_k χ(√λ x_k) P_ψ g_n` for smooth compactly supported data
`g_n → g` with `‖g_n − g‖_{G,λ} ≤ 2^{-n}` (`HalfSpaceLift.exists_fast_smooth_data`). For smooth data
the lift is in `W^{1,2}_p(Q_T)` (`HalfSpaceLift.isW12pSobolev_liftW`), satisfies the boundary
condition (`HalfSpaceLift.isW01pZeroWith_liftWx_sub`) and the weighted estimate
(`HalfSpaceLift.exists_wNormLam_liftW_le`); it is linear in the data, so `(w_n)` is Cauchy. The
limit exists by completeness, and `W^{1,2}_p` and `W̊^{0,1}_p` are closed
(`BoundaryStraightening.IsW12pSobolev.of_tendsto_p`, `Assembly.IsW01pZeroWith.of_tendsto`).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open ReactionDiffusionLib.ParabolicOblique.Assembly ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem eLpNorm_le_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (f g : α → ℂ) : eLpNorm f p μ ≤ eLpNorm g p μ + eLpNorm (f - g) p μ := by
  calc eLpNorm f p μ = eLpNorm (g + (f - g)) p μ := by rw [add_sub_cancel]
    _ ≤ _ := eLpNorm_add_le hp1

/-- Triangle inequality for `BoundaryStraightening.wNormLam`. -/
theorem wNormLam_le_add {p : ℝ≥0∞} (hp1 : 1 ≤ p) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u ut v vt : ℝ × (Fin d → ℝ) → ℂ) (ux vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wNormLam p Ω lam u ut ux uxx ≤
      wNormLam p Ω lam v vt vx vxx + wNormLam p Ω lam (u - v) (ut - vt) (ux - vx) (uxx - vxx) := by
  unfold wNormLam
  have h := fun (f g : ℝ × (Fin d → ℝ) → ℂ) => eLpNorm_le_add_sub (μ := volume.restrict Ω) hp1 f g
  calc _ ≤ (eLpNorm vt p (volume.restrict Ω) + eLpNorm (ut - vt) p (volume.restrict Ω)) +
        ∑ i, ∑ j, (eLpNorm (vxx i j) p (volume.restrict Ω) +
          eLpNorm (uxx i j - vxx i j) p (volume.restrict Ω)) +
        ENNReal.ofReal (Real.sqrt lam) * ∑ i, (eLpNorm (vx i) p (volume.restrict Ω) +
          eLpNorm (ux i - vx i) p (volume.restrict Ω)) +
        ENNReal.ofReal lam * (eLpNorm v p (volume.restrict Ω) +
          eLpNorm (u - v) p (volume.restrict Ω)) := by
        gcongr with i _ j _ i _
        · exact h _ _
        · exact h _ _
        · exact h _ _
        · exact h _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, mul_add, Pi.sub_apply]
        ring

/-- `liftGNorm` of smooth data is at most `‖g‖_{G,λ} + ‖g_n − g‖_{G,λ}`. -/
theorem liftGNorm_le_add {p : ℝ≥0∞} (hp1 : 1 ≤ p) (k : Fin d) (T : WithBot ℝ) (lam : ℝ)
    (a g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    liftGNorm p k T lam a ≤ gNormLam p (neumannCyl k T) lam g gt gx +
      gNormLam p (neumannCyl k T) lam (a - g) (dTc a - gt) (fun i => dXc a i - gx i) := by
  unfold liftGNorm gNormLam
  have h := fun (f g : ℝ × (Fin d → ℝ) → ℂ) =>
    eLpNorm_le_add_sub (μ := volume.restrict (neumannCyl k T)) hp1 f g
  calc _ ≤ ∑ l, (eLpNorm (gx l) p (volume.restrict (neumannCyl k T)) +
        eLpNorm (dXc a l - gx l) p (volume.restrict (neumannCyl k T))) +
        ENNReal.ofReal (Real.sqrt lam) * (eLpNorm g p (volume.restrict (neumannCyl k T)) +
          eLpNorm (a - g) p (volume.restrict (neumannCyl k T))) +
        ENNReal.ofReal (Real.sqrt lam)⁻¹ * (eLpNorm gt p (volume.restrict (neumannCyl k T)) +
          eLpNorm (dTc a - gt) p (volume.restrict (neumannCyl k T))) := by
        gcongr with l _
        · exact h _ _
        · exact h _ _
        · exact h _ _
    _ = _ := by
        simp only [Finset.sum_add_distrib, mul_add]
        ring

/-- **The half-space lift of boundary data** (the lift hypothesis
`HalfSpaceTrace.HasHalfSpaceLift`, for every `T`, with one constant `N`). -/
theorem exists_hasHalfSpaceLift {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d) :
    ∃ N : ℝ≥0, ∀ T : WithBot ℝ, HalfSpaceTrace.HasHalfSpaceLift p k T N := by
  obtain ⟨ψ, hψ, hψc, -, hψ1, hψs⟩ := exists_liftKernel k
  have hψk : IsLiftKernel k ψ := ⟨hψ.continuous, hψc, hψs⟩
  obtain ⟨N0, hN0, hN⟩ := exists_wNormLam_liftW_le hp1 hpt k hψ hψk
  have hNd : N0 * ((d : ℝ≥0∞) + 1) ≠ ∞ :=
    ENNReal.mul_ne_top hN0 (ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top d, ENNReal.one_ne_top⟩)
  refine ⟨(N0 * ((d : ℝ≥0∞) + 1)).toNNReal, fun T lam hlam g gt gx hG => ?_⟩
  set Q := neumannCyl k T
  obtain ⟨gs, hgs, he⟩ := exists_fast_smooth_data hp1 hpt lam hG
  have hgs2 : ∀ n, ContDiff ℝ 2 (gs n) := fun n => (hgs n).1.of_le (by simp)
  set u : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (gs n)
  set ut : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => liftW k ψ lam (dTc (gs n))
  set ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWx k ψ lam (gs n)
  set uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun n => liftWxx k ψ lam (gs n)
  have hW : ∀ n, IsW12pSobolev p Q (u n) (ut n) (ux n) (uxx n) := fun n =>
    isW12pSobolev_liftW hψ hψk hlam (hgs2 n) (hgs n).2 T
  have hB : ∀ n, IsW01pZeroWith p Q (fun z => ux n k z - gs n z)
      (fun i z => uxx n k i z - dXc (gs n) i z) := fun n =>
    isW01pZeroWith_liftWx_sub hp1 hpt hψ hψk hψ1 hlam (hgs2 n) (hgs n).2 T
  have hcau : ∀ n m, wNormLam p Q lam (u n - u m) (ut n - ut m) (ux n - ux m) (uxx n - uxx m) ≤
      N0 * ((1 / 2) ^ n + (1 / 2) ^ m) := fun n m =>
    (wNormLam_lift_sub_le hp1 T hψ hψk hN hlam (hgs2 n) (hgs2 m)).trans
      (mul_le_mul' le_rfl (add_le_add (he n) (he m)))
  obtain ⟨U, hUm, hU⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).1) hN0
    fun n m => (eLpNorm_le_wNormLam_0 hlam _ _ _ _).trans (hcau n m)
  obtain ⟨Ut, hUtm, hUt⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.1) hN0
    fun n m => (eLpNorm_le_wNormLam_t _ _ _ _).trans (hcau n m)
  have hx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.1 i) hN0
    fun n m => (eLpNorm_le_wNormLam_x hlam _ _ _ _ i).trans (hcau n m)
  choose Ux hUxm hUx using hx
  have hxx := fun i j => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.2.1 i j) hN0
    fun n m => (eLpNorm_le_wNormLam_xx _ _ _ _ i j).trans (hcau n m)
  choose Uxx hUxxm hUxx using hxx
  -- membership in `W^{1,2}_p`
  have hWlim : IsW12pSobolev p Q U Ut Ux Uxx := by
    refine BoundaryStraightening.IsW12pSobolev.of_tendsto_p hp1 hpt hW hUm hUtm hUxm hUxxm ?_
    unfold w12pNorm
    simpa using ((hU.add hUt).add (tendsto_finsetSum Finset.univ fun i _ => hUx i)).add
      (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hUxx i j)
  -- data errors
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / 2) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hs1 : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have hg0 : ∀ n, eLpNorm (gs n - g) p (volume.restrict Q) ≤ (1 / 2) ^ n := fun n =>
    ((le_mul_of_one_le_left zero_le hs1).trans (le_add_right le_add_self)).trans (he n)
  have hgx0 : ∀ n i, eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q) ≤ (1 / 2) ^ n :=
    fun n i => ((Finset.single_le_sum
      (f := fun i => eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_add_right (le_add_right le_rfl))).trans (he n)
  have sq : ∀ {a : ℕ → ℝ≥0∞}, (∀ n, a n ≤ (1 / 2) ^ n) → Tendsto a atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => zero_le) h
  have hsub : ∀ {a b : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (a n - F) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (b n - G) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => a n z - b n z) - fun z => F z - G z) p
        (volume.restrict Q)) atTop (𝓝 0) := fun {a b F G} ha hb => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha.add hb) (fun _ => zero_le) fun n => ?_
    have : ((fun z => a n z - b n z) - fun z => F z - G z) = (a n - F) - (b n - G) := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [this]
    exact eLpNorm_sub_le hp1
  -- boundary condition
  have hBlim : IsW01pZeroWith p Q (fun z => Ux k z - g z) (fun i z => Uxx k i z - gx i z) :=
    IsW01pZeroWith.of_tendsto hp1 hB ((hUxm k).sub hG.1) (fun i => (hUxxm k i).sub (hG.2.2.1 i))
      (hsub (hUx k) (sq hg0))
      (fun i => hsub (hUxx k i) (sq fun n => hgx0 n i))
  refine ⟨U, Ut, Ux, Uxx, hWlim, hBlim.isW01pZero, ?_⟩
  -- the bound
  set G := gNormLam p Q lam g gt gx
  have hWn : Tendsto (fun n => wNormLam p Q lam (U - u n) (Ut - ut n) (Ux - ux n)
      (Uxx - uxx n)) atTop (𝓝 0) := by
    have c := fun {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {F : ℝ × (Fin d → ℝ) → ℂ}
        (h : Tendsto (fun n => eLpNorm (f n - F) p (volume.restrict Q)) atTop (𝓝 0)) =>
      h.congr fun n => (eLpNorm_sub_comm (f n) F p (volume.restrict Q))
    unfold wNormLam
    have h1 := c hUt
    have h2 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => c (hUxx i j)
    have h3 := ENNReal.Tendsto.const_mul (tendsto_finsetSum Finset.univ fun i _ => c (hUx i))
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal (Real.sqrt lam))
    have h4 := ENNReal.Tendsto.const_mul (c hU) (Or.inr ENNReal.ofReal_ne_top)
      (a := ENNReal.ofReal lam)
    simpa using ((h1.add h2).add h3).add h4
  have hlimb : wNormLam p Q lam U Ut Ux Uxx ≤ N0 * G := by
    have hR : Tendsto (fun n => N0 * (G + (1 / 2) ^ n) + wNormLam p Q lam (U - u n) (Ut - ut n)
        (Ux - ux n) (Uxx - uxx n)) atTop (𝓝 (N0 * (G + 0) + 0)) :=
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hpow) (Or.inr hN0)).add hWn
    rw [add_zero, add_zero] at hR
    refine ge_of_tendsto hR (Eventually.of_forall fun n => ?_)
    refine (wNormLam_le_add hp1 Q lam U Ut (u n) (ut n) Ux (ux n) Uxx (uxx n)).trans ?_
    gcongr
    refine (hN T hlam ((hgs2 n).of_le (by norm_num))).trans (mul_le_mul' le_rfl ?_)
    exact (liftGNorm_le_add hp1 k T lam (gs n) g gt gx).trans (add_le_add le_rfl (he n))
  have hUxa : ∀ i, AEStronglyMeasurable (Ux i) (volume.restrict Q) := fun i =>
    (hUxm i).aestronglyMeasurable
  have hUxxa : ∀ i j, AEStronglyMeasurable (Uxx i j) (volume.restrict Q) := fun i j =>
    (hUxxm i j).aestronglyMeasurable
  calc wNormH p Q lam U Ut Ux Uxx ≤ wNormLam p Q lam U Ut Ux Uxx :=
        wNormH_le_wNormLam hp1 U Ut hUxa hUxxa
    _ ≤ N0 * G := hlimb
    _ ≤ N0 * (((d : ℝ≥0∞) + 1) * gNormH p Q lam g gt gx) :=
        mul_le_mul' le_rfl (gNormLam_le_gNormH g gt fun i => (hG.2.2.1 i).aestronglyMeasurable)
    _ = _ := by rw [ENNReal.coe_toNNReal hNd, mul_assoc]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
