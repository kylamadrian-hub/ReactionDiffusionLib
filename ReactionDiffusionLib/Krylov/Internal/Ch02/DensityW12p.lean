/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Density

/-!
# `C_0^{1,2}(Ω̄)` is dense in `W^{1,2}_p(Ω)` (Krylov, p. 51)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, p. 51:
"the set `C_0^{r,k+2r}(\bar{ℝ}^{d+1}_T)` turns out to be dense in `W^{r,k+2r}_p(ℝ^{d+1}_T)`".
Here for `r = 1`, `k = 0`, `p ∈ [1, ∞)` and any `Ω` (`IsW12pSobolev.exists_C0_seq`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The triangle inequality for the norm (1) of Definition 2.2.1, `p ≥ 1`. -/
theorem w12pNorm_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (Ω : Set (ℝ × (Fin d → ℝ)))
    (a at' b bt c ct : ℝ × (Fin d → ℝ) → ℂ) (ax bx cx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (axx bxx cxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    w12pNorm p Ω (a - c) (at' - ct) (ax - cx) (axx - cxx) ≤
      w12pNorm p Ω (a - b) (at' - bt) (ax - bx) (axx - bxx) +
        w12pNorm p Ω (b - c) (bt - ct) (bx - cx) (bxx - cxx) := by
  have e : ∀ f g h : ℝ × (Fin d → ℝ) → ℂ, eLpNorm (f - h) p (volume.restrict Ω) ≤
      eLpNorm (f - g) p (volume.restrict Ω) + eLpNorm (g - h) p (volume.restrict Ω) :=
    fun f g h => by
      rw [← sub_add_sub_cancel f g h]
      exact eLpNorm_add_le hp1
  simp only [w12pNorm, Pi.sub_apply]
  calc _ ≤ (eLpNorm (a - b) p (volume.restrict Ω) + eLpNorm (b - c) p (volume.restrict Ω)) +
        (eLpNorm (at' - bt) p (volume.restrict Ω) + eLpNorm (bt - ct) p (volume.restrict Ω)) +
        ∑ i, (eLpNorm (ax i - bx i) p (volume.restrict Ω) +
          eLpNorm (bx i - cx i) p (volume.restrict Ω)) +
        ∑ i, ∑ j, (eLpNorm (axx i j - bxx i j) p (volume.restrict Ω) +
          eLpNorm (bxx i j - cxx i j) p (volume.restrict Ω)) :=
        add_le_add (add_le_add (add_le_add (e _ _ _) (e _ _ _))
          (Finset.sum_le_sum fun i _ => e _ _ _))
          (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e _ _ _)
    _ = _ := by
        simp only [Finset.sum_add_distrib]
        ring

/-- Each component of the norm (1) is bounded by the norm. -/
theorem le_w12pNorm {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} :
    eLpNorm u p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx ∧
      eLpNorm ut p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx ∧
      (∀ i, eLpNorm (ux i) p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx) ∧
      ∀ i j, eLpNorm (uxx i j) p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx := by
  unfold w12pNorm
  refine ⟨le_self_add.trans (le_self_add.trans le_self_add), le_add_self.trans
    (le_self_add.trans le_self_add), fun i => ?_, fun i j => ?_⟩
  · exact (Finset.single_le_sum (f := fun i => eLpNorm (ux i) p (volume.restrict Ω))
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans (le_add_self.trans le_self_add)
  · exact ((Finset.single_le_sum (f := fun j => eLpNorm (uxx i j) p (volume.restrict Ω))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans (Finset.single_le_sum
        (f := fun i => ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω)) (fun _ _ => zero_le)
        (Finset.mem_univ i))).trans le_add_self

/-- **Density of `C_0^{1,2}(Ω̄)` in `W^{1,2}_p(Ω)`** (Krylov, p. 51), `1 ≤ p < ∞`: every
`u ∈ W^{1,2}_p(Ω)` has a defining sequence of functions of `C^{1,2}(Ω̄)` vanishing for large
`|t| + |x|`, converging to `u` in the norm (1) of Definition 2.2.1. -/
theorem IsW12pSobolev.exists_C0_seq {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) :
    ∃ (v vt : ℕ → ℝ × (Fin d → ℝ) → ℂ) (vx : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, IsC12BarWitness Ω (v n) (vt n) (vx n) (vxx n)) ∧
      (∀ n, ∃ R : ℝ, ∀ z : ℝ × (Fin d → ℝ), R < |z.1| + ‖z.2‖ → v n z = 0) ∧
      (∀ n, MemLp (v n) p (volume.restrict Ω) ∧ MemLp (vt n) p (volume.restrict Ω) ∧
        (∀ i, MemLp (vx n i) p (volume.restrict Ω)) ∧
        ∀ i j, MemLp (vxx n i j) p (volume.restrict Ω)) ∧
      Tendsto (fun n => w12pNorm p Ω (v n - u) (vt n - ut) (vx n - ux) (vxx n - uxx)) atTop
        (𝓝 0) := by
  obtain ⟨-, -, -, -, w, wt, wx, wxx, hw, hwL, hc1, hc2, hc3, hc4⟩ := hu
  have hwu : Tendsto (fun n => w12pNorm p Ω (w n - u) (wt n - ut) (wx n - ux) (wxx n - uxx))
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun n => ∑ i, eLpNorm ((wx n - ux) i) p (volume.restrict Ω)) atTop
        (𝓝 0) := by simpa using tendsto_finsetSum Finset.univ fun i _ => hc3 i
    have h4 : Tendsto (fun n => ∑ i, ∑ j, eLpNorm ((wxx n - uxx) i j) p (volume.restrict Ω))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => hc4 i j
    simpa [w12pNorm] using ((hc1.add hc2).add h3).add h4
  have happ := fun n => (hw n).exists_cutoff_approx hp1 hpt (hwL n)
  choose W Wt Wx Wxx hW hWR hWL hWt using happ
  have hk : ∀ n, ∃ k, w12pNorm p Ω (W n k - w n) (Wt n k - wt n) (Wx n k - wx n)
      (Wxx n k - wxx n) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    ((ENNReal.tendsto_nhds_zero.1 (hWt n)) _ (by
      simp only [one_div, gt_iff_lt, ENNReal.ofReal_pos, inv_pos]; positivity)).exists
  choose k hk using hk
  refine ⟨fun n => W n (k n), fun n => Wt n (k n), fun n => Wx n (k n), fun n => Wxx n (k n),
    fun n => hW n (k n), fun n => hWR n (k n), fun n => hWL n (k n), ?_⟩
  have hε : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hε.add hwu)
    (fun _ => zero_le) fun n => ?_
  exact (w12pNorm_sub_le hp1 Ω _ _ (w n) (wt n) _ _ _ (wx n) _ _ (wxx n) _).trans
    (add_le_add (by simpa using hk n) le_rfl)

end ReactionDiffusionLib.Krylov

end
