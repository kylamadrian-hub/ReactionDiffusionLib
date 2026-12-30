/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev

/-!
# Limits in `L_p` and closedness of `W^{1,2}_p` (internal)

* `exists_lim_of_geom`: a sequence of `L_p` functions, `1 ≤ p`, with
  `‖f n − f m‖_p ≤ A (2^{−n} + 2^{−m})` has a limit in `L_p`, and converges to it almost
  everywhere (the completeness argument of `MeasureTheory.Lp.cauchy_complete_eLpNorm`).
* `tendsto_eLpNorm_sub_of_close`: the diagonal step `f n ≈ g n → h`.
* `IsW12pSobolev.of_tendsto`: Krylov's `W^{1,2}_p(Ω)` is closed under `L_p` convergence of the
  function and of its Sobolev derivatives (a diagonal sequence of defining sequences).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Filter Topology
open scoped ENNReal

section Lim

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [CompleteSpace E]

theorem geom_le (N n m : ℕ) (hn : N ≤ n) (hm : N ≤ m) :
    (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ m ≤ 2 * (1 / 2 : ℝ) ^ N := by
  have h1 : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hn
  have h2 : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hm
  linarith

/-- **Geometric Cauchy sequences converge in `L_p` and almost everywhere.** -/
theorem exists_lim_of_geom {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → α → E} (hf : ∀ n, MemLp (f n) p μ)
    {A : ℝ≥0∞} (hA : A ≠ ∞)
    (h : ∀ n m, eLpNorm (f n - f m) p μ ≤ A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m)) :
    ∃ g : α → E, MemLp g p μ ∧ Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0) ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
  set B : ℕ → ℝ≥0∞ := fun N => (A + 1) * ENNReal.ofReal (4 * (1 / 2 : ℝ) ^ N) with hBdef
  have hA1 : A + 1 ≠ ∞ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.one_ne_top⟩
  have hA0 : A + 1 ≠ 0 := by simp
  have hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m → eLpNorm (f n - f m) p μ < B N := by
    intro N n m hn hm
    have hpos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ N := by positivity
    calc eLpNorm (f n - f m) p μ ≤ A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := h n m
      _ ≤ (A + 1) * ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ N) :=
          mul_le_mul' le_self_add (ENNReal.ofReal_le_ofReal (geom_le N n m hn hm))
      _ < B N := by
          change (A + 1) * _ < (A + 1) * _
          rw [mul_comm (A + 1), mul_comm (A + 1)]
          exact ENNReal.mul_lt_mul_left hA0 hA1
            ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  have hsum : Summable fun N : ℕ => 4 * (1 / 2 : ℝ) ^ N :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
  have hB : ∑' i, B i ≠ ∞ := by
    rw [hBdef, ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      hsum]
    exact ENNReal.mul_ne_top hA1 ENNReal.ofReal_ne_top
  obtain ⟨g, -, hlim⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae
    (fun n => (hf n).aestronglyMeasurable)
    (Lp.ae_tendsto_of_cauchy_eLpNorm (fun n => (hf n).aestronglyMeasurable) hp hB hcau)
  have ht := Lp.cauchy_tendsto_of_tendsto (fun m => (hf m).aestronglyMeasurable) g hB hcau hlim
  exact ⟨g, Lp.memLp_of_cauchy_tendsto hp hf g ht, ht, hlim⟩

omit [CompleteSpace E] in
/-- **Diagonal step.** If `‖f n − g n‖_p ≤ 1/n` and `g n → h` in `L_p`, then `f n → h`. -/
theorem tendsto_eLpNorm_sub_of_close {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : ℕ → α → E} {h : α → E}
    (h1 : ∀ n, eLpNorm (f n - g n) p μ ≤ (n : ℝ≥0∞)⁻¹)
    (h2 : Tendsto (fun n => eLpNorm (g n - h) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n - h) p μ) atTop (𝓝 0) := by
  have hub : Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ + eLpNorm (g n - h) p μ) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_inv_nat_nhds_zero.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun _ => bot_le)
    fun n => ?_
  have e : f n - h = (f n - g n) + (g n - h) := by abel
  rw [e]
  exact (eLpNorm_add_le hp).trans (add_le_add_left (h1 n) _)

/-- A sequence tending to `0` is eventually below any positive level. -/
theorem eventually_lt_of_tendsto_zero {s : ℕ → ℝ≥0∞} (hs : Tendsto s atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) : ∀ᶠ k in atTop, s k < ε :=
  hs.eventually (gt_mem_nhds hε)

end Lim

section Closed

variable {d : ℕ}

/-- **`W^{1,2}_p` is closed under `L_p` limits** (`1 ≤ p`). -/
theorem IsW12pSobolev.of_tendsto {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℕ → ℝ × (Fin d → ℝ) → ℂ} {ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ n, Krylov.IsW12pSobolev p Ω (u n) (ut n) (ux n) (uxx n))
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : MemLp v p (volume.restrict Ω)) (hvt : MemLp vt p (volume.restrict Ω))
    (hvx : ∀ i, MemLp (vx i) p (volume.restrict Ω))
    (hvxx : ∀ i j, MemLp (vxx i j) p (volume.restrict Ω))
    (t1 : Tendsto (fun n => eLpNorm (u n - v) p (volume.restrict Ω)) atTop (𝓝 0))
    (t2 : Tendsto (fun n => eLpNorm (ut n - vt) p (volume.restrict Ω)) atTop (𝓝 0))
    (t3 : ∀ i, Tendsto (fun n => eLpNorm (ux n i - vx i) p (volume.restrict Ω)) atTop (𝓝 0))
    (t4 : ∀ i j, Tendsto (fun n => eLpNorm (uxx n i j - vxx i j) p (volume.restrict Ω)) atTop
      (𝓝 0)) :
    Krylov.IsW12pSobolev p Ω v vt vx vxx := by
  -- for each `n`, a member of the defining sequence of `u n` within `1/n`
  have hk : ∀ n : ℕ, ∃ (w wt : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      Krylov.IsC12BarWitness Ω w wt wx wxx ∧
      (MemLp w p (volume.restrict Ω) ∧ MemLp wt p (volume.restrict Ω) ∧
        (∀ i, MemLp (wx i) p (volume.restrict Ω)) ∧
        ∀ i j, MemLp (wxx i j) p (volume.restrict Ω)) ∧
      eLpNorm (w - u n) p (volume.restrict Ω) ≤ (n : ℝ≥0∞)⁻¹ ∧
      eLpNorm (wt - ut n) p (volume.restrict Ω) ≤ (n : ℝ≥0∞)⁻¹ ∧
      (∀ i, eLpNorm (wx i - ux n i) p (volume.restrict Ω) ≤ (n : ℝ≥0∞)⁻¹) ∧
      ∀ i j, eLpNorm (wxx i j - uxx n i j) p (volume.restrict Ω) ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    obtain ⟨-, -, -, -, w, wt, wx, wxx, hw, hwL, c1, c2, c3, c4⟩ := h n
    have hε : (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
    have e3 : ∀ᶠ k in atTop, ∀ i, eLpNorm (wx k i - ux n i) p (volume.restrict Ω) <
        (n : ℝ≥0∞)⁻¹ := eventually_all.2 fun i => eventually_lt_of_tendsto_zero (c3 i) hε
    have e4 : ∀ᶠ k in atTop, ∀ i j, eLpNorm (wxx k i j - uxx n i j) p (volume.restrict Ω) <
        (n : ℝ≥0∞)⁻¹ := eventually_all.2 fun i => eventually_all.2 fun j =>
      eventually_lt_of_tendsto_zero (c4 i j) hε
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := ((eventually_lt_of_tendsto_zero c1 hε).and
      ((eventually_lt_of_tendsto_zero c2 hε).and (e3.and e4))).exists
    exact ⟨w k, wt k, wx k, wxx k, hw k, hwL k, hk1.le, hk2.le, fun i => (hk3 i).le,
      fun i j => (hk4 i j).le⟩
  choose w wt wx wxx hw hwL e1 e2 e3 e4 using hk
  refine ⟨hv, hvt, hvx, hvxx, w, wt, wx, wxx, hw, hwL, ?_, ?_, fun i => ?_, fun i j => ?_⟩
  · exact tendsto_eLpNorm_sub_of_close hp e1 t1
  · exact tendsto_eLpNorm_sub_of_close hp e2 t2
  · exact tendsto_eLpNorm_sub_of_close hp
      (fun n => e3 n i) (t3 i)
  · exact tendsto_eLpNorm_sub_of_close hp
      (fun n => e4 n i j) (t4 i j)

end Closed

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
