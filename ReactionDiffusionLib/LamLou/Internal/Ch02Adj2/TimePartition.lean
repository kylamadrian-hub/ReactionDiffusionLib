/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# A smooth partition of unity in time (internal)

For `n ≥ 1` the functions `β_k(t) = S(n t − k + 1) − S(n t − k)`, `k = 0, …, n + 1`
(`S = Real.smoothTransition`), are smooth, nonnegative, sum to `1` on `[0, 1]` (telescoping) and
vanish unless `|t − k/n| < 1/n`. With the nodes `t_k = min(k/n, 1) ∈ [0, 1]` this gives the
approximation `F(x, t) ≈ ∑_k β_k(t) F(x, t_k)`, uniformly for `x` in a compact set, of a function
continuous on `K × [0, 1]` (`exists_tensor_approx`). Used to reduce the spatial Green identity for
a non-tensor multiplier to tensor multipliers `a(x) χ(t)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.tbump`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.sum_tbump`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_tensor_approx`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open Set
open scoped ContDiff

/-- `β_k(t) = S(n t − k + 1) − S(n t − k)`. -/
@[expose] def tbump (n k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (n * t - k + 1) - Real.smoothTransition (n * t - k)

/-- The node `t_k = min(k/n, 1)`. -/
@[expose] def tnode (n k : ℕ) : ℝ := min ((k : ℝ) / n) 1

theorem contDiff_tbump (n k : ℕ) : ContDiff ℝ ∞ (tbump n k) := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => (n : ℝ) * t - k + 1) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => (n : ℝ) * t - k) := by fun_prop
  exact ((Real.smoothTransition.contDiff (n := ⊤)).comp h1).sub
    ((Real.smoothTransition.contDiff (n := ⊤)).comp h2)

theorem tbump_nonneg (n k : ℕ) (t : ℝ) : 0 ≤ tbump n k t :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem sum_tbump {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ k ∈ Finset.range (n + 2), tbump n k t = 1 := by
  have h := Finset.sum_range_sub' (fun k : ℕ => Real.smoothTransition (n * t - k + 1)) (n + 2)
  have e : ∀ k : ℕ, Real.smoothTransition (n * t - (k + 1 : ℕ) + 1) =
      Real.smoothTransition (n * t - k) := fun k => by
    congr 1; push_cast; ring
  simp only [e] at h
  simp only [tbump]
  rw [h]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : Real.smoothTransition (n * t - ((0 : ℕ) : ℝ) + 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by push_cast; nlinarith [ht.1])
  have h2 : Real.smoothTransition (n * t - ((n + 1 : ℕ) : ℝ)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by push_cast; nlinarith [ht.2])
  rw [h1, h2, sub_zero]

theorem abs_sub_lt_of_tbump_ne_zero {n k : ℕ} (hn : 0 < n) {t : ℝ} (h : tbump n k t ≠ 0) :
    |t - k / n| < 1 / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlo : 0 < (n : ℝ) * t - k + 1 := by
    by_contra hc
    replace hc := not_lt.1 hc
    apply h
    simp only [tbump, Real.smoothTransition.zero_of_nonpos hc,
      Real.smoothTransition.zero_of_nonpos (show (n : ℝ) * t - k ≤ 0 by linarith), sub_self]
  have hhi : (n : ℝ) * t - k < 1 := by
    by_contra hc
    replace hc := not_lt.1 hc
    apply h
    simp only [tbump, Real.smoothTransition.one_of_one_le hc,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ n * t - k + 1 by linarith), sub_self]
  have e : t - k / n = (n * t - k) / n := by field_simp
  rw [e, abs_div, abs_of_pos hn', div_lt_div_iff_of_pos_right hn', abs_lt]
  constructor <;> linarith

theorem tnode_mem (n k : ℕ) : tnode n k ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)) zero_le_one, min_le_right _ _⟩

theorem abs_sub_tnode_lt {n k : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : tbump n k t ≠ 0) : |t - tnode n k| < 1 / n := by
  refine lt_of_le_of_lt ?_ (abs_sub_lt_of_tbump_ne_zero hn h)
  simp only [tnode]
  rcases le_total ((k : ℝ) / n) 1 with hk | hk
  · rw [min_eq_left hk]
  · rw [min_eq_right hk, abs_sub_comm t 1, abs_of_nonneg (by linarith [ht.2]),
      abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]

/-- **Tensor approximation.** For `F` continuous on `K × [0, 1]` (`K` compact) and `ε > 0`,
some `n ≥ 1` has `‖F(x, t) − ∑_k β_k(t) F(x, t_k)‖ ≤ ε` for all `x ∈ K`, `t ∈ [0, 1]`. -/
theorem exists_tensor_approx {α G : Type*} [PseudoMetricSpace α] [SeminormedAddCommGroup G]
    [NormedSpace ℝ G] {K : Set α} (hK : IsCompact K) {F : α × ℝ → G}
    (hF : ContinuousOn F (K ×ˢ Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F (x, t) - ∑ k ∈ Finset.range (n + 2), tbump n k t • F (x, tnode n k)‖ ≤ ε := by
  have hU := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hU
  obtain ⟨δ, hδ, hδU⟩ := hU ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hnδ : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hn
    linarith
  refine ⟨n, hn0, fun x hx t ht => ?_⟩
  have hsum : F (x, t) = ∑ k ∈ Finset.range (n + 2), tbump n k t • F (x, t) := by
    rw [← Finset.sum_smul, sum_tbump ht, one_smul]
  rw [hsum, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.range (n + 2), (tbump n k t • F (x, t) - tbump n k t • F (x, tnode n k))‖
      ≤ ∑ k ∈ Finset.range (n + 2), ‖tbump n k t • F (x, t) - tbump n k t • F (x, tnode n k)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 2), tbump n k t * ε := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (tbump_nonneg n k t)]
        by_cases h0 : tbump n k t = 0
        · simp [h0]
        refine mul_le_mul_of_nonneg_left ?_ (tbump_nonneg n k t)
        have hd : dist (x, t) (x, tnode n k) < δ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          exact lt_of_le_of_lt (max_le (abs_nonneg _) le_rfl)
            ((abs_sub_tnode_lt hn0 ht h0).trans hnδ)
        exact (le_of_lt (by
          have := hδU (x, t) ⟨hx, ht⟩ (x, tnode n k) ⟨hx, tnode_mem n k⟩ hd
          rwa [dist_eq_norm] at this))
    _ = ε := by rw [← Finset.sum_mul, sum_tbump ht, one_mul]

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
