/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.GirardinLam.CNlp
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Thm12Core
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SecondLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Prop31
import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpreadingLower
import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Provider of `GirardinLam.thm1_1_ii`

Provider of the theorem
`GirardinLam.thm1_1_ii` (Girardin–Lam, Theorem 1.1(2)). Exports
`ReactionDiffusionLib.Proof.GirardinLam.thm1_1_ii` with exactly the type of that statement.

Route:
* closed form of `c_nlp` and `c_nlp < 2`: `cNlp_eq`, `cNlp_lt_two`;
* first limit: the set `S` of speeds of convergence to `(1, 0)` contains `(0, 2√(1 − a))`
  (`spreading_ge_minimal_speed`, since every nonnegative wave has speed
  `≥ 2√(1 − a)`) and is bounded by `2` (`u_le_exp`); with `c₂ = sup S` and `c₁ = 2√(rd)`
  (compact support of `v₀` gives alternative (1)), `thm1_2_core` gives `f(c₂) ≤ 2√(rd)`, i.e.
  `c₂ ≥ c_nlp`; `S` is an interval. Neither `hNP` nor Lewis–Li–Weinberger is used here;
* second limit: Proposition 1.5 (`secondLimit`, with `c₀ = c_nlp + ε` and `hNP`);
* third limit: barriers (`extinction_ahead`).
-/

public section

namespace ReactionDiffusionLib.Proof.GirardinLam

open Set Filter Topology Real ReactionDiffusionLib.Competition _root_.GirardinLam
  _root_.GirardinLam.Internal

/-- **Girardin–Lam, Theorem 1.1(2)** (p. 6), proof. -/
theorem thm1_1_ii {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (_hu₀ : Continuous u₀) (hu₀I : ∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hu₀supp : ∃ x₀ : ℝ, tsupport u₀ ⊆ Set.Iic x₀)
    (_hv₀ : Continuous v₀) (hv₀I : ∀ x, v₀ x ∈ Set.Icc (0 : ℝ) 1) (hv₀ne : v₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd₁ : 2 < 2 * Real.sqrt (r * d))
    (hrd₂ : 2 * Real.sqrt (r * d) < 2 * (Real.sqrt (1 - a) + Real.sqrt a))
    (hNP : ∃ c' < cNlp d r a, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    cNlp d r a = Real.sqrt (r * d) - Real.sqrt a + (1 - a) / (Real.sqrt (r * d) - Real.sqrt a) ∧
      cNlp d r a < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp d r a → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp d r a - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * d) - cNlp d r a) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp d r a + ε) * t < x → x < (2 * Real.sqrt (r * d) - ε) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * d) + ε) * t < x →
        |u t x| + |v t x| ≤ η) := by
  have hb0 : 0 < b := by linarith
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  have hsa : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  -- `(0, 2√(1 − a)) ⊆ S`
  have hlow : ∀ c, 0 < c → c < 2 * Real.sqrt (1 - a) → c ∈ spreadSet u v := by
    intro c hc0 hc
    refine ⟨hc0, fun η hη => ?_⟩
    filter_upwards [spreading_ge_minimal_speed hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀ne hc0
      ⟨2 * Real.sqrt (1 - a), hc, fun c' U V hW hn =>
        Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hW hn⟩ η hη]
      with t h x hx0 hx
    exact h x (by rw [abs_of_nonneg hx0]; exact hx)
  -- `S ≤ 2`
  obtain ⟨x₁, hx₁⟩ := u_le_exp hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀supp
  have hup : ∀ c ∈ spreadSet u v, c ≤ 2 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    have hlim : Tendsto (fun t : ℝ => exp (-((c - 2) * t - x₁))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (c - 2) * t - x₁) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x₁) (tendsto_id.const_mul_atTop (by linarith))
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    obtain ⟨t, ht, hconv, hsmall⟩ := ((eventually_ge_atTop 1).and ((hc.2 (1 / 2)
      (by norm_num)).and (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
    have h1 := hconv (c * t) (by have := hc.1; positivity) le_rfl
    have h2 := hx₁ t (by linarith) (c * t)
    have e : -(c * t - 2 * t - x₁) = -((c - 2) * t - x₁) := by ring
    rw [e] at h2
    have := neg_abs_le (u t (c * t) - 1)
    have := abs_nonneg (v t (c * t))
    linarith
  have hne : (spreadSet u v).Nonempty :=
    ⟨Real.sqrt (1 - a), hlow _ hsa (by linarith)⟩
  have hbdd : BddAbove (spreadSet u v) := ⟨2, hup⟩
  set c₂ := sSup (spreadSet u v) with hc₂
  have hlub : IsLUB (spreadSet u v) c₂ := isLUB_csSup hne hbdd
  have hc₂a : 2 * Real.sqrt (1 - a) ≤ c₂ := by
    refine le_of_forall_lt fun c hc => ?_
    by_cases hc0 : c ≤ 0
    · exact lt_of_le_of_lt hc0 (lt_of_lt_of_le hsa (hlub.1 (hlow _ hsa (by linarith))))
    push Not at hc0
    exact lt_of_lt_of_le (by linarith) (hlub.1 (hlow ((c + 2 * Real.sqrt (1 - a)) / 2)
      (by linarith) (by linarith)))
  have hc₂2 : c₂ ≤ 2 := csSup_le hne hup
  -- alternative (1) with `c₁ = 2√(rd)`
  have hv1 : ∃ M : ℝ, ∀ x, |v 0 x * Real.exp (lambdaV d r (2 * Real.sqrt (r * d)) * x)| ≤ M := by
    have hc0 : 0 < 2 * Real.sqrt (r * d) := by linarith
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
      hv₀supp.isCompact.isBounded
    refine ⟨exp (lambdaV d r (2 * Real.sqrt (r * d)) * |R|), fun x => ?_⟩
    rw [(hsol.2.2.2.2.2.1 x).2]
    by_cases hx : x ∈ tsupport v₀
    · have h1 := hR hx
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
      rw [abs_mul, abs_of_nonneg (hv₀I x).1, abs_of_pos (exp_pos _)]
      have h2 : exp (lambdaV d r (2 * Real.sqrt (r * d)) * x) ≤
          exp (lambdaV d r (2 * Real.sqrt (r * d)) * |R|) := by
        apply exp_le_exp.2
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self x, le_abs_self R])
          (lambdaV_pos hd hr hc0).le
      calc v₀ x * exp (lambdaV d r (2 * Real.sqrt (r * d)) * x)
          ≤ 1 * exp (lambdaV d r (2 * Real.sqrt (r * d)) * |R|) :=
            mul_le_mul (hv₀I x).2 h2 (exp_pos _).le zero_le_one
        _ = _ := one_mul _
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]; exact (exp_pos _).le
  have hf := thm1_2_core hd hr ha₀ ha₁ hb le_rfl hc₂a (by linarith) hu₀I hv₀I hsol hlub
    (Or.inl hv1)
  have hNc₂ : cNlp d r a ≤ c₂ := cNlp_le_of_fSpeed_le ha₁ hrd₁.le hrd₂.le hc₂a hf
  refine ⟨cNlp_eq d r a, cNlp_lt_two ha₀.le ha₁ hrd₁ hrd₂, fun ε hε hεN η hη => ?_,
    fun ε hε _ η hη => ?_, extinction_ahead hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀supp
      hv₀supp hrd₁.le⟩
  · obtain ⟨s, hs, hs2, -⟩ := hlub.exists_between (show cNlp d r a - ε < c₂ by linarith)
    have hmemS := spreadSet_mono hs (show 0 < cNlp d r a - ε by linarith) hs2.le
    filter_upwards [hmemS.2 η hη] with t h x hx0 hx
    exact h x hx0 hx.le
  · obtain ⟨c', hc', hW⟩ := hNP
    exact secondLimit hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hu₀supp hv₀ne hrd₁
      ⟨c', by linarith, hW⟩ (Or.inr (by linarith)) ε hε η hη

end ReactionDiffusionLib.Proof.GirardinLam

end
