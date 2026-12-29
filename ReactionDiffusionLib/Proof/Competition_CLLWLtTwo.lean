/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Competition.LVWaveNotThinOfTwoLe
import ReactionDiffusionLib.Competition.Internal.CLLW.Attainment
import ReactionDiffusionLib.Competition.Internal.CLLW.FastTail
import ReactionDiffusionLib.Competition.Internal.CLLW.StrictMono
import ReactionDiffusionLib.Competition.Internal.CLLW.TailDichotomy
import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit

/-!
# Provider of the note's Theorem 3.4 (`c⋆ < 2`)

Registered in `frozen-manifest.json` as the provider of the frozen theorem
`ReactionDiffusionLib.Competition.cLLW_lt_two`; it exports
`ReactionDiffusionLib.Proof.cLLW_lt_two` with exactly the type of that statement.

Proof (Theorem 3.4 of the note). Let `c⋆ ∈ [2√(1 − a), 2]` be the least speed of monotone waves,
attained by a monotone wave `(U, V)` (Lemma 3.1). If `c⋆ < 2`, the wave has `U' < 0 < V'`
(Lemma 3.6) and `U, V ≥ 0`. If `c⋆ = 2`, then `c⋆ > 2√(1 − a)` since `a > 0`, so
`U'/U → −λ₊(2) = −(1 + √a) < −1 = −ν(2)` (Proposition 3.2), hence `U(ξ)e^{ξ} → 0`; this
contradicts the sealed Lemma 3.3 (`lvWave_not_thin_of_two_le`).

## References

* K.-Y. Lam, note "`c_LLW < 2`" (December 2026), Theorem 3.4.
-/

public section

namespace ReactionDiffusionLib.Proof

open Filter Topology

/-- **Note, Theorem 3.4 (provider), `c⋆ < 2`.** Some speed `0 < c < 2` carries a traveling wave
with `U, V ≥ 0` and `U' < 0 < V'`. -/
theorem cLLW_lt_two {d r a b : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) :
    ∃ c, 0 < c ∧ c < 2 ∧ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨cS, hlo, hhi, ⟨U, V, hw, hU, hV, hUb, hVb⟩, hmin⟩ :=
    Competition.Internal.exists_least_monotone_lvWave_speed hd hr ha₀ ha₁ hb₀
  obtain ⟨-, -, hv0, -, -⟩ := Competition.Internal.Wave.lvStar_bounds ha₀ ha₁ hb₀
  have hsq : Real.sqrt (1 - a) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have hpos : 0 < cS := (mul_pos two_pos (Real.sqrt_pos.2 (by linarith))).trans_le hlo
  rcases lt_or_eq_of_le hhi with hlt | heq
  · exact ⟨cS, hpos, hlt, U, V, hw, fun ξ ↦ ⟨(hUb ξ).1, hv0.trans (hVb ξ).1⟩,
      Competition.Internal.lvWave_deriv_strict_of_monotone hd hr ha₀ ha₁ hb₀ hw hU hV hUb hVb⟩
  · exfalso
    subst heq
    have hfast := Competition.Internal.minimal_lvWave_fast_tail_aux hd hr ha₀ ha₁ hb₀
      (by linarith) hmin hw hU hV hUb hVb
    have hν : ((2 : ℝ) - Real.sqrt (2 ^ 2 - 4)) / 2 = 1 := by norm_num
    have hlam : 0 < Real.sqrt ((2 : ℝ) ^ 2 - 4 * (1 - a)) := Real.sqrt_pos.2 (by nlinarith)
    have hUd : Differentiable ℝ U := hw.1.differentiable (by norm_num)
    have h0 := Competition.Internal.tendsto_mul_exp_zero_of_logDeriv (ν := 1) hUd
      (Competition.Internal.lvWave_U_pos ha₀ ha₁ hw hUb) hfast (by
        set s := Real.sqrt ((2 : ℝ) ^ 2 - 4 * (1 - a)); linarith)
    refine Competition.lvWave_not_thin_of_two_le hd hr ha₀ ha₁ hb₀ le_rfl hw hU hV hUb hVb ?_
    rw [hν]
    exact h0

end ReactionDiffusionLib.Proof

end
