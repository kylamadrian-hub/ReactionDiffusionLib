/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave
import ReactionDiffusionLib.Competition.Internal.Wave.MonotoneProfileWave
import ReactionDiffusionLib.Competition.Internal.Wave.SpeedLimit
import ReactionDiffusionLib.Competition.Internal.Wave.WaveOfTwoLe
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Sequences

/-!
# The minimal wave speed of the Lotka–Volterra competition system

The speeds of the nonnegative traveling waves connecting `(u⋆, v⋆)` to `(0, 1)` form a closed
half-line `[c⋆, ∞)` with `2√(1 − a) ≤ c⋆ ≤ 2`, and for every `c ≥ c⋆` there is a wave with
`U' < 0 < V'`.

The proof follows A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of
parabolic systems*, Chapter 3, §4.2: a wave of speed `c` is obtained as a limit of solutions of
half-line problems, which are constructed below an upper function. As upper functions we take
(1) a wave with `U' < 0 < V'` of a smaller speed, which gives the waves of all larger speeds;
(2) waves of speeds `c n → c⋆`, which give a wave of speed `c⋆`; (3) an arbitrary nonnegative
wave of speed `c`, which gives a wave with `U' < 0 < V'` of the same speed, so that `c ≥ c⋆`.

## Main statements

* `exists_lvWave_of_upperPairs`
* `exists_minimal_lvWave_speed`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

variable {d r a b : ℝ}

/-- **A wave from upper pairs.** If the speeds `c n ≥ c₁ > 0` converge to `c` and there is an
upper pair for every `c n`, then there is a traveling wave of speed `c` with `U, V ≥ 0` and
`U' < 0 < V'`. -/
theorem exists_lvWave_of_upperPairs (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) {c₁ cL : ℝ} (hc₁ : 0 < c₁) {c : ℕ → ℝ} (hcn : ∀ n, c₁ ≤ c n)
    (hc : Tendsto c atTop (𝓝 cL))
    (hB : ∀ n, ∃ Ub Vb : ℝ → ℝ, IsLVUpperPair d r a b (c n) Ub Vb) :
    ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b cL U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  obtain ⟨-, -, hv0, -, -⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have hex : ∀ n : ℕ, ∃ (β s x : ℝ) (U V : ℝ → ℝ), 0 < s ∧
      IsLVHalfLineSol d r a b (c n) (lvDerivBound d r b c₁) β s U V ∧ x ≤ β ∧
      V x = (1 + lvVStar a b) / 2 ∧ (n : ℝ) ≤ β - x := fun n => by
    obtain ⟨Ub, Vb, h⟩ := hB n
    exact exists_isLVHalfLineSol_far hd hr ha₀ ha₁ hb₀ hc₁ (hcn n) h n
  choose β s x U V hs hsol hx hVx hfar using hex
  obtain ⟨UL, VL, hprof, hV0⟩ := exists_isLVMonotoneProfile_of_tendsto hd ha₀ ha₁ hb₀ hc hs
    hsol hVx (tendsto_atTop_mono hfar tendsto_natCast_atTop_atTop)
  have hcL : 0 < cL := hc₁.trans_le (ge_of_tendsto' hc hcn)
  obtain ⟨hwave, hstrict⟩ := hprof.isLVTravelingWave hd hr ha₀ ha₁ hb₀ hcL hV0
  exact ⟨UL, VL, hwave, fun ξ => ⟨(hprof.2.2.2.2.2.2.1 ξ).1,
    hv0.trans (hprof.2.2.2.2.2.2.2 ξ).1⟩, hstrict⟩

/-- **Minimal wave speed of the Lotka–Volterra competition system.** For `d, r > 0`, `0 < a < 1`,
`b > 0` there is `c⋆ ∈ [2√(1 − a), 2]` such that (i) for every `c ≥ c⋆` there is a traveling wave
of speed `c` connecting `(u⋆, v⋆)` to `(0, 1)` with `U, V ≥ 0`, `U' < 0 < V'`; (ii) every
nonnegative traveling wave has speed `≥ c⋆`. -/
theorem exists_minimal_lvWave_speed (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) :
    ∃ cStar : ℝ, 2 * Real.sqrt (1 - a) ≤ cStar ∧ cStar ≤ 2 ∧
      (∀ c : ℝ, cStar ≤ c → ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
        (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ∧
      ∀ (c : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c U V → (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) →
        cStar ≤ c := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {c | ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ} := ⟨_, rfl⟩
  have hmem : ∀ c, c ∈ S ↔ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧ ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := fun c => by
    rw [hS]
    rfl
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 2 * Real.sqrt (1 - a) := ⟨_, rfl⟩
  have hc₁0 : 0 < c₁ := by
    rw [hc₁]
    exact mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have hlow : ∀ c ∈ S, c₁ ≤ c := by
    intro c hcS
    obtain ⟨U, V, hw, hnn, -⟩ := (hmem c).1 hcS
    exact hc₁ ▸ lvWave_two_mul_sqrt_le ha₀ ha₁ hb₀ hw hnn
  have h2 : (2 : ℝ) ∈ S := (hmem 2).2 (exists_lvWave_of_two_le hd hr ha₀ ha₁ hb₀ le_rfl)
  have hbdd : BddBelow S := ⟨c₁, hlow⟩
  have hne : S.Nonempty := ⟨2, h2⟩
  -- a member of `S` gives upper pairs for all larger speeds
  have hupper : ∀ c₀ ∈ S, ∀ c, c₀ ≤ c → ∃ Ub Vb : ℝ → ℝ, IsLVUpperPair d r a b c Ub Vb := by
    intro c₀ hc₀ c hc
    obtain ⟨U, V, hw, hnn, hst⟩ := (hmem c₀).1 hc₀
    exact ⟨U, V, lvWave_isLVUpperPair hd hr ha₀ ha₁ hb₀ hw hnn hc fun _ ξ =>
      ⟨(hst ξ).1.le, (hst ξ).2.le⟩⟩
  -- the infimum is attained
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  have hstar : sInf S ∈ S :=
    (hmem _).2 (exists_lvWave_of_upperPairs hd hr ha₀ ha₁ hb₀ hc₁0 (fun n => hlow _ (huS n)) hu
      fun n => hupper _ (huS n) _ le_rfl)
  have hstar1 : c₁ ≤ sInf S := hlow _ hstar
  refine ⟨sInf S, hc₁ ▸ hstar1, csInf_le hbdd h2, fun c hc => ?_, fun c U V hw hnn => ?_⟩
  · exact exists_lvWave_of_upperPairs hd hr ha₀ ha₁ hb₀ hc₁0 (c := fun _ => c)
      (fun _ => hstar1.trans hc) tendsto_const_nhds fun _ => hupper _ hstar c hc
  · have hcc : c₁ ≤ c := hc₁ ▸ lvWave_two_mul_sqrt_le ha₀ ha₁ hb₀ hw hnn
    refine csInf_le hbdd ((hmem c).2 ?_)
    exact exists_lvWave_of_upperPairs hd hr ha₀ ha₁ hb₀ hc₁0 (c := fun _ => c)
      (fun _ => hcc) tendsto_const_nhds fun _ =>
        ⟨U, V, lvWave_isLVUpperPair hd hr ha₀ ha₁ hb₀ hw hnn le_rfl fun h =>
          absurd h (lt_irrefl c)⟩

end ReactionDiffusionLib.Competition.Internal.Wave

end
