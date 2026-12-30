/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Papers.GirardinLam.Internal.RatioBounds
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveFacts
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave
import ReactionDiffusionLib.Competition.Internal.Wave.MinimalSpeed

/-!
# Upper semicontinuity of the minimal wave speed in the parameters

It replaces
the citation of Kan-on (1997), Lemma 4.2, in Girardin–Lam (arXiv:1803.00454v5), §4.1.4.

If the Lotka–Volterra system with `(d, r, a, b)`, `b > 1`, has a nonnegative wave of speed `c₀`,
then for every `c > c₀` and all `(r', a', b')` close enough to `(r, a, b)` it has a nonnegative,
strictly monotone wave of speed `c`. Proof: the strictly monotone wave `(U, V)` of `(r, a, b)` at
speed `c₀' = (c₀ + c)/2` (minimal-speed theorem) satisfies
`U'' + cU' + U(1 − U − a'V) = (c − c₀')U' + (a − a')UV` and
`dV'' + cV' + r'V(1 − V − b'U) = (c − c₀')V' + (r' − r)V(1 − V − bU) − r'(b' − b)UV`; by the
ratio bounds (`lvWave_ratio_bounds`) it is an upper pair for `(r', a', b')` at speed `c` once
`ρK(2 + b + r) ≤ c − c₀'`, and `exists_lvWave_of_upperPairs` gives the wave. The radius `ρ` also
keeps `r' > 0`, `0 < a' < 1`, `b' > 1`.

## Main statements

* `exists_lvWave_of_params_near`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition.Internal.Wave

variable {d r a b : ℝ}

/-- **Upper semicontinuity of the least speed of nonnegative waves in `(r, a, b)`
(`b > 1`). -/
theorem exists_lvWave_of_params_near (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) {c₀ c : ℝ} (hc : c₀ < c)
    (h₀ : ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c₀ U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) :
    ∃ ρ > (0 : ℝ), ∀ r' a' b' : ℝ, |r' - r| < ρ → |a' - a| < ρ → |b' - b| < ρ →
      ∃ U V : ℝ → ℝ, IsLVTravelingWave d r' a' b' c U V ∧ (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
        ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ := by
  have hb0 : 0 < b := by linarith
  obtain ⟨U₀, V₀, hw₀, hnn₀⟩ := h₀
  have hc₀ := lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hw₀ hnn₀
  set c' := (c₀ + c) / 2 with hc'
  obtain ⟨U, V, hw, -, hmono⟩ := exists_strictMono_lvWave_of_nn hd hr ha₀ ha₁ hb0
    ⟨U₀, V₀, hw₀, hnn₀⟩ (show c₀ ≤ c' by linarith)
  obtain ⟨K, hK⟩ := lvWave_ratio_bounds hd hr ha₀ ha₁ hb
    (show 2 * Real.sqrt (1 - a) < c' by linarith) hw hmono
  obtain ⟨-, -, hUb, hVb⟩ := LV.lvWave_bounds hw hmono
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  rw [hus] at hUb
  rw [hvs] at hVb
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set δ := c - c' with hδ
  have hδ0 : 0 < δ := by rw [hδ, hc']; linarith
  set S := 2 + b + r with hS
  have hS1 : 1 ≤ S := by rw [hS]; linarith
  set ρ := min (min (r / 2) (min (a / 2) ((1 - a) / 2))) (min ((b - 1) / 2)
    (min 1 (δ / (K' * S)))) with hρ
  have hρ0 : 0 < ρ := by
    have h1 : 0 < δ / (K' * S) := by positivity
    refine lt_min (lt_min (by positivity) (lt_min (by positivity) (by linarith)))
      (lt_min (by linarith) (lt_min one_pos h1))
  have hρr : ρ ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ a / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρa' : ρ ≤ (1 - a) / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρb : ρ ≤ (b - 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρδ : ρ ≤ δ / (K' * S) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρKS : ρ * K' * S ≤ δ := by
    rw [le_div_iff₀ (by positivity)] at hρδ
    linarith [show ρ * (K' * S) = ρ * K' * S by ring]
  have hρK : ρ * K' ≤ δ := by
    have : ρ * K' ≤ ρ * K' * S := le_mul_of_one_le_right (by positivity) hS1
    linarith
  refine ⟨ρ, hρ0, fun r' a' b' hr' ha' hb' => ?_⟩
  obtain ⟨hr'1, hr'2⟩ := abs_lt.1 hr'
  obtain ⟨ha'1, ha'2⟩ := abs_lt.1 ha'
  obtain ⟨hb'1, hb'2⟩ := abs_lt.1 hb'
  have hr'0 : 0 < r' := by linarith
  have ha'0 : 0 < a' := by linarith
  have ha'l : a' < 1 := by linarith
  have hb'g : 1 < b' := by linarith
  have hb'0 : 0 < b' := by linarith
  have hus' : lvUStar a' b' = 1 := by simp [lvUStar, hb'g.le]
  have hvs' : lvVStar a' b' = 0 := by simp [lvVStar, hb'g.le]
  obtain ⟨hU2, hV2, hUeq, hVeq, tUm, tVm, -, tVp⟩ := hw
  rw [hus] at tUm
  rw [hvs] at tVm
  have hup : IsLVUpperPair d r' a' b' c U V := by
    refine ⟨hU2.differentiable (by norm_num), hU2.differentiable_deriv_two,
      hV2.differentiable (by norm_num), hV2.differentiable_deriv_two,
      fun x => ⟨(hUb x).1, (hUb x).2.le⟩, fun x => ⟨(hVb x).1.le, (hVb x).2⟩,
      fun x => ?_, fun x => ?_, by rw [hus']; exact tUm, by rw [hvs']; exact tVm, tVp⟩
    · -- the `U`-inequality
      obtain ⟨k1, -, -⟩ := hK x
      have hA0 : 0 ≤ U x * V x := mul_nonneg (hUb x).1.le (hVb x).1.le
      have hPu : 0 < -deriv U x := by linarith [(hmono x).1]
      have k1' : U x * V x ≤ K' * (-deriv U x) :=
        k1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hPu.le)
      have e : deriv (deriv U) x + c * deriv U x + U x * (1 - U x - a' * V x) =
          (c - c') * deriv U x + (a - a') * (U x * V x) := by
        linear_combination hUeq x
      rw [e]
      have t1 : (a - a') * (U x * V x) ≤ ρ * (U x * V x) :=
        mul_le_mul_of_nonneg_right (by linarith) hA0
      have t2 := mul_le_mul_of_nonneg_left k1' hρ0.le
      have t3 : ρ * K' * (-deriv U x) ≤ δ * (-deriv U x) :=
        mul_le_mul_of_nonneg_right hρK hPu.le
      have e2 : (c - c') * deriv U x = -(δ * (-deriv U x)) := by rw [hδ]; ring
      rw [e2]
      nlinarith
    · -- the `V`-inequality
      obtain ⟨-, k2, k3⟩ := hK x
      have hU0 := (hUb x).1
      have hV0 := (hVb x).1
      have hV1 := (hVb x).2
      have hA0 : 0 ≤ U x * V x := mul_nonneg hU0.le hV0.le
      have hPv := (hmono x).2
      have k2' : V x * (1 - V x) ≤ K' * deriv V x :=
        k2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hPv.le)
      have k3' : U x * V x ≤ K' * deriv V x :=
        k3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hPv.le)
      have e : d * deriv (deriv V) x + c * deriv V x + r' * V x * (1 - V x - b' * U x) =
          δ * deriv V x + (r' - r) * (V x * (1 - V x - b * U x)) -
            r' * (b' - b) * (U x * V x) := by
        rw [hδ]
        linear_combination hVeq x
      rw [e]
      -- `|(r' − r)·V(1 − V − bU)| ≤ ρ (V(1 − V) + b UV)`
      have hX : |V x * (1 - V x - b * U x)| ≤ V x * (1 - V x) + b * (U x * V x) := by
        have h1 : 0 ≤ V x * (1 - V x) := mul_nonneg hV0.le (by linarith)
        have h2 : 0 ≤ b * (U x * V x) := mul_nonneg hb0.le hA0
        have e3 : V x * (1 - V x - b * U x) = V x * (1 - V x) - b * (U x * V x) := by ring
        rw [e3, abs_le]
        constructor <;> linarith
      have t1 : -(ρ * (V x * (1 - V x) + b * (U x * V x))) ≤
          (r' - r) * (V x * (1 - V x - b * U x)) := by
        have h1 := neg_abs_le ((r' - r) * (V x * (1 - V x - b * U x)))
        rw [abs_mul] at h1
        have h2 : |r' - r| * |V x * (1 - V x - b * U x)| ≤
            ρ * (V x * (1 - V x) + b * (U x * V x)) :=
          mul_le_mul hr'.le hX (abs_nonneg _) hρ0.le
        linarith
      have t2 : V x * (1 - V x) + b * (U x * V x) ≤ K' * deriv V x + b * (K' * deriv V x) := by
        have := mul_le_mul_of_nonneg_left k3' hb0.le
        linarith
      have t3 := mul_le_mul_of_nonneg_left t2 hρ0.le
      have t4 : r' * (b' - b) * (U x * V x) ≤ (r + 1) * ρ * (U x * V x) := by
        have h1 : r' * (b' - b) ≤ (r + 1) * ρ :=
          (mul_le_mul_of_nonneg_left hb'2.le hr'0.le).trans
            (mul_le_mul_of_nonneg_right (by linarith) hρ0.le)
        exact mul_le_mul_of_nonneg_right h1 hA0
      have t5 := mul_le_mul_of_nonneg_left k3' (show 0 ≤ (r + 1) * ρ by positivity)
      have t6 : ρ * K' * S * deriv V x ≤ δ * deriv V x :=
        mul_le_mul_of_nonneg_right hρKS hPv.le
      have e4 : ρ * K' * S * deriv V x = ρ * (K' * deriv V x + b * (K' * deriv V x)) +
          (r + 1) * ρ * (K' * deriv V x) := by rw [hS]; ring
      linarith
  have hc0 : 0 < c := by
    have := Real.sqrt_nonneg (1 - a)
    linarith
  obtain ⟨W, Z, hw', hnn', hmono'⟩ := exists_lvWave_of_upperPairs hd hr'0 ha'0 ha'l hb'0
    (c₁ := c) (c := fun _ => c) hc0 (fun _ => le_rfl) tendsto_const_nhds
    (fun _ => ⟨U, V, hup⟩)
  exact ⟨W, Z, hw', hnn', hmono'⟩

end GirardinLam.Internal

end
