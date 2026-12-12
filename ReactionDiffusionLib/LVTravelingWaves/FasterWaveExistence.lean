/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveFromSuper

/-!
# Lotka–Volterra waves at every faster speed

Let `(U₀, V₀)` be a wave `IsLVTravelingWave d r a b c₀ U₀ V₀` with `U₀' < 0 < V₀'` (strict
monotonicity of the given wave is a hypothesis), and let `c > c₀`, with `0 < λ < Λ` the roots of
`s² − cs + (1 − a)`. Then there is `β₀ > b` (`β₀ < 1` if `b < 1`) such that for every
`β ∈ [b, β₀]` there is a wave `IsLVTravelingWave d r a β c U V` with `U` nonincreasing, `V`
nondecreasing, `0 ≤ U`, `0 ≤ V ≤ 1`, and `κe^{−λξ} ≤ U ≤ Ce^{−λξ}` on a right half-line.

The wave is obtained by monotone iteration between the subsolution of `FasterWaveSubsolution`
and the supersolutions of `FasterWaveSuperBGtOneConsts` (`b > 1`) and
`FasterWaveSuperBLtOneConsts` (`b < 1`). For the general theory of travelling waves of monotone
systems see Volpert–Volpert–Volpert (1994); the proof here is self-contained.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- The conclusion for one `β`: a monotone wave at speed `c` with `U ≍ e^{−λξ}`. -/
@[expose] def HasMonotoneLVWave (d r a β c lam : ℝ) : Prop :=
  ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a β c U V ∧ Antitone U ∧ Monotone V ∧
    (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ ∧ V ξ ≤ 1) ∧
    ∃ κ C ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ →
      κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ))

/-- **Faster waves, case `b > 1`.** -/
theorem exists_fasterWave_of_one_lt {d r a b c₀ c lam Lam : ℝ} {U₀ V₀ : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (ha1 : a < 1) (hb : 1 < b) (hcc : c₀ < c) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (hW : IsLVTravelingWave d r a b c₀ U₀ V₀) (hmono : ∀ ξ, deriv U₀ ξ < 0 ∧ 0 < deriv V₀ ξ) :
    ∃ β₀, b < β₀ ∧ ∀ β, b ≤ β → β ≤ β₀ → HasMonotoneLVWave d r a β c lam := by
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds hW hmono
  obtain ⟨he1, he2⟩ := lvWave_coopForm hW
  obtain ⟨hU1, hU2⟩ := hasDerivAt_of_contDiff_two hW.1
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two hW.2.1
  obtain ⟨s₁, ξR, CU, ν₀, M₀, hs₁, hR, hCU, hν₀, hM⟩ :=
    lvWave_right_riccati_decay hd hr ha0.le ha1 (by linarith) hcc hsum hprod hlam hLam hW hmono
  obtain ⟨μ, hμ0, ξL, hμ⟩ := lvWave_left_riccati hd hr hb hW hmono
  have hUbot : Tendsto U₀ atBot (𝓝 1) := hus ▸ hW.2.2.2.2.1
  obtain ⟨η, hη0, hη1, Ub, Wb, hUb, hUa, hWa, hbd, hlow, hdec, hWt, β₀, hβ₀, hWb⟩ :=
    exists_fasterWave_kinkSuper_of_one_lt (U0' := deriv U₀) (U0'' := deriv (deriv U₀))
        (W0 := fun x => 1 - V₀ x)
      (W0' := fun x => -deriv V₀ x) (W0'' := fun x => -deriv (deriv V₀) x)
      hd hr ha0.le ha1 hb hcc hsum hprod hlam hLam hU1 hU2
      (fun x => by simpa using (hV1 x).const_sub 1) (fun x => (hV2 x).neg) he1 he2
      (fun x => (hbU x).1.le) (fun x => hus ▸ (hbU x).2.le)
      (fun x => by linarith [(hbV x).2]) (fun x => by linarith [hvs ▸ (hbV x).1])
      (fun x => (hmono x).1) (fun x => by linarith [(hmono x).2]) hUbot hW.2.2.2.2.2.2.1
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hW.2.2.2.2.2.2.2)
      hs₁ hR hCU hν₀ hM hμ0 (fun x hx => by have := hμ x hx; simp only [sub_sub_cancel]; linarith)
  refine ⟨β₀, hβ₀, fun β hβ hβ' =>
      hasMonotoneLVWave_of_kinkSuper hd hr ha0 ha1 (by linarith) hsum hprod hlam hLam
    hη0 hη1 hUb (hWb β hβ hβ') hUa hWa (fun x => ⟨(hbd x).1, by linarith [(hbd x).2.1],
      (hbd x).2.2⟩) hlow hdec hWt (fun h => absurd h (by linarith))⟩

/-- **Faster waves, case `b < 1`.** -/
theorem exists_fasterWave_of_lt_one {d r a b c₀ c lam Lam : ℝ} {U₀ V₀ : ℝ → ℝ}
    (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb : b < 1) (hcc : c₀ < c)
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (hW : IsLVTravelingWave d r a b c₀ U₀ V₀) (hmono : ∀ ξ, deriv U₀ ξ < 0 ∧ 0 < deriv V₀ ξ) :
    ∃ β₀, b < β₀ ∧ β₀ < 1 ∧ ∀ β, b ≤ β → β ≤ β₀ → HasMonotoneLVWave d r a β c lam := by
  have hab : 0 < 1 - a * b := by nlinarith
  have hus : lvUStar a b = (1 - a) / (1 - a * b) := by simp [lvUStar, not_le.2 hb]
  have hvs : lvVStar a b = (1 - b) / (1 - a * b) := by simp [lvVStar, not_le.2 hb]
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds hW hmono
  obtain ⟨he1, he2⟩ := lvWave_coopForm hW
  obtain ⟨hU1, hU2⟩ := hasDerivAt_of_contDiff_two hW.1
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two hW.2.1
  obtain ⟨s₁, ξR, CU, ν₀, M₀, hs₁, hR, hCU, hν₀, hM⟩ :=
    lvWave_right_riccati_decay hd hr ha0.le ha1 hb0.le hcc hsum hprod hlam hLam hW hmono
  have hus0 : 0 < lvUStar a b := by rw [hus]; exact div_pos (by linarith) hab
  have hus1 : lvUStar a b ≤ 1 := by
    rw [hus, div_le_one hab]; nlinarith
  have hvs0 : 0 < lvVStar a b := by rw [hvs]; exact div_pos (by linarith) hab
  have hba : (1 : ℝ) - b * a ≠ 0 := (by nlinarith : (0 : ℝ) < 1 - b * a).ne'
  have husw : lvUStar a b = 1 - a + a * (1 - lvVStar a b) := by
    rw [hus, hvs]; field_simp [hba]; ring
  have hwsu : 1 - lvVStar a b = b * lvUStar a b := by
    rw [hus, hvs]; field_simp [hba]; ring
  obtain ⟨η, hη0, hη1, Ub, Wb, hUb, hUa, hWa, hbd, hlow, hdec, hWt, hWv, β₀, hβ₀, hWb⟩ :=
    exists_fasterWave_kinkSuper_of_lt_one (U0' := deriv U₀) (U0'' := deriv (deriv U₀))
        (W0 := fun x => 1 - V₀ x)
      (W0' := fun x => -deriv V₀ x) (W0'' := fun x => -deriv (deriv V₀) x)
      (us := lvUStar a b) (ws := 1 - lvVStar a b) (vs := lvVStar a b)
      hd hr ha0.le ha1 hb0 hb hcc hsum hprod hlam hLam hU1 hU2
      (fun x => by simpa using (hV1 x).const_sub 1) (fun x => (hV2 x).neg) he1 he2
      (fun x => (hbU x).1.le) (fun x => (hbU x).2.le)
      (fun x => by linarith [(hbV x).2]) (fun x => by linarith [(hbV x).1])
      (fun x => (hmono x).1) (fun x => by linarith [(hmono x).2]) hW.2.2.2.2.1
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hW.2.2.2.2.2.1) hW.2.2.2.2.2.2.1
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hW.2.2.2.2.2.2.2)
      hus0 hus1 husw hwsu (by ring) hvs0 hs₁ hR hCU hν₀ hM
  refine ⟨min β₀ ((1 + b) / 2), lt_min hβ₀ (by linarith),
    (min_le_right _ _).trans_lt (by linarith), fun β hβ hβ' =>
    hasMonotoneLVWave_of_kinkSuper hd hr ha0 ha1 (by linarith) hsum hprod hlam hLam hη0 hη1 hUb
      (hWb β hβ (hβ'.trans (min_le_left _ _))) hUa hWa hbd hlow hdec hWt
      (fun _ => ⟨lvVStar a b / 2, half_pos hvs0, fun x => by linarith [hWv x]⟩)⟩

/-- **Lotka–Volterra waves at every faster speed.** -/
theorem exists_fasterWave {d r a b c₀ c lam Lam : ℝ} {U₀ V₀ : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b ≠ 1) (hcc : c₀ < c)
    (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (hW : IsLVTravelingWave d r a b c₀ U₀ V₀) (hmono : ∀ ξ, deriv U₀ ξ < 0 ∧ 0 < deriv V₀ ξ) :
    ∃ β₀, b < β₀ ∧ (b < 1 → β₀ < 1) ∧ ∀ β, b ≤ β → β ≤ β₀ → HasMonotoneLVWave d r a β c lam := by
  rcases lt_or_gt_of_ne hb1 with hb | hb
  · obtain ⟨β₀, h1, h2, h3⟩ :=
      exists_fasterWave_of_lt_one hd hr ha0 ha1 hb0 hb hcc hsum hprod hlam hLam hW hmono
    exact ⟨β₀, h1, fun _ => h2, h3⟩
  · obtain ⟨β₀, h1, h3⟩ :=
      exists_fasterWave_of_one_lt hd hr ha0 ha1 hb hcc hsum hprod hlam hLam hW hmono
    exact ⟨β₀, h1, fun h => absurd h (by linarith), h3⟩

end ReactionDiffusionLib.LV

end
