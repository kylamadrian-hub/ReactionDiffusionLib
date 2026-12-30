/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LS3SubPair
import ReactionDiffusionLib.Papers.GirardinLam.Internal.BoundaryProfile
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpeedLowerSemicont
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Rescale
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed

/-!
# Lower bound on a right half-line (`0 < b ≤ 1`)

As `LS3RightLower` (same construction), for `0 < b ≤ 1`, where the left state of (1.1) is the
coexistence state `(k₁, k₂) = ((1 − a)/(1 − ab), (1 − b)/(1 − ab))` (the case used for the
Liu–Liu–Lam papers, `Papers/LiuLiuLam/`). The normal form of `F_{−δ}` has
`b' = (1 − δ)b/(1 + 2δ) < 1` and left state with `(1 − δ)u⋆' = k₁ − δ(1 + 2a)/(1 − ab)`,
`(1 + 2δ)v⋆' = k₂ + δ(2 + b)/(1 − ab)`; `V_L ≥ (1 + 2δ)v⋆' > 0` gives `p` directly. The boundary
hypothesis is one-sided: `u(t, X₀) ≥ k₁ − ε`, `v(t, X₀) ≤ k₂ + ε` eventually, for every
`ε > 0`.

## Main statements

* `exists_right_lower_bound_le_one`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Competition.Internal.Wave

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Right lower bound (`0 < b ≤ 1`).** If every nonnegative wave has speed `> c > 0` and
`liminf u(t, X₀) ≥ k₁`, `limsup v(t, X₀) ≤ k₂`, then `u` is bounded below by a positive constant
on `X₀ ≤ x ≤ ct − K` for large `t`. -/
theorem exists_right_lower_bound_le_one (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb0 : 0 < b) (hb : b ≤ 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c : ℝ} (hc : 0 < c)
    (hlt : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c < c')
    {X₀ : ℝ} (hX : ∀ ε > (0 : ℝ), ∀ᶠ t in atTop, (1 - a) / (1 - a * b) - ε ≤ u t X₀ ∧
      v t X₀ ≤ (1 - b) / (1 - a * b) + ε) :
    ∃ κ > (0 : ℝ), ∃ T K : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, X₀ ≤ x → x ≤ c * t - K → κ ≤ u t x := by
  -- the least speed and `c'' ∈ (c, c⋆)`
  obtain ⟨cStar, -, -, hex, hmin⟩ := Competition.exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb0
  have hcS : c < cStar := by
    obtain ⟨U, V, hw, hn, -⟩ := hex cStar le_rfl
    exact hlt cStar U V hw hn
  set c'' := (c + cStar) / 2 with hc''
  have hc''c : c < c'' := by rw [hc'']; linarith
  have hc''0 : 0 < c'' := hc.trans hc''c
  have hlt'' : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c'' < c' := fun c' U V hw hn => by
    have := hmin c' U V hw hn
    rw [hc'']; linarith
  -- the lower bound at `c''`
  obtain ⟨ρ, hρ, hnear⟩ := not_nn_of_params_near hd hr ha₀ ha₁ hb0 hlt''
  set ρ' := min ρ (min ((1 - a) / 2) (min (b / 2) (min (a / 2) (r / 2)))) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (by linarith))))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_delta_params_near r a b hρ'0)
  -- the choice of `δ`
  have hcc : 0 < 1 - (c / c'') ^ 2 := by
    have h1 : c / c'' < 1 := (div_lt_one hc''0).2 hc''c
    have h2 : 0 < c / c'' := div_pos hc hc''0
    nlinarith
  set δ := min (min (ε₁ / 2) (1 / 4)) (1 - (c / c'') ^ 2) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) hcc
  have hδε : δ < ε₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 - (c / c'') ^ 2 := min_le_right _ _
  obtain ⟨hR, hA, hB⟩ := hball (show dist (-δ) 0 < ε₁ by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ0]; exact hδε)
  set r' := deltaR r (-δ)
  set a' := deltaA a (-δ)
  set b' := deltaB b (-δ)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'a : ρ' ≤ (1 - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'b : ρ' ≤ b / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _))
  have hρ'a0 : ρ' ≤ a / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hρ'r : ρ' ≤ r / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hR1, hR2⟩ := abs_lt.1 hR
  obtain ⟨hA1, hA2⟩ := abs_lt.1 hA
  obtain ⟨hB1, hB2⟩ := abs_lt.1 hB
  have hr'0 : 0 < r' := by linarith
  have ha'0 : 0 < a' := by linarith
  have ha'1 : a' < 1 := by linarith
  have hb'0 : 0 < b' := by linarith
  have hb'1 : b' < 1 := by
    simp only [b', deltaB]
    rw [div_lt_one (by linarith)]
    nlinarith
  have hab : a * b < 1 := by nlinarith
  have ha'b' : a' * b' = a * b := by
    simp only [a', b', deltaA, deltaB]
    have h1 : (1 : ℝ) - -(2 * δ) ≠ 0 := ne_of_gt (by linarith)
    have h2 : (1 : ℝ) + -δ ≠ 0 := ne_of_gt (by linarith)
    field_simp
  set us' := lvUStar a' b' with hus'
  set vs' := lvVStar a' b' with hvs'
  have hus'e : us' = (1 - a') / (1 - a' * b') := by
    simp only [hus', lvUStar, not_le.2 hb'1, ite_false]
  have hvs'e : vs' = (1 - b') / (1 - a' * b') := by
    simp only [hvs', lvVStar, not_le.2 hb'1, ite_false]
  obtain ⟨-, hus'1, -, -, hvs'pos⟩ := lvStar_bounds ha'0 ha'1 hb'0
  have hvs'0 : 0 < vs' := hvs'pos hb'1
  -- no nonnegative wave of the normal form at speed `c''`, hence a boundary profile
  have hno := hnear r' a' b' (hR.trans_le hρ'ρ) (hA.trans_le hρ'ρ) (hB.trans_le hρ'ρ) c'' le_rfl
  obtain ⟨Ut, Pt, Vt, Qt, hUtc, hPtc, hVtc, hQtc, hsolt, hUt0, hVt0, hUtanti, hVtmono, hbt,
    hUtlim, -⟩ := exists_boundaryProfile hd hr'0 ha'0 ha'1 hb'0 hc''0 hno
  -- rescale back to `F_{−δ}`
  have hδ1 : -1 < -δ := by linarith
  have hδ2 : -δ < 1 / 2 := by linarith
  set s := Real.sqrt (1 + -δ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hm1 : 0 < 1 + -δ := by linarith
  have hm2 : 0 < 1 - 2 * -δ := by linarith
  set UL : ℝ → ℝ := fun x => (1 + -δ) * Ut (s * x) with hUL
  set PL : ℝ → ℝ := fun x => (1 + -δ) * s * Pt (s * x) with hPL
  set VL : ℝ → ℝ := fun x => (1 - 2 * -δ) * Vt (s * x) with hVL
  set QL : ℝ → ℝ := fun x => (1 - 2 * -δ) * s * Qt (s * x) with hQL
  set cF := c'' * s with hcF
  have eU : rescaleU (-δ) UL = Ut := funext fun ξ => by
    simp only [rescaleU, hUL, ← hs]; field_simp
  have eP : rescaleP (-δ) PL = Pt := funext fun ξ => by
    simp only [rescaleP, hPL, ← hs]; field_simp
  have hne : (1 : ℝ) - -(2 * δ) ≠ 0 := ne_of_gt (by linarith)
  have eV : rescaleV (-δ) VL = Vt := funext fun ξ => by
    simp only [rescaleV, hVL, ← hs]; field_simp [hne]
  have eQ : rescaleQ (-δ) QL = Qt := funext fun ξ => by
    simp only [rescaleQ, hQL, ← hs]; field_simp [hne]
  have eS : ((fun ξ => ξ / s) ⁻¹' Iio (0 : ℝ)) = Iio 0 := by
    ext ξ; simp only [mem_preimage, mem_Iio]; exact div_neg_iff_of_pos hs0
  have ec : cF / s = c'' := by rw [hcF]; field_simp
  have hprof : IsLVDeltaSolOn d r a b (-δ) cF (Iio 0) UL PL VL QL := by
    rw [isLVSolOn_rescale_iff hδ1 hδ2, ← hs, eU, eP, eV, eQ, eS, ec]
    exact hsolt
  -- properties of the rescaled profile
  have hsx : ∀ ξ ≤ (0 : ℝ), s * ξ ≤ 0 := fun ξ hξ => mul_nonpos_of_nonneg_of_nonpos hs0.le hξ
  have hsx' : ∀ ξ < (0 : ℝ), s * ξ < 0 := fun ξ hξ => mul_neg_of_pos_of_neg hs0 hξ
  have hUtb : ∀ y ≤ (0 : ℝ), 0 ≤ Ut y ∧ Ut y ≤ us' := fun y hy => by
    rcases hy.lt_or_eq with hy | rfl
    · exact ⟨(hbt y hy).1.le, (hbt y hy).2.1⟩
    · rw [hUt0]; exact ⟨le_rfl, (lvStar_bounds ha'0 ha'1 hb'0).1.le⟩
  have hVtb : ∀ y ≤ (0 : ℝ), 0 ≤ Vt y := fun y hy => by
    rcases hy.lt_or_eq with hy | rfl
    · exact (hbt y hy).2.2.1.le
    · rw [hVt0]; exact zero_le_one
  have hUL0 : UL 0 = 0 := by simp only [hUL, mul_zero, hUt0]
  have hULb : ∀ ξ ≤ 0, 0 ≤ UL ξ ∧ UL ξ ≤ (1 - δ) * us' := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := hUtb _ (hsx ξ hξ)
    simp only [hUL]
    constructor
    · exact mul_nonneg hm1.le h1
    · have := mul_le_mul_of_nonneg_left h2 hm1.le
      linarith [show (1 + -δ) * us' = (1 - δ) * us' by ring]
  have hVtlow : ∀ y ≤ (0 : ℝ), vs' ≤ Vt y := fun y hy => by
    rcases hy.lt_or_eq with hy | rfl
    · exact (hbt y hy).2.2.2.1
    · rw [hVt0]; exact (lvStar_bounds ha'0 ha'1 hb'0).2.2.2.1.le
  have hVLnn : ∀ ξ ≤ 0, 0 ≤ VL ξ := fun ξ hξ => mul_nonneg hm2.le (hVtb _ (hsx ξ hξ))
  have hVL0 : VL 0 = 1 + 2 * δ := by simp only [hVL, mul_zero, hVt0]; ring
  have hVLmono : MonotoneOn VL (Iic 0) := fun x hx y hy hxy => by
    simp only [hVL]
    exact mul_le_mul_of_nonneg_left (hVtmono (show s * x ∈ Iic 0 from hsx x hx)
      (show s * y ∈ Iic 0 from hsx y hy) (mul_le_mul_of_nonneg_left hxy hs0.le)) hm2.le
  have hULanti : AntitoneOn UL (Iic 0) := fun x hx y hy hxy => by
    simp only [hUL]
    exact mul_le_mul_of_nonneg_left (hUtanti (show s * x ∈ Iic 0 from hsx x hx)
      (show s * y ∈ Iic 0 from hsx y hy) (mul_le_mul_of_nonneg_left hxy hs0.le)) hm1.le
  set vlow := (1 - 2 * -δ) * vs' with hvlow
  have hvlow0 : 0 < vlow := mul_pos hm2 hvs'0
  have hVLlow : ∀ ξ ≤ 0, vlow ≤ VL ξ := fun ξ hξ =>
    mul_le_mul_of_nonneg_left (hVtlow _ (hsx ξ hξ)) hm2.le
  set p := min (δ / a) (2 * δ * vlow) with hp
  have hp0 : 0 < p := lt_min (div_pos hδ0 ha₀) (by positivity)
  have hap : a * p ≤ δ := by
    have := mul_le_mul_of_nonneg_left (min_le_left (δ / a) (2 * δ * vlow)) ha₀.le
    rwa [mul_div_cancel₀ _ ha₀.ne'] at this
  have hpv : p ≤ 2 * δ * vlow := min_le_right _ _
  have hpos : ∀ ξ < 0, 0 ≤ 2 * δ * VL ξ + p * (2 * VL ξ + p + b * UL ξ - 1) := by
    intro ξ hξ
    have hV := hVLnn ξ hξ.le
    have hU := (hULb ξ hξ.le).1
    have hbU : 0 ≤ b * UL ξ := mul_nonneg hb0.le hU
    have h2 : -p ≤ p * (2 * VL ξ + p + b * UL ξ - 1) := by
      have := mul_nonneg hp0.le (show 0 ≤ 2 * VL ξ + p + b * UL ξ by linarith)
      have e : p * (2 * VL ξ + p + b * UL ξ - 1) = p * (2 * VL ξ + p + b * UL ξ) - p := by
        ring
      linarith
    have h3 : 2 * δ * vlow ≤ 2 * δ * VL ξ :=
      mul_le_mul_of_nonneg_left (hVLlow ξ hξ.le) (by linarith)
    linarith
  -- the left state of the normal form against `(k₁, k₂)`
  have hk₁ : (1 - δ) * us' = (1 - a) / (1 - a * b) - δ * (1 + 2 * a) / (1 - a * b) := by
    rw [hus'e, ha'b']
    simp only [a', deltaA]
    field_simp
    ring
  have hk₂ : (1 - 2 * -δ) * vs' = (1 - b) / (1 - a * b) + δ * (2 + b) / (1 - a * b) := by
    rw [hvs'e, ha'b']
    simp only [b', deltaB]
    field_simp
    ring
  -- boundary behaviour at `x = X₀`
  have hk0 : 0 < 1 - a * b := by linarith
  set εX := min (δ * (1 + 2 * a) / (1 - a * b)) (δ * (2 + b) / (1 - a * b)) / 2 with hεX
  have hεX0 : 0 < εX := by
    have : 0 < min (δ * (1 + 2 * a) / (1 - a * b)) (δ * (2 + b) / (1 - a * b)) :=
      lt_min (by positivity) (by positivity)
    rw [hεX]; linarith
  have hεX1 : εX < δ * (1 + 2 * a) / (1 - a * b) := by
    have h := min_le_left (δ * (1 + 2 * a) / (1 - a * b)) (δ * (2 + b) / (1 - a * b))
    have : 0 < δ * (1 + 2 * a) / (1 - a * b) := by positivity
    rw [hεX]; linarith
  have hεX2 : εX < δ * (2 + b) / (1 - a * b) := by
    have h := min_le_right (δ * (1 + 2 * a) / (1 - a * b)) (δ * (2 + b) / (1 - a * b))
    have : 0 < δ * (2 + b) / (1 - a * b) := by positivity
    rw [hεX]; linarith
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hX εX hεX0)
  set T := max T₁ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hcore := lvClassical_ge_boundaryProfile hd hr ha₀.le hb0.le hu₀I hv₀I hsol
    (δ := δ) (cF := cF) (p := p) (X₀ := X₀) hT0
    (by change Continuous (fun x => (1 + -δ) * Ut (s * x)); fun_prop)
    (by change Continuous (fun x => (1 + -δ) * s * Pt (s * x)); fun_prop)
    (by change Continuous (fun x => (1 - 2 * -δ) * Vt (s * x)); fun_prop)
    (by change Continuous (fun x => (1 - 2 * -δ) * s * Qt (s * x)); fun_prop)
    hprof hUL0 (fun ξ hξ => ⟨(hULb ξ hξ).1, (hULb ξ hξ).2.trans (by
      have := mul_le_mul_of_nonneg_left hus'1 (show (0 : ℝ) ≤ 1 - δ by linarith)
      linarith)⟩) hVLnn
    (by rw [hVL0]; linarith) hp0.le hap hpos
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hT₁ t ((le_max_left _ _).trans ht)
      have hm := (lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol t
        (hT0.trans ht) X₀).2.2
      refine ⟨fun ξ hξ => (hULb ξ hξ).2.trans (by linarith), fun ξ hξ => ?_⟩
      refine le_min hm ?_
      have := hVLlow ξ hξ
      linarith)
  -- conclusion
  have hcF : c ≤ cF := by
    have h1 : c / c'' ≤ s := by
      rw [hs]
      apply Real.le_sqrt_of_sq_le
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc''0.le
    rw [mul_div_cancel₀ _ hc''0.ne'] at h2
    rw [hcF]; linarith
  refine ⟨UL (-1), mul_pos hm1 (hbt _ (hsx' (-1) (by norm_num))).1, T, cF * T - X₀ + 1, hT0,
    fun t ht x hx hxc => ?_⟩
  have h1 := hcore t ht x hx
  have h2 : x - X₀ - cF * (t - T) ≤ -1 := by
    have : c * t ≤ cF * t := mul_le_mul_of_nonneg_right hcF (hT0.trans ht)
    linarith
  have h3 : min (x - X₀ - cF * (t - T)) 0 ≤ -1 := (min_le_left _ _).trans h2
  have h4 := hULanti (show min (x - X₀ - cF * (t - T)) 0 ∈ Iic 0 from min_le_right _ _)
    (show (-1 : ℝ) ∈ Iic 0 by norm_num) h3
  exact h4.trans h1

end GirardinLam.Internal

end
