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
# Lower bound on a right half-line (`b > 1`)

The least speed `c⋆` need not be attained: from `hlt` at `c` one gets `c < c⋆`, and we work at
`c'' = (c + c⋆)/2 ∈ (c, c⋆)`. By the lower semicontinuity of the least speed
(`not_nn_of_params_near`) the normal form `(r', a', b')` of the `F_{−δ}` system has no nonnegative
wave of speed `≤ c''` for small `δ > 0`; `exists_boundaryProfile` gives its boundary profile, which,
rescaled back (`U_L(ξ) = (1−δ)Ũ(√(1−δ)ξ)`, `V_L(ξ) = (1+2δ)Ṽ(√(1−δ)ξ)`), solves the `F_{−δ}` wave
system at speed `c_F = c''√(1−δ) ≥ c` on `(−∞, 0)`. With `p = min(δ/a, 2δ v_min)`, `v_min = V_L(ξ₁)`
where `bU_L > 1` on `(−∞, ξ₁]` (as `U_L(−∞) = 1 − δ > 1/b`), the core lemma
`lvClassical_ge_boundaryProfile` applies once `u(t, X₀) > 1 − δ` and `v(t, X₀) < min(1, p)`.

The boundary behaviour `(u, v)(t, X₀) → (1, 0)` is a hypothesis here (it comes from the hair-trigger
cone and the Liouville step, `SpreadingLower`).

## Main statements

* `exists_right_lower_bound`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Competition.Internal.Wave

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Lower bound on a right half-line (`b > 1`).** If every nonnegative wave has speed `> c > 0`
and `(u, v)(t, X₀) → (1, 0)`, then `u` is bounded below by a positive constant on `X₀ ≤ x ≤ ct − K`
for large `t`. -/
theorem exists_right_lower_bound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c : ℝ} (hc : 0 < c)
    (hlt : ∀ (c' : ℝ) (U V : ℝ → ℝ), IsLVTravelingWave d r a b c' U V →
      (∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) → c < c')
    {X₀ : ℝ} (hX : Tendsto (fun t => u t X₀) atTop (𝓝 1) ∧
      Tendsto (fun t => v t X₀) atTop (𝓝 0)) :
    ∃ κ > (0 : ℝ), ∃ T K : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x, X₀ ≤ x → x ≤ c * t - K → κ ≤ u t x := by
  have hb0 : 0 < b := by linarith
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
  -- lower semicontinuity of the least speed at `c''`
  obtain ⟨ρ, hρ, hnear⟩ := not_nn_of_params_near hd hr ha₀ ha₁ hb0 hlt''
  set ρ' := min ρ (min ((1 - a) / 2) (min ((b - 1) / 2) (min (a / 2) (r / 2)))) with hρ'
  have hρ'0 : 0 < ρ' := lt_min hρ (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (by linarith))))
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_delta_params_near r a b hρ'0)
  -- the choice of `δ`
  have hcc : 0 < 1 - (c / c'') ^ 2 := by
    have h1 : c / c'' < 1 := (div_lt_one hc''0).2 hc''c
    have h2 : 0 < c / c'' := div_pos hc hc''0
    nlinarith
  have hbb : 0 < 1 - 1 / b := by
    have : 1 / b < 1 := (div_lt_one hb0).2 hb
    linarith
  set δ := min (min (ε₁ / 2) (1 / 4)) (min (1 - (c / c'') ^ 2) ((1 - 1 / b) / 2)) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min (by linarith) (by norm_num)) (lt_min hcc (by linarith))
  have hδε : δ < ε₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hδ4 : δ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hδc : δ ≤ 1 - (c / c'') ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδb : δ < 1 - 1 / b := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (by linarith)
  have hb1δ : 1 < b * (1 - δ) := by
    have h1 : 1 / b < 1 - δ := by linarith
    rw [div_lt_iff₀ hb0] at h1
    linarith
  obtain ⟨hR, hA, hB⟩ := hball (show dist (-δ) 0 < ε₁ by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hδ0]; exact hδε)
  set r' := deltaR r (-δ)
  set a' := deltaA a (-δ)
  set b' := deltaB b (-δ)
  have hρ'ρ : ρ' ≤ ρ := min_le_left _ _
  have hρ'a : ρ' ≤ (1 - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ'b : ρ' ≤ (b - 1) / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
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
  have hb'1 : 1 < b' := by linarith
  have hb'0 : 0 < b' := by linarith
  have hus' : lvUStar a' b' = 1 := by simp [lvUStar, hb'1.le]
  have hvs' : lvVStar a' b' = 0 := by simp [lvVStar, hb'1.le]
  -- no nonnegative wave of the normal form at speed `c''`, hence a boundary profile
  have hno := hnear r' a' b' (hR.trans_le hρ'ρ) (hA.trans_le hρ'ρ) (hB.trans_le hρ'ρ) c'' le_rfl
  obtain ⟨Ut, Pt, Vt, Qt, hUtc, hPtc, hVtc, hQtc, hsolt, hUt0, hVt0, hUtanti, hVtmono, hbt,
    hUtlim, -⟩ := exists_boundaryProfile hd hr'0 ha'0 ha'1 hb'0 hc''0 hno
  rw [hus'] at hbt hUtlim
  rw [hvs'] at hbt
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
  have hUtb : ∀ y ≤ (0 : ℝ), 0 ≤ Ut y ∧ Ut y ≤ 1 := fun y hy => by
    rcases hy.lt_or_eq with hy | rfl
    · exact ⟨(hbt y hy).1.le, (hbt y hy).2.1⟩
    · rw [hUt0]; exact ⟨le_rfl, zero_le_one⟩
  have hVtb : ∀ y ≤ (0 : ℝ), 0 ≤ Vt y := fun y hy => by
    rcases hy.lt_or_eq with hy | rfl
    · exact (hbt y hy).2.2.1.le
    · rw [hVt0]; exact zero_le_one
  have hUL0 : UL 0 = 0 := by simp only [hUL, mul_zero, hUt0]
  have hULb : ∀ ξ ≤ 0, 0 ≤ UL ξ ∧ UL ξ ≤ 1 - δ := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := hUtb _ (hsx ξ hξ)
    simp only [hUL]
    constructor
    · exact mul_nonneg hm1.le h1
    · have := mul_le_mul_of_nonneg_left h2 hm1.le; linarith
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
  have hULlim : Tendsto UL atBot (𝓝 (1 - δ)) := by
    have := (hUtlim.comp (tendsto_id.const_mul_atBot hs0)).const_mul (1 + -δ)
    simp only [mul_one] at this
    rw [show (1 : ℝ) - δ = 1 + -δ by ring]
    exact this
  -- `ξ₁` and `v_min`
  obtain ⟨ξ₁', hξ₁'⟩ := eventually_atBot.1 (hULlim.eventually (lt_mem_nhds
    (show 1 / b < 1 - δ by linarith)))
  set ξ₁ := min ξ₁' (-1) with hξ₁
  have hξ₁0 : ξ₁ < 0 := (min_le_right _ _).trans_lt (by norm_num)
  have hbig : ∀ ξ ≤ ξ₁, 1 < b * UL ξ := fun ξ hξ => by
    have := hξ₁' ξ (hξ.trans (min_le_left _ _))
    rw [div_lt_iff₀ hb0] at this
    linarith
  set vmin := VL ξ₁ with hvmin
  have hvmin0 : 0 < vmin := mul_pos hm2 (hbt _ (hsx' ξ₁ hξ₁0)).2.2.1
  set p := min (δ / a) (2 * δ * vmin) with hp
  have hp0 : 0 < p := lt_min (div_pos hδ0 ha₀) (by positivity)
  have hap : a * p ≤ δ := by
    have := mul_le_mul_of_nonneg_left (min_le_left (δ / a) (2 * δ * vmin)) ha₀.le
    rwa [mul_div_cancel₀ _ ha₀.ne'] at this
  have hpv : p ≤ 2 * δ * vmin := min_le_right _ _
  have hpos : ∀ ξ < 0, 0 ≤ 2 * δ * VL ξ + p * (2 * VL ξ + p + b * UL ξ - 1) := by
    intro ξ hξ
    have hV := hVLnn ξ hξ.le
    have hU := (hULb ξ hξ.le).1
    rcases le_or_gt 1 (b * UL ξ) with h1 | h1
    · have := mul_nonneg hp0.le (show 0 ≤ 2 * VL ξ + p + b * UL ξ - 1 by linarith)
      have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hδ0.le) hV
      linarith
    · have hξξ : ξ₁ < ξ := by
        by_contra hle
        push Not at hle
        linarith [hbig ξ hle]
      have hVv : vmin ≤ VL ξ := hVLmono (show ξ₁ ∈ Iic 0 from hξ₁0.le)
        (show ξ ∈ Iic 0 from hξ.le) hξξ.le
      have hbU : 0 ≤ b * UL ξ := mul_nonneg hb0.le hU
      have h2 : -p ≤ p * (2 * VL ξ + p + b * UL ξ - 1) := by
        have := mul_nonneg hp0.le (show 0 ≤ 2 * VL ξ + p + b * UL ξ by linarith)
        have e : p * (2 * VL ξ + p + b * UL ξ - 1) = p * (2 * VL ξ + p + b * UL ξ) - p := by
          ring
        linarith
      have h3 : 2 * δ * vmin ≤ 2 * δ * VL ξ :=
        mul_le_mul_of_nonneg_left hVv (by linarith)
      linarith
  -- boundary behaviour at `x = X₀`
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hX.1.eventually (lt_mem_nhds
    (show 1 - δ < 1 by linarith))).and (hX.2.eventually (gt_mem_nhds
    (show (0 : ℝ) < min 1 p from lt_min one_pos hp0))))
  set T := max T₁ 0 with hT
  have hT0 : 0 ≤ T := le_max_right _ _
  have hcore := lvClassical_ge_boundaryProfile hd hr ha₀.le hb0.le hu₀I hv₀I hsol
    (δ := δ) (cF := cF) (p := p) (X₀ := X₀) hT0
    (by change Continuous (fun x => (1 + -δ) * Ut (s * x)); fun_prop)
    (by change Continuous (fun x => (1 + -δ) * s * Pt (s * x)); fun_prop)
    (by change Continuous (fun x => (1 - 2 * -δ) * Vt (s * x)); fun_prop)
    (by change Continuous (fun x => (1 - 2 * -δ) * s * Qt (s * x)); fun_prop)
    hprof hUL0 (fun ξ hξ => ⟨(hULb ξ hξ).1, (hULb ξ hξ).2.trans (by linarith)⟩) hVLnn
    (by rw [hVL0]; linarith) hp0.le hap hpos
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hT₁ t ((le_max_left _ _).trans ht)
      refine ⟨fun ξ hξ => (hULb ξ hξ).2.trans h1.le, fun ξ hξ => h2.le.trans ?_⟩
      exact min_le_min le_rfl (by linarith [hVLnn ξ hξ]))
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
