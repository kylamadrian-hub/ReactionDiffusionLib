/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.MovingBump

/-!
# Tools for the second component `v` (diffusion `d`)

* `scalar_comparisonD_rightHalf`: scalar comparison with diffusion `D` on a moving right half-line,
  from the pair comparison `compComparison_rightHalf` with a decoupled first equation.
* `lvClassical_v_pos`: `v₀ ≢ 0` gives `v > 0` for `t > 0` (spatial rescaling `x ↦ √d x` and
  `pos_propagates_halfSpace`).
* `bumpV_le_rightHalf`: a moving clamped cosine bump `ε e^{−cξ/(2d)} cos(ωξ)` stays below `v` on a
  moving half-line where `u ≤ (1 − μ)/b`.

## Main statements

* `scalar_comparisonD_rightHalf`, `lvClassical_v_pos`, `bumpV_le_rightHalf`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

/-- **Scalar comparison with diffusion `D` on a moving right half-line.** -/
theorem scalar_comparisonD_rightHalf {t₀ T₁ D : ℝ} (hD : 0 ≤ D) {r₁ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀)) {f : ℝ × ℝ → ℝ → ℝ} {w₁ w₂ : ℝ × ℝ → ℝ}
    (hlip : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ openRightHalf t₀ r₁, ∀ z z' : ℝ, |z| ≤ M →
      |z'| ≤ M → |f p z - f p z'| ≤ L * |z - z'|)
    (hc₁ : ContinuousOn w₁ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hc₂ : ContinuousOn w₂ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}, |w₁ p| ≤ M ∧ |w₂ p| ≤ M)
    (hsub : IsGenSubD D (fun _ => 0) f w₁ (openRightHalf t₀ r₁))
    (hsup : IsGenSuperD D (fun _ => 0) f w₂ (openRightHalf t₀ r₁))
    (hinit : ∀ x, r₁ t₀ ≤ x → w₁ (t₀, x) ≤ w₂ (t₀, x))
    (hleft : ∀ t ∈ Icc t₀ T₁, w₁ (t, r₁ t) ≤ w₂ (t, r₁ t)) :
    ∀ p ∈ closedRightHalf t₀ r₁, p.1 ≤ T₁ → w₁ p ≤ w₂ p := by
  have hO := isOpen_openRightHalf hr₁
  have h0sub : IsGenSubD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₂) (fun _ => 0)
      (openRightHalf t₀ r₁) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have h0sup : IsGenSuperD 1 (fun _ => 0) (frozenV (fun _ _ _ => (0 : ℝ)) w₁) (fun _ => 0)
      (openRightHalf t₀ r₁) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hasC21_const 0 _, fun p _ => by
      simp [parabolicOpD, frozenV]⟩
  have key := compComparison_rightHalf (t₀ := t₀) (T₁ := T₁) (d₁ := 1) (d₂ := D) hr₁
    (b₁ := fun _ => 0) (b₂ := fun _ => 0) (f₁ := fun _ _ _ => 0) (f₂ := fun p _ w => f p w)
    (u₁ := fun _ => 0) (v₁ := w₂) (u₂ := fun _ => 0) (v₂ := w₁) zero_le_one hD
    ⟨fun _ => ⟨0, fun _ _ _ => by simp⟩, fun _ => ⟨0, fun _ _ _ => by simp⟩,
      fun M _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩,
      fun M hM => by
        obtain ⟨L, hL⟩ := hlip M hM
        refine ⟨max L 0, fun p hp z z' w w' _ _ hw hw' => ?_⟩
        refine (hL p hp w w' hw hw').trans ?_
        have := abs_nonneg (z - z')
        have := abs_nonneg (w - w')
        nlinarith [le_max_left L 0, le_max_right L 0]⟩
    ⟨fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ => le_rfl⟩
    continuousOn_const hc₂ continuousOn_const hc₁
    (by
      obtain ⟨M, hM⟩ := hM
      exact ⟨M, fun p hp => ⟨(abs_nonneg _).trans (hM p hp).1 |>.trans_eq' (by simp),
        (hM p hp).2, (abs_nonneg _).trans (hM p hp).1 |>.trans_eq' (by simp), (hM p hp).1⟩⟩)
    ⟨h0sub, hsup⟩ ⟨h0sup, hsub⟩ (fun x hx => ⟨le_rfl, hinit x hx⟩)
    (fun t ht => ⟨le_rfl, hleft t ht⟩)
  exact fun p hp hpT => (key p hp hpT).2

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Positivity of `v`**: `v₀ ≢ 0` gives `v > 0` for `t > 0`. -/
theorem lvClassical_v_pos (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hv₀ne : v₀ ≠ 0) :
    ∀ t, 0 < t → ∀ x, 0 < v t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, 0 < v₀ x₀ := by
    by_contra h
    push Not at h
    exact hv₀ne (funext fun x => le_antisymm (h x) (hv₀I x).1)
  set s := Real.sqrt d with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  have hs2 : s * s = d := Real.mul_self_sqrt hd.le
  -- positivity near `t = 0`
  have hc0 : ContinuousWithinAt (Function.uncurry v) (Ici 0 ×ˢ univ) (0, x₀) :=
    hsol.2.1 _ ⟨le_rfl, trivial⟩
  have hv0x : Function.uncurry v (0, x₀) = v₀ x₀ := (hsol.2.2.2.2.2.1 x₀).2
  obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.1 hc0 (v₀ x₀ / 2) (by positivity)
  intro t ht x
  set t₁ := min (ε / 2) (t / 2) with ht₁
  have ht₁0 : 0 < t₁ := lt_min (by positivity) (by positivity)
  have ht₁t : t₁ < t := (min_le_right _ _).trans_lt (by linarith)
  have hpos1 : 0 < v t₁ x₀ := by
    have h := hball (show (t₁, x₀) ∈ Ici (0 : ℝ) ×ˢ univ from ⟨ht₁0.le, trivial⟩)
      (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_self, abs_zero,
          abs_of_pos ht₁0]
        exact max_lt ((min_le_left _ _).trans_lt (by linarith)) hε)
    rw [hv0x, Real.dist_eq, abs_lt] at h
    change 0 < Function.uncurry v (t₁, x₀)
    linarith [h.1]
  -- the rescaled function `W(t, y) = v(t, s y)`
  set W : ℝ × ℝ → ℝ := fun p => v p.1 (s * p.2) with hW
  have hOs : Ioi t₁ ×ˢ (univ : Set ℝ) ⊆ Ioi 0 ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi ht₁0.le) subset_rfl
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, s * p.2)) (Ioi t₁ ×ˢ univ) (Ioi 0 ×ˢ univ) :=
    fun p hp => ⟨ht₁0.trans hp.1, trivial⟩
  have hφ : Continuous fun p : ℝ × ℝ => (p.1, s * p.2) := by fun_prop
  have hWC21 : HasC21 W (fun p => deriv (fun σ => v σ (s * p.2)) p.1)
      (fun p => s * deriv (v p.1) (s * p.2)) (fun p => s * (s * deriv (deriv (v p.1)) (s * p.2)))
      (Ioi t₁ ×ˢ univ) := by
    have hlin : ∀ y : ℝ, HasDerivAt (fun y => s * y) s y := fun y => by
      simpa using (hasDerivAt_id y).const_mul s
    refine ⟨fun p hp => hV.hasDerivAt_t (p.1, s * p.2) (hmaps hp), fun p hp => ?_,
      fun p hp => ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun y => Function.uncurry v (p.1, y)) (deriv (v p.1) (s * p.2))
          (s * p.2) := hV.hasDerivAt_x (p.1, s * p.2) (hmaps hp)
      exact (h1.comp p.2 (hlin p.2)).congr_deriv (mul_comm _ _)
    · have h1 : HasDerivAt (fun y => deriv (v p.1) y) (deriv (deriv (v p.1)) (s * p.2))
          (s * p.2) := hV.hasDerivAt_xx (p.1, s * p.2) (hmaps hp)
      exact ((h1.comp p.2 (hlin p.2)).const_mul s).congr_deriv (by ring)
    · exact hV.continuousOn_t.comp hφ.continuousOn hmaps
    · exact continuousOn_const.mul (hV.continuousOn_x.comp hφ.continuousOn hmaps)
    · exact continuousOn_const.mul (continuousOn_const.mul
        (hV.continuousOn_xx.comp hφ.continuousOn hmaps))
  set K := r * (1 + b) with hK
  have hK0 : 0 ≤ K := by positivity
  have hsuper : IsGenSuper (fun _ => 0) (fun _ z => -(K * z)) W (Ioi t₁ ×ˢ univ) := by
    refine isGenSuper_of_isClassicalSuper (isOpen_Ioi.prod isOpen_univ)
      ⟨_, _, _, hWC21, fun p hp => ?_⟩
    have hp' := hmaps hp
    have h1 := hmem p.1 (le_of_lt hp'.1) (s * p.2)
    unfold parabolicOp
    have e := hVeq (p.1, s * p.2) hp'
    have e2 : s * (s * deriv (deriv (v p.1)) (s * p.2)) =
        d * deriv (deriv (v p.1)) (s * p.2) := by
      rw [← mul_assoc, hs2]
    change 0 ≤ deriv (fun σ => v σ (s * p.2)) p.1 - s * (s * deriv (deriv (v p.1)) (s * p.2)) -
      0 * _ - -(K * v p.1 (s * p.2))
    rw [e2]
    simp only at e
    rw [e, hK]
    have h2 : 0 ≤ 1 - v p.1 (s * p.2) - b * u p.1 (s * p.2) + (1 + b) := by
      have := mul_le_mul_of_nonneg_left h1.1.2 hb
      linarith [h1.2.2]
    have := mul_nonneg (mul_nonneg hr.le h1.2.1) h2
    nlinarith
  have hcont : ContinuousOn W (Icc t₁ t ×ˢ univ) :=
    hsol.2.1.comp hφ.continuousOn (fun p hp => ⟨ht₁0.le.trans hp.1.1, trivial⟩)
  have key := pos_propagates_halfSpace (W := W) (x₁ := x₀ / s) (y₀ := x / s) hK0 hcont hsuper
    (fun p hp => (hmem p.1 (ht₁0.le.trans hp.1.1) _).2.1) ht₁t (by
      simp only [hW, mul_div_cancel₀ _ hs0.ne']; exact hpos1)
  simpa [hW, mul_div_cancel₀ _ hs0.ne'] using key

/-- `C^{2,1}` structure of the moving bump with diffusion `D`. -/
theorem hasC21_cosBumpD_moving (D c ε ω xs t₀ : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun q => cosBump D c ε ω (q.2 - xs - c * (q.1 - t₀)))
      (fun q => cosBumpDeriv D c ε ω (q.2 - xs - c * (q.1 - t₀)) * -c)
      (fun q => cosBumpDeriv D c ε ω (q.2 - xs - c * (q.1 - t₀)))
      (fun q => cosBumpDeriv2 D c ε ω (q.2 - xs - c * (q.1 - t₀))) O := by
  refine ⟨fun q _ => ?_, fun q _ => ?_, fun q _ => ?_, ?_, ?_, ?_⟩
  · have hin : HasDerivAt (fun s => q.2 - xs - c * (s - t₀)) (-c) q.1 := by
      have := ((hasDerivAt_id q.1).sub_const t₀).const_mul c |>.const_sub (q.2 - xs)
      exact this.congr_deriv (by simp)
    exact (hasDerivAt_cosBump _).comp q.1 hin
  · have hin : HasDerivAt (fun y => y - xs - c * (q.1 - t₀)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const xs).sub_const _
    exact ((hasDerivAt_cosBump _).comp q.2 hin).congr_deriv (mul_one _)
  · have hin : HasDerivAt (fun y => y - xs - c * (q.1 - t₀)) 1 q.2 :=
      ((hasDerivAt_id q.2).sub_const xs).sub_const _
    exact ((hasDerivAt_cosBumpDeriv _).comp q.2 hin).congr_deriv (mul_one _)
  · unfold cosBumpDeriv; fun_prop
  · unfold cosBumpDeriv; fun_prop
  · unfold cosBumpDeriv2; fun_prop

/-- **Moving bump below `v` on a moving half-line** where `bu ≤ 1 − μ`. -/
theorem bumpV_le_rightHalf (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ μ c c' cl ℓ ε ω xs : ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε) (hω : 0 < ω) (hc : |c| ≤ c') (hcl : cl ≤ c)
    (hℓ : ℓ + π / (2 * ω) ≤ xs)
    (hμ : d * ω ^ 2 + c' ^ 2 / (4 * d) + r * (ε * exp (c' / (2 * d) * (π / (2 * ω)))) ≤ r * μ)
    (hsup : ∀ t, t₀ < t → ∀ x, ℓ + cl * (t - t₀) < x → b * u t x ≤ 1 - μ)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * d) * (π / (2 * ω))) ≤ v t₀ x) :
    ∀ t, t₀ ≤ t → ∀ x, cosBump d c ε ω (max (-(π / (2 * ω)))
      (min (x - xs - c * (t - t₀)) (π / (2 * ω)))) ≤ v t x := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * d) * R) with hE
  have hc'0 : 0 ≤ c' := (abs_nonneg c).trans hc
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => r * z * (μ - z) with hf
  set r₁ : ℝ → ℝ := fun t => ℓ + cl * (t - t₀) with hr₁
  have hr₁c : ContinuousOn r₁ (Ici t₀) := by fun_prop
  set D := openRightHalf t₀ r₁ with hD
  have hDo : IsOpen D := isOpen_openRightHalf hr₁c
  have hDs : D ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans hp.1, trivial⟩
  set ξ : ℝ × ℝ → ℝ := fun q => q.2 - xs - c * (q.1 - t₀) with hξ
  have hξc : Continuous ξ := by fun_prop
  set cl' : ℝ → ℝ := fun y => max (-R) (min y R) with hcl'
  have hclR : ∀ y, |cl' y| ≤ R := fun y => by
    simp only [hcl']; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclω : ∀ y, |ω * cl' y| ≤ π / 2 := fun y => by
    rw [abs_mul, abs_of_pos hω]
    have := mul_le_mul_of_nonneg_left (hclR y) hω.le
    rw [hR, mul_div_assoc', mul_comm ω π, mul_div_mul_right _ _ hω.ne'] at this
    linarith
  set W : ℝ × ℝ → ℝ := fun q => cosBump d c ε ω (cl' (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hcl', cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => cosBump_nonneg hε.le (hclω _)
  have hWle : ∀ q, W q ≤ ε * E := fun q => by
    have h1 := cosBump_le (c := c) (ω := ω) hd hε.le (hclR (ξ q))
    have h2 : exp (|c| / (2 * d) * R) ≤ E := by
      apply exp_le_exp.2
      have : |c| / (2 * d) ≤ c' / (2 * d) := div_le_div_of_nonneg_right hc (by positivity)
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
  have hWzero : ∀ q, R ≤ |ξ q| → W q = 0 := fun q hin => by
    simp only [hW, hcl']
    rcases le_abs'.1 hin with h | h
    · rw [min_eq_left (by linarith), max_eq_left h]
      apply cosBump_eq_zero
      rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
    · rw [min_eq_right h, max_eq_right (by linarith)]
      apply cosBump_eq_zero
      rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
  have hleft0 : ∀ t, t₀ ≤ t → ∀ x, x ≤ r₁ t → W (t, x) = 0 := by
    intro t ht x hx
    apply hWzero
    have h1 : ξ (t, x) ≤ -R := by
      simp only [hξ, hr₁] at hx ⊢
      have := mul_le_mul_of_nonneg_right hcl (show 0 ≤ t - t₀ by linarith)
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  -- `W` is a generalized subsolution of `w_t − d w_xx = r w(μ − w)` on `D`
  have hsub : IsGenSubD d (fun _ => 0) f W D := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := D ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hDo.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl' (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl', min_eq_left h.2.le, max_eq_right h.1.le]
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump d c ε ω (ξ q), _, _, _,
        hasC21_cosBumpD_moving d c ε ω xs t₀ Op, fun q' hq' => by
          simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have hode := cosBump_ode (c := c) (ε := ε) (ω := ω) hd.ne' (ξ q)
      have h0 := cosBump_nonneg (D := d) (c := c) hε.le hωξ
      have hle : cosBump d c ε ω (ξ q) ≤ ε * E := by
        have := hWle q; simp only [hW] at this; rwa [hclin q ⟨hq, hin⟩] at this
      have hc2 : c ^ 2 ≤ c' ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
        rw [sq_abs] at h
        exact h
      have hk : d * ω ^ 2 + c ^ 2 / (4 * d) + r * cosBump d c ε ω (ξ q) ≤ r * μ := by
        have h1 : c ^ 2 / (4 * d) ≤ c' ^ 2 / (4 * d) :=
          div_le_div_of_nonneg_right hc2 (by positivity)
        have h2 := mul_le_mul_of_nonneg_left hle hr.le
        linarith
      have e : cosBumpDeriv d c ε ω (ξ q) * -c - d * cosBumpDeriv2 d c ε ω (ξ q) -
          0 * cosBumpDeriv d c ε ω (ξ q) -
            r * cosBump d c ε ω (ξ q) * (μ - cosBump d c ε ω (ξ q)) =
          cosBump d c ε ω (ξ q) * (d * ω ^ 2 + c ^ 2 / (4 * d) + r * cosBump d c ε ω (ξ q) -
            r * μ) := by
        linear_combination (-1 : ℝ) * hode
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
    · push Not at hin
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 _,
        fun q' _ => hW0 q', (hWzero q hin).symm, ?_⟩
      simp [parabolicOpD, hf]
  -- `v` is a supersolution on `D`
  have hsup' : IsGenSuperD d (fun _ => 0) f (Function.uncurry v) D := by
    refine isGenSuperD_of_isClassicalSuperD hDo ⟨_, _, _, hV.mono hDs, fun p hp => ?_⟩
    have hp' := hDs hp
    have h1 := hmem p.1 (le_of_lt hp'.1) p.2
    simp only [parabolicOpD, hf]
    have e := hVeq p hp'
    change 0 ≤ deriv (fun s => v s p.2) p.1 - d * deriv (deriv (v p.1)) p.2 - 0 * _ -
      r * v p.1 p.2 * (μ - v p.1 p.2)
    rw [e]
    have := hsup p.1 hp.1 p.2 hp.2
    have := mul_nonneg hr.le h1.2.1
    nlinarith
  intro t ht x
  by_cases hx : x ≤ r₁ t
  · have := hleft0 t ht x hx
    simp only [hW] at this
    rw [this]
    exact (hmem t (ht₀.le.trans ht) x).2.1
  push Not at hx
  have hI : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.le.trans hp.1.1, trivial⟩
  have key := scalar_comparisonD_rightHalf (t₀ := t₀) (T₁ := t) hd.le hr₁c (f := f)
    (w₁ := W) (w₂ := Function.uncurry v)
    (fun M _ => ⟨r * (|μ| + 2 * M), fun p _ z z' hz hz' => by
        simp only [hf]
        have e : r * z * (μ - z) - r * z' * (μ - z') = r * ((z - z') * (μ - z - z')) := by ring
        rw [e, abs_mul, abs_of_pos hr, abs_mul, mul_assoc, mul_comm |z - z'|]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hr.le
        have := abs_le.1 hz
        have := abs_le.1 hz'
        have := le_abs_self μ
        have := neg_abs_le μ
        rw [abs_le]; constructor <;> linarith⟩)
    hWc.continuousOn (hsol.2.1.mono hI)
    ⟨max (ε * E) 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p).trans (le_max_left _ _), by
      have h1 := hmem p.1 (ht₀.le.trans hp.1.1) p.2
      exact (abs_le.2 ⟨by linarith [h1.2.1], h1.2.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsup'
    (fun y hy => by
      change W (t₀, y) ≤ v t₀ y
      by_cases hy' : |y - xs| ≤ R
      · exact (hWle _).trans (hinit y hy')
      · push Not at hy'
        rw [hWzero (t₀, y) (by simp only [hξ, sub_self, mul_zero, sub_zero]; exact hy'.le)]
        exact (hmem t₀ ht₀.le y).2.1)
    (fun s hs => by
      change W (s, r₁ s) ≤ v s (r₁ s)
      rw [hleft0 s hs.1 (r₁ s) le_rfl]
      exact (hmem s (ht₀.le.trans hs.1) _).2.1)
    (t, x) ⟨ht, hx.le⟩ le_rfl
  exact key

end GirardinLam.Internal

end
