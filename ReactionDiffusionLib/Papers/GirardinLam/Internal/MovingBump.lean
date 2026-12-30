/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.HairTrigger

/-!
# Moving cosine bumps on a moving half-line

Used for the hair-trigger cone and in the proof of Theorem 1.1(1). Let `u` be a supersolution of
`w_t − w_xx = w(μ − w)` on the moving half-line `{t > t₀, x > ℓ + c_l(t − t₀)}` (for instance
`μ = 1 − aη` where `v ≤ η`, or `μ = 1 − a` everywhere). A clamped cosine bump moving at speed
`c ≥ c_l`, starting at time `t₀` inside the half-line and below `u(t₀, ·)`, stays below `u`
(`bump_le_rightHalf`; scalar comparison `comparison_rightHalf`).

## Main statements

* `bump_le_rightHalf`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- `C^{2,1}` structure of `q ↦ φ(q.2 − x⋆ − c(q.1 − t₀))`. -/
theorem hasC21_cosBump_moving' (c ε ω xs t₀ : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun q => cosBump 1 c ε ω (q.2 - xs - c * (q.1 - t₀)))
      (fun q => cosBumpDeriv 1 c ε ω (q.2 - xs - c * (q.1 - t₀)) * -c)
      (fun q => cosBumpDeriv 1 c ε ω (q.2 - xs - c * (q.1 - t₀)))
      (fun q => cosBumpDeriv2 1 c ε ω (q.2 - xs - c * (q.1 - t₀))) O := by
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

/-- **Moving bump below `u` on a moving half-line.** -/
theorem bump_le_rightHalf (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {t₀ μ c c' cl ℓ ε ω xs : ℝ}
    (ht₀ : 0 < t₀) (hε : 0 < ε) (hω : 0 < ω) (hc : |c| ≤ c') (hcl : cl ≤ c)
    (hℓ : ℓ + π / (2 * ω) ≤ xs)
    (hμ : 1 * ω ^ 2 + c' ^ 2 / (4 * 1) + ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ μ)
    (hsup : ∀ t, t₀ < t → ∀ x, ℓ + cl * (t - t₀) < x →
      u t x * (μ - u t x) ≤ u t x * (1 - u t x - a * v t x))
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * 1) * (π / (2 * ω))) ≤ u t₀ x) :
    ∀ t, t₀ ≤ t → ∀ x, cosBump 1 c ε ω (max (-(π / (2 * ω)))
      (min (x - xs - c * (t - t₀)) (π / (2 * ω)))) ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * 1) * R) with hE
  have hc'0 : 0 ≤ c' := (abs_nonneg c).trans hc
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => z * (μ - z) with hf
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
  set W : ℝ × ℝ → ℝ := fun q => cosBump 1 c ε ω (cl' (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hcl', cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => cosBump_nonneg hε.le (hclω _)
  have hWle : ∀ q, W q ≤ ε * E := fun q => by
    have h1 := cosBump_le (c := c) (ω := ω) one_pos hε.le (hclR (ξ q))
    have h2 : exp (|c| / (2 * 1) * R) ≤ E := by
      apply exp_le_exp.2
      have : |c| / (2 * 1) ≤ c' / (2 * 1) := by linarith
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
  -- left of the half-line the bump vanishes
  have hleft0 : ∀ t, t₀ ≤ t → ∀ x, x ≤ r₁ t → W (t, x) = 0 := by
    intro t ht x hx
    apply hWzero
    have h1 : ξ (t, x) ≤ -R := by
      simp only [hξ, hr₁] at hx ⊢
      have := mul_le_mul_of_nonneg_right hcl (show 0 ≤ t - t₀ by linarith)
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  -- `W` is a generalized subsolution on `D`
  have hsub : IsGenSubD 1 (fun _ => 0) f W D := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := D ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hDo.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl' (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl', min_eq_left h.2.le, max_eq_right h.1.le]
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump 1 c ε ω (ξ q), _, _, _,
        hasC21_cosBump_moving' c ε ω xs t₀ Op, fun q' hq' => by
          simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have hμ' : 1 * ω ^ 2 + c ^ 2 / (4 * 1) + ε * exp (|c| / (2 * 1) * R) ≤ μ := by
        have h1 : c ^ 2 ≤ c' ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
          rw [sq_abs] at h
          exact h
        have h2 : exp (|c| / (2 * 1) * R) ≤ E := by
          apply exp_le_exp.2
          have : |c| / (2 * 1) ≤ c' / (2 * 1) := by linarith
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h2 hε.le
        linarith
      have key := cosBump_sub (D := 1) (c := c) (ε := ε) (ω := ω) (μ := μ) one_pos hε.le hμ'
        hin.le hωξ
      linarith
    · push Not at hin
      refine ⟨D, hDo, hq, subset_rfl, fun _ => 0, _, _, _, hasC21_const 0 _,
        fun q' _ => hW0 q', (hWzero q hin).symm, ?_⟩
      simp [parabolicOpD, hf]
  -- `u` is a supersolution on `D`
  have hsup' : IsGenSuperD 1 (fun _ => 0) f (Function.uncurry u) D := by
    refine isGenSuperD_of_isClassicalSuperD hDo ⟨_, _, _, hU.mono hDs, fun p hp => ?_⟩
    have hp' := hDs hp
    simp only [parabolicOpD, hf]
    have e := hUeq p hp'
    change 0 ≤ deriv (fun s => u s p.2) p.1 - 1 * deriv (deriv (u p.1)) p.2 - 0 * _ -
      u p.1 p.2 * (μ - u p.1 p.2)
    rw [e]
    have := hsup p.1 hp.1 p.2 hp.2
    linarith
  intro t ht x
  by_cases hx : x ≤ r₁ t
  · have := hleft0 t ht x hx
    simp only [hW] at this
    rw [this]
    exact (hmem t (ht₀.le.trans ht) x).1.1
  push Not at hx
  have hI : closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ t} ⊆ Ici 0 ×ˢ univ :=
    fun p hp => ⟨ht₀.le.trans hp.1.1, trivial⟩
  have key := comparison_rightHalf (t₀ := t₀) (T₁ := t) hr₁c (b := fun _ => 0) (f := f)
    (u := W) (v := Function.uncurry u)
    ⟨continuousOn_const, fun _ => ⟨0, fun _ _ _ => by simp⟩, fun M _ => ⟨|μ| + 2 * M,
      fun p _ z z' hz hz' => by
        simp only [hf]
        have e : z * (μ - z) - z' * (μ - z') = (z - z') * (μ - z - z') := by ring
        rw [e, abs_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have := abs_le.1 hz
        have := abs_le.1 hz'
        have := le_abs_self μ
        have := neg_abs_le μ
        rw [abs_le]; constructor <;> linarith⟩⟩
    hWc.continuousOn (hsol.1.mono hI)
    ⟨ε * E, by rintro _ ⟨p, -, rfl⟩; exact hWle p⟩
    ⟨0, by rintro _ ⟨p, hp, rfl⟩; exact (hmem p.1 (ht₀.le.trans hp.1.1) p.2).1.1⟩
    (isGenSubD_one_iff.1 hsub) (isGenSuperD_one_iff.1 hsup')
    (fun y hy => by
      change W (t₀, y) ≤ u t₀ y
      by_cases hy' : |y - xs| ≤ R
      · exact (hWle _).trans (hinit y hy')
      · push Not at hy'
        rw [hWzero (t₀, y) (by simp only [hξ, sub_self, mul_zero, sub_zero]; exact hy'.le)]
        exact (hmem t₀ ht₀.le y).1.1)
    (fun s hs => by
      change W (s, r₁ s) ≤ u s (r₁ s)
      rw [hleft0 s hs.1 (r₁ s) le_rfl]
      exact (hmem s (ht₀.le.trans hs.1) _).1.1)
    (t, x) ⟨ht, hx.le⟩ le_rfl
  exact key

end GirardinLam.Internal

end
