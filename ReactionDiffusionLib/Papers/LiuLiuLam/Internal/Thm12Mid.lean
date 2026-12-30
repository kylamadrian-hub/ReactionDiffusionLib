/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Back
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBCone

/-!
# Theorem 1.2 of part III: the middle zone ahead of speed `2`

Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Theorem 1.2, second line of (1.8), on the part
`(2 + ε)t < x < (c₁ − ε)t` of the middle zone (`thm1_2_mid_right`): there `u₂ ≤ e^{−(x−2t)+C}`
(KPP barrier) and `u₃ → 0`, so `u₁` is a supersolution of a logistic equation, moving cosine
bumps launched at a large time inside the region give `u₁ ≥ κ` on the cone
(`bump_le_region`, `cone_lower_region`), and one box step gives `u₁ → 1` (as Girardin–Lam
Proposition 3.1(1)). `thm1_2_of_left_mid`: the conclusion from the remaining part
`(ŝ_nlp + ε)t < x < (2 + ε)t` of the middle zone (that part is `thm1_2_mid` in `Thm12Left`;
the reduction `thm1_2_of_left_mid` is superseded by `thm1_2_of_mid`).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison ReactionDiffusionLib.Spreading LiuLiuLam.III
  GirardinLam.Internal
open scoped ENNReal

variable {D ρ μ : ℝ} {w wt wx wxx : ℝ × ℝ → ℝ}

/-- **Moving bump below `w` on a right region** `{t > t₀, x > a t}`. -/
theorem bump_le_region {t₀ a : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (ht₀ : 0 < t₀)
    (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hsup : ∀ p : ℝ × ℝ, t₀ < p.1 → a * p.1 < p.2 → ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    {c c' ε ω xs : ℝ} (hε : 0 < ε) (hω : 0 < ω) (hc : |c| ≤ c') (hca : a ≤ c)
    (hxs : a * t₀ + π / (2 * ω) < xs)
    (hμ : D * ω ^ 2 + c' ^ 2 / (4 * D) + ρ * (ε * exp (c' / (2 * D) * (π / (2 * ω)))) ≤ ρ * μ)
    (hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * D) * (π / (2 * ω))) ≤ w (t₀, x)) :
    ∀ t, t₀ ≤ t → ε ≤ w (t, xs + c * (t - t₀)) := by
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * D) * R) with hE
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => ρ * z * (μ - z) with hf
  set Dm : Set (ℝ × ℝ) := {p | t₀ < p.1} ∩ {p | a * p.1 < p.2} with hDm
  set C : Set (ℝ × ℝ) := {p | t₀ ≤ p.1} ∩ {p | a * p.1 ≤ p.2} with hC
  have hO : IsOpen Dm := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (by fun_prop) continuous_snd)
  have hCc : IsClosed C := (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (by fun_prop) continuous_snd)
  have hOs : Dm ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨ht₀.trans hp.1, trivial⟩
  set ξ : ℝ × ℝ → ℝ := fun q => q.2 - xs - c * (q.1 - t₀) with hξ
  set cl : ℝ → ℝ := fun y => max (-R) (min y R) with hcl
  have hclR : ∀ y, |cl y| ≤ R := fun y => by
    simp only [hcl]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hclω : ∀ y, |ω * cl y| ≤ π / 2 := fun y => by
    rw [abs_mul, abs_of_pos hω]
    have := mul_le_mul_of_nonneg_left (hclR y) hω.le
    rw [hR, mul_div_assoc', mul_comm ω π, mul_div_mul_right _ _ hω.ne'] at this
    linarith
  set W : ℝ × ℝ → ℝ := fun q => cosBump D c ε ω (cl (ξ q)) with hW
  have hWc : Continuous W := by simp only [hW, hcl, hξ, cosBump]; fun_prop
  have hW0 : ∀ q, 0 ≤ W q := fun q => cosBump_nonneg hε.le (hclω _)
  have hexp : exp (|c| / (2 * D) * R) ≤ E := by
    apply exp_le_exp.2
    have : |c| / (2 * D) ≤ c' / (2 * D) := div_le_div_of_nonneg_right hc (by positivity)
    nlinarith
  have hWle : ∀ q, W q ≤ ε * E := fun q =>
    (cosBump_le (c := c) (ω := ω) hD hε.le (hclR (ξ q))).trans
      (mul_le_mul_of_nonneg_left hexp hε.le)
  have hzero : ∀ y, R ≤ |y| → cosBump D c ε ω (cl y) = 0 := by
    intro y hy
    simp only [hcl]
    rcases le_abs'.1 hy with h | h
    · rw [min_eq_left (by linarith), max_eq_left h]
      apply cosBump_eq_zero
      rw [abs_mul, abs_of_pos hω, abs_neg, abs_of_pos hR0, hR]; field_simp
    · rw [min_eq_right h, max_eq_right (by linarith)]
      apply cosBump_eq_zero
      rw [abs_mul, abs_of_pos hω, abs_of_pos hR0, hR]; field_simp
  have hsub : IsGenSubD D (fun _ => 0) f W Dm := by
    refine ⟨hWc.continuousOn, fun q hq => ?_⟩
    by_cases hin : |ξ q| < R
    · set Op := Dm ∩ {q | |ξ q| < R}
      have hOp : IsOpen Op := hO.inter (isOpen_lt (by fun_prop) continuous_const)
      have hclin : ∀ q' ∈ Op, cl (ξ q') = ξ q' := fun q' hq' => by
        have h := abs_lt.1 (show |ξ q'| < R from hq'.2)
        simp only [hcl, min_eq_left h.2.le, max_eq_right h.1.le]
      have hCb := hasC21_cosBump_movingD D c ε ω (xs - c * (t₀ - 1)) Op
      have e : ∀ q : ℝ × ℝ, q.2 - (xs - c * (t₀ - 1)) - c * (q.1 - 1) = ξ q := fun q => by
        simp only [hξ]; ring
      simp only [e] at hCb
      refine ⟨Op, hOp, ⟨hq, hin⟩, inter_subset_left, fun q => cosBump D c ε ω (ξ q), _, _, _,
        hCb, fun q' hq' => by simp only [hW]; rw [hclin q' hq'],
        by simp only [hW]; rw [hclin q ⟨hq, hin⟩], ?_⟩
      simp only [parabolicOpD, hf]
      have hxR : |ξ q| ≤ R := hin.le
      have hωξ : |ω * ξ q| ≤ π / 2 := by
        have := hclω (ξ q); rwa [hclin q ⟨hq, hin⟩] at this
      have h1 : c ^ 2 ≤ c' ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg c) hc 2
        rw [sq_abs] at h
        exact h
      have h2 : c ^ 2 / (4 * D) ≤ c' ^ 2 / (4 * D) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have hode := cosBump_ode (c := c) (ε := ε) (ω := ω) hD.ne' (ξ q)
      have hb0 := cosBump_nonneg (D := D) (c := c) hε.le hωξ
      have hb1 := (cosBump_le (c := c) (ω := ω) hD hε.le hxR).trans
        (mul_le_mul_of_nonneg_left hexp hε.le)
      set B := cosBump D c ε ω (ξ q)
      have h3 : D * ω ^ 2 + c ^ 2 / (4 * D) ≤ ρ * μ - ρ * B := by
        have := mul_le_mul_of_nonneg_left hb1 hρ.le
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hb0
      have e2 : cosBumpDeriv D c ε ω (ξ q) * -c - D * cosBumpDeriv2 D c ε ω (ξ q) =
          (D * ω ^ 2 + c ^ 2 / (4 * D)) * B := by linarith
      simp only [zero_mul, sub_zero]
      rw [e2]
      nlinarith
    · push Not at hin
      have hq0 : W q = 0 := hzero _ hin
      refine ⟨Dm, hO, hq, subset_rfl, fun _ => 0, _, _, _,
        hasC21_const 0 _, fun q' _ => hW0 q', hq0.symm, ?_⟩
      simp [parabolicOpD, hf]
  have hsupw : IsGenSuperD D (fun _ => 0) f w Dm :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p hp.1 hp.2]⟩
  have hCs : C ⊆ Ici 0 ×ˢ univ := fun p hp => ⟨ht₀.le.trans hp.1, trivial⟩
  intro t ht
  have key := scalar_comparisonD_closed (t₀ := t₀) (T₁ := t) hD.le hO (fun p hp => hp.1)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := hp
      simp only [mem_ofPred_eq] at h1 h2
      refine ⟨?_, ?_⟩ <;> simp only [mem_ofPred_eq] <;> linarith) hCc
    (fun M' _ => ⟨|ρ| * (|μ| + 2 * M'), fun _ _ z z' hz hz' => lip_logisticG le_rfl hz hz'⟩)
    hWc.continuousOn (hwc.mono (inter_subset_left.trans hCs))
    ⟨max (ε * E) 1, fun p hp => ⟨by
      rw [abs_of_nonneg (hW0 p)]; exact (hWle p).trans (le_max_left _ _), by
      have h1 := h01 p (ht₀.le.trans hp.1.1)
      exact (abs_le.2 ⟨by linarith [h1.1], h1.2⟩).trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun p hp hpD _ => by
      obtain ⟨h1, h2⟩ := hp
      simp only [mem_ofPred_eq] at h1 h2
      by_cases e1 : t₀ < p.1
      · have e2 : p.2 = a * p.1 := by
          by_contra hne
          exact hpD ⟨e1, lt_of_le_of_ne h2 (Ne.symm hne)⟩
        have : W p = 0 := by
          refine hzero _ ?_
          simp only [hξ]
          rw [e2, abs_sub_comm]
          have : R < xs + c * (p.1 - t₀) - a * p.1 := by
            have := mul_le_mul_of_nonneg_right hca (by linarith : (0 : ℝ) ≤ p.1 - t₀)
            nlinarith
          rw [abs_of_pos (by linarith)]
          linarith
        rw [this]; exact (h01 p (ht₀.le.trans h1)).1
      · have e3 : p.1 = t₀ := le_antisymm (not_lt.1 e1) h1
        by_cases hy : |p.2 - xs| ≤ R
        · have : p = (t₀, p.2) := Prod.ext e3 rfl
          rw [this]
          exact (hWle _).trans (hinit p.2 hy)
        · push Not at hy
          have : W p = 0 := by
            refine hzero _ ?_
            simp only [hξ, e3, sub_self, mul_zero, sub_zero]
            exact hy.le
          rw [this]; exact (h01 p (ht₀.le.trans h1)).1)
  have hp : (t, xs + c * (t - t₀)) ∈ C := by
    refine ⟨ht, ?_⟩
    change a * t ≤ xs + c * (t - t₀)
    have := mul_le_mul_of_nonneg_right hca (by linarith : (0 : ℝ) ≤ t - t₀)
    nlinarith
  have := key _ hp le_rfl
  simp only [hW, hξ, add_sub_cancel_left, sub_self] at this
  rw [show cl 0 = 0 by simp [hcl, hR0.le]] at this
  simpa [cosBump] using this

/-- **Hair-trigger cone on a right region.** -/
theorem cone_lower_region {t₀ a ca cb : ℝ} (hD : 0 < D) (hρ : 0 < ρ) (hμ0 : 0 < μ)
    (ht₀ : 0 < t₀) (ha : 0 ≤ a) (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (h01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ w p ∧ w p ≤ 1)
    (hpos : ∀ x, 0 < w (t₀, x))
    (hsup : ∀ p : ℝ × ℝ, t₀ < p.1 → a * p.1 < p.2 → ρ * w p * (μ - w p) ≤ wt p - D * wxx p)
    (hca : a < ca) (hcab : ca ≤ cb) (hcb : cb < 2 * Real.sqrt (D * ρ * μ)) :
    ∃ κ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, ca * t ≤ x → x ≤ cb * t → κ ≤ w (t, x) := by
  have hDρμ : 0 < D * ρ * μ := by positivity
  set sμ := Real.sqrt (D * ρ * μ) with hsμ
  have hsμ0 : 0 < sμ := Real.sqrt_pos.2 hDρμ
  have hsμ2 : sμ ^ 2 = D * ρ * μ := Real.sq_sqrt hDρμ.le
  set c' := (cb + 2 * sμ) / 2 with hc'
  have hcbc' : cb < c' := by rw [hc']; linarith
  have hc's : c' < 2 * sμ := by rw [hc']; linarith
  have hc'0 : 0 < c' := by linarith
  set g₀ := ρ * μ - c' ^ 2 / (4 * D) with hg₀
  have hg₀0 : 0 < g₀ := by
    have h1 : c' ^ 2 < (2 * sμ) ^ 2 := by nlinarith
    have h2 : c' ^ 2 / (4 * D) < ρ * μ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    rw [hg₀]; linarith
  set ω := Real.sqrt (g₀ / (2 * D)) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : D * ω ^ 2 = g₀ / 2 := by
    rw [hω, Real.sq_sqrt (by positivity)]; field_simp
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c' / (2 * D) * R) with hE
  have hE0 : 0 < E := exp_pos _
  set xs := a * t₀ + R + 1 with hxs
  have hxs0 : 0 < xs := by rw [hxs]; positivity
  have hc1 : ContinuousOn (fun x => w (t₀, x)) (Icc (xs - R) (xs + R)) :=
    (hwc.comp (Continuous.prodMk_right t₀).continuousOn
      (fun x _ => ⟨ht₀.le, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  set m := w (t₀, xm) with hm
  have hm0 : 0 < m := hpos xm
  set ε := min (g₀ / 2 / (ρ * E)) (m / E) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεE : ρ * (ε * E) ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / (ρ * E)) (m / E))
      (show 0 ≤ ρ * E by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith [mul_assoc ρ ε E, mul_comm ρ ε]
  have hεm : ε * E ≤ m := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / (ρ * E)) (m / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hμ : D * ω ^ 2 + c' ^ 2 / (4 * D) + ρ * (ε * exp (c' / (2 * D) * (π / (2 * ω)))) ≤
      ρ * μ := by
    rw [← hR, ← hE, hω2]; linarith
  have hinit : ∀ x, |x - xs| ≤ π / (2 * ω) → ε * exp (c' / (2 * D) * (π / (2 * ω))) ≤
      w (t₀, x) := by
    intro x hx
    rw [abs_le] at hx
    rw [← hR, ← hE]
    exact hεm.trans (hmin ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  refine ⟨ε, hε0, max (max (2 * t₀) ((R + 1) / (ca - a))) (c' * t₀ / (c' - cb)),
    fun t ht x hx1 hx2 => ?_⟩
  have ht2 : 2 * t₀ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htA : (R + 1) / (ca - a) ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htB : c' * t₀ / (c' - cb) ≤ t := (le_max_right _ _).trans ht
  have htt : 0 < t - t₀ := by linarith
  set c := (x - xs) / (t - t₀) with hcdef
  have hcx : xs + c * (t - t₀) = x := by rw [hcdef]; field_simp; ring
  have hA : R + 1 ≤ t * (ca - a) := by rwa [div_le_iff₀ (by linarith)] at htA
  have hB : c' * t₀ ≤ t * (c' - cb) := by rwa [div_le_iff₀ (by linarith)] at htB
  have hca' : a ≤ c := by
    rw [hcdef, le_div_iff₀ htt]
    have : ca * t - xs ≥ a * (t - t₀) := by rw [hxs]; nlinarith
    linarith
  have hcc' : c ≤ c' := by
    rw [hcdef, div_le_iff₀ htt]
    nlinarith
  have hc0 : 0 ≤ c := ha.trans hca'
  have key := bump_le_region (a := a) (t₀ := t₀) hD hρ ht₀ hw hwc h01 hsup (c := c) (c' := c')
    (xs := xs) hε0 hω0 (by rw [abs_of_nonneg hc0]; exact hcc') hca' (by rw [hxs]; linarith)
    hμ hinit t (by linarith)
  rwa [hcx] at key

variable {d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ : ℝ} {lam : ℝ≥0∞} {u₀ : Fin 3 → ℝ → ℝ}
  {u : Fin 3 → ℝ → ℝ → ℝ}

/-- `ŝ_nlp(c₁) < 2` for `c₁ > 2`. -/
theorem sHatNlp_lt_two {a c₁ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hc1 : 2 < c₁) :
    sHatNlp a c₁ < 2 := by
  have hsa : Real.sqrt a < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using ha₁
  have hsb : Real.sqrt (1 - a) < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha₀
  unfold sHatNlp
  split_ifs with h
  · set y := c₁ / 2 - Real.sqrt a with hy
    have hy0 : 0 < y := by rw [hy]; linarith
    have hy1 : 1 - Real.sqrt a < y := by rw [hy]; linarith
    rw [add_div' _ _ _ hy0.ne', div_lt_iff₀ hy0]
    nlinarith
  · linarith

/-- `u₂` is small beyond `(2 + ε′)t`. -/
theorem u2_small_beyond_two (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (hH : SatisfiesH lam u₀)
    (hmem : ∀ i, ∀ t, 0 ≤ t → ∀ x, 0 ≤ u i t x ∧ u i t x ≤ 1)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ M > (0 : ℝ), ∀ ε' > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε') * t < x → u 1 t x ≤ M := by
  obtain ⟨R₁, hR₁⟩ := exists_eq_zero_of_hasCompactSupport (hH.2.1 1 (by decide)).2
  have hC1 : HasC21d (u 1) (Ioi 0 ×ˢ univ) := lvn_hasC21 hsol 1
  have hb1 := exp_ahead (w := u 1) (D := 1) (ρ := 1) one_pos one_pos one_pos
    (exp_pos (1 * R₁)).le (by simpa using hC1) (hsol 1).1 (hmem 1) (fun p hp => by
      have e := sol_eq₁ hsol p hp
      have h0 := hmem 0 p.1 (le_of_lt hp.1) p.2
      have h1 := hmem 1 p.1 (le_of_lt hp.1) p.2
      have h2 := hmem 2 p.1 (le_of_lt hp.1) p.2
      have := mul_nonneg ha₂₁.le h0.1
      have := mul_nonneg ha₂₃.le h2.1
      have h3 : 1 * u 1 p.1 p.2 * (1 - a₂₁ * u 0 p.1 p.2 - u 1 p.1 p.2 - a₂₃ * u 2 p.1 p.2) ≤
          1 * u 1 p.1 p.2 * (1 - u 1 p.1 p.2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [h1.1])
      linarith)
    (fun x => by
      rw [(hsol 1).2.2.2.1 x]
      exact init_le_of_support one_pos (fun x => ((hH.1 1).2 x).2) (fun x hx => hR₁ x hx) x)
  have e2 : (1 : ℝ) * 1 + 1 / 1 = 2 := by norm_num
  rw [e2] at hb1
  exact fun M hM ε' hε' =>
    eventually_le_of_exp one_pos (exp_pos _).le (by linarith : (2 : ℝ) < 2 + ε') hM hb1

/-- The logistic level for `u₁` in the middle zone. -/
theorem exists_mu_level {c₁ ε D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hc₁ : c₁ = 2 * Real.sqrt (D * r)) (hε : 0 < ε) (hεc : ε / 2 < c₁) :
    ∃ μ, 0 < μ ∧ μ < 1 ∧ c₁ - ε / 2 < 2 * Real.sqrt (D * r * μ) := by
  have hc₁pos : 0 < c₁ := by linarith
  set q := ((c₁ - ε / 2) / c₁) ^ 2 with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [hq]
    have h0 : 0 < (c₁ - ε / 2) / c₁ := div_pos (by linarith) hc₁pos
    have h1 : (c₁ - ε / 2) / c₁ < 1 := by rw [div_lt_one hc₁pos]; linarith
    nlinarith
  refine ⟨(1 + q) / 2, by linarith, by linarith, ?_⟩
  have hqμ : q < (1 + q) / 2 := by linarith
  have h1 : (c₁ - ε / 2) ^ 2 < 4 * (D * r * ((1 + q) / 2)) := by
    have h2 : c₁ ^ 2 = 4 * (D * r) := by
      rw [hc₁, mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h3 : (c₁ - ε / 2) ^ 2 = q * c₁ ^ 2 := by
      rw [hq, div_pow]; field_simp
    rw [h3, h2]
    have := mul_lt_mul_of_pos_left hqμ (show (0 : ℝ) < 4 * (D * r) by positivity)
    nlinarith
  have h4 : (c₁ - ε / 2) < Real.sqrt (4 * (D * r * ((1 + q) / 2))) :=
    Real.lt_sqrt_of_sq_lt h1
  rw [show (4 : ℝ) * (D * r * ((1 + q) / 2)) = 2 ^ 2 * (D * r * ((1 + q) / 2)) by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at h4
  exact h4

/-- **`u₁` is bounded below on the cone `(2 + ε/2, c₁ − ε/2)`.** -/
theorem u1_good_lower (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hH : SatisfiesH lam u₀)
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    {c'' ε : ℝ} (hc''mem : c'' ∈ upperSpeedSet (u 2)) (hc''2 : c'' < 2) (hε : 0 < ε)
    (hreg : 2 + ε < 2 * Real.sqrt (d₁ * r₁) - ε) :
    ∃ κ > (0 : ℝ), GoodLower (u 0) κ (2 + ε / 2) (2 * Real.sqrt (d₁ * r₁) - ε / 2) := by
  set c₁ := 2 * Real.sqrt (d₁ * r₁) with hc₁
  obtain ⟨hmem, -⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  have hd : ∀ i, 0 < (![d₁, 1, d₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hd₁, hd₃]
  have hr : ∀ i, 0 < (![r₁, 1, r₃] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> simp [hr₁, hr₃]
  have hA : ∀ i j, 0 ≤ (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hAii : ∀ i, (![![1, a₁₂, a₁₃], ![a₂₁, 1, a₂₃], ![a₃₁, a₃₂, 1]] : Fin 3 → Fin 3 → ℝ)
      i i = 1 := by
    intro i; fin_cases i <;> simp
  have hpos0 : ∀ t, 0 < t → ∀ x, 0 < u 0 t x :=
    lvn_pos hd hr hA hAii (fun i x => (hH.1 i).2 x) hsol 0 (hH.2.1 0 (by decide)).1
  obtain ⟨μ, hμ0, hμ1, hcb⟩ := exists_mu_level hd₁ hr₁ hc₁ hε (by linarith)
  set δ₁ := (1 - μ) / (a₁₂ + a₁₃) with hδ₁
  have hδ₁0 : 0 < δ₁ := div_pos (by linarith) (by positivity)
  have hδ₁e : a₁₂ * δ₁ + a₁₃ * δ₁ = 1 - μ := by rw [hδ₁]; field_simp
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1
    (u2_small_beyond_two ha₂₁ ha₂₃ hH hmem hsol δ₁ hδ₁0 (ε / 4) (by positivity))
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 (hc''mem.2 δ₁ hδ₁0)
  set t₀ := max (max T₂ T₃) 1 with ht₀
  have ht₀0 : 0 < t₀ := by linarith [le_max_right (max T₂ T₃) 1]
  obtain ⟨κ, hκ, Tc, hTc⟩ := cone_lower_region (D := d₁) (ρ := r₁) (μ := μ) (t₀ := t₀)
    (a := 2 + ε / 4) (ca := 2 + ε / 2) (cb := c₁ - ε / 2) (w := Function.uncurry (u 0))
    hd₁ hr₁ hμ0 ht₀0 (by positivity) (lvn_hasC21 hsol 0) (hsol 0).1
    (fun p hp => hmem 0 p.1 hp p.2) (fun x => hpos0 t₀ ht₀0 x) (fun p hp1 hp2 => by
      have ht0 : 0 < p.1 := ht₀0.trans hp1
      have hu2 := hT₂ p.1 (((le_max_left _ _).trans (le_max_left _ _)).trans hp1.le) p.2 hp2
      have hu3 := hT₃ p.1 (((le_max_right _ _).trans (le_max_left _ _)).trans hp1.le) p.2 (by
        have := mul_lt_mul_of_pos_right (show c'' < 2 + ε / 4 by linarith) ht0
        linarith)
      have e := sol_eq₀ hsol p ⟨ht0, trivial⟩
      have g0 := hmem 0 p.1 ht0.le p.2
      change r₁ * u 0 p.1 p.2 * (μ - u 0 p.1 p.2) ≤ deriv (fun s => u 0 s p.2) p.1 -
        d₁ * deriv (deriv (u 0 p.1)) p.2
      rw [e]
      have h4 : μ - u 0 p.1 p.2 ≤ 1 - u 0 p.1 p.2 - a₁₂ * u 1 p.1 p.2 - a₁₃ * u 2 p.1 p.2 := by
        have := mul_le_mul_of_nonneg_left hu2 ha₁₂.le
        have := mul_le_mul_of_nonneg_left hu3 ha₁₃.le
        linarith
      exact mul_le_mul_of_nonneg_left h4 (mul_nonneg hr₁.le g0.1))
    (by linarith) (by linarith) hcb
  exact ⟨κ, hκ, fun α β hα hβ => ⟨max Tc 0, fun t ht x hx1 hx2 => by
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    exact hTc t ((le_max_left _ _).trans ht) x
      (le_trans (mul_le_mul_of_nonneg_right hα.le ht0) hx1)
      (le_trans hx2 (mul_le_mul_of_nonneg_right hβ.le ht0))⟩⟩

/-- `a₁₂M + a₁₃M ≤ η/4` and `M ≤ η/4` for `M = η/(4(a₁₂ + a₁₃ + 1))`. -/
theorem small_M {a₁₂ a₁₃ η : ℝ} (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (hη : 0 < η) :
    a₁₂ * (η / (4 * (a₁₂ + a₁₃ + 1))) + a₁₃ * (η / (4 * (a₁₂ + a₁₃ + 1))) ≤ η / 4 ∧
      η / (4 * (a₁₂ + a₁₃ + 1)) ≤ η / 4 := by
  constructor
  · have e : a₁₂ * (η / (4 * (a₁₂ + a₁₃ + 1))) + a₁₃ * (η / (4 * (a₁₂ + a₁₃ + 1))) =
        η / 4 * ((a₁₂ + a₁₃) / (a₁₂ + a₁₃ + 1)) := by field_simp
    rw [e]
    have : (a₁₂ + a₁₃) / (a₁₂ + a₁₃ + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Theorem 1.2 of part III, the middle zone ahead of speed `2`.** -/
theorem thm1_2_mid_right (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x →
      x < (2 * Real.sqrt (d₁ * r₁) - ε) * t → |u 0 t x - 1| + |u 1 t x| ≤ η := by
  intro ε hε η hη
  obtain ⟨hmem, -⟩ := sol_mem hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH.1 hsol
  obtain ⟨h1', -, -, -⟩ := thm1_2_partial hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁
    ha₂₁₁ hlam hH hσ hsol
  by_cases hreg : 2 + ε < 2 * Real.sqrt (d₁ * r₁) - ε
  swap
  · push Not at hreg
    filter_upwards [eventually_gt_atTop 0] with t ht x hx1 hx2
    exfalso
    have := mul_le_mul_of_nonneg_right hreg ht.le
    linarith
  have hc1 : 2 < 2 * Real.sqrt (d₁ * r₁) := by
    have : 1 < Real.sqrt (d₁ * r₁) := by rw [Real.lt_sqrt zero_le_one]; simpa using hdr₁
    linarith
  have hσ2 : sigma3 d₃ r₃ lam < 2 := hσ.trans (sHatNlp_lt_two ha₂₁ ha₂₁₁ hc1)
  obtain ⟨c'', hc''mem, hc''2⟩ := h1' 2 hσ2
  obtain ⟨κ, hκ, hgood⟩ := u1_good_lower hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hH hsol
    hc''mem hc''2 hε hreg
  set M := η / (4 * (a₁₂ + a₁₃ + 1)) with hM
  have hM0 : 0 < M := by positivity
  have hup2 : GoodUpper1 (u 1) M (2 + ε / 2) (2 * Real.sqrt (d₁ * r₁) - ε / 2) := by
    intro α β hα _
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (u2_small_beyond_two ha₂₁ ha₂₃ hH hmem hsol M hM0 (ε / 4) (by positivity))
    refine ⟨max T 1, fun t ht x hx1 _ => hT t ((le_max_left _ _).trans ht) x ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have := mul_lt_mul_of_pos_right (show 2 + ε / 4 < α by linarith) ht0
    linarith
  have hup3 : GoodUpper1 (u 2) M (2 + ε / 2) (2 * Real.sqrt (d₁ * r₁) - ε / 2) := by
    intro α β hα _
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hc''mem.2 M hM0)
    refine ⟨max T 1, fun t ht x hx1 _ => hT t ((le_max_left _ _).trans ht) x ?_⟩
    have ht0 : 0 < t := by linarith [le_max_right T 1]
    have := mul_lt_mul_of_pos_right (show c'' < α by linarith) ht0
    linarith
  have hl := lower_of_good2 (D := d₁) (ρ := r₁) (a₁ := a₁₂) (a₂ := a₁₃) (m₀ := κ)
    (ε := η / 4) hd₁ hr₁ ha₁₂.le ha₁₃.le hκ (by positivity) (lvn_hasC21 hsol 0) (hsol 0).1
    (hmem 0) (fun p hp => le_of_eq (by rw [sol_eq₀ hsol p hp]; ring)) hgood hup2 hup3
  obtain ⟨Ta, hTa⟩ := hl (2 + ε) (2 * Real.sqrt (d₁ * r₁) - ε) (by linarith) (by linarith)
  obtain ⟨Tb, hTb⟩ := hup2 (2 + ε) (2 * Real.sqrt (d₁ * r₁) - ε) (by linarith) (by linarith)
  obtain ⟨hMb, hM4⟩ := small_M ha₁₂ ha₁₃ hη
  refine eventually_atTop.2 ⟨max (max Ta Tb) 0, fun t ht x hx1 hx2 => ?_⟩
  have hta : Ta ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htb : Tb ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
  have hu0 := hTa t hta x hx1.le hx2.le
  have hu1 := hTb t htb x hx1.le hx2.le
  have g0 := hmem 0 t ht0 x
  have g1 := hmem 1 t ht0 x
  rw [abs_of_nonpos (by linarith [g0.2]), abs_of_nonneg g1.1]
  linarith

/-- **Reduction of Theorem 1.2** to the left part `(ŝ_nlp + ε)t < x < (2 + ε)t` of the middle
zone. -/
theorem thm1_2_of_left_mid (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hr₁ : 0 < r₁) (hr₃ : 0 < r₃)
    (ha₁₂ : 0 < a₁₂) (ha₁₃ : 0 < a₁₃) (ha₂₁ : 0 < a₂₁) (ha₂₃ : 0 < a₂₃) (ha₃₁ : 0 < a₃₁)
    (ha₃₂ : 0 < a₃₂) (hdr₁ : 1 < d₁ * r₁) (ha₂₁₁ : a₂₁ < 1) (ha₁₂₁ : 1 < a₁₂)
    (hlam : 0 < lam) (hH : SatisfiesH lam u₀)
    (hσ : sigma3 d₃ r₃ lam < sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)))
    (hsol : IsSolution d₁ d₃ r₁ r₃ a₁₂ a₁₃ a₂₁ a₂₃ a₃₁ a₃₂ u₀ u)
    (hleft : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁)) + ε) * t < x → x < (2 + ε) * t →
      |u 0 t x - 1| + |u 1 t x| ≤ η) :
    (∀ c > sigma3 d₃ r₃ lam, ∃ c' ∈ upperSpeedSet (u 2), c' < c) ∧
      SatisfiesHc1c2 d₃ r₃ (2 * Real.sqrt (d₁ * r₁)) (sHatNlp a₂₁ (2 * Real.sqrt (d₁ * r₁))) lam
        u₀ u := by
  refine thm1_2_of_mid hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁ ha₃₂ hdr₁ ha₂₁₁ ha₁₂₁ hlam hH hσ
    hsol fun ε hε η hη => ?_
  filter_upwards [hleft ε hε η hη, thm1_2_mid_right hd₁ hd₃ hr₁ hr₃ ha₁₂ ha₁₃ ha₂₁ ha₂₃ ha₃₁
    ha₃₂ hdr₁ ha₂₁₁ hlam hH hσ hsol (ε / 2) (by positivity) η hη, eventually_gt_atTop 0]
    with t h1 h2 ht x hx1 hx2
  by_cases hx : x < (2 + ε) * t
  · exact h1 x hx1 hx
  · push Not at hx
    exact h2 x (by nlinarith) (by nlinarith)

end LiuLiuLam.Internal.ThmB

end
