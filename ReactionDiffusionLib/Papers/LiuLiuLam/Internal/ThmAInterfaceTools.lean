/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBStrip
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBBox

/-!
# Lower bounds for a scalar supersolution with a variable linear reaction

Tools for Q. Liu, S. Liu, K.-Y. Lam III (arXiv:1910.04217v2), Proposition A.4. For a function
`w` with `w_t − w_xx ≥ a(t,x)(g(t,x) − w)`, `a ≥ 0`:

* `hasC21_lincomb`: linear combinations of `C^{2,1}` functions;
* `box_lower_lin`: if `a ≥ a₀ > 0`, `g ≥ k` and `w ≥ m > 0` on a parabolic box, then
  `w ≥ k − ε` at the top centre of the box (subsolution
  `(K − (K − m′)e^{−a₀(t − t₀)}) cos(β(x − x₀))`); `τ`, `L` depend only on `a₀, k, m, ε`;
* `strip_between`: if `g ≥ δ₁ > 0` on the strip `αt ≤ x ≤ βt` and `w ≥ δ` on its two edges,
  then `w` has a positive lower bound on the strip (minimum principle with a constant).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  GirardinLam.Internal

/-- Linear combinations of `C^{2,1}` functions. -/
theorem hasC21_lincomb {w₁ wt₁ wx₁ wxx₁ w₂ wt₂ wx₂ wxx₂ : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (h₁ : HasC21 w₁ wt₁ wx₁ wxx₁ O) (h₂ : HasC21 w₂ wt₂ wx₂ wxx₂ O) (a b : ℝ) :
    HasC21 (fun p => a * w₁ p + b * w₂ p) (fun p => a * wt₁ p + b * wt₂ p)
      (fun p => a * wx₁ p + b * wx₂ p) (fun p => a * wxx₁ p + b * wxx₂ p) O :=
  ⟨fun p hp => ((h₁.hasDerivAt_t p hp).const_mul a).add ((h₂.hasDerivAt_t p hp).const_mul b),
    fun p hp => ((h₁.hasDerivAt_x p hp).const_mul a).add ((h₂.hasDerivAt_x p hp).const_mul b),
    fun p hp => ((h₁.hasDerivAt_xx p hp).const_mul a).add
      ((h₂.hasDerivAt_xx p hp).const_mul b),
    (h₁.continuousOn_t.const_smul a).add (h₂.continuousOn_t.const_smul b),
    (h₁.continuousOn_x.const_smul a).add (h₂.continuousOn_x.const_smul b),
    (h₁.continuousOn_xx.const_smul a).add (h₂.continuousOn_xx.const_smul b)⟩

/-- **Lower bound on a box** for `w_t − w_xx ≥ a (g − w)`, `a ≥ a₀ > 0`, `g ≥ k`. -/
theorem box_lower_lin {a₀ k m ε : ℝ} (ha₀ : 0 < a₀) (hm : 0 < m) (hε : 0 < ε) :
    ∃ τ > (0 : ℝ), ∃ L > (0 : ℝ), ∀ (t₀ x₀ A M : ℝ) (w wt wx wxx a g : ℝ × ℝ → ℝ),
      HasC21 w wt wx wxx (boxO t₀ τ x₀ L) → ContinuousOn w (boxC t₀ τ x₀ L) →
      (∀ p ∈ boxC t₀ τ x₀ L, m ≤ w p ∧ w p ≤ M) →
      (∀ p ∈ boxO t₀ τ x₀ L, a₀ ≤ a p ∧ a p ≤ A ∧ k ≤ g p) →
      (∀ p ∈ boxO t₀ τ x₀ L, a p * (g p - w p) ≤ wt p - wxx p) →
      k - ε ≤ w (t₀ + τ, x₀) := by
  rcases le_or_gt k ε with hkε | hkε
  · refine ⟨1, one_pos, 1, one_pos, fun t₀ x₀ _ _ w _ _ _ _ _ _ _ hw _ _ => ?_⟩
    have := (hw (t₀ + 1, x₀) ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩).1
    linarith
  set K := k - ε / 2 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  set m' := min m K with hm'
  have hm'0 : 0 < m' := lt_min hm hK0
  have hm'K : m' ≤ K := min_le_right _ _
  set β := Real.sqrt (a₀ * ε / (2 * K)) with hβ
  have hβ0 : 0 < β := Real.sqrt_pos.2 (by positivity)
  have hβ2 : β ^ 2 * K = a₀ * (ε / 2) := by
    rw [hβ, Real.sq_sqrt (by positivity)]; field_simp
  set L := π / (2 * β) with hL
  have hL0 : 0 < L := by positivity
  have h2K : 0 < 2 * K / ε := by positivity
  set τ := Real.log (2 * K / ε + 1) / a₀ with hτ
  have hlog0 : 0 < Real.log (2 * K / ε + 1) := Real.log_pos (by linarith)
  have hτ0 : 0 < τ := by positivity
  refine ⟨τ, hτ0, L, hL0, fun t₀ x₀ A M w wt wx wxx a g hw hwc hw01 ha hsup => ?_⟩
  set θ : ℝ → ℝ := fun t => K - (K - m') * exp (-(a₀ * (t - t₀))) with hθ
  set W : ℝ × ℝ → ℝ := fun p => θ p.1 * cos (β * (p.2 - x₀)) with hW
  have hWC : HasC21 W
      (fun p => (K - m') * (a₀ * exp (-(a₀ * (p.1 - t₀)))) * cos (β * (p.2 - x₀)))
      (fun p => θ p.1 * (-(sin (β * (p.2 - x₀))) * β))
      (fun p => θ p.1 * (-(cos (β * (p.2 - x₀)) * β) * β)) (boxO t₀ τ x₀ L) := by
    refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, ?_, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s => -(a₀ * (s - t₀))) (-(a₀ * 1)) p.1 :=
        (((hasDerivAt_id p.1).sub_const t₀).const_mul a₀).neg
      have := ((h1.exp.const_mul (K - m')).const_sub K).mul_const (cos (β * (p.2 - x₀)))
      exact this.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((Real.hasDerivAt_cos _).comp p.2 h1).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · have h1 : HasDerivAt (fun y => β * (y - x₀)) (β * 1) p.2 :=
        ((hasDerivAt_id p.2).sub_const x₀).const_mul β
      have := ((((Real.hasDerivAt_sin _).comp p.2 h1).neg).mul_const β).const_mul (θ p.1)
      exact this.congr_deriv (by ring)
    · exact Continuous.continuousOn (by fun_prop)
    · exact Continuous.continuousOn (by simp only [hθ]; fun_prop)
    · exact Continuous.continuousOn (by simp only [hθ]; fun_prop)
  have hθ_mem : ∀ t, t₀ ≤ t → m' ≤ θ t ∧ θ t ≤ K := by
    intro t ht
    have hE : exp (-(a₀ * (t - t₀))) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    have hE0 := exp_pos (-(a₀ * (t - t₀)))
    simp only [hθ]
    constructor <;> nlinarith
  have hcos : ∀ y, |y - x₀| ≤ L → 0 ≤ cos (β * (y - x₀)) := by
    intro y hy
    apply cos_nonneg_of_mem_Icc
    have h1 : |β * (y - x₀)| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hβ0]
      calc β * |y - x₀| ≤ β * L := mul_le_mul_of_nonneg_left hy hβ0.le
        _ = π / 2 := by rw [hL]; field_simp
    exact abs_le.1 h1
  have hO := isOpen_boxO t₀ τ x₀ L
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => a p * (g p - z) with hf
  have hsubW : IsGenSubD 1 (fun _ => 0) f W (boxO t₀ τ x₀ L) := by
    refine isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hWC, fun p hp => ?_⟩
    simp only [parabolicOpD, hf, hW]
    have hx : |p.2 - x₀| ≤ L := abs_le.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
    set φ := cos (β * (p.2 - x₀))
    have hφ0 : 0 ≤ φ := hcos p.2 hx
    have hφ1 : φ ≤ 1 := cos_le_one _
    obtain ⟨hθ1, hθ2⟩ := hθ_mem p.1 hp.1.1.le
    obtain ⟨ha1, -, hg⟩ := ha p hp
    set E := exp (-(a₀ * (p.1 - t₀)))
    have hθE : θ p.1 = K - (K - m') * E := rfl
    have e1 : (K - m') * (a₀ * E) = a₀ * (K - θ p.1) := by rw [hθE]; ring
    have h1 : β ^ 2 * θ p.1 ≤ a₀ * (ε / 2) := by
      rw [← hβ2]; exact mul_le_mul_of_nonneg_left hθ2 (by positivity)
    have h2 : 0 ≤ g p - θ p.1 * φ := by
      have : θ p.1 * φ ≤ θ p.1 := mul_le_of_le_one_right (by linarith) hφ1
      linarith
    have h3 : a₀ * (g p - θ p.1 * φ) ≤ a p * (g p - θ p.1 * φ) :=
      mul_le_mul_of_nonneg_right ha1 h2
    have h4 : φ * (a₀ * (k - θ p.1)) ≤ a₀ * (g p - θ p.1 * φ) := by
      have : φ * (k - θ p.1) ≤ g p - θ p.1 * φ := by nlinarith
      nlinarith
    have h5 : φ * (a₀ * (K - θ p.1) + β ^ 2 * θ p.1) ≤ φ * (a₀ * (k - θ p.1)) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0
      have : a₀ * (K - θ p.1) + a₀ * (ε / 2) = a₀ * (k - θ p.1) := by rw [hK]; ring
      linarith
    have e2 : (K - m') * (a₀ * E) * φ - 1 * (θ p.1 * (-(φ * β) * β)) =
        φ * (a₀ * (K - θ p.1) + β ^ 2 * θ p.1) := by rw [e1]; ring
    simp only [zero_mul, sub_zero]
    linarith
  have hsupw : IsGenSuperD 1 (fun _ => 0) f w (boxO t₀ τ x₀ L) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw, fun p hp => by
      simp only [parabolicOpD, hf]; linarith [hsup p hp]⟩
  have hcmp := scalar_comparisonD_closed (t₀ := t₀) (T₁ := t₀ + τ) zero_le_one hO
    (boxO_time _ _ _ _) (boxO_subset _ _ _ _) (isClosed_boxC _ _ _ _)
    (fun _ _ => ⟨A, fun p hp z z' _ _ => by
      obtain ⟨ha1, ha2, -⟩ := ha p hp
      simp only [hf]
      rw [show a p * (g p - z) - a p * (g p - z') = a p * (z' - z) by ring, abs_mul,
        abs_of_pos (ha₀.trans_le ha1), abs_sub_comm]
      exact mul_le_mul_of_nonneg_right ha2 (abs_nonneg _)⟩)
    (Continuous.continuousOn (by simp only [hW, hθ]; fun_prop)) (hwc.mono inter_subset_left)
    ⟨K + |M| + 1, fun p hp => by
      have h01 := hw01 p hp.1
      obtain ⟨hθ1, hθ2⟩ := hθ_mem p.1 hp.1.1.1
      refine ⟨?_, by
        rw [abs_of_nonneg (by linarith)]; linarith [le_abs_self M, abs_nonneg M]⟩
      simp only [hW]
      rw [abs_mul, abs_of_pos (by linarith : 0 < θ p.1)]
      have := abs_cos_le_one (β * (p.2 - x₀))
      nlinarith [abs_nonneg M]⟩
    hsubW hsupw (fun p hp hpO hpT => by
      have h01 := hw01 p hp
      simp only [hW]
      rcases boxC_boundary hp hpO hpT with h | h
      · have hθt : θ p.1 = m' := by
          simp only [hθ, h, sub_self, mul_zero, neg_zero, exp_zero]; ring
        rw [hθt]
        have := cos_le_one (β * (p.2 - x₀))
        have := min_le_left m K
        nlinarith
      · have hc0 : cos (β * (p.2 - x₀)) = 0 := by
          rcases abs_eq hL0.le |>.1 h with h' | h'
          · rw [h', hL]; field_simp; exact cos_pi_div_two
          · rw [h', hL, mul_neg]; field_simp; rw [cos_neg]; exact cos_pi_div_two
        rw [hc0, mul_zero]; exact (hm.trans_le h01.1).le)
  have hp : (t₀ + τ, x₀) ∈ boxC t₀ τ x₀ L :=
    ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have key := hcmp _ hp le_rfl
  simp only [hW, hθ, sub_self, mul_zero, cos_zero, mul_one] at key
  have he1 : K * exp (-(a₀ * (t₀ + τ - t₀))) ≤ ε / 2 := by
    have : -(a₀ * (t₀ + τ - t₀)) = -Real.log (2 * K / ε + 1) := by
      rw [hτ]; field_simp; ring
    rw [this, exp_neg, exp_log (by positivity), ← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    have : ε / 2 * (2 * K / ε) = K := by field_simp
    nlinarith
  have hE0 := exp_pos (-(a₀ * (t₀ + τ - t₀)))
  have : (K - m') * exp (-(a₀ * (t₀ + τ - t₀))) ≤ K * exp (-(a₀ * (t₀ + τ - t₀))) := by
    nlinarith
  linarith

/-- **Minimum principle on a strip** `αt ≤ x ≤ βt` for `w_t − w_xx ≥ a (g − w)`, `a ≥ 0`. -/
theorem strip_between {α β δ δ₁ T₁ T₂ A M : ℝ} (hαβ : α < β) (hδ : 0 < δ) (hδ₁ : 0 < δ₁)
    {w wt wx wxx a g : ℝ × ℝ → ℝ} (hw : HasC21 w wt wx wxx (Ioi 0 ×ˢ univ))
    (hwc : ContinuousOn w (Ici 0 ×ˢ univ)) (hwM : ∀ p : ℝ × ℝ, 0 ≤ p.1 → |w p| ≤ M)
    (hpos : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < w p)
    (ha : ∀ p : ℝ × ℝ, 0 < p.1 → 0 ≤ a p ∧ a p ≤ A)
    (hg : ∀ t, T₂ ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → δ₁ ≤ g (t, x))
    (hsup : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), a p * (g p - w p) ≤ wt p - wxx p)
    (hedge : ∀ t, T₁ ≤ t → δ ≤ w (t, α * t) ∧ δ ≤ w (t, β * t)) :
    ∃ δ' > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x → x ≤ β * t → δ' ≤ w (t, x) := by
  set T₀ := max (max T₁ T₂) 1 with hT₀
  have hT₀1 : 1 ≤ T₀ := le_max_right _ _
  have hT₀0 : 0 < T₀ := by linarith
  have hT₁ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₂ : T₂ ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hsl : ContinuousOn (fun x => w (T₀, x)) (Icc (α * T₀) (β * T₀)) :=
    (hwc.comp (Continuous.prodMk_right T₀).continuousOn
      (fun x _ => ⟨hT₀0.le, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by nlinarith)) hsl
  set m₀ := w (T₀, xm) with hm₀
  have hm₀0 : 0 < m₀ := hpos _ hT₀0
  set δ' := min (min δ δ₁) m₀ with hδ'
  have hδ'0 : 0 < δ' := lt_min (lt_min hδ hδ₁) hm₀0
  have hδ'δ : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ'δ₁ : δ' ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ'm : δ' ≤ m₀ := min_le_right _ _
  refine ⟨δ', hδ'0, T₀, fun t ht x hx1 hx2 => ?_⟩
  set Dm : Set (ℝ × ℝ) := {p | T₀ < p.1} ∩ ({p | α * p.1 < p.2} ∩ {p | p.2 < β * p.1})
    with hDm
  set C : Set (ℝ × ℝ) := {p | T₀ ≤ p.1} ∩ ({p | α * p.1 ≤ p.2} ∩ {p | p.2 ≤ β * p.1})
    with hC
  have hDo : IsOpen Dm := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt (by fun_prop) continuous_snd).inter (isOpen_lt continuous_snd (by fun_prop)))
  have hCc : IsClosed C := (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le (by fun_prop) continuous_snd).inter (isClosed_le continuous_snd (by fun_prop)))
  have hDC : Dm ⊆ C := fun p hp => by
    obtain ⟨h1, h2, h3⟩ := hp
    simp only [hC, mem_inter_iff, mem_ofPred_eq] at h1 h2 h3 ⊢
    exact ⟨h1.le, h2.le, h3.le⟩
  have hDt : Dm ⊆ {p | T₀ < p.1} := fun p hp => hp.1
  have hDs : Dm ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hT₀0.trans hp.1, trivial⟩
  have hCs : C ⊆ Ici 0 ×ˢ univ := fun p hp => ⟨hT₀0.le.trans hp.1, trivial⟩
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => a p * (g p - z) with hf
  have hsub : IsGenSubD 1 (fun _ => 0) f (fun _ => δ') Dm :=
    isGenSubD_const hDo fun p hp => by
      simp only [hf]
      have hp1 : 0 < p.1 := hT₀0.trans hp.1
      have := hg p.1 (hT₂.trans hp.1.le) p.2 hp.2.1.le hp.2.2.le
      exact mul_nonneg (ha p hp1).1 (by linarith)
  have hsupw : IsGenSuperD 1 (fun _ => 0) f w Dm :=
    isGenSuperD_of_isClassicalSuperD hDo ⟨_, _, _, hw.mono hDs, fun p hp => by
      simp only [parabolicOpD, hf]
      have := hsup p (hDs hp)
      linarith⟩
  have key := scalar_comparisonD_closed (t₀ := T₀) (T₁ := t) zero_le_one hDo hDt hDC hCc
    (fun _ _ => ⟨A, fun p hp z z' _ _ => by
      obtain ⟨ha1, ha2⟩ := ha p (hT₀0.trans hp.1)
      simp only [hf]
      rw [show a p * (g p - z) - a p * (g p - z') = a p * (z' - z) by ring, abs_mul,
        abs_of_nonneg ha1, abs_sub_comm]
      exact mul_le_mul_of_nonneg_right ha2 (abs_nonneg _)⟩)
    continuousOn_const (hwc.mono (inter_subset_left.trans hCs))
    ⟨max δ' M, fun p hp => ⟨by rw [abs_of_pos hδ'0]; exact le_max_left _ _,
      (hwM p (hT₀0.le.trans hp.1.1)).trans (le_max_right _ _)⟩⟩
    hsub hsupw (fun p hp hpD hpT => by
      obtain ⟨h1, h2, h3⟩ := hp
      simp only [mem_ofPred_eq] at h1 h2 h3
      by_cases e1 : T₀ < p.1
      · by_cases e2 : α * p.1 < p.2
        · have e3 : p.2 = β * p.1 := by
            by_contra hne
            exact hpD ⟨e1, e2, lt_of_le_of_ne h3 hne⟩
          have := (hedge p.1 (hT₁.trans h1)).2
          rw [← e3] at this
          exact hδ'δ.trans this
        · have e3 : p.2 = α * p.1 := le_antisymm (not_lt.1 e2) h2
          have := (hedge p.1 (hT₁.trans h1)).1
          rw [← e3] at this
          exact hδ'δ.trans this
      · have e3 : p.1 = T₀ := le_antisymm (not_lt.1 e1) h1
        have hp2 : p.2 ∈ Icc (α * T₀) (β * T₀) := ⟨by rw [← e3]; exact h2, by
          rw [← e3]; exact h3⟩
        have := hmin hp2
        simp only [mem_ofPred_eq] at this
        rw [show p = (T₀, p.2) from Prod.ext e3 rfl]
        exact hδ'm.trans this)
  exact key (t, x) ⟨ht, hx1, hx2⟩ le_rfl

end LiuLiuLam.Internal.ThmB

end
