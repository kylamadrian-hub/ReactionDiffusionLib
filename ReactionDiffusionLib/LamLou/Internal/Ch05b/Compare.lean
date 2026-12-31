/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.LocalMax
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator

/-!
# Parabolic comparison for nonlinearities that are only one-sided Lipschitz in `s`

Lam–Lou §5.1 assumes on `F = F(x, s)` only (5.4): `|F(x₁, s₁) − F(x₂, s₂)| ≤
C₁(R)(|x₁ − x₂|^β + |s₁ − s₂|)` for `0 ≤ s_i ≤ R`; `F` need not be differentiable in `s` nor
continuous up to `∂Ω`. The comparison core `Ch01Cmp.le_of_data` uses the continuity of `f` only
for the uniform continuity of `f` in the gradient variable; for `f` independent of the gradient
this step is trivial. This file copies `le_of_data`, `le_of_data_autonomous` and the two halves of
Corollary 1.2.4(1) (`monotoneOn_of_subequilibrium`, `antitoneOn_of_superequilibrium`) with the
hypotheses on `f` replaced by: independent of the gradient, and one-sided Lipschitz in `s` on
bounded sets.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.le_of_data_indep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.le_of_data_autonomous_indep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.monotoneOn_of_subequilibrium_indep`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.antitoneOn_of_superequilibrium_indep`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen ReactionDiffusionLib.LamLou.Internal.Ch01Cmp
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Comparison with local data** (copy of `Ch01Cmp.le_of_data`) for a nonlinearity independent
of the gradient variable: the continuity of `f` is not needed (it was used only for the uniform
continuity of `f` in the gradient variable). -/
theorem le_of_data_indep {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {T : ℝ} (hT : 0 ≤ T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (ha : ContinuousOn a (closure Ω ×ˢ Icc 0 T)) (hb : ContinuousOn b (closure Ω ×ˢ Icc 0 T))
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 T))
    (hell : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    {f : E × ℝ → ℝ → E → ℝ}
    (hfq : ∀ X : E × ℝ, ∀ s : ℝ, ∀ q q' : E, f X s q = f X s q')
    (hfs : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f X s₁ q - f X s₂ q ≤ K * (s₁ - s₂))
    {w₁ w₂ : E × ℝ → ℝ} (hw₁ : ContinuousOn w₁ (closure Ω ×ˢ Icc 0 T))
    (hw₂ : ContinuousOn w₂ (closure Ω ×ˢ Icc 0 T)) (h0 : ∀ x ∈ Ω, w₁ (x, 0) ≤ w₂ (x, 0))
    (hint : ∀ t₁ > (0 : ℝ), ∃ R : ℝ, ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, t₁ ≤ X₀.2 →
      ∃ P₁ P₂ : Prop, (P₁ ∨ P₂) ∧ IsIntSub (Ω ×ˢ Ioc 0 T) a b c f w₁ X₀ P₁ R ∧
        IsIntSuper (Ω ×ˢ Ioc 0 T) a b c f w₂ X₀ P₂ R)
    (hbd : ∀ X₀ ∈ frontier Ω ×ˢ Ioc 0 T, w₁ X₀ ≤ w₂ X₀ ∨ ∃ v : E, ∃ r : ℝ,
      0 < ⟪v, -inwardUnitNormal Ω X₀.1⟫ ∧ 0 ≤ r ∧
      IsBdrySub Ω v r (fun x => w₁ (x, X₀.2) - w₂ (x, X₀.2)) X₀.1) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, w₁ X ≤ w₂ X := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hΩc := hΩb.isBounded.isCompact_closure
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) := hΩc.prod isCompact_Icc
  set w : E × ℝ → ℝ := fun X => w₁ X - w₂ X with hwdef
  have hw : ContinuousOn w (closure Ω ×ˢ Icc 0 T) := hw₁.sub hw₂
  have h0' : ∀ x ∈ closure Ω, w (x, 0) ≤ 0 :=
    le_zero_closure hT hw (fun x hx => sub_nonpos.2 (h0 x hx))
  obtain ⟨h, hh2, hh0, hhB⟩ := exists_uniform_boundary_weight hΩ
  obtain ⟨Kc, hKc⟩ := hK.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := exists_bound_parabolicOp_weight hK c ha hb hh2
  obtain ⟨G, hG⟩ :=
    hΩc.exists_bound_of_continuousOn (hh2.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hw₁
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hw₂
  obtain ⟨Kf, hKf⟩ := hfs (max M₁ M₂)
  set lam := max 0 (Kc + Kf + 1) with hlamdef
  have hlam0 : 0 ≤ lam := le_max_left _ _
  have hlamc : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 1 ≤ lam - c X - Kf := fun X hX => by
    have h1 := hKc X hX
    rw [Real.norm_eq_abs] at h1
    have h2 := le_abs_self (c X)
    have h3 := le_max_right 0 (Kc + Kf + 1)
    linarith
  have hMw : ∀ X ∈ closure Ω ×ˢ Icc 0 T, w₁ X ∈ Icc (-max M₁ M₂) (max M₁ M₂) ∧
      w₂ X ∈ Icc (-max M₁ M₂) (max M₁ M₂) := fun X hX => by
    have h1 := hM₁ X hX
    have h2 := hM₂ X hX
    rw [Real.norm_eq_abs] at h1 h2
    have := le_max_left M₁ M₂
    have := le_max_right M₁ M₂
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [abs_le.1 h1, abs_le.1 h2]
  intro X hX
  refine sub_nonpos.1 (nonpos_of_forall_isMaxOn hΩc hw h0' hh2.continuous.continuousOn hh0 lam
    ?_ X hX)
  intro m₀ hm₀
  obtain ⟨δw, hδw, hδw'⟩ :=
    Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hw) m₀ hm₀
  obtain ⟨R, hR⟩ := hint δw hδw
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, 0 < δ := ⟨1, one_pos⟩
  have hδf : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ s ∈ Icc (-max M₁ M₂) (max M₁ M₂),
      ∀ q₁ ∈ closedBall (0 : E) (R + 1), ∀ q₂ ∈ closedBall (0 : E) (R + 1), ‖q₁ - q₂‖ < δ →
        |f X s q₁ - f X s q₂| < m₀ / 3 := fun X _ s _ q₁ _ q₂ _ _ => by
    rw [hfq X s q₁ q₂, sub_self, abs_zero]
    positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC X hX)
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG X.1 hX.1)
  have hEpos : 0 < (G + 1) * Real.exp (lam * T) := by positivity
  refine ⟨min (m₀ / (3 * (C + 1))) (min 1 δ / ((G + 1) * Real.exp (lam * T))),
    lt_min (by positivity) (div_pos (lt_min one_pos hδ) hEpos), ?_⟩
  intro ε hε X₀ hX₀ hmax hm
  have hε1 : ε * (3 * (C + 1)) < m₀ :=
    (lt_div_iff₀ (by positivity)).1 (hε.2.trans_le (min_le_left _ _))
  have hε2 : ε * ((G + 1) * Real.exp (lam * T)) < min 1 δ :=
    (lt_div_iff₀ hEpos).1 (hε.2.trans_le (min_le_right _ _))
  have hX₀K : X₀ ∈ closure Ω ×ˢ Icc 0 T := ⟨hX₀.1, hX₀.2.1.le, hX₀.2.2⟩
  set e := Real.exp (-lam * X₀.2) with hedef
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hlam0) hX₀.2.1.le)
  have heT : Real.exp (-lam * T) ≤ e := Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_left hX₀.2.2 hlam0
    linarith)
  have hεh : ε * h X₀.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.1.le (hh0 X₀.1 hX₀.1)
  have hew : m₀ ≤ e * w X₀ := by linarith
  have hwnn : 0 < w X₀ := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonneg_of_nonpos he0.le hneg]
  have hwpos : m₀ ≤ w X₀ := by nlinarith [mul_nonneg (sub_nonneg.2 he1) hwnn.le]
  have ht₁ : δw ≤ X₀.2 := by
    by_contra hlt
    push Not at hlt
    have hY : (X₀.1, (0 : ℝ)) ∈ closure Ω ×ˢ Icc 0 T := ⟨hX₀.1, left_mem_Icc.2 hT⟩
    have hd : dist X₀ (X₀.1, 0) < δw := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hX₀.2.1,
        max_eq_right hX₀.2.1.le]
      exact hlt
    have h1 := hδw' X₀ hX₀K _ hY hd
    rw [Real.dist_eq] at h1
    have h2 := h0' X₀.1 hX₀.1
    have h3 := le_abs_self (w X₀ - w (X₀.1, 0))
    linarith
  by_cases hxΩ : X₀.1 ∈ Ω
  · -- an interior maximum point
    have hX₀Ω : X₀ ∈ Ω ×ˢ Ioc 0 T := ⟨hxΩ, hX₀.2⟩
    obtain ⟨P₁, P₂, hP, ⟨V₁, hV₁, θ₁, hθ₁, hle₁, heq₁, hineq₁, hb₁⟩,
      ⟨V₂, hV₂, θ₂, hθ₂, hle₂, heq₂, hineq₂, hb₂⟩⟩ := hR X₀ hX₀Ω ht₁
    have hV₁o := IsC21On.isOpen hθ₁
    have hV₂o := IsC21On.isOpen hθ₂
    have hθ₁' : IsC21On (V₁ ∩ V₂) θ₁ := IsC21On.inter hθ₁ hV₂o
    have hθ₂' : IsC21On (V₁ ∩ V₂) θ₂ :=
      IsC21On.mono hθ₂ (hV₁o.inter hV₂o) inter_subset_right
    have hΘ := IsC21On.sub hθ₁' hθ₂'
    have hX₀V : X₀ ∈ V₁ ∩ V₂ := ⟨hV₁, hV₂⟩
    obtain ⟨hstep, hgrad⟩ := interior_step (a := a) (b := b) (c := c) hΩo hΘ hX₀V hX₀Ω hh2
      (lam := lam) (ε := ε) (W := fun X => Real.exp (-lam * X.2) * w X + ε * h X.1)
      (fun Y hY => by
        have h1 := hle₁ Y ⟨hY.1.1, hY.2⟩
        have h2 := hle₂ Y ⟨hY.1.2, hY.2⟩
        have h3 := mul_le_mul_of_nonneg_left (show θ₁ Y - θ₂ Y ≤ w₁ Y - w₂ Y by linarith)
          (Real.exp_pos (-lam * Y.2)).le
        simp only [hwdef]
        linarith)
      (by simp only [hwdef, heq₁, heq₂])
      (fun Y hY => hmax Y ⟨subset_closure hY.1, hY.2.1.le, hY.2.2⟩)
      (hell X₀ hX₀Ω)
    rw [← hedef] at hstep hgrad
    rw [parabolicOp_sub hθ₁' hθ₂' hX₀V] at hstep
    simp only [heq₁, heq₂] at hstep
    -- the gradients
    set q₁ := gradient (fun y => θ₁ (y, X₀.2)) X₀.1 with hq₁
    set q₂ := gradient (fun y => θ₂ (y, X₀.2)) X₀.1 with hq₂
    have hD : HasFDerivAt (fun y => θ₁ (y, X₀.2) - θ₂ (y, X₀.2))
        (fderiv ℝ (fun y => θ₁ (y, X₀.2)) X₀.1 - fderiv ℝ (fun y => θ₂ (y, X₀.2)) X₀.1) X₀.1 :=
      (IsC21On.differentiableAt_slice hθ₁' hX₀V).hasFDerivAt.sub
        (IsC21On.differentiableAt_slice hθ₂' hX₀V).hasFDerivAt
    rw [hD.fderiv] at hgrad
    have hqq : ‖q₁ - q₂‖ = ‖fderiv ℝ (fun y => θ₁ (y, X₀.2)) X₀.1 -
        fderiv ℝ (fun y => θ₂ (y, X₀.2)) X₀.1‖ := by
      rw [hq₁, hq₂, gradient, gradient, ← map_sub, LinearIsometryEquiv.norm_map]
    have hnorm : e * ‖q₁ - q₂‖ ≤ ε * G := by
      have h1 := congrArg norm (eq_neg_of_add_eq_zero_left hgrad)
      rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg he0.le,
        Real.norm_of_nonneg hε.1.le] at h1
      rw [hqq, h1]
      exact mul_le_mul_of_nonneg_left (hG X₀.1 hX₀.1) hε.1.le
    have hEE : Real.exp (-lam * T) * Real.exp (lam * T) = 1 := by
      rw [← Real.exp_add]
      simp
    have hdq : ‖q₁ - q₂‖ < min 1 δ := by
      have h1 : ‖q₁ - q₂‖ * Real.exp (-lam * T) ≤ ε * G := by
        nlinarith [norm_nonneg (q₁ - q₂)]
      have h2 : ‖q₁ - q₂‖ ≤ ε * G * Real.exp (lam * T) := by
        have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (lam * T)).le
        rw [mul_assoc, hEE, mul_one] at this
        exact this
      have h3 : ε * G * Real.exp (lam * T) ≤ ε * ((G + 1) * Real.exp (lam * T)) := by
        have := Real.exp_pos (lam * T)
        nlinarith [hε.1]
      linarith
    -- the nonlinearity
    obtain ⟨hs₁, hs₂⟩ := hMw X₀ hX₀K
    have hsle : w₂ X₀ ≤ w₁ X₀ := by
      have : w X₀ = w₁ X₀ - w₂ X₀ := rfl
      linarith
    have hfd : f X₀ (w₁ X₀) q₁ - f X₀ (w₂ X₀) q₂ ≤ Kf * (w₁ X₀ - w₂ X₀) + m₀ / 3 := by
      have hd1 : ‖q₁ - q₂‖ < 1 := hdq.trans_le (min_le_left _ _)
      have hdδ : ‖q₁ - q₂‖ < δ := hdq.trans_le (min_le_right _ _)
      rcases hP with hp | hp
      · have hq1 := hb₁ hp
        have hq2 : ‖q₂‖ ≤ R + 1 := by
          have := norm_sub_norm_le q₂ q₁
          rw [norm_sub_rev] at this
          linarith
        have h1 := hδf X₀ hX₀K (w₁ X₀) hs₁ q₁ (mem_closedBall_zero_iff.2 (by linarith)) q₂
          (mem_closedBall_zero_iff.2 hq2) hdδ
        have h2 := hKf X₀ hX₀K q₂ (w₁ X₀) hs₁ (w₂ X₀) hs₂ hsle
        linarith [le_abs_self (f X₀ (w₁ X₀) q₁ - f X₀ (w₁ X₀) q₂)]
      · have hq2 := hb₂ hp
        have hq1 : ‖q₁‖ ≤ R + 1 := by
          have := norm_sub_norm_le q₁ q₂
          linarith
        have h1 := hδf X₀ hX₀K (w₂ X₀) hs₂ q₁ (mem_closedBall_zero_iff.2 hq1) q₂
          (mem_closedBall_zero_iff.2 (by linarith)) hdδ
        have h2 := hKf X₀ hX₀K q₁ (w₁ X₀) hs₁ (w₂ X₀) hs₂ hsle
        linarith [le_abs_self (f X₀ (w₂ X₀) q₁ - f X₀ (w₂ X₀) q₂)]
    rw [heq₁] at hineq₁
    rw [heq₂] at hineq₂
    have hew' : m₀ ≤ e * (w₁ X₀ - w₂ X₀) := hew
    have hP1 : e * (parabolicOp a b c θ₁ X₀ - parabolicOp a b c θ₂ X₀) ≤
        e * (Kf * (w₁ X₀ - w₂ X₀) + m₀ / 3) :=
      mul_le_mul_of_nonneg_left (by linarith) he0.le
    have hP2 : 0 ≤ (lam - c X₀ - Kf - 1) * (e * (w₁ X₀ - w₂ X₀)) :=
      mul_nonneg (by linarith [hlamc X₀ hX₀K]) (by linarith)
    have hP3 : e * (m₀ / 3) ≤ m₀ / 3 := mul_le_of_le_one_left (by positivity) he1
    have hP4 : ε * (parabolicOp a b c (fun Y => h Y.1) X₀ + c X₀ * h X₀.1) ≤ ε * C :=
      mul_le_mul_of_nonneg_left (le_of_abs_le (hC X₀ hX₀K)) hε.1.le
    have hP5 : ε * C < m₀ / 3 := by linarith [hε.1]
    linarith
  · -- a boundary maximum point
    have hfr : X₀.1 ∈ frontier Ω := ⟨hX₀.1, by rwa [hΩo.interior_eq]⟩
    rcases hbd X₀ ⟨hfr, hX₀.2⟩ with hle |
      ⟨v, r, hv, hr, ⟨A, F, A', DF, hA, hF, hDF, hFd, hev, heqA, hB⟩⟩
    · have : w X₀ ≤ 0 := sub_nonpos.2 hle
      linarith
    · simp only [Prod.mk.eta] at heqA
      have hwz : w X₀ = A X₀.1 + F X₀.1 := by rw [heqA]
      have hAA : HasFDerivAt (fun x => e * A x + ε * h x) (e • A' + ε • fderiv ℝ h X₀.1) X₀.1 :=
        (hA.const_mul e).add ((hh2.differentiable (by norm_num) X₀.1).hasFDerivAt.const_mul ε)
      have hFF : ContinuousOn (fun x => -e * F x) (closure Ω) := continuousOn_const.mul hF
      have hDFF : ContinuousOn (fun x => (-e) • DF x) (closure Ω) := hDF.const_smul (-e)
      have hFFd : ∀ x ∈ Ω, HasFDerivAt (fun x => -e * F x) ((-e) • DF x) x :=
        fun x hx => (hFd x hx).const_mul (-e)
      have key := apply_le_of_isMaxOn_sub hΩb hfr hv hAA hFF hDFF hFFd
        (by
          filter_upwards [hev, self_mem_nhdsWithin] with x hx₁ hx
          have hxK : (x, X₀.2) ∈ closure Ω ×ˢ Icc 0 T := ⟨hx, hX₀K.2⟩
          have h1 : e * w (x, X₀.2) + ε * h x ≤ e * w X₀ + ε * h X₀.1 := hmax (x, X₀.2) hxK
          simp only [hwdef] at h1
          have h2 := mul_le_mul_of_nonneg_left hx₁ he0.le
          simp only [hwdef] at hwz
          rw [hwz] at h1
          linarith)
      simp only [add_apply, smul_apply, smul_eq_mul] at key
      have hP1 := mul_le_mul_of_nonneg_left hB he0.le
      have hP3 : 0 ≤ r * (e * (A X₀.1 + F X₀.1) + ε * h X₀.1) := by
        rw [← hwz]
        exact mul_nonneg hr (by linarith)
      have hP4 := mul_lt_mul_of_pos_left (hhB X₀.1 hfr v hv r hr) hε.1
      linarith

/-- (Copy of `Ch01Cmp.le_of_data_autonomous`: `f` independent of the gradient, one-sided
Lipschitz in `s`.)
The core `le_of_data` for time-independent coefficients and nonlinearity, with the
hypotheses of Lam–Lou §1.2 on `f` (continuity, differentiability in `s`, `∂_s f` bounded above
on bounded sets) and boundary data for `B = p · D + p^0` at every boundary point. -/
theorem le_of_data_autonomous_indep {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E}
    {c p0 : E → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {f : E → ℝ → E → ℝ}
    (hfq : ∀ x : E, ∀ s : ℝ, ∀ q q' : E, f x s q = f x s q')
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f x s₁ q - f x s₂ q ≤ K * (s₁ - s₂))
    {T : ℝ} (hT : 0 ≤ T) {w₁ w₂ : E × ℝ → ℝ} (hw₁ : ContinuousOn w₁ (closure Ω ×ˢ Icc 0 T))
    (hw₂ : ContinuousOn w₂ (closure Ω ×ˢ Icc 0 T)) (h0 : ∀ x ∈ Ω, w₁ (x, 0) ≤ w₂ (x, 0))
    (hint : ∀ t₁ > (0 : ℝ), ∃ R : ℝ, ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, t₁ ≤ X₀.2 →
      ∃ P₁ P₂ : Prop, (P₁ ∨ P₂) ∧
        IsIntSub (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) w₁ X₀ P₁ R ∧
        IsIntSuper (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) w₂ X₀ P₂ R)
    (hbd : ∀ X₀ ∈ frontier Ω ×ˢ Ioc 0 T,
      IsBdrySub Ω (p X₀.1) (p0 X₀.1) (fun x => w₁ (x, X₀.2)) X₀.1 ∧
      IsBdrySuper Ω (p X₀.1) (p0 X₀.1) (fun x => w₂ (x, X₀.2)) X₀.1) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, w₁ X ≤ w₂ X := by
  obtain ⟨hΩ, ha, hb, hc, ⟨lam0, hlam0, hell⟩, hp, hp0⟩ := hset
  have hfst : MapsTo (fun X : E × ℝ => X.1) (closure Ω ×ˢ Icc 0 T) (closure Ω) :=
    fun X hX => hX.1
  refine le_of_data_indep hΩ hT (ha.comp continuousOn_fst hfst) (hb.comp continuousOn_fst hfst)
    (hc.comp continuousOn_fst hfst)
    (fun X hX ξ => le_trans (by positivity) (hell X.1 hX.1 ξ))
    (fun X s q q' => hfq X.1 s q q') (fun M => ?_) hw₁ hw₂ h0 hint
    (fun X₀ hX₀ => Or.inr ⟨p X₀.1, p0 X₀.1, hp X₀.1 hX₀.1, hp0 X₀.1 hX₀.1,
      (hbd X₀ hX₀).1.sub_super (hbd X₀ hX₀).2⟩)
  obtain ⟨K, hK⟩ := hf_s M
  exact ⟨K, fun X hX q s₁ hs₁ s₂ hs₂ hle => hK X.1 hX.1 q s₁ hs₁ s₂ hs₂ hle⟩

section Sattinger

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {T : ℝ} {u : E × ℝ → ℝ}

/-- **Lam–Lou, Corollary 1.2.4(1), subequilibrium case**, internal form, for `f`
independent of the gradient and one-sided
Lipschitz in `s` (copy of the `Ch01Cmp` version). -/
theorem monotoneOn_of_subequilibrium_indep (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hfq : ∀ x : E, ∀ s : ℝ, ∀ q q' : E, f x s q = f x s q')
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f x s₁ q - f x s₂ q ≤ K * (s₁ - s₂))
    (hT : 0 < T) (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    (hsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    (hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (heq : IsObliqueGenSubequilibrium Ω a b c p p0 f (fun x => u (x, 0))) :
    ∀ x ∈ Ω, MonotoneOn (fun t => u (x, t)) (Icc 0 T) := by
  have hΩ := hset.1
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨-, Du, hDuc, hDu, -⟩ := id hBsup
  -- step 1: `u(·, 0) ≤ u(·, t)`
  have step1 := le_of_data_autonomous_indep hset hfq hf_s hT.le
    (w₁ := fun X => u (X.1, 0)) (w₂ := fun X => u (X.1, X.2 + 0))
    (hu_cont.comp (Continuous.continuousOn (by fun_prop))
      fun X hX => ⟨hX.1, left_mem_Icc.2 hT.le⟩)
    (continuousOn_shift hu_cont le_rfl (by simp)) (fun x _ => by simp)
    (fun t₁ ht₁ => by
      obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc ht₁
      exact ⟨R, fun X₀ hX₀ ht => ⟨False, True, Or.inr trivial,
        isIntSub_of_subequilibrium (g := fun x => u (x, 0)) heq hX₀ R,
        isIntSuper_of_classical hΩo le_rfl (by simp) hsup hDu hX₀ True
          fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht, by simpa using hX₀.2.2⟩⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_subequilibrium heq hX₀.1,
      isBdrySuper_of_classical hBsup hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2)⟩)
  -- step 2: `u(·, t) ≤ u(·, t + τ)`
  intro x hx s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  have hτpos : 0 < t - s := sub_pos.2 hlt
  obtain ⟨Rτ, hRτ⟩ := exists_norm_le_of_continuousOn hΩ hDuc hτpos
  have step2 := le_of_data_autonomous_indep hset hfq hf_s (T := T - (t - s))
    (by linarith [ht.2, hs.1])
    (w₁ := fun X => u (X.1, X.2 + 0)) (w₂ := fun X => u (X.1, X.2 + (t - s)))
    (continuousOn_shift hu_cont le_rfl (by linarith))
    (continuousOn_shift hu_cont hτpos.le (by linarith))
    (fun y hy => by
      have := step1 (y, t - s) ⟨subset_closure hy, hτpos.le, by linarith [ht.2, hs.1]⟩
      simpa using this)
    (fun _ _ => ⟨Rτ, fun X₀ hX₀ _ => ⟨False, True, Or.inr trivial,
      isIntSub_of_classical hΩo le_rfl (by linarith) hsub hDu hX₀ False False.elim,
      isIntSuper_of_classical hΩo hτpos.le (by linarith) hsup hDu hX₀ True
        fun _ => hRτ _ ⟨subset_closure hX₀.1, by linarith [hX₀.2.1], by linarith [hX₀.2.2]⟩⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub hX₀.1 (s := X₀.2 + 0)
        ⟨by simpa using hX₀.2.1, by linarith [hX₀.2.2]⟩,
      isBdrySuper_of_classical hBsup hX₀.1 (s := X₀.2 + (t - s))
        ⟨by linarith [hX₀.2.1], by linarith [hX₀.2.2]⟩⟩)
  have h2 := step2 (x, s) ⟨subset_closure hx, hs.1, by linarith [ht.2]⟩
  have e : s + (t - s) = t := by ring
  simpa [e] using h2

/-- **Lam–Lou, Corollary 1.2.4(1), superequilibrium case**, internal form, for `f`
independent of the gradient and one-sided
Lipschitz in `s` (copy of the `Ch01Cmp` version). -/
theorem antitoneOn_of_superequilibrium_indep (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hfq : ∀ x : E, ∀ s : ℝ, ∀ q q' : E, f x s q = f x s q')
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f x s₁ q - f x s₂ q ≤ K * (s₁ - s₂))
    (hT : 0 < T) (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    (hsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    (hBsub : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (hBsup : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (heq : IsObliqueGenSuperequilibrium Ω a b c p p0 f (fun x => u (x, 0))) :
    ∀ x ∈ Ω, AntitoneOn (fun t => u (x, t)) (Icc 0 T) := by
  have hΩ := hset.1
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨-, Du, hDuc, hDu, -⟩ := id hBsub
  -- step 1: `u(·, t) ≤ u(·, 0)`
  have step1 := le_of_data_autonomous_indep hset hfq hf_s hT.le
    (w₁ := fun X => u (X.1, X.2 + 0)) (w₂ := fun X => u (X.1, 0))
    (continuousOn_shift hu_cont le_rfl (by simp))
    (hu_cont.comp (Continuous.continuousOn (by fun_prop))
      fun X hX => ⟨hX.1, left_mem_Icc.2 hT.le⟩) (fun x _ => by simp)
    (fun t₁ ht₁ => by
      obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDuc ht₁
      exact ⟨R, fun X₀ hX₀ ht => ⟨True, False, Or.inl trivial,
        isIntSub_of_classical hΩo le_rfl (by simp) hsub hDu hX₀ True
          (fun _ => hR _ ⟨subset_closure hX₀.1, by simpa using ht, by simpa using hX₀.2.2⟩),
        isIntSuper_of_superequilibrium (g := fun x => u (x, 0)) heq hX₀ R⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub hX₀.1 (s := X₀.2 + 0) (by simpa using hX₀.2),
      isBdrySuper_of_superequilibrium heq hX₀.1⟩)
  -- step 2: `u(·, t + τ) ≤ u(·, t)`
  intro x hx s hs t ht hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  have hτpos : 0 < t - s := sub_pos.2 hlt
  obtain ⟨Rτ, hRτ⟩ := exists_norm_le_of_continuousOn hΩ hDuc hτpos
  have step2 := le_of_data_autonomous_indep hset hfq hf_s (T := T - (t - s))
    (by linarith [ht.2, hs.1])
    (w₁ := fun X => u (X.1, X.2 + (t - s))) (w₂ := fun X => u (X.1, X.2 + 0))
    (continuousOn_shift hu_cont hτpos.le (by linarith))
    (continuousOn_shift hu_cont le_rfl (by linarith))
    (fun y hy => by
      have := step1 (y, t - s) ⟨subset_closure hy, hτpos.le, by linarith [ht.2, hs.1]⟩
      simpa using this)
    (fun _ _ => ⟨Rτ, fun X₀ hX₀ _ => ⟨True, False, Or.inl trivial,
      isIntSub_of_classical hΩo hτpos.le (by linarith) hsub hDu hX₀ True
        (fun _ => hRτ _ ⟨subset_closure hX₀.1, by linarith [hX₀.2.1], by linarith [hX₀.2.2]⟩),
      isIntSuper_of_classical hΩo le_rfl (by linarith) hsup hDu hX₀ False False.elim⟩⟩)
    (fun X₀ hX₀ => ⟨isBdrySub_of_classical hBsub hX₀.1 (s := X₀.2 + (t - s))
        ⟨by linarith [hX₀.2.1], by linarith [hX₀.2.2]⟩,
      isBdrySuper_of_classical hBsup hX₀.1 (s := X₀.2 + 0)
        ⟨by simpa using hX₀.2.1, by linarith [hX₀.2.2]⟩⟩)
  have h2 := step2 (x, s) ⟨subset_closure hx, hs.1, by linarith [ht.2]⟩
  have e : s + (t - s) = t := by ring
  simpa [e] using h2

end Sattinger

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
