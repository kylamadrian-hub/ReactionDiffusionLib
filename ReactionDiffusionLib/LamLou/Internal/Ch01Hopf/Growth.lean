/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.WeightedMax
public import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.GrowthBarrier
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# The growth lemma on a general cylinder

Lam–Lou, Lemma 1.1.8 (after G. M. Lieberman, *Second Order Parabolic Differential Equations*,
1996, Lemma 2.6), on the cylinder `Q = {|x − x₀| < R, t₀ − αR² < t < t₀}` with bounded
coefficients: there is `k ∈ ℕ` (depending only on `α`, `λ`, `Λ`, `Λ₁ R`, `Λ₂ R²`) such that every
nonnegative generalized supersolution `u` of `u_t + L u ≥ 0` in `Q`, continuous on `Q̄`, with
`u ≥ h` on `{|x − x₀| < εR, t = t₀ − αR²}`, `0 < ε ≤ 1/2`, satisfies `u ≥ ε^{2k+2} h / 2` on
`{|x − x₀| ≤ R/2, t = t₀}`.

The proof compares `u` with the barrier `h (εR)^{2q−4} ψ`, `q = k + 3`, of `GrowthBarrier`, on the
sets `{t₀ − αR² ≤ t ≤ τ, |x − x₀|² ≤ ψ₀(t)}`, `τ < t₀`, and lets `τ → t₀`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.le_of_continuousWithinAt_lt`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.growth_lemma`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology Metric ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Passing to the limit `t → t₀⁻` in `f ≤ g`. -/
theorem le_of_continuousWithinAt_lt {f g : ℝ → ℝ} {t₁ t₀ : ℝ} (h : t₁ < t₀)
    (hf : ContinuousWithinAt f (Icc t₁ t₀) t₀) (hg : ContinuousWithinAt g (Icc t₁ t₀) t₀)
    (hle : ∀ t ∈ Ico t₁ t₀, f t ≤ g t) : f t₀ ≤ g t₀ := by
  have hf' := hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT h)
  have hg' := hg.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT h)
  exact le_of_tendsto_of_tendsto hf'.tendsto hg'
    (Filter.eventually_of_mem (Ico_mem_nhdsLT h) hle)

/-- A function `≥ 0` on `(t₁, t₀)` and continuous within `[t₁, t₀]` is `≥ 0` on `[t₁, t₀]`. -/
theorem nonneg_of_continuousOn_Icc {f : ℝ → ℝ} {t₁ t₀ : ℝ} (h : t₁ < t₀)
    (hf : ContinuousOn f (Icc t₁ t₀)) (hpos : ∀ t ∈ Ioo t₁ t₀, 0 ≤ f t) :
    ∀ t ∈ Icc t₁ t₀, 0 ≤ f t := by
  intro t ht
  have hcl : t ∈ closure (Ioo t₁ t₀) := by rw [closure_Ioo h.ne]; exact ht
  have hne : (𝓝[Ioo t₁ t₀] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have ht' : Tendsto f (𝓝[Ioo t₁ t₀] t) (𝓝 (f t)) :=
    ((hf t ht).mono Ioo_subset_Icc_self).tendsto
  exact ge_of_tendsto ht' (Filter.eventually_of_mem self_mem_nhdsWithin hpos)

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}

/-- Bounds of continuous coefficients on a compact set. -/
theorem exists_coeff_bounds {K : Set (E × ℝ)} (hK : IsCompact K) (ha : ContinuousOn a K)
    (hb : ContinuousOn b K) (hc : ContinuousOn c K) :
    ∃ Λ Λ₁ Λ₂ : ℝ, 0 ≤ Λ₁ ∧ 0 ≤ Λ₂ ∧
      ∀ X ∈ K, ∑ i, a X i i ≤ Λ ∧ ‖b X‖ ≤ Λ₁ ∧ |c X| ≤ Λ₂ := by
  have htr : ContinuousOn (fun X => ∑ i, a X i i) K := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp (continuous_apply i)).comp_continuousOn ha
  obtain ⟨Λ, hΛ⟩ := hK.exists_bound_of_continuousOn htr
  obtain ⟨Λ₁, hΛ₁⟩ := hK.exists_bound_of_continuousOn hb
  obtain ⟨Λ₂, hΛ₂⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨Λ, max Λ₁ 0, max Λ₂ 0, le_max_right _ _, le_max_right _ _, fun X hX => ⟨?_, ?_, ?_⟩⟩
  · exact (le_abs_self _).trans (by simpa using hΛ X hX)
  · exact (hΛ₁ X hX).trans (le_max_left _ _)
  · exact (by simpa using hΛ₂ X hX : |c X| ≤ Λ₂).trans (le_max_left _ _)

/-- Real-number estimate for the bottom of the comparison set: `C ψ ≤ h` there. -/
theorem growth_bottom_le {h ε R S : ℝ} (k : ℕ) (hh : 0 < h) (hε : 0 < ε) (hR : 0 < R)
    (hS : 0 ≤ S) (hSr : S ≤ ε ^ 2 * R ^ 2) :
    h * (ε * R) ^ (2 * k + 2) *
      ((ε ^ 2 * R ^ 2 - S) ^ 2 * ((ε ^ 2 * R ^ 2) ^ (k + 3))⁻¹) ≤ h := by
  set r₀ := ε ^ 2 * R ^ 2 with hr₀
  have hr0 : 0 < r₀ := by positivity
  have h1 : (r₀ - S) ^ 2 ≤ r₀ ^ 2 := by
    have h0 : 0 ≤ r₀ - S := by linarith
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hpow : (ε * R) ^ (2 * k + 2) = r₀ ^ (k + 1) := by rw [hr₀]; ring
  have hr : r₀ ^ (k + 3) = r₀ ^ (k + 1) * r₀ ^ 2 := by ring
  rw [hpow, hr]
  have hrk : 0 < r₀ ^ (k + 1) := by positivity
  have hr2 : 0 < r₀ ^ 2 := by positivity
  have e : h * r₀ ^ (k + 1) * ((r₀ - S) ^ 2 * (r₀ ^ (k + 1) * r₀ ^ 2)⁻¹) =
      h * ((r₀ - S) ^ 2 / r₀ ^ 2) := by
    field_simp
  rw [e]
  have : (r₀ - S) ^ 2 / r₀ ^ 2 ≤ 1 := by rw [div_le_one hr2]; exact h1
  calc h * ((r₀ - S) ^ 2 / r₀ ^ 2) ≤ h * 1 := mul_le_mul_of_nonneg_left this hh.le
    _ = h := mul_one h

/-- Real-number estimate for the top: `C ψ(x, t₀) ≥ ε^κ h / 2` for `|x − x₀|² ≤ R²/4`. -/
theorem growth_top_ge {h ε R S : ℝ} (k : ℕ) (hh : 0 < h) (hε : 0 < ε) (hR : 0 < R)
    (hSR : S ≤ R ^ 2 / 4) :
    ε ^ (2 * k + 2) * h / 2 ≤
      h * (ε * R) ^ (2 * k + 2) * ((R ^ 2 - S) ^ 2 * ((R ^ 2) ^ (k + 3))⁻¹) := by
  have hR4 : 0 < (R ^ 2) ^ 2 := by positivity
  have hRk : 0 < R ^ (2 * k + 2) := by positivity
  have hsplit : (R ^ 2) ^ (k + 3) = R ^ (2 * k + 2) * (R ^ 2) ^ 2 := by ring
  have e : h * (ε * R) ^ (2 * k + 2) * ((R ^ 2 - S) ^ 2 * ((R ^ 2) ^ (k + 3))⁻¹) =
      h * ε ^ (2 * k + 2) * ((R ^ 2 - S) ^ 2 / (R ^ 2) ^ 2) := by
    rw [hsplit, mul_pow]
    field_simp
  rw [e]
  have h2 : 9 / 16 * (R ^ 2) ^ 2 ≤ (R ^ 2 - S) ^ 2 := by
    have h3 : 3 / 4 * R ^ 2 ≤ R ^ 2 - S := by linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    calc 9 / 16 * (R ^ 2) ^ 2 = (3 / 4 * R ^ 2) ^ 2 := by ring
      _ ≤ (R ^ 2 - S) ^ 2 := h4
  have h3 : 1 / 2 ≤ (R ^ 2 - S) ^ 2 / (R ^ 2) ^ 2 := by
    rw [le_div_iff₀ hR4]; linarith
  have hhε : 0 < h * ε ^ (2 * k + 2) := by positivity
  calc ε ^ (2 * k + 2) * h / 2 = h * ε ^ (2 * k + 2) * (1 / 2) := by ring
    _ ≤ h * ε ^ (2 * k + 2) * ((R ^ 2 - S) ^ 2 / (R ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left h3 hhε.le

/-- **The barrier inequality** at a point of `{T₀ < t ≤ t₀, |x − x₀|² ≤ ψ₀(t)}` (inside `Q`). -/
theorem parabolicOp_growthBarrier_nonpos {x₀ : E} {T₀ m r₀ α R lam Λ Λ₁ Λ₂ : ℝ} {k : ℕ}
    {X : E × ℝ} (hα : 0 < α) (hm₁ : 3 / (4 * α) ≤ m) (hm₂ : m ≤ 1 / α) (hlam : 0 < lam)
    (hΛ₂ : 0 ≤ Λ₂) (hR : 0 < R) (hP : 0 < m * (X.2 - T₀) + r₀)
    (hPR : m * (X.2 - T₀) + r₀ ≤ R ^ 2) (hS : ‖X.1 - x₀‖ ^ 2 ≤ m * (X.2 - T₀) + r₀)
    (hXR : ‖X.1 - x₀‖ ≤ R)
    (hell : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∑ i, a X i i ≤ Λ) (hb : ‖b X‖ ≤ Λ₁) (hc : |c X| ≤ Λ₂)
    (hq : α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 ≤
      24 * ((k : ℝ) + 3) * lam) :
    parabolicOp a b c (growthBarrier x₀ T₀ m r₀ (k + 3)) X ≤ 0 := by
  rw [parabolicOp_growthBarrier a b c x₀ T₀ m r₀ k X hP]
  set PX := m * (X.2 - T₀) + r₀ with hPX'
  set S := ‖X.1 - x₀‖ ^ 2 with hS'
  have hB : 0 < (PX ^ (k + 3))⁻¹ := by positivity
  have hbx : ⟪X.1 - x₀, b X⟫ ≤ Λ₁ * R :=
    calc ⟪X.1 - x₀, b X⟫ ≤ ‖X.1 - x₀‖ * ‖b X‖ := real_inner_le_norm _ _
      _ ≤ R * Λ₁ := mul_le_mul hXR hb (norm_nonneg _) hR.le
      _ = Λ₁ * R := mul_comm _ _
  have hbr := growth_bracket_nonpos (m := m) (α := α) (q := (k : ℝ) + 3) (P := PX)
    (S := S) (lam := lam) (Λ := Λ) (Λ₁ := Λ₁) (Λ₂ := Λ₂) (R := R)
    (Qa := ∑ i, ∑ j, a X i j * (X.1 - x₀) i * (X.1 - x₀) j) (tra := ∑ i, a X i i)
    (bx := ⟪X.1 - x₀, b X⟫) (cc := c X) hα hm₁ hm₂ hP hPR (by positivity) hS hlam
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) (hell _) htr hbx
    (by linarith [neg_abs_le (c X)]) hΛ₂ hq
  have hval : growthBarrier x₀ T₀ m r₀ (k + 3) X = (PX - S) ^ 2 * (PX ^ (k + 3))⁻¹ := rfl
  rw [hval]
  have e : m * (PX ^ (k + 3))⁻¹ * (2 * (PX - S) - (k + 3 : ℝ) * (PX - S) ^ 2 / PX) -
      ((PX ^ (k + 3))⁻¹ * (8 * ∑ i, ∑ j, a X i j * (X.1 - x₀) i * (X.1 - x₀) j -
        4 * (PX - S) * ∑ i, a X i i) - 4 * (PX ^ (k + 3))⁻¹ * (PX - S) * ⟪X.1 - x₀, b X⟫ +
        c X * ((PX - S) ^ 2 * (PX ^ (k + 3))⁻¹)) =
      (PX ^ (k + 3))⁻¹ * (m * (2 * (PX - S) - ((k : ℝ) + 3) * (PX - S) ^ 2 / PX) -
        (8 * ∑ i, ∑ j, a X i j * (X.1 - x₀) i * (X.1 - x₀) j -
          4 * (PX - S) * ∑ i, a X i i) + 4 * (PX - S) * ⟪X.1 - x₀, b X⟫ -
        c X * (PX - S) ^ 2) := by ring
  rw [e]
  exact mul_nonpos_of_nonneg_of_nonpos hB.le hbr

/-- **The comparison step** of the growth lemma: below every `τ < t₀`, `C ψ ≤ u` on
`{T₀ ≤ t ≤ τ, |x − x₀|² ≤ ψ₀(t)}`, given `C ψ ≤ u` on the bottom of that set. -/
theorem growth_comparison {x₀ : E} {t₀ T₀ R α m r₀ C lam Λ Λ₁ Λ₂ : ℝ} {k : ℕ}
    {u : E × ℝ → ℝ} (hR : 0 < R) (hα : 0 < α) (hlam : 0 < lam) (hΛ₂ : 0 ≤ Λ₂)
    (_hT₀ : T₀ < t₀) (hm₀ : 0 < m) (hm₁ : 3 / (4 * α) ≤ m) (hm₂ : m ≤ 1 / α) (hr₀ : 0 < r₀)
    (hPt₀ : m * (t₀ - T₀) + r₀ = R ^ 2) (hC : 0 ≤ C)
    (hq : α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 ≤
      24 * ((k : ℝ) + 3) * lam)
    (hell : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀},
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀}, ∑ i, a X i i ≤ Λ)
    (hb : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀}, ‖b X‖ ≤ Λ₁)
    (hc : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀}, |c X| ≤ Λ₂)
    (hu_cont : ContinuousOn u {X : E × ℝ | ‖X.1 - x₀‖ ≤ R ∧ T₀ ≤ X.2 ∧ X.2 ≤ t₀})
    (hu_nonneg : ∀ X : E × ℝ, ‖X.1 - x₀‖ < R → T₀ ≤ X.2 → X.2 < t₀ → 0 ≤ u X)
    (hu : IsParabolicGenSupersolution {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀}
      a b c (fun _ _ _ => 0) u)
    (hbot : ∀ X : E × ℝ, X.2 = T₀ → ‖X.1 - x₀‖ ^ 2 ≤ r₀ →
      C * growthBarrier x₀ T₀ m r₀ (k + 3) X ≤ u X) :
    ∀ τ, τ < t₀ → ∀ X : E × ℝ, T₀ ≤ X.2 → X.2 ≤ τ → ‖X.1 - x₀‖ ^ 2 ≤ m * (X.2 - T₀) + r₀ →
      C * growthBarrier x₀ T₀ m r₀ (k + 3) X ≤ u X := by
  set ψ := growthBarrier x₀ T₀ m r₀ (k + 3) with hψ
  set Q := {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ T₀ < X.2 ∧ X.2 < t₀} with hQ
  set Qc := {X : E × ℝ | ‖X.1 - x₀‖ ≤ R ∧ T₀ ≤ X.2 ∧ X.2 ≤ t₀} with hQc
  have hPmono : ∀ t, t ≤ t₀ → m * (t - T₀) + r₀ ≤ R ^ 2 := fun t ht => by
    rw [← hPt₀]; have := mul_le_mul_of_nonneg_left (sub_le_sub_right ht T₀) hm₀.le; linarith
  have hPlt : ∀ t, t < t₀ → m * (t - T₀) + r₀ < R ^ 2 := fun t ht => by
    rw [← hPt₀]; have := mul_lt_mul_of_pos_left (sub_lt_sub_right ht T₀) hm₀; linarith
  have hPpos : ∀ t, T₀ ≤ t → 0 < m * (t - T₀) + r₀ := fun t ht => by
    have := mul_nonneg hm₀.le (sub_nonneg.2 ht); linarith
  have hψc : IsC21On {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} ψ := isC21On_growthBarrier _ _ _ _ _
  have hlt_norm : ∀ X : E × ℝ, X.2 < t₀ → ‖X.1 - x₀‖ ^ 2 ≤ m * (X.2 - T₀) + r₀ →
      ‖X.1 - x₀‖ < R := fun X h1 h2 =>
    (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (h2.trans_lt (hPlt _ h1))
  intro τ hτ
  set K := {X : E × ℝ | T₀ ≤ X.2 ∧ X.2 ≤ τ ∧ ‖X.1 - x₀‖ ^ 2 ≤ m * (X.2 - T₀) + r₀} with hK
  set G := {X : E × ℝ | T₀ < X.2 ∧ ‖X.1 - x₀‖ ^ 2 < m * (X.2 - T₀) + r₀} with hG
  have hPcont : Continuous fun X : E × ℝ => m * (X.2 - T₀) + r₀ :=
    (continuous_const.mul (continuous_snd.sub continuous_const)).add continuous_const
  have hncont : Continuous fun X : E × ℝ => ‖X.1 - x₀‖ ^ 2 :=
    ((continuous_fst.sub continuous_const).norm).pow 2
  have hKsub : K ⊆ Qc := fun X hX =>
    ⟨(hlt_norm X (lt_of_le_of_lt hX.2.1 hτ) hX.2.2).le, hX.1, hX.2.1.trans hτ.le⟩
  have hKc : IsCompact K := by
    have hQcc : IsCompact Qc := by
      have : Qc = closedBall x₀ R ×ˢ Icc T₀ t₀ := by
        ext X; simp [hQc, mem_closedBall, dist_eq_norm]
      rw [this]; exact (isCompact_closedBall _ _).prod isCompact_Icc
    refine hQcc.of_isClosed_subset ?_ hKsub
    exact (isClosed_le continuous_const continuous_snd).inter
      ((isClosed_le continuous_snd continuous_const).inter (isClosed_le hncont hPcont))
  have hGQ : ∀ X ∈ G, X.2 ≤ τ → X ∈ Q := fun X hX hXτ =>
    ⟨hlt_norm X (lt_of_le_of_lt hXτ hτ) hX.2.le, hX.1, lt_of_le_of_lt hXτ hτ⟩
  have hψcont : ContinuousOn ψ K := (IsC21On.contDiffOn hψc).continuousOn.mono
    fun X hX => hPpos _ hX.1
  have key := nonpos_of_forall_not_isMaxOn_exp (G := G) (w := fun X => C * ψ X - u X) (Λ₂ + 1) hKc
    ((continuousOn_const.mul hψcont).sub (hu_cont.mono hKsub)) ?_ ?_
  · intro X hX1 hX2 hX3
    have := key X ⟨hX1, hX2, hX3⟩
    linarith
  · -- the parabolic boundary
    intro X hX hXG
    simp only [hG, mem_ofPred_eq, not_and_or, not_lt] at hXG
    rcases hXG with hbot' | hlat
    · have ht : X.2 = T₀ := le_antisymm hbot' hX.1
      have hS : ‖X.1 - x₀‖ ^ 2 ≤ r₀ := by
        have := hX.2.2
        rw [ht, sub_self, mul_zero, zero_add] at this
        exact this
      have := hbot X ht hS
      linarith
    · have heq : ‖X.1 - x₀‖ ^ 2 = m * (X.2 - T₀) + r₀ := le_antisymm hX.2.2 hlat
      have hψ0 : ψ X = 0 := by
        change (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) ^ 2 *
          ((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ = 0
        rw [heq]; simp
      have := hu_nonneg X (hlt_norm X (lt_of_le_of_lt hX.2.1 hτ) hX.2.2) hX.1
        (lt_of_le_of_lt hX.2.1 hτ)
      simp only [hψ0, mul_zero, zero_sub]
      linarith
  · -- an interior positive weighted maximum is impossible
    intro X hXK hXG hwpos hmax
    have hXQ : X ∈ Q := hGQ X hXG hXK.2.1
    obtain ⟨V, hXV, θ, hθ, hle, heq, hop⟩ := hu X hXQ
    set W := V ∩ {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} with hW
    have hWo : IsOpen {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} := IsC21On.isOpen hψc
    have hψW : IsC21On W ψ := by
      rw [hW, inter_comm]; exact IsC21On.inter hψc (IsC21On.isOpen hθ)
    have hθW : IsC21On W θ := IsC21On.inter hθ hWo
    have hCψ : IsC21On W (fun Y => C * ψ Y) := IsC21On.const_mul hψW C
    have hφ : IsC21On W (fun Y => C * ψ Y - θ Y) := IsC21On.sub hCψ hθW
    have hXW : X ∈ W := ⟨hXV, hPpos _ hXK.1⟩
    have hGo : IsOpen G := (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt hncont hPcont)
    have hRn : G ∩ {Y : E × ℝ | Y.2 ≤ τ} ∈ 𝓝[{Y : E × ℝ | Y.2 ≤ X.2}] X := by
      rw [mem_nhdsWithin]
      exact ⟨G, hGo, hXG, fun Y hY => ⟨hY.1, hY.2.trans hXK.2.1⟩⟩
    have hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j := fun ξ =>
      le_trans (by positivity) (hell X hXQ ξ)
    have hcore := sub_mul_le_parabolicOp_of_isMaxOn_exp (a := a) (b := b) (c := c)
      (w := fun X => C * ψ X - u X) (Λ₂ + 1) hφ hXW hRn
      (fun Y hY => by
        have := hle Y ⟨hY.1.1, hGQ Y hY.2.1 hY.2.2⟩
        linarith)
      (by simp only [heq])
      (fun Y hY => hmax Y ⟨hY.1.1.le, hY.2, hY.1.2.le⟩) hA
    have hbar : parabolicOp a b c ψ X ≤ 0 :=
      parabolicOp_growthBarrier_nonpos hα hm₁ hm₂ hlam hΛ₂ hR (hPpos _ hXK.1)
        (hPmono _ (hXK.2.1.trans hτ.le)) hXG.2.le hXQ.1.le (hell X hXQ) (htr X hXQ) (hb X hXQ)
        (hc X hXQ) hq
    have hopφ : parabolicOp a b c (fun Y => C * ψ Y - θ Y) X ≤ 0 := by
      rw [parabolicOp_sub hCψ hθW hXW, parabolicOp_const_mul]
      have : C * parabolicOp a b c ψ X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hC hbar
      simp only at hop
      linarith
    have hcX : c X ≤ Λ₂ := (le_abs_self _).trans (hc X hXQ)
    have hφX : C * ψ X - θ X = C * ψ X - u X := by rw [heq]
    rw [hφX] at hcore
    have h1 : 1 ≤ Λ₂ + 1 - c X := by linarith
    have h2 : C * ψ X - u X ≤ (Λ₂ + 1 - c X) * (C * ψ X - u X) := by
      have := mul_le_mul_of_nonneg_right h1 hwpos.le; linarith
    linarith

/-- **Growth lemma** (Lam–Lou, Lemma 1.1.8, for supersolutions and `ε ≤ 1/2`), on a general
cylinder `Q = {|x − x₀| < R, t₀ − αR² < t < t₀}`, coefficients with ellipticity `λ`, `tr a ≤ Λ`,
`|b| ≤ Λ₁`, `|c| ≤ Λ₂` in `Q`. The exponent is `κ = 2k + 2`. -/
theorem growth_lemma {x₀ : E} {t₀ R α lam Λ Λ₁ Λ₂ : ℝ} (hR : 0 < R) (hα : 0 < α)
    (hlam : 0 < lam) (hΛ₂ : 0 ≤ Λ₂)
    (hell : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀},
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (htr : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀},
      ∑ i, a X i i ≤ Λ)
    (hb : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀}, ‖b X‖ ≤ Λ₁)
    (hc : ∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀}, |c X| ≤ Λ₂) :
    ∃ k : ℕ, ∀ u : E × ℝ → ℝ,
      ContinuousOn u {X : E × ℝ | ‖X.1 - x₀‖ ≤ R ∧ t₀ - α * R ^ 2 ≤ X.2 ∧ X.2 ≤ t₀} →
      (∀ X ∈ {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀}, 0 ≤ u X) →
      IsParabolicGenSupersolution
        {X : E × ℝ | ‖X.1 - x₀‖ < R ∧ t₀ - α * R ^ 2 < X.2 ∧ X.2 < t₀} a b c
        (fun _ _ _ => 0) u →
      ∀ h ε : ℝ, 0 < h → 0 < ε → ε ≤ 1 / 2 →
        (∀ x : E, ‖x - x₀‖ < ε * R → h ≤ u (x, t₀ - α * R ^ 2)) →
        ∀ x : E, ‖x - x₀‖ ≤ R / 2 → ε ^ (2 * k + 2) * h / 2 ≤ u (x, t₀) := by
  refine ⟨⌈α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 / (24 * lam)⌉₊, ?_⟩
  set k := ⌈α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 / (24 * lam)⌉₊
    with hk
  intro u hu_cont hu_nonneg hu h ε hh hε hε2 hbot x hx
  set T₀ := t₀ - α * R ^ 2 with hT₀
  set m := (1 - ε ^ 2) / α with hm
  set r₀ := ε ^ 2 * R ^ 2 with hr₀
  set ψ := growthBarrier x₀ T₀ m r₀ (k + 3) with hψ
  set C := h * (ε * R) ^ (2 * k + 2) with hC
  have hαR : 0 < α * R ^ 2 := by positivity
  have hT₀lt : T₀ < t₀ := by rw [hT₀]; linarith
  have hε2' : ε ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hε.le hε2 2; norm_num at this; linarith
  have hm0 : 0 < m := by rw [hm]; exact div_pos (by linarith) hα
  have hm1 : 3 / (4 * α) ≤ m := by
    rw [hm, div_le_div_iff₀ (by positivity) hα]; nlinarith
  have hm2 : m ≤ 1 / α := by
    rw [hm]; exact div_le_div_of_nonneg_right (by nlinarith) hα.le
  have hr₀pos : 0 < r₀ := by positivity
  have hPt₀ : m * (t₀ - T₀) + r₀ = R ^ 2 := by
    rw [hm, hT₀, hr₀]; field_simp; ring
  have hq : α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 ≤
      24 * ((k : ℝ) + 3) * lam := by
    have h1 := Nat.le_ceil (α * (2 / α + 8 * lam + 4 * Λ + 4 * Λ₁ * R + Λ₂ * R ^ 2) ^ 2 /
      (24 * lam))
    rw [← hk, div_le_iff₀ (by positivity)] at h1
    have : (k : ℝ) * (24 * lam) ≤ 24 * ((k : ℝ) + 3) * lam := by nlinarith
    linarith
  have hu_nonneg' : ∀ X : E × ℝ, ‖X.1 - x₀‖ < R → T₀ ≤ X.2 → X.2 < t₀ → 0 ≤ u X := by
    intro X hX1 hX2 hX3
    have hcont : ContinuousOn (fun t => u (X.1, t)) (Icc T₀ t₀) :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨hX1.le, ht.1, ht.2⟩
    exact nonneg_of_continuousOn_Icc hT₀lt hcont
      (fun t ht => hu_nonneg _ ⟨hX1, ht.1, ht.2⟩) X.2 ⟨hX2, hX3.le⟩
  have hbotC : ∀ X : E × ℝ, X.2 = T₀ → ‖X.1 - x₀‖ ^ 2 ≤ r₀ → C * ψ X ≤ u X := by
    intro X ht hS
    have hψX : ψ X = (r₀ - ‖X.1 - x₀‖ ^ 2) ^ 2 * (r₀ ^ (k + 3))⁻¹ := by
      change (m * (X.2 - T₀) + r₀ - ‖X.1 - x₀‖ ^ 2) ^ 2 *
        ((m * (X.2 - T₀) + r₀) ^ (k + 3))⁻¹ = _
      rw [ht, sub_self, mul_zero, zero_add]
    rcases lt_or_eq_of_le hS with hlt | heq
    · have hnorm : ‖X.1 - x₀‖ < ε * R := by
        have : ‖X.1 - x₀‖ ^ 2 < (ε * R) ^ 2 := by rw [mul_pow]; exact hlt
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 this
      have hu1 : h ≤ u X := by
        have := hbot X.1 hnorm
        rw [← ht] at this
        exact this
      rw [hψX, hC]
      exact (growth_bottom_le k hh hε hR (by positivity) hS).trans hu1
    · have hψ0 : ψ X = 0 := by rw [hψX, heq]; simp
      have hnorm : ‖X.1 - x₀‖ < R := by
        have : ‖X.1 - x₀‖ ^ 2 < R ^ 2 := by
          rw [heq, hr₀]
          have : ε ^ 2 * R ^ 2 ≤ 1 / 4 * R ^ 2 := mul_le_mul_of_nonneg_right hε2' (by positivity)
          linarith
        exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 this
      rw [hψ0, mul_zero]
      exact hu_nonneg' X hnorm ht.ge (by rw [ht]; exact hT₀lt)
  have hcomp := growth_comparison (a := a) (b := b) (c := c) (k := k) hR hα hlam hΛ₂ hT₀lt hm0
    hm1 hm2 hr₀pos hPt₀ (by positivity) hq hell htr hb hc hu_cont hu_nonneg' hu hbotC
  -- conclusion at `t = t₀`
  set t₁ := t₀ - α * R ^ 2 / 2 with ht₁
  have ht₁lt : t₁ < t₀ := by rw [ht₁]; linarith
  have hT₀t₁ : T₀ ≤ t₁ := by rw [hT₀, ht₁]; linarith
  have hxR : ‖x - x₀‖ < R := lt_of_le_of_lt hx (by linarith)
  have h1 : ‖x - x₀‖ ^ 2 ≤ R ^ 2 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hx 2
    calc ‖x - x₀‖ ^ 2 ≤ (R / 2) ^ 2 := this
      _ = R ^ 2 / 4 := by ring
  have hineq : ∀ t ∈ Ico t₁ t₀, C * ψ (x, t) ≤ u (x, t) := by
    intro t ht
    refine hcomp t ht.2 (x, t) (hT₀t₁.trans ht.1) le_rfl ?_
    have h3 : m * (t₀ - t) ≤ 1 / α * (α * R ^ 2 / 2) := by
      apply mul_le_mul hm2 _ (by linarith [ht.2]) (by positivity)
      rw [ht₁] at ht; linarith [ht.1]
    have e : 1 / α * (α * R ^ 2 / 2) = R ^ 2 / 2 := by field_simp
    have e2 : m * ((x, t).2 - T₀) + r₀ = (m * (t₀ - T₀) + r₀) - m * (t₀ - t) := by
      simp only; ring
    rw [e2, hPt₀]
    linarith [sq_nonneg R]
  have hlim : C * ψ (x, t₀) ≤ u (x, t₀) := by
    have hψc : IsC21On {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} ψ :=
      isC21On_growthBarrier _ _ _ _ _
    refine le_of_continuousWithinAt_lt (f := fun t => C * ψ (x, t)) (g := fun t => u (x, t))
      ht₁lt ?_ ?_ hineq
    · have hmem : (x, t₀) ∈ {X : E × ℝ | 0 < m * (X.2 - T₀) + r₀} := by
        change 0 < m * (t₀ - T₀) + r₀; rw [hPt₀]; positivity
      have hψa : ContinuousAt ψ (x, t₀) :=
        (IsC21On.contDiffOn hψc).continuousOn.continuousAt ((IsC21On.isOpen hψc).mem_nhds hmem)
      exact (continuousAt_const.mul
        (hψa.comp (continuous_const.prodMk continuous_id).continuousAt)).continuousWithinAt
    · refine (hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn ?_) t₀
        ⟨by linarith, le_rfl⟩
      intro t ht
      exact ⟨hxR.le, hT₀t₁.trans ht.1, ht.2⟩
  refine le_trans ?_ hlim
  have hψt : ψ (x, t₀) = (R ^ 2 - ‖x - x₀‖ ^ 2) ^ 2 * ((R ^ 2) ^ (k + 3))⁻¹ := by
    change (m * (t₀ - T₀) + r₀ - ‖x - x₀‖ ^ 2) ^ 2 * ((m * (t₀ - T₀) + r₀) ^ (k + 3))⁻¹ = _
    rw [hPt₀]
  rw [hψt, hC]
  exact growth_top_ge k hh hε hR h1

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
