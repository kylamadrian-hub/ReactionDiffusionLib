/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysMinMaxGlue

/-!
# Reaction comparison, time shifts and positive parts

For the operator `w_t − a w_xx − b w_x − f(t,x,w)`:

* `IsGenSubD.of_reaction_le`, `IsGenSuperD.of_reaction_ge`: a generalized subsolution for a
  reaction `g` is one for every `f` with `g ≤ f` at its own values (and dually);
* `IsGenSubD.sub_time`, `IsGenSuperD.sub_time`: `u − χ(t)` is a generalized sub/supersolution
  for the shifted reaction `(t,x,z) ↦ g(t,x,z + χ(t)) − χ'(t)`;
* `isGenSubD_max_zero`: if `u` is continuous on an open `U`, a generalized subsolution on
  `{u > 0} ∩ U`, and `f(·, 0) ≥ 0`, then `u⁺ = max(u, 0)` is a generalized subsolution on `U`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

theorem IsGenSubD.of_reaction_le {a : ℝ} {b : ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ → ℝ}
    {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (h : IsGenSubD a b g u U)
    (hfg : ∀ p ∈ U, g p (u p) ≤ f p (u p)) : IsGenSubD a b f u U := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p hp
  refine ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, ?_⟩
  have := hfg p hp
  simp only [parabolicOpD] at hop ⊢
  rw [heq] at hop ⊢
  linarith

theorem IsGenSuperD.of_reaction_ge {a : ℝ} {b : ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ → ℝ}
    {v : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (h : IsGenSuperD a b g v U)
    (hfg : ∀ p ∈ U, f p (v p) ≤ g p (v p)) : IsGenSuperD a b f v U := by
  refine ⟨h.1, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p hp
  refine ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, ?_⟩
  have := hfg p hp
  simp only [parabolicOpD] at hop ⊢
  rw [heq] at hop ⊢
  linarith

/-- `HasC21` of `w − χ(t)`. -/
theorem HasC21.sub_time {w wt wx wxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} {χ χ' : ℝ → ℝ}
    (hw : HasC21 w wt wx wxx O) (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχ' : Continuous χ') :
    HasC21 (fun p => w p - χ p.1) (fun p => wt p - χ' p.1) wx wxx O where
  hasDerivAt_t p hp := (hw.hasDerivAt_t p hp).sub (hχ p.1)
  hasDerivAt_x p hp := by simpa using hw.hasDerivAt_x p hp
  hasDerivAt_xx p hp := hw.hasDerivAt_xx p hp
  continuousOn_t := hw.continuousOn_t.sub (hχ'.comp continuous_fst).continuousOn
  continuousOn_x := hw.continuousOn_x
  continuousOn_xx := hw.continuousOn_xx

/-- `u − χ(t)` is a generalized subsolution for the shifted reaction. -/
theorem IsGenSubD.sub_time {a : ℝ} {b : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {χ χ' : ℝ → ℝ} (h : IsGenSubD a b g u U)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχ' : Continuous χ') :
    IsGenSubD a b (fun p z => g p (z + χ p.1) - χ' p.1) (fun p => u p - χ p.1) U := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  refine ⟨h.1.sub (hχc.comp continuous_fst).continuousOn, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p hp
  refine ⟨O, hO, hpO, hOU, fun q => w q - χ q.1, fun q => wt q - χ' q.1, wx, wxx,
    hw.sub_time hχ hχ', fun q hq => by simp only; linarith [hle q hq], by simp only; rw [heq],
    ?_⟩
  simp only [parabolicOpD, sub_add_cancel] at hop ⊢
  linarith

/-- `v − χ(t)` is a generalized supersolution for the shifted reaction. -/
theorem IsGenSuperD.sub_time {a : ℝ} {b : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} {χ χ' : ℝ → ℝ} (h : IsGenSuperD a b g v U)
    (hχ : ∀ t, HasDerivAt χ (χ' t) t) (hχ' : Continuous χ') :
    IsGenSuperD a b (fun p z => g p (z + χ p.1) - χ' p.1) (fun p => v p - χ p.1) U := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  refine ⟨h.1.sub (hχc.comp continuous_fst).continuousOn, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := h.2 p hp
  refine ⟨O, hO, hpO, hOU, fun q => w q - χ q.1, fun q => wt q - χ' q.1, wx, wxx,
    hw.sub_time hχ hχ', fun q hq => by simp only; linarith [hle q hq], by simp only; rw [heq],
    ?_⟩
  simp only [parabolicOpD, sub_add_cancel] at hop ⊢
  linarith

/-- **Positive part**: `max(u, 0)` is a generalized subsolution on `U` if `u` is continuous on
the open `U`, a generalized subsolution where it is positive, and `f(·, 0) ≥ 0`. -/
theorem isGenSubD_max_zero {a : ℝ} {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hc : ContinuousOn u U)
    (hsub : IsGenSubD a b f u (U ∩ {p | 0 < u p})) (hf0 : ∀ p ∈ U, 0 ≤ f p 0) :
    IsGenSubD a b f (fun p => max (u p) 0) U := by
  refine ⟨hc.sup continuousOn_const, fun p hp => ?_⟩
  by_cases h : 0 < u p
  · obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := hsub.2 p ⟨hp, h⟩
    exact ⟨O, hO, hpO, hOU.trans inter_subset_left, w, wt, wx, wxx, hw,
      fun q hq => (hle q hq).trans (le_max_left _ _), heq.trans (max_eq_left h.le).symm, hop⟩
  · refine ⟨U, hU, hp, subset_rfl, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
      ⟨fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _,
        fun _ _ => hasDerivAt_const _ _, continuousOn_const, continuousOn_const,
        continuousOn_const⟩, fun q _ => le_max_right _ _, (max_eq_right (not_lt.1 h)).symm, ?_⟩
    have := hf0 p hp
    simp only [parabolicOpD]
    linarith

/-- The set `{u > 0} ∩ U` is open when `u` is continuous on the open `U`. -/
theorem isOpen_inter_pos {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hc : ContinuousOn u U) : IsOpen (U ∩ {p | 0 < u p}) :=
  hc.isOpen_inter_preimage hU isOpen_Ioi

end ReactionDiffusionLib.Comparison

end
