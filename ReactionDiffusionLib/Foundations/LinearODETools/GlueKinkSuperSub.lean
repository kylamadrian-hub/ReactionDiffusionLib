/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneIterationWaves

/-!
# Gluing two smooth pieces at one kink

`glue x₀ f g` is `f` on `(−∞, x₀)` and `g` on `[x₀, ∞)`. If `f x₀ = g x₀`, the pieces are `C²`,
each satisfies the differential inequality on its side, and the derivative jumps down at `x₀`
(`g' x₀ ≤ f' x₀`), then the glued function is an upper solution with one kink
(`isKinkSuper_glue`); with the jump up and the inequality reversed it is a lower solution
(`isKinkSub_glue`). Smooth functions are kink solutions with no kink (`isKinkSuper_smooth`,
`isKinkSub_smooth`).

Typical upper solutions `min(1, Φ)`, `min(Φ_L, Φ_R)` and lower solutions `η max(φ, 0)` of
travelling-wave problems are of this form.
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology

/-- `f` on `(−∞, x₀)`, `g` on `[x₀, ∞)`. -/
@[expose] noncomputable def glue (x₀ : ℝ) (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < x₀ then f x else g x

theorem glue_of_lt {x₀ x : ℝ} (f g : ℝ → ℝ) (h : x < x₀) : glue x₀ f g x = f x := by
  simp [glue, h]

theorem glue_of_ge {x₀ x : ℝ} (f g : ℝ → ℝ) (h : x₀ ≤ x) : glue x₀ f g x = g x := by
  simp [glue, not_lt.2 h]

theorem glue_eventuallyEq_left {x₀ x : ℝ} (f g : ℝ → ℝ) (h : x < x₀) :
    glue x₀ f g =ᶠ[𝓝 x] f := by
  filter_upwards [Iio_mem_nhds h] with y hy using glue_of_lt f g hy

theorem glue_eventuallyEq_right {x₀ x : ℝ} (f g : ℝ → ℝ) (h : x₀ < x) :
    glue x₀ f g =ᶠ[𝓝 x] g := by
  filter_upwards [Ioi_mem_nhds h] with y hy using glue_of_ge f g (le_of_lt hy)

theorem glue_eqOn_Iic {x₀ : ℝ} {f g : ℝ → ℝ} (hm : f x₀ = g x₀) :
    EqOn (glue x₀ f g) f (Iic x₀) := by
  intro y hy
  rcases (mem_Iic.1 hy).lt_or_eq with h | h
  · exact glue_of_lt f g h
  · rw [h, glue_of_ge f g le_rfl, hm]

theorem glue_eqOn_Ici {x₀ x : ℝ} (f g : ℝ → ℝ) (hx : x₀ ≤ x) :
    EqOn (glue x₀ f g) g (Ici x) := fun _ hy => glue_of_ge f g (hx.trans hy)

theorem continuous_glue {x₀ : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hm : f x₀ = g x₀) : Continuous (glue x₀ f g) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases lt_trichotomy x x₀ with h | h | h
  · exact hf.continuousAt.congr (glue_eventuallyEq_left f g h).symm
  · subst h
    refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
    · exact hf.continuousAt.continuousWithinAt.congr (glue_eqOn_Iic hm)
        (glue_eqOn_Iic hm (mem_Iic.2 le_rfl))
    · exact hg.continuousAt.continuousWithinAt.congr (glue_eqOn_Ici f g le_rfl)
        (glue_eqOn_Ici f g le_rfl (mem_Ici.2 le_rfl))
  · exact hg.continuousAt.congr (glue_eventuallyEq_right f g h).symm

/-- Right derivative of a glued function. -/
theorem hasDerivWithinAt_glue_Ici {x₀ : ℝ} {f f' g g' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x) (x : ℝ) :
    HasDerivWithinAt (glue x₀ f g) (glue x₀ f' g' x) (Ici x) x := by
  rcases lt_or_ge x x₀ with h | h
  · rw [glue_of_lt f' g' h]
    exact ((hf x).congr_of_eventuallyEq (glue_eventuallyEq_left f g h)).hasDerivWithinAt
  · rw [glue_of_ge f' g' h]
    exact (hg x).hasDerivWithinAt.congr (glue_eqOn_Ici f g h) (glue_of_ge f g h)

theorem continuousWithinAt_glue_Ici {x₀ : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) (x : ℝ) : ContinuousWithinAt (glue x₀ f g) (Ici x) x := by
  rcases lt_or_ge x x₀ with h | h
  · exact (hf.continuousAt.congr (glue_eventuallyEq_left f g h).symm).continuousWithinAt
  · exact hg.continuousAt.continuousWithinAt.congr (glue_eqOn_Ici f g h) (glue_of_ge f g h)

/-- **Upper solution with one downward kink.** -/
theorem isKinkSuper_glue {D c x₀ : ℝ} {G f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hm : f x₀ = g x₀) (hjump : g' x₀ ≤ f' x₀)
    (hL : ∀ x, x < x₀ → D * f'' x + c * f' x + G x ≤ 0)
    (hR : ∀ x, x₀ < x → D * g'' x + c * g' x + G x ≤ 0) :
    IsKinkSuper D c G (glue x₀ f g) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (hg' x).continuousAt
  refine ⟨continuous_glue cf cg hm, {x₀}, finite_singleton x₀, glue x₀ f' g', glue x₀ f'' g'',
    hasDerivWithinAt_glue_Ici hf hg, continuousWithinAt_glue_Ici cf' cg', ?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne (show x ≠ x₀ from hx) with h | h
    · rw [glue_of_lt f' g' h, glue_of_lt f'' g'' h]
      exact ⟨(hf x).congr_of_eventuallyEq (glue_eventuallyEq_left f g h),
        (hf' x).congr_of_eventuallyEq (glue_eventuallyEq_left f' g' h)⟩
    · rw [glue_of_ge f' g' h.le, glue_of_ge f'' g'' h.le]
      exact ⟨(hg x).congr_of_eventuallyEq (glue_eventuallyEq_right f g h),
        (hg' x).congr_of_eventuallyEq (glue_eventuallyEq_right f' g' h)⟩
  · intro x hx
    rw [mem_singleton_iff.1 hx]
    refine ⟨f' x₀, (hf x₀).hasDerivWithinAt.congr (glue_eqOn_Iic hm)
      (glue_eqOn_Iic hm (mem_Iic.2 le_rfl)), ?_⟩
    rw [glue_of_ge f' g' le_rfl]
    exact hjump
  · intro x hx
    rcases lt_or_gt_of_ne (show x ≠ x₀ from hx) with h | h
    · rw [glue_of_lt f' g' h, glue_of_lt f'' g'' h]; exact hL x h
    · rw [glue_of_ge f' g' h.le, glue_of_ge f'' g'' h.le]; exact hR x h

/-- **Lower solution with one upward kink.** -/
theorem isKinkSub_glue {D c x₀ : ℝ} {G f f' f'' g g' g'' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hm : f x₀ = g x₀) (hjump : f' x₀ ≤ g' x₀)
    (hL : ∀ x, x < x₀ → 0 ≤ D * f'' x + c * f' x + G x)
    (hR : ∀ x, x₀ < x → 0 ≤ D * g'' x + c * g' x + G x) :
    IsKinkSub D c G (glue x₀ f g) := by
  have cf : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
  have cg : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.2 fun x => (hf' x).continuousAt
  have cg' : Continuous g' := continuous_iff_continuousAt.2 fun x => (hg' x).continuousAt
  refine ⟨continuous_glue cf cg hm, {x₀}, finite_singleton x₀, glue x₀ f' g', glue x₀ f'' g'',
    hasDerivWithinAt_glue_Ici hf hg, continuousWithinAt_glue_Ici cf' cg', ?_, ?_, ?_⟩
  · intro x hx
    rcases lt_or_gt_of_ne (show x ≠ x₀ from hx) with h | h
    · rw [glue_of_lt f' g' h, glue_of_lt f'' g'' h]
      exact ⟨(hf x).congr_of_eventuallyEq (glue_eventuallyEq_left f g h),
        (hf' x).congr_of_eventuallyEq (glue_eventuallyEq_left f' g' h)⟩
    · rw [glue_of_ge f' g' h.le, glue_of_ge f'' g'' h.le]
      exact ⟨(hg x).congr_of_eventuallyEq (glue_eventuallyEq_right f g h),
        (hg' x).congr_of_eventuallyEq (glue_eventuallyEq_right f' g' h)⟩
  · intro x hx
    rw [mem_singleton_iff.1 hx]
    refine ⟨f' x₀, (hf x₀).hasDerivWithinAt.congr (glue_eqOn_Iic hm)
      (glue_eqOn_Iic hm (mem_Iic.2 le_rfl)), ?_⟩
    rw [glue_of_ge f' g' le_rfl]
    exact hjump
  · intro x hx
    rcases lt_or_gt_of_ne (show x ≠ x₀ from hx) with h | h
    · rw [glue_of_lt f' g' h, glue_of_lt f'' g'' h]; exact hL x h
    · rw [glue_of_ge f' g' h.le, glue_of_ge f'' g'' h.le]; exact hR x h

/-- A smooth upper solution has no kink. -/
theorem isKinkSuper_smooth {D c : ℝ} {G g g' g'' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hL : ∀ x, D * g'' x + c * g' x + G x ≤ 0) : IsKinkSuper D c G g :=
  ⟨continuous_iff_continuousAt.2 fun x => (hg x).continuousAt, ∅, finite_empty, g', g'',
    fun x => (hg x).hasDerivWithinAt, fun x => (hg' x).continuousAt.continuousWithinAt,
    fun x _ => ⟨hg x, hg' x⟩, fun x hx => absurd hx (notMem_empty x), fun x _ => hL x⟩

/-- A smooth lower solution has no kink. -/
theorem isKinkSub_smooth {D c : ℝ} {G g g' g'' : ℝ → ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : ∀ x, HasDerivAt g' (g'' x) x)
    (hL : ∀ x, 0 ≤ D * g'' x + c * g' x + G x) : IsKinkSub D c G g :=
  ⟨continuous_iff_continuousAt.2 fun x => (hg x).continuousAt, ∅, finite_empty, g', g'',
    fun x => (hg x).hasDerivWithinAt, fun x => (hg' x).continuousAt.continuousWithinAt,
    fun x _ => ⟨hg x, hg' x⟩, fun x hx => absurd hx (notMem_empty x), fun x _ => hL x⟩

end ReactionDiffusionLib.ODE

end
