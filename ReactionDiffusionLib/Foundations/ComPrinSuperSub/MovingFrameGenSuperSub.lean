/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.C21FrechetDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Lemma 1: moving frame

`isGenSub_movingFrame_iff`, `isGenSuper_movingFrame_iff`: generalized sub/supersolutions are
invariant under the change to a moving frame `y = x − s(t)`. With `Φ(t, y) = (t, y + s t)`, a
test function `w` at `Φ q` gives the test function `w ∘ Φ` at `q`, with time derivative
`w_t ∘ Φ + ṡ · (w_x ∘ Φ)` (chain rule, via `HasC21.hasFDerivAt`).
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set Filter Topology

variable {s s' : ℝ → ℝ}

lemma continuous_shift (hs : ∀ t, HasDerivAt s (s' t) t) :
    Continuous (fun p : ℝ × ℝ => (p.1, p.2 + s p.1)) := by
  have hsc : Continuous s := continuous_iff_continuousAt.mpr fun t => (hs t).continuousAt
  exact continuous_fst.prodMk (continuous_snd.add (hsc.comp continuous_fst))

/-- Transport of `C^{2,1}` data along `Φ(t, y) = (t, y + s t)`. -/
theorem HasC21.shift (hs : ∀ t, HasDerivAt s (s' t) t) (hs' : Continuous s')
    {w wt wx wxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hw : HasC21 w wt wx wxx O) (hO : IsOpen O) :
    HasC21 (fun p => w (p.1, p.2 + s p.1))
      (fun p => wt (p.1, p.2 + s p.1) + s' p.1 * wx (p.1, p.2 + s p.1))
      (fun p => wx (p.1, p.2 + s p.1)) (fun p => wxx (p.1, p.2 + s p.1))
      {p | (p.1, p.2 + s p.1) ∈ O} where
  hasDerivAt_t p hp := by
    have hF := hw.hasFDerivAt hO hp
    have hγ : HasDerivAt (fun τ : ℝ => (τ, p.2 + s τ)) ((1 : ℝ), s' p.1) p.1 :=
      (hasDerivAt_id' p.1).prodMk ((hs p.1).const_add p.2)
    have := HasFDerivAt.comp_hasDerivAt (x := p.1) hF hγ
    refine this.congr_deriv ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    ring
  hasDerivAt_x p hp := by
    have h := HasDerivAt.comp (x := p.2) (hw.hasDerivAt_x _ hp)
      ((hasDerivAt_id' p.2).add_const (s p.1))
    rw [mul_one] at h
    exact h
  hasDerivAt_xx p hp := by
    have h := HasDerivAt.comp (x := p.2) (hw.hasDerivAt_xx _ hp)
      ((hasDerivAt_id' p.2).add_const (s p.1))
    rw [mul_one] at h
    exact h
  continuousOn_t := by
    have hΦ := (continuous_shift hs).continuousOn (s := {p | (p.1, p.2 + s p.1) ∈ O})
    exact (hw.continuousOn_t.comp hΦ fun _ hp => hp).add
      ((hs'.comp continuous_fst).continuousOn.mul (hw.continuousOn_x.comp hΦ fun _ hp => hp))
  continuousOn_x :=
    hw.continuousOn_x.comp (continuous_shift hs).continuousOn fun _ hp => hp
  continuousOn_xx :=
    hw.continuousOn_xx.comp (continuous_shift hs).continuousOn fun _ hp => hp

theorem isGenSub_shift (hs : ∀ t, HasDerivAt s (s' t) t) (hs' : Continuous s')
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {n : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (h : IsGenSub b f n U) :
    IsGenSub (fun p => b (p.1, p.2 + s p.1) + s' p.1)
      (fun p z => f (p.1, p.2 + s p.1) z) (fun p => n (p.1, p.2 + s p.1))
      {p | (p.1, p.2 + s p.1) ∈ U} := by
  obtain ⟨hc, htest⟩ := h
  refine ⟨hc.comp (continuous_shift hs).continuousOn (fun _ hp => hp), fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := htest _ hp
  refine ⟨{q | (q.1, q.2 + s q.1) ∈ O}, hO.preimage (continuous_shift hs), hpO,
    fun q hq => hOU hq, _, _, _, _, hw.shift hs hs' hO, fun q hq => hle _ hq, heq, ?_⟩
  have e : parabolicOp (fun p => b (p.1, p.2 + s p.1) + s' p.1)
      (fun p z => f (p.1, p.2 + s p.1) z) (fun p => w (p.1, p.2 + s p.1))
      (fun p => wt (p.1, p.2 + s p.1) + s' p.1 * wx (p.1, p.2 + s p.1))
      (fun p => wx (p.1, p.2 + s p.1)) (fun p => wxx (p.1, p.2 + s p.1)) p =
      parabolicOp b f w wt wx wxx (p.1, p.2 + s p.1) := by
    simp only [parabolicOp]; ring
  exact e.trans_le hop

theorem isGenSuper_shift (hs : ∀ t, HasDerivAt s (s' t) t) (hs' : Continuous s')
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {n : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (h : IsGenSuper b f n U) :
    IsGenSuper (fun p => b (p.1, p.2 + s p.1) + s' p.1)
      (fun p z => f (p.1, p.2 + s p.1) z) (fun p => n (p.1, p.2 + s p.1))
      {p | (p.1, p.2 + s p.1) ∈ U} := by
  obtain ⟨hc, htest⟩ := h
  refine ⟨hc.comp (continuous_shift hs).continuousOn (fun _ hp => hp), fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, hOU, w, wt, wx, wxx, hw, hle, heq, hop⟩ := htest _ hp
  refine ⟨{q | (q.1, q.2 + s q.1) ∈ O}, hO.preimage (continuous_shift hs), hpO,
    fun q hq => hOU hq, _, _, _, _, hw.shift hs hs' hO, fun q hq => hle _ hq, heq, ?_⟩
  have e : parabolicOp (fun p => b (p.1, p.2 + s p.1) + s' p.1)
      (fun p z => f (p.1, p.2 + s p.1) z) (fun p => w (p.1, p.2 + s p.1))
      (fun p => wt (p.1, p.2 + s p.1) + s' p.1 * wx (p.1, p.2 + s p.1))
      (fun p => wx (p.1, p.2 + s p.1)) (fun p => wxx (p.1, p.2 + s p.1)) p =
      parabolicOp b f w wt wx wxx (p.1, p.2 + s p.1) := by
    simp only [parabolicOp]; ring
  exact hop.trans_eq e.symm

theorem isGenSub_movingFrame_iff {s : ℝ → ℝ} (hs : ContDiff ℝ 1 s)
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {n : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (_hU : IsOpen U) :
    IsGenSub b f n U ↔
      IsGenSub (fun p => b (p.1, p.2 + s p.1) + deriv s p.1)
        (fun p z => f (p.1, p.2 + s p.1) z) (fun p => n (p.1, p.2 + s p.1))
        {p | (p.1, p.2 + s p.1) ∈ U} := by
  have hd : Differentiable ℝ s := hs.differentiable one_ne_zero
  have hcd : Continuous (deriv s) := hs.continuous_deriv le_rfl
  constructor
  · exact isGenSub_shift (fun t => (hd t).hasDerivAt) hcd
  · intro h
    have := isGenSub_shift (s := fun t => -s t) (s' := fun t => -deriv s t)
      (fun t => (hd t).hasDerivAt.neg) hcd.neg h
    simpa using this

theorem isGenSuper_movingFrame_iff {s : ℝ → ℝ} (hs : ContDiff ℝ 1 s)
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {n : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (_hU : IsOpen U) :
    IsGenSuper b f n U ↔
      IsGenSuper (fun p => b (p.1, p.2 + s p.1) + deriv s p.1)
        (fun p z => f (p.1, p.2 + s p.1) z) (fun p => n (p.1, p.2 + s p.1))
        {p | (p.1, p.2 + s p.1) ∈ U} := by
  have hd : Differentiable ℝ s := hs.differentiable one_ne_zero
  have hcd : Continuous (deriv s) := hs.continuous_deriv le_rfl
  constructor
  · exact isGenSuper_shift (fun t => (hd t).hasDerivAt) hcd
  · intro h
    have := isGenSuper_shift (s := fun t => -s t) (s' := fun t => -deriv s t)
      (fun t => (hd t).hasDerivAt.neg) hcd.neg h
    simpa using this

end ReactionDiffusionLib.Comparison

end
