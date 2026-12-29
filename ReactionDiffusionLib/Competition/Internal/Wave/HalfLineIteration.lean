/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineLinear
public import ReactionDiffusionLib.Competition.Internal.Wave.HalfLineMaxPrinciple
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The half-line problem for a monotone system of two wave equations

For the system `d₁ U'' + c U' − K U + G₁(U, W) = 0`, `d₂ W'' + c W' − K W + G₂(U, W) = 0` on
`(−∞, β]` with `(U, W)(β) = (p₁, p₂)`, where `G₁`, `G₂` are nondecreasing in both arguments on a
box: if the constant `(p₁, p₂)` is a lower function and `(B₁, B₂) ≥ (p₁, p₂)` is an upper function
(possibly with concave kinks), there is a solution between them, both components of which are
nonincreasing. The solution is the limit of the monotone iteration started from the lower
function, as in A. I. Volpert, V. A. Volpert, V. A. Volpert, *Traveling wave solutions of
parabolic systems*, Chapter 3, §4.2 (there with a parabolic problem in place of the iteration).

## Main statements

* `halfLineSol_le_of_isKinkSuperAt`, `le_halfLineSol`, `halfLineSol_mono`,
  `antitoneOn_halfLineSol`: comparison for the linear problem.
* `exists_halfLine_solution`: the solution of the half-line problem.
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

/-! ### Comparison for the linear problem -/

section Scalar

variable {d c K M β p : ℝ} {f : ℝ → ℝ}

private theorem halfLineSol_ode (hd : 0 < d) (hK : 0 < K) (hf : Continuous f)
    (hM : ∀ t, |f t| ≤ M) (β p x : ℝ) :
    ∃ y2 : ℝ, HasDerivAt (halfLineSolDeriv d c K β p f) y2 x ∧
      d * y2 + c * halfLineSolDeriv d c K β p f x + (f x - K * halfLineSol d c K β p f x) = 0 :=
  ⟨_, hasDerivAt_halfLineSolDeriv hd hK hf hM β p x, by field_simp; ring⟩

/-- The solution of the linear problem lies below an upper function with concave kinks. -/
theorem halfLineSol_le_of_isKinkSuperAt (hd : 0 < d) (hK : 0 < K) (hf : Continuous f)
    (hM : ∀ t, |f t| ≤ M) {B g : ℝ → ℝ} (hBc : ContinuousOn B (Iic β))
    (hBb : ∃ m : ℝ, ∀ x ≤ β, m ≤ B x)
    (hB : ∀ x < β, IsKinkSuperAt d c B (g x - K * B x) x) (hfg : ∀ x < β, f x ≤ g x)
    (hβ : p ≤ B β) : ∀ x ≤ β, halfLineSol d c K β p f x ≤ B x := by
  have key : ∀ x ≤ β, 0 ≤ B x - halfLineSol d c K β p f x := by
    refine nonneg_of_isKinkSuperAt (c := c) hd hK
      (φ := fun z => B z - halfLineSol d c K β p f z)
      (hBc.sub (continuous_halfLineSol hd hK hf.measurable hM β p).continuousOn) ?_
      (fun x hx => ?_) ?_
    · obtain ⟨m, hm⟩ := hBb
      refine ⟨m - (|p| + M / K), fun x hx => ?_⟩
      have := abs_halfLineSol_le (c := c) hd hK hM p hx
      linarith [hm x hx, le_abs_self (halfLineSol d c K β p f x)]
    · obtain ⟨y2, hy2, hy⟩ := halfLineSol_ode (c := c) hd hK hf hM β p x
      refine ((hB x hx).sub_solution (Eventually.of_forall fun z =>
        hasDerivAt_halfLineSol hd hK hf.measurable hM β p z) hy2 hy).mono ?_
      linarith [hfg x hx]
    · rw [halfLineSol_self]; linarith
  intro x hx
  linarith [key x hx]

/-- The solution of the linear problem lies above the boundary value, if this constant is a lower
function. -/
theorem le_halfLineSol (hd : 0 < d) (hK : 0 < K) (hf : Continuous f) (hM : ∀ t, |f t| ≤ M)
    (hlow : ∀ x < β, K * p ≤ f x) : ∀ x ≤ β, p ≤ halfLineSol d c K β p f x := by
  have key : ∀ x ≤ β, 0 ≤ halfLineSol d c K β p f x - p := by
    refine nonneg_of_isKinkSuperAt (c := c) hd hK
      (φ := fun z => halfLineSol d c K β p f z - p)
      ((continuous_halfLineSol hd hK hf.measurable hM β p).continuousOn.sub continuousOn_const)
      ⟨-(|p| + M / K) - p, fun x hx => ?_⟩ (fun x hx => ?_) ?_
    · have := abs_halfLineSol_le (c := c) hd hK hM p hx
      linarith [neg_abs_le (halfLineSol d c K β p f x)]
    · obtain ⟨y2, hy2, hy⟩ := halfLineSol_ode (c := c) hd hK hf hM β p x
      refine isKinkSuperAt_of_hasDerivAt (φ1 := halfLineSolDeriv d c K β p f) (φ2 := y2)
        (Eventually.of_forall fun z =>
          (hasDerivAt_halfLineSol hd hK hf.measurable hM β p z).sub_const p) hy2 ?_
      linarith [hlow x hx]
    · rw [halfLineSol_self]; simp
  intro x hx
  linarith [key x hx]

/-- The solution of the linear problem is nondecreasing in the source term. -/
theorem halfLineSol_mono (hd : 0 < d) (hK : 0 < K) (hf : Continuous f) (hM : ∀ t, |f t| ≤ M)
    {g : ℝ → ℝ} (hg : Continuous g) (hMg : ∀ t, |g t| ≤ M) (hfg : ∀ x < β, f x ≤ g x) :
    ∀ x ≤ β, halfLineSol d c K β p f x ≤ halfLineSol d c K β p g x := by
  refine halfLineSol_le_of_isKinkSuperAt hd hK hf hM (g := g)
    (continuous_halfLineSol hd hK hg.measurable hMg β p).continuousOn
    ⟨-(|p| + M / K), fun x hx => ?_⟩ (fun x hx => ?_) hfg (by rw [halfLineSol_self])
  · have := abs_halfLineSol_le (c := c) hd hK hMg p hx
    linarith [neg_abs_le (halfLineSol d c K β p g x)]
  · obtain ⟨y2, hy2, hy⟩ := halfLineSol_ode (c := c) hd hK hg hMg β p x
    exact isKinkSuperAt_of_hasDerivAt (Eventually.of_forall fun z =>
      hasDerivAt_halfLineSol hd hK hg.measurable hMg β p z) hy2 hy.le

/-- If the source term is nonincreasing and the solution of the linear problem lies above its
boundary value, then the solution is nonincreasing. -/
theorem antitoneOn_halfLineSol (hd : 0 < d) (hK : 0 < K) (hf : Continuous f)
    (hM : ∀ t, |f t| ≤ M) (hfa : Antitone f)
    (hlow : ∀ x ≤ β, p ≤ halfLineSol d c K β p f x) :
    AntitoneOn (halfLineSol d c K β p f) (Iic β) := by
  intro x₁ _ x₂ hx₂ h12
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = x₂ - x₁ := ⟨_, rfl⟩
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hcy := continuous_halfLineSol (c := c) hd hK hf.measurable hM β p
  have key : ∀ x ≤ β, 0 ≤ halfLineSol d c K β p f (x - h) - halfLineSol d c K β p f x := by
    refine nonneg_of_isKinkSuperAt (c := c) hd hK
      (φ := fun z => halfLineSol d c K β p f (z - h) - halfLineSol d c K β p f z)
      ((hcy.comp (continuous_id.sub continuous_const)).sub hcy).continuousOn
      ⟨-(|p| + M / K) - (|p| + M / K), fun x hx => ?_⟩ (fun x hx => ?_) ?_
    · have h1 := abs_halfLineSol_le (c := c) hd hK hM p hx
      have hxh : x - h ≤ β := by linarith
      have h2 := abs_halfLineSol_le (c := c) hd hK hM p hxh
      linarith [neg_abs_le (halfLineSol d c K β p f (x - h)),
        le_abs_self (halfLineSol d c K β p f x)]
    · obtain ⟨y2, hy2, hy⟩ := halfLineSol_ode (c := c) hd hK hf hM β p x
      obtain ⟨y2', hy2', hy'⟩ := halfLineSol_ode (c := c) hd hK hf hM β p (x - h)
      refine isKinkSuperAt_of_hasDerivAt
        (φ1 := fun z => halfLineSolDeriv d c K β p f (z - h) - halfLineSolDeriv d c K β p f z)
        (φ2 := y2' - y2) (Eventually.of_forall fun z =>
          ((hasDerivAt_halfLineSol hd hK hf.measurable hM β p (z - h)).comp_sub_const z h).sub
            (hasDerivAt_halfLineSol hd hK hf.measurable hM β p z))
        ((hy2'.comp_sub_const x h).sub hy2) ?_
      have := hfa (sub_le_self x hh0)
      linarith
    · have := hlow (β - h) (by linarith)
      rw [halfLineSol_self]; linarith
  have := key x₂ hx₂
  rw [hh, sub_sub_cancel] at this
  linarith

end Scalar

/-! ### The monotone iteration -/

/-- `G` is nondecreasing in both arguments on the box `[p₁, M₁] × [p₂, M₂]`. -/
@[expose] def MonoOnBox (G : ℝ → ℝ → ℝ) (p₁ M₁ p₂ M₂ : ℝ) : Prop :=
  ∀ ⦃u u' w w' : ℝ⦄, p₁ ≤ u → u ≤ u' → u' ≤ M₁ → p₂ ≤ w → w ≤ w' → w' ≤ M₂ → G u w ≤ G u' w'

/-- The source term of an iteration step: `G (u, w)`, with the argument clamped to `(−∞, β]`. -/
private def src (G : ℝ → ℝ → ℝ) (β : ℝ) (u w : ℝ → ℝ) (t : ℝ) : ℝ :=
  G (u (min t β)) (w (min t β))

section Src

variable {β p₁ p₂ M₁ M₂ F : ℝ} {G : ℝ → ℝ → ℝ} {u w u' w' : ℝ → ℝ}

private theorem continuous_src (hG : Continuous (Function.uncurry G)) (hu : Continuous u)
    (hw : Continuous w) : Continuous (src G β u w) :=
  hG.comp ((hu.comp (continuous_id.min continuous_const)).prodMk
    (hw.comp (continuous_id.min continuous_const)))

private theorem abs_src_le (hF : ∀ u w, p₁ ≤ u → u ≤ M₁ → p₂ ≤ w → w ≤ M₂ → |G u w| ≤ F)
    (hu : ∀ x ≤ β, p₁ ≤ u x ∧ u x ≤ M₁) (hw : ∀ x ≤ β, p₂ ≤ w x ∧ w x ≤ M₂) (t : ℝ) :
    |src G β u w t| ≤ F :=
  hF _ _ (hu _ (min_le_right _ _)).1 (hu _ (min_le_right _ _)).2 (hw _ (min_le_right _ _)).1
    (hw _ (min_le_right _ _)).2

private theorem src_le_src (hG : MonoOnBox G p₁ M₁ p₂ M₂) (hu : ∀ x ≤ β, p₁ ≤ u x)
    (hw : ∀ x ≤ β, p₂ ≤ w x) (hu' : ∀ x ≤ β, u' x ≤ M₁) (hw' : ∀ x ≤ β, w' x ≤ M₂)
    (huu : ∀ x ≤ β, u x ≤ u' x) (hww : ∀ x ≤ β, w x ≤ w' x) (t : ℝ) :
    src G β u w t ≤ src G β u' w' t :=
  hG (hu _ (min_le_right _ _)) (huu _ (min_le_right _ _)) (hu' _ (min_le_right _ _))
    (hw _ (min_le_right _ _)) (hww _ (min_le_right _ _)) (hw' _ (min_le_right _ _))

private theorem antitone_src (hG : MonoOnBox G p₁ M₁ p₂ M₂)
    (hu : ∀ x ≤ β, p₁ ≤ u x ∧ u x ≤ M₁) (hw : ∀ x ≤ β, p₂ ≤ w x ∧ w x ≤ M₂)
    (hua : AntitoneOn u (Iic β)) (hwa : AntitoneOn w (Iic β)) : Antitone (src G β u w) := by
  intro s t hst
  have h := min_le_min_right β hst
  exact hG (hu _ (min_le_right _ _)).1 (hua (min_le_right s β) (min_le_right t β) h)
    (hu _ (min_le_right _ _)).2 (hw _ (min_le_right _ _)).1
    (hwa (min_le_right s β) (min_le_right t β) h) (hw _ (min_le_right _ _)).2

end Src

/-- The iterates: `w⁰ = (p₁, p₂)`, and `w^{n+1}` solves the linear problems with source
`G (wⁿ)` and boundary value `(p₁, p₂)`. -/
private noncomputable def iter (d₁ d₂ c K β p₁ p₂ : ℝ) (G₁ G₂ : ℝ → ℝ → ℝ) :
    ℕ → (ℝ → ℝ) × (ℝ → ℝ)
  | 0 => (fun _ => p₁, fun _ => p₂)
  | n + 1 =>
    (halfLineSol d₁ c K β p₁ (src G₁ β (iter d₁ d₂ c K β p₁ p₂ G₁ G₂ n).1
        (iter d₁ d₂ c K β p₁ p₂ G₁ G₂ n).2),
      halfLineSol d₂ c K β p₂ (src G₂ β (iter d₁ d₂ c K β p₁ p₂ G₁ G₂ n).1
        (iter d₁ d₂ c K β p₁ p₂ G₁ G₂ n).2))

/-- The properties of an iterate. -/
private structure Inv (β p₁ p₂ : ℝ) (B₁ B₂ u w : ℝ → ℝ) : Prop where
  cu : Continuous u
  cw : Continuous w
  bu : ∀ x ≤ β, p₁ ≤ u x ∧ u x ≤ B₁ x
  bw : ∀ x ≤ β, p₂ ≤ w x ∧ w x ≤ B₂ x
  au : AntitoneOn u (Iic β)
  aw : AntitoneOn w (Iic β)

section System

variable {d₁ d₂ c K β p₁ p₂ M₁ M₂ F₁ F₂ : ℝ} {G₁ G₂ : ℝ → ℝ → ℝ} {B₁ B₂ : ℝ → ℝ}

/-- One step for one component: the solution of the linear problem with source `G (u, w)` lies
between `p` and `B` and is nonincreasing. -/
private theorem step {d p F : ℝ} {G : ℝ → ℝ → ℝ} {B u w : ℝ → ℝ} (hd : 0 < d) (hK : 0 < K)
    (hGc : Continuous (Function.uncurry G)) (hG : MonoOnBox G p₁ M₁ p₂ M₂)
    (hF : ∀ u w, p₁ ≤ u → u ≤ M₁ → p₂ ≤ w → w ≤ M₂ → |G u w| ≤ F)
    (hp : K * p ≤ G p₁ p₂) (hBc : ContinuousOn B (Iic β)) (hBp : ∀ x ≤ β, p ≤ B x)
    (hB₁ : ∀ x ≤ β, p₁ ≤ B₁ x ∧ B₁ x ≤ M₁) (hB₂ : ∀ x ≤ β, p₂ ≤ B₂ x ∧ B₂ x ≤ M₂)
    (hBs : ∀ x < β, IsKinkSuperAt d c B (G (B₁ x) (B₂ x) - K * B x) x)
    (h : Inv β p₁ p₂ B₁ B₂ u w) :
    Continuous (halfLineSol d c K β p (src G β u w)) ∧
      (∀ x ≤ β, p ≤ halfLineSol d c K β p (src G β u w) x ∧
        halfLineSol d c K β p (src G β u w) x ≤ B x) ∧
      AntitoneOn (halfLineSol d c K β p (src G β u w)) (Iic β) := by
  have hu : ∀ x ≤ β, p₁ ≤ u x ∧ u x ≤ M₁ := fun x hx =>
    ⟨(h.bu x hx).1, (h.bu x hx).2.trans (hB₁ x hx).2⟩
  have hw : ∀ x ≤ β, p₂ ≤ w x ∧ w x ≤ M₂ := fun x hx =>
    ⟨(h.bw x hx).1, (h.bw x hx).2.trans (hB₂ x hx).2⟩
  have hf := continuous_src (β := β) hGc h.cu h.cw
  have hM := abs_src_le (β := β) hF hu hw
  have hlow : ∀ x ≤ β, p ≤ halfLineSol d c K β p (src G β u w) x := by
    refine le_halfLineSol hd hK hf hM fun x _ => hp.trans ?_
    exact hG le_rfl (hu _ (min_le_right _ _)).1 (hu _ (min_le_right _ _)).2 le_rfl
      (hw _ (min_le_right _ _)).1 (hw _ (min_le_right _ _)).2
  refine ⟨continuous_halfLineSol hd hK hf.measurable hM β p, fun x hx => ⟨hlow x hx, ?_⟩,
    antitoneOn_halfLineSol hd hK hf hM (antitone_src hG hu hw h.au h.aw) hlow⟩
  refine halfLineSol_le_of_isKinkSuperAt hd hK hf hM hBc ⟨p, hBp⟩ hBs (fun y hy => ?_)
    (hBp β le_rfl) x hx
  rw [src, min_eq_left hy.le]
  exact hG (hu y hy.le).1 (h.bu y hy.le).2 (hB₁ y hy.le).2 (hw y hy.le).1 (h.bw y hy.le).2
    (hB₂ y hy.le).2

/-- **The half-line problem for a monotone system.** Let `G₁`, `G₂` be continuous, bounded and
nondecreasing in both arguments on the box `[p₁, M₁] × [p₂, M₂]`, let the constant `(p₁, p₂)` be a
lower function (`K pᵢ ≤ Gᵢ (p₁, p₂)`) and let `(B₁, B₂)`, with values in the box on `(−∞, β]`, be
an upper function in the sense of `IsKinkSuperAt`. Then there is a solution `(U, W)` of
`dᵢ y'' + c y' − K y + Gᵢ(U, W) = 0` on `(−∞, β]` with `(U, W)(β) = (p₁, p₂)`,
`(p₁, p₂) ≤ (U, W) ≤ (B₁, B₂)`, both components nonincreasing, and with an explicit bound for the
derivatives. (The functions `U`, `W` are defined and twice differentiable on `ℝ`.) -/
theorem exists_halfLine_solution (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hK : 0 < K)
    (hG₁c : Continuous (Function.uncurry G₁)) (hG₂c : Continuous (Function.uncurry G₂))
    (hG₁ : MonoOnBox G₁ p₁ M₁ p₂ M₂) (hG₂ : MonoOnBox G₂ p₁ M₁ p₂ M₂)
    (hF₁ : ∀ u w, p₁ ≤ u → u ≤ M₁ → p₂ ≤ w → w ≤ M₂ → |G₁ u w| ≤ F₁)
    (hF₂ : ∀ u w, p₁ ≤ u → u ≤ M₁ → p₂ ≤ w → w ≤ M₂ → |G₂ u w| ≤ F₂)
    (hp₁ : K * p₁ ≤ G₁ p₁ p₂) (hp₂ : K * p₂ ≤ G₂ p₁ p₂)
    (hB₁c : ContinuousOn B₁ (Iic β)) (hB₂c : ContinuousOn B₂ (Iic β))
    (hB₁ : ∀ x ≤ β, p₁ ≤ B₁ x ∧ B₁ x ≤ M₁) (hB₂ : ∀ x ≤ β, p₂ ≤ B₂ x ∧ B₂ x ≤ M₂)
    (hB₁s : ∀ x < β, IsKinkSuperAt d₁ c B₁ (G₁ (B₁ x) (B₂ x) - K * B₁ x) x)
    (hB₂s : ∀ x < β, IsKinkSuperAt d₂ c B₂ (G₂ (B₁ x) (B₂ x) - K * B₂ x) x) :
    ∃ U W : ℝ → ℝ, Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧ Differentiable ℝ W ∧
      Differentiable ℝ (deriv W) ∧ U β = p₁ ∧ W β = p₂ ∧
      (∀ x ≤ β, p₁ ≤ U x ∧ U x ≤ B₁ x) ∧ (∀ x ≤ β, p₂ ≤ W x ∧ W x ≤ B₂ x) ∧
      AntitoneOn U (Iic β) ∧ AntitoneOn W (Iic β) ∧
      (∀ x ≤ β, d₁ * deriv (deriv U) x + c * deriv U x - K * U x + G₁ (U x) (W x) = 0) ∧
      (∀ x ≤ β, d₂ * deriv (deriv W) x + c * deriv W x - K * W x + G₂ (U x) (W x) = 0) ∧
      (∀ x ≤ β, |deriv U x| ≤
        rootPos d₁ c K * (|p₁| + F₁ / K) + F₁ / (d₁ * rootNeg d₁ c K)) ∧
      ∀ x ≤ β, |deriv W x| ≤ rootPos d₂ c K * (|p₂| + F₂ / K) + F₂ / (d₂ * rootNeg d₂ c K) := by
  set it := iter d₁ d₂ c K β p₁ p₂ G₁ G₂ with hit
  -- every iterate has the invariant properties
  have hInv : ∀ n, Inv β p₁ p₂ B₁ B₂ (it n).1 (it n).2 := by
    intro n
    induction n with
    | zero =>
      exact ⟨continuous_const, continuous_const, fun x hx => ⟨le_rfl, (hB₁ x hx).1⟩,
        fun x hx => ⟨le_rfl, (hB₂ x hx).1⟩, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl⟩
    | succ n ih =>
      obtain ⟨a1, a2, a3⟩ := step (c := c) hd₁ hK hG₁c hG₁ hF₁ hp₁ hB₁c (fun x hx => (hB₁ x hx).1)
        hB₁ hB₂ hB₁s ih
      obtain ⟨b1, b2, b3⟩ := step (c := c) hd₂ hK hG₂c hG₂ hF₂ hp₂ hB₂c (fun x hx => (hB₂ x hx).1)
        hB₁ hB₂ hB₂s ih
      exact ⟨a1, b1, a2, b2, a3, b3⟩
  have hbox₁ : ∀ n, ∀ x ≤ β, p₁ ≤ (it n).1 x ∧ (it n).1 x ≤ M₁ := fun n x hx =>
    ⟨((hInv n).bu x hx).1, ((hInv n).bu x hx).2.trans (hB₁ x hx).2⟩
  have hbox₂ : ∀ n, ∀ x ≤ β, p₂ ≤ (it n).2 x ∧ (it n).2 x ≤ M₂ := fun n x hx =>
    ⟨((hInv n).bw x hx).1, ((hInv n).bw x hx).2.trans (hB₂ x hx).2⟩
  have hsc₁ : ∀ n, Continuous (src G₁ β (it n).1 (it n).2) := fun n =>
    continuous_src hG₁c (hInv n).cu (hInv n).cw
  have hsc₂ : ∀ n, Continuous (src G₂ β (it n).1 (it n).2) := fun n =>
    continuous_src hG₂c (hInv n).cu (hInv n).cw
  have hsb₁ : ∀ n t, |src G₁ β (it n).1 (it n).2 t| ≤ F₁ := fun n =>
    abs_src_le hF₁ (hbox₁ n) (hbox₂ n)
  have hsb₂ : ∀ n t, |src G₂ β (it n).1 (it n).2 t| ≤ F₂ := fun n =>
    abs_src_le hF₂ (hbox₁ n) (hbox₂ n)
  -- the iterates increase
  have hstep : ∀ n, ∀ x ≤ β, (it n).1 x ≤ (it (n + 1)).1 x ∧ (it n).2 x ≤ (it (n + 1)).2 x := by
    intro n
    induction n with
    | zero => exact fun x hx => ⟨((hInv 1).bu x hx).1, ((hInv 1).bw x hx).1⟩
    | succ n ih =>
      intro x hx
      exact ⟨halfLineSol_mono hd₁ hK (hsc₁ n) (hsb₁ n) (hsc₁ (n + 1)) (hsb₁ (n + 1))
          (fun y _ => src_le_src hG₁ (fun z hz => (hbox₁ n z hz).1) (fun z hz => (hbox₂ n z hz).1)
            (fun z hz => (hbox₁ (n + 1) z hz).2) (fun z hz => (hbox₂ (n + 1) z hz).2)
            (fun z hz => (ih z hz).1) (fun z hz => (ih z hz).2) y) x hx,
        halfLineSol_mono hd₂ hK (hsc₂ n) (hsb₂ n) (hsc₂ (n + 1)) (hsb₂ (n + 1))
          (fun y _ => src_le_src hG₂ (fun z hz => (hbox₁ n z hz).1) (fun z hz => (hbox₂ n z hz).1)
            (fun z hz => (hbox₁ (n + 1) z hz).2) (fun z hz => (hbox₂ (n + 1) z hz).2)
            (fun z hz => (ih z hz).1) (fun z hz => (ih z hz).2) y) x hx⟩
  -- the pointwise limits
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : ℝ → ℝ, ∀ x ≤ β, Tendsto (fun n => (it n).1 x) atTop (𝓝 (U₀ x)) :=
    ⟨fun x => ⨆ n, (it n).1 x, fun x hx => tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun n => (hstep n x hx).1)
      ⟨M₁, by rintro _ ⟨n, rfl⟩; exact (hbox₁ n x hx).2⟩⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀ : ℝ → ℝ, ∀ x ≤ β, Tendsto (fun n => (it n).2 x) atTop (𝓝 (W₀ x)) :=
    ⟨fun x => ⨆ n, (it n).2 x, fun x hx => tendsto_atTop_ciSup
      (monotone_nat_of_le_succ fun n => (hstep n x hx).2)
      ⟨M₂, by rintro _ ⟨n, rfl⟩; exact (hbox₂ n x hx).2⟩⟩
  have hU₀b : ∀ x ≤ β, p₁ ≤ U₀ x ∧ U₀ x ≤ B₁ x := fun x hx =>
    ⟨ge_of_tendsto' (hU₀ x hx) fun n => ((hInv n).bu x hx).1,
      le_of_tendsto' (hU₀ x hx) fun n => ((hInv n).bu x hx).2⟩
  have hW₀b : ∀ x ≤ β, p₂ ≤ W₀ x ∧ W₀ x ≤ B₂ x := fun x hx =>
    ⟨ge_of_tendsto' (hW₀ x hx) fun n => ((hInv n).bw x hx).1,
      le_of_tendsto' (hW₀ x hx) fun n => ((hInv n).bw x hx).2⟩
  have hU₀a : AntitoneOn U₀ (Iic β) := fun x hx y hy hxy =>
    le_of_tendsto_of_tendsto' (hU₀ y hy) (hU₀ x hx) fun n => (hInv n).au hx hy hxy
  have hW₀a : AntitoneOn W₀ (Iic β) := fun x hx y hy hxy =>
    le_of_tendsto_of_tendsto' (hW₀ y hy) (hW₀ x hx) fun n => (hInv n).aw hx hy hxy
  have hU₀M : ∀ x ≤ β, p₁ ≤ U₀ x ∧ U₀ x ≤ M₁ := fun x hx =>
    ⟨(hU₀b x hx).1, (hU₀b x hx).2.trans (hB₁ x hx).2⟩
  have hW₀M : ∀ x ≤ β, p₂ ≤ W₀ x ∧ W₀ x ≤ M₂ := fun x hx =>
    ⟨(hW₀b x hx).1, (hW₀b x hx).2.trans (hB₂ x hx).2⟩
  -- the limit sources
  have hlim : ∀ (G : ℝ → ℝ → ℝ), Continuous (Function.uncurry G) → ∀ t,
      Tendsto (fun n => src G β (it n).1 (it n).2 t) atTop (𝓝 (src G β U₀ W₀ t)) := by
    intro G hG t
    have h1 := (hU₀ _ (min_le_right t β)).prodMk_nhds (hW₀ _ (min_le_right t β))
    exact (hG.tendsto (U₀ (min t β), W₀ (min t β))).comp h1
  have hm₁ : Measurable (src G₁ β U₀ W₀) := (antitone_src hG₁ hU₀M hW₀M hU₀a hW₀a).measurable
  have hm₂ : Measurable (src G₂ β U₀ W₀) := (antitone_src hG₂ hU₀M hW₀M hU₀a hW₀a).measurable
  have hb₁ : ∀ t, |src G₁ β U₀ W₀ t| ≤ F₁ := abs_src_le hF₁ hU₀M hW₀M
  have hb₂ : ∀ t, |src G₂ β U₀ W₀ t| ≤ F₂ := abs_src_le hF₂ hU₀M hW₀M
  -- the limits solve the linear problems with the limit sources
  have hUeq : ∀ x ≤ β, U₀ x = halfLineSol d₁ c K β p₁ (src G₁ β U₀ W₀) x := fun x hx =>
    tendsto_nhds_unique ((hU₀ x hx).comp (tendsto_add_atTop_nat 1))
      (tendsto_halfLineSol hd₁ hK (fun n => (hsc₁ n).measurable) hsb₁ (hlim G₁ hG₁c) β p₁ x)
  have hWeq : ∀ x ≤ β, W₀ x = halfLineSol d₂ c K β p₂ (src G₂ β U₀ W₀) x := fun x hx =>
    tendsto_nhds_unique ((hW₀ x hx).comp (tendsto_add_atTop_nat 1))
      (tendsto_halfLineSol hd₂ hK (fun n => (hsc₂ n).measurable) hsb₂ (hlim G₂ hG₂c) β p₂ x)
  set U := halfLineSol d₁ c K β p₁ (src G₁ β U₀ W₀) with hU
  set W := halfLineSol d₂ c K β p₂ (src G₂ β U₀ W₀) with hW
  have hUc : Continuous U := continuous_halfLineSol hd₁ hK hm₁ hb₁ β p₁
  have hWc : Continuous W := continuous_halfLineSol hd₂ hK hm₂ hb₂ β p₂
  have hsrc : ∀ G : ℝ → ℝ → ℝ, src G β U₀ W₀ = src G β U W := by
    intro G
    funext t
    rw [src, src, hUeq _ (min_le_right t β), hWeq _ (min_le_right t β)]
  have hc₁ : Continuous (src G₁ β U₀ W₀) := by rw [hsrc]; exact continuous_src hG₁c hUc hWc
  have hc₂ : Continuous (src G₂ β U₀ W₀) := by rw [hsrc]; exact continuous_src hG₂c hUc hWc
  have hdU : ∀ x, HasDerivAt U (halfLineSolDeriv d₁ c K β p₁ (src G₁ β U₀ W₀) x) x :=
    hasDerivAt_halfLineSol hd₁ hK hm₁ hb₁ β p₁
  have hdW : ∀ x, HasDerivAt W (halfLineSolDeriv d₂ c K β p₂ (src G₂ β U₀ W₀) x) x :=
    hasDerivAt_halfLineSol hd₂ hK hm₂ hb₂ β p₂
  have hdU' : deriv U = halfLineSolDeriv d₁ c K β p₁ (src G₁ β U₀ W₀) :=
    funext fun x => (hdU x).deriv
  have hdW' : deriv W = halfLineSolDeriv d₂ c K β p₂ (src G₂ β U₀ W₀) :=
    funext fun x => (hdW x).deriv
  have hd2U := hasDerivAt_halfLineSolDeriv (c := c) hd₁ hK hc₁ hb₁ β p₁
  have hd2W := hasDerivAt_halfLineSolDeriv (c := c) hd₂ hK hc₂ hb₂ β p₂
  refine ⟨U, W, fun x => (hdU x).differentiableAt, ?_, fun x => (hdW x).differentiableAt, ?_,
    halfLineSol_self _ _ _ _ _ _, halfLineSol_self _ _ _ _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdU']; exact fun x => (hd2U x).differentiableAt
  · rw [hdW']; exact fun x => (hd2W x).differentiableAt
  · exact fun x hx => hUeq x hx ▸ hU₀b x hx
  · exact fun x hx => hWeq x hx ▸ hW₀b x hx
  · exact fun x hx y hy hxy => by rw [← hUeq x hx, ← hUeq y hy]; exact hU₀a hx hy hxy
  · exact fun x hx y hy hxy => by rw [← hWeq x hx, ← hWeq y hy]; exact hW₀a hx hy hxy
  · intro x hx
    have hs : src G₁ β U₀ W₀ x = G₁ (U x) (W x) := by
      rw [hsrc, src, min_eq_left hx]
    rw [hdU', (hd2U x).deriv, ← hs]
    field_simp
    ring
  · intro x hx
    have hs : src G₂ β U₀ W₀ x = G₂ (U x) (W x) := by
      rw [hsrc, src, min_eq_left hx]
    rw [hdW', (hd2W x).deriv, ← hs]
    field_simp
    ring
  · exact fun x hx => hdU' ▸ abs_halfLineSolDeriv_le hd₁ hK hb₁ p₁ hx
  · exact fun x hx => hdW' ▸ abs_halfLineSolDeriv_le hd₂ hK hb₂ p₂ hx

end System

end ReactionDiffusionLib.Competition.Internal.Wave

end
