/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.GreenKernelSecondOrder
public import ReactionDiffusionLib.Foundations.LinearODETools.MinPrinWithKinks
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Monotone iteration between an upper and a lower solution

For the travelling-wave system `D₁ U'' + c U' + F₁(U, W) = 0`, `D₂ W'' + c W' + F₂(U, W) = 0`,
with `σ_i u + F_i` nondecreasing in both arguments on a box, an upper solution `(Ū, W̄)` and a
lower solution `(U̲, W̲)` with finitely many kinks (pointing down for the upper, up for the lower),
ordered and box-valued, with `Ū`, `W̄` nonincreasing, there is a `C²` solution between them that
is nonincreasing (`monotone_iteration`).

The proof is the iteration `Φ_{n+1} = T(σΦ_n + F(Φ_n))` with the Green operator `T` of
`GreenKernelSecondOrder`; `T Φ̄ ≤ Φ̄` and `T Φ̲ ≥ Φ̲` come from the minimum principle of
`MinPrinWithKinks` (`greenOp_le_of_super`, `le_greenOp_of_sub`).
-/

public section

namespace ReactionDiffusionLib.ODE

open Set Filter Topology MeasureTheory

/-- `g` is an upper solution of `D g'' + c g' + G = 0` with finitely many downward kinks: it is
continuous, has a right-continuous right derivative, is `C²` off a finite set `S`, its left
derivative at a kink is `≥` the right one, and `D g'' + c g' + G ≤ 0` off `S`. -/
@[expose] def IsKinkSuper (D c : ℝ) (G g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∃ S : Set ℝ, S.Finite ∧ ∃ g' g'' : ℝ → ℝ,
    (∀ x, HasDerivWithinAt g (g' x) (Ici x) x) ∧ (∀ x, ContinuousWithinAt g' (Ici x) x) ∧
    (∀ x ∉ S, HasDerivAt g (g' x) x ∧ HasDerivAt g' (g'' x) x) ∧
    (∀ x ∈ S, ∃ gL, HasDerivWithinAt g gL (Iic x) x ∧ g' x ≤ gL) ∧
    ∀ x ∉ S, D * g'' x + c * g' x + G x ≤ 0

/-- `g` is a lower solution with finitely many upward kinks (all inequalities reversed). -/
@[expose] def IsKinkSub (D c : ℝ) (G g : ℝ → ℝ) : Prop :=
  Continuous g ∧ ∃ S : Set ℝ, S.Finite ∧ ∃ g' g'' : ℝ → ℝ,
    (∀ x, HasDerivWithinAt g (g' x) (Ici x) x) ∧ (∀ x, ContinuousWithinAt g' (Ici x) x) ∧
    (∀ x ∉ S, HasDerivAt g (g' x) x ∧ HasDerivAt g' (g'' x) x) ∧
    (∀ x ∈ S, ∃ gL, HasDerivWithinAt g gL (Iic x) x ∧ gL ≤ g' x) ∧
    ∀ x ∉ S, 0 ≤ D * g'' x + c * g' x + G x

section Comparison

variable {D c σ ρm ρp : ℝ}

/-- **`T Φ̄ ≤ Φ̄`** for one component. -/
theorem greenOp_le_of_super (hD : 0 < D) (hσ : 0 < σ) (hm : ρm < 0) (hp : 0 < ρp)
    (hrm : D * ρm ^ 2 + c * ρm - σ = 0) (hrp : D * ρp ^ 2 + c * ρp - σ = 0)
    {g G : ℝ → ℝ} {Bg Bh : ℝ} (hs : IsKinkSuper D c G g) (hGc : Continuous G)
    (hgB : ∀ x, |g x| ≤ Bg) (hhB : ∀ x, |σ * g x + G x| ≤ Bh) (ξ : ℝ) :
    greenOp D ρm ρp (fun s => σ * g s + G s) ξ ≤ g ξ := by
  obtain ⟨hgc, S, hS, g', g'', hR, hRc, hsm, hk, hL⟩ := hs
  have hhc : Continuous fun s => σ * g s + G s := (continuous_const.mul hgc).add hGc
  obtain ⟨hT1, hT2, hTode⟩ := greenOp_ode hD.ne' hm hp hrm hrp hhc hhB
  have hTb := abs_greenOp_le (D := D) hD hm hp hhB
  have hTc := continuous_greenOp (D := D) hm hp hhc.measurable hhB
  set T := greenOp D ρm ρp fun s => σ * g s + G s
  set T1 := greenOpDecomp' D ρm ρp fun s => σ * g s + G s
  set T2 := greenOpDecomp'' D ρm ρp fun s => σ * g s + G s
  have := kink_min_principle (y := fun x => g x - T x) (y' := fun x => g' x - T1 x)
    (y'' := fun x => g'' x - T2 x)
    (B := Bg + (D * (ρp - ρm))⁻¹ * (Bh * ∫ t, greenK ρm ρp t)) hS hD hσ (hgc.sub hTc)
    (fun x => by
      have h1 := (abs_le.1 (hgB x)).1
      have h2 := (abs_le.1 (hTb x)).2
      linarith)
    (fun x => (hR x).sub (hT1 x).hasDerivWithinAt)
    (fun x => (hRc x).sub (hT2 x).continuousAt.continuousWithinAt)
    (fun x hx => ⟨(hsm x hx).1.sub (hT1 x), (hsm x hx).2.sub (hT2 x)⟩)
    (fun x hx => by
      obtain ⟨gL, hgL, hle⟩ := hk x hx
      exact ⟨gL - T1 x, hgL.sub (hT1 x).hasDerivWithinAt, by linarith⟩)
    (fun x hx => by
      have h1 := hL x hx
      have h2 := hTode x
      linarith)
    ξ
  linarith

/-- **`T Φ̲ ≥ Φ̲`** for one component. -/
theorem le_greenOp_of_sub (hD : 0 < D) (hσ : 0 < σ) (hm : ρm < 0) (hp : 0 < ρp)
    (hrm : D * ρm ^ 2 + c * ρm - σ = 0) (hrp : D * ρp ^ 2 + c * ρp - σ = 0)
    {g G : ℝ → ℝ} {Bg Bh : ℝ} (hs : IsKinkSub D c G g) (hGc : Continuous G)
    (hgB : ∀ x, |g x| ≤ Bg) (hhB : ∀ x, |σ * g x + G x| ≤ Bh) (ξ : ℝ) :
    g ξ ≤ greenOp D ρm ρp (fun s => σ * g s + G s) ξ := by
  obtain ⟨hgc, S, hS, g', g'', hR, hRc, hsm, hk, hL⟩ := hs
  have hhc : Continuous fun s => σ * g s + G s := (continuous_const.mul hgc).add hGc
  obtain ⟨hT1, hT2, hTode⟩ := greenOp_ode hD.ne' hm hp hrm hrp hhc hhB
  have hTb := abs_greenOp_le (D := D) hD hm hp hhB
  have hTc := continuous_greenOp (D := D) hm hp hhc.measurable hhB
  set T := greenOp D ρm ρp fun s => σ * g s + G s
  set T1 := greenOpDecomp' D ρm ρp fun s => σ * g s + G s
  set T2 := greenOpDecomp'' D ρm ρp fun s => σ * g s + G s
  have := kink_min_principle (y := fun x => T x - g x) (y' := fun x => T1 x - g' x)
    (y'' := fun x => T2 x - g'' x)
    (B := Bg + (D * (ρp - ρm))⁻¹ * (Bh * ∫ t, greenK ρm ρp t)) hS hD hσ (hTc.sub hgc)
    (fun x => by
      have h1 := (abs_le.1 (hgB x)).2
      have h2 := (abs_le.1 (hTb x)).1
      linarith)
    (fun x => (hT1 x).hasDerivWithinAt.sub (hR x))
    (fun x => (hT2 x).continuousAt.continuousWithinAt.sub (hRc x))
    (fun x hx => ⟨(hT1 x).sub (hsm x hx).1, (hT2 x).sub (hsm x hx).2⟩)
    (fun x hx => by
      obtain ⟨gL, hgL, hle⟩ := hk x hx
      exact ⟨T1 x - gL, (hT1 x).hasDerivWithinAt.sub hgL, by linarith⟩)
    (fun x hx => by
      have h1 := hL x hx
      have h2 := hTode x
      linarith)
    ξ
  linarith

end Comparison

/-- One step of the iteration: `Φ ↦ (T₁(σ₁U + F₁(U,W)), T₂(σ₂W + F₂(U,W)))`. -/
noncomputable def monotoneIterationStep (D₁ D₂ σ₁ σ₂ ρ1m ρ1p ρ2m ρ2p : ℝ) (F₁ F₂ : ℝ → ℝ → ℝ)
    (Φ : (ℝ → ℝ) × (ℝ → ℝ)) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (greenOp D₁ ρ1m ρ1p (fun s => σ₁ * Φ.1 s + F₁ (Φ.1 s) (Φ.2 s)),
    greenOp D₂ ρ2m ρ2p (fun s => σ₂ * Φ.2 s + F₂ (Φ.1 s) (Φ.2 s)))

/-- **Monotone iteration.** -/
theorem monotone_iteration {D₁ D₂ c σ₁ σ₂ ρ1m ρ1p ρ2m ρ2p : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (h1m : ρ1m < 0) (h1p : 0 < ρ1p) (h2m : ρ2m < 0)
    (h2p : 0 < ρ2p) (hr1m : D₁ * ρ1m ^ 2 + c * ρ1m - σ₁ = 0)
    (hr1p : D₁ * ρ1p ^ 2 + c * ρ1p - σ₁ = 0) (hr2m : D₂ * ρ2m ^ 2 + c * ρ2m - σ₂ = 0)
    (hr2p : D₂ * ρ2p ^ 2 + c * ρ2p - σ₂ = 0)
    {F₁ F₂ : ℝ → ℝ → ℝ} (hF₁ : Continuous (Function.uncurry F₁))
    (hF₂ : Continuous (Function.uncurry F₂)) {lo₁ hi₁ lo₂ hi₂ : ℝ}
    (hH₁ : ∀ u u' w w', lo₁ ≤ u → u ≤ u' → u' ≤ hi₁ → lo₂ ≤ w → w ≤ w' → w' ≤ hi₂ →
      σ₁ * u + F₁ u w ≤ σ₁ * u' + F₁ u' w')
    (hH₂ : ∀ u u' w w', lo₁ ≤ u → u ≤ u' → u' ≤ hi₁ → lo₂ ≤ w → w ≤ w' → w' ≤ hi₂ →
      σ₂ * w + F₂ u w ≤ σ₂ * w' + F₂ u' w')
    {Ub Wb Ul Wl : ℝ → ℝ}
    (hUb : IsKinkSuper D₁ c (fun x => F₁ (Ub x) (Wb x)) Ub)
    (hWb : IsKinkSuper D₂ c (fun x => F₂ (Ub x) (Wb x)) Wb)
    (hUl : IsKinkSub D₁ c (fun x => F₁ (Ul x) (Wl x)) Ul)
    (hWl : IsKinkSub D₂ c (fun x => F₂ (Ul x) (Wl x)) Wl)
    (hord : ∀ x, Ul x ≤ Ub x ∧ Wl x ≤ Wb x)
    (hbox : ∀ x, lo₁ ≤ Ul x ∧ Ub x ≤ hi₁ ∧ lo₂ ≤ Wl x ∧ Wb x ≤ hi₂)
    (hantiU : Antitone Ub) (hantiW : Antitone Wb) :
    ∃ U W U' U'' W' W'' : ℝ → ℝ, Antitone U ∧ Antitone W ∧
      (∀ x, Ul x ≤ U x ∧ U x ≤ Ub x ∧ Wl x ≤ W x ∧ W x ≤ Wb x) ∧
      (∀ x, HasDerivAt U (U' x) x) ∧ (∀ x, HasDerivAt U' (U'' x) x) ∧
      (∀ x, HasDerivAt W (W' x) x) ∧ (∀ x, HasDerivAt W' (W'' x) x) ∧
      (∀ x, D₁ * U'' x + c * U' x + F₁ (U x) (W x) = 0) ∧
      (∀ x, D₂ * W'' x + c * W' x + F₂ (U x) (W x) = 0) := by
  -- bounds of `H_i` on the box
  have hK : IsCompact (Icc lo₁ hi₁ ×ˢ Icc lo₂ hi₂) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ =>
    σ₁ * p.1 + F₁ p.1 p.2) (by
      have := hF₁.continuousOn (s := Icc lo₁ hi₁ ×ˢ Icc lo₂ hi₂)
      exact (continuousOn_const.mul continuousOn_fst).add this)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × ℝ =>
    σ₂ * p.2 + F₂ p.1 p.2) (by
      have := hF₂.continuousOn (s := Icc lo₁ hi₁ ×ˢ Icc lo₂ hi₂)
      exact (continuousOn_const.mul continuousOn_snd).add this)
  have hbd₁ : ∀ u w, u ∈ Icc lo₁ hi₁ → w ∈ Icc lo₂ hi₂ → |σ₁ * u + F₁ u w| ≤ B₁ :=
    fun u w hu hw => by simpa [Real.norm_eq_abs] using hB₁ (u, w) ⟨hu, hw⟩
  have hbd₂ : ∀ u w, u ∈ Icc lo₁ hi₁ → w ∈ Icc lo₂ hi₂ → |σ₂ * w + F₂ u w| ≤ B₂ :=
    fun u w hu hw => by simpa [Real.norm_eq_abs] using hB₂ (u, w) ⟨hu, hw⟩
  have hF₁c : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      Continuous fun x => F₁ (f x) (g x) := fun hf hg => hF₁.comp (hf.prodMk hg)
  have hF₂c : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g →
      Continuous fun x => F₂ (f x) (g x) := fun hf hg => hF₂.comp (hf.prodMk hg)
  have hF₁m : ∀ {f g : ℝ → ℝ}, Measurable f → Measurable g →
      Measurable fun x => F₁ (f x) (g x) := fun hf hg => hF₁.measurable.comp (hf.prodMk hg)
  have hF₂m : ∀ {f g : ℝ → ℝ}, Measurable f → Measurable g →
      Measurable fun x => F₂ (f x) (g x) := fun hf hg => hF₂.measurable.comp (hf.prodMk hg)
  -- the box membership of an ordered pair
  have inbox : ∀ {U W : ℝ → ℝ}, (∀ x, Ul x ≤ U x ∧ U x ≤ Ub x ∧ Wl x ≤ W x ∧ W x ≤ Wb x) →
      ∀ x, U x ∈ Icc lo₁ hi₁ ∧ W x ∈ Icc lo₂ hi₂ := fun h x =>
    ⟨⟨(hbox x).1.trans (h x).1, (h x).2.1.trans (hbox x).2.1⟩,
      ⟨(hbox x).2.2.1.trans (h x).2.2.1, (h x).2.2.2.trans (hbox x).2.2.2⟩⟩
  have hbUb : ∀ x, Ul x ≤ Ub x ∧ Ub x ≤ Ub x ∧ Wl x ≤ Wb x ∧ Wb x ≤ Wb x := fun x =>
    ⟨(hord x).1, le_rfl, (hord x).2, le_rfl⟩
  have hbUl : ∀ x, Ul x ≤ Ul x ∧ Ul x ≤ Ub x ∧ Wl x ≤ Wl x ∧ Wl x ≤ Wb x := fun x =>
    ⟨le_rfl, (hord x).1, le_rfl, (hord x).2⟩
  have absb : ∀ a lo hi : ℝ, a ∈ Icc lo hi → |a| ≤ |lo| + |hi| := fun a lo hi ha => by
    rw [abs_le]
    constructor <;> linarith [ha.1, ha.2, abs_nonneg lo, abs_nonneg hi, neg_abs_le lo,
      le_abs_self hi]
  -- comparisons with the upper and lower solutions
  have hcU : ∀ x, greenOp D₁ ρ1m ρ1p (fun s => σ₁ * Ub s + F₁ (Ub s) (Wb s)) x ≤ Ub x :=
    greenOp_le_of_super hD₁ hσ₁ h1m h1p hr1m hr1p hUb (hF₁c hUb.1 hWb.1)
      (fun x => absb _ _ _ (inbox hbUb x).1) (fun x => hbd₁ _ _ (inbox hbUb x).1 (inbox hbUb x).2)
  have hcW : ∀ x, greenOp D₂ ρ2m ρ2p (fun s => σ₂ * Wb s + F₂ (Ub s) (Wb s)) x ≤ Wb x :=
    greenOp_le_of_super hD₂ hσ₂ h2m h2p hr2m hr2p hWb (hF₂c hUb.1 hWb.1)
      (fun x => absb _ _ _ (inbox hbUb x).2) (fun x => hbd₂ _ _ (inbox hbUb x).1 (inbox hbUb x).2)
  have hcUl : ∀ x, Ul x ≤ greenOp D₁ ρ1m ρ1p (fun s => σ₁ * Ul s + F₁ (Ul s) (Wl s)) x :=
    le_greenOp_of_sub hD₁ hσ₁ h1m h1p hr1m hr1p hUl (hF₁c hUl.1 hWl.1)
      (fun x => absb _ _ _ (inbox hbUl x).1) (fun x => hbd₁ _ _ (inbox hbUl x).1 (inbox hbUl x).2)
  have hcWl : ∀ x, Wl x ≤ greenOp D₂ ρ2m ρ2p (fun s => σ₂ * Wl s + F₂ (Ul s) (Wl s)) x :=
    le_greenOp_of_sub hD₂ hσ₂ h2m h2p hr2m hr2p hWl (hF₂c hUl.1 hWl.1)
      (fun x => absb _ _ _ (inbox hbUl x).2) (fun x => hbd₂ _ _ (inbox hbUl x).1 (inbox hbUl x).2)
  -- monotonicity of one step in its argument
  set step := monotoneIterationStep D₁ D₂ σ₁ σ₂ ρ1m ρ1p ρ2m ρ2p F₁ F₂ with hstep
  have stepMono : ∀ {U W U₂ W₂ : ℝ → ℝ}, Measurable U → Measurable W → Measurable U₂ →
      Measurable W₂ → (∀ x, Ul x ≤ U x ∧ U x ≤ Ub x ∧ Wl x ≤ W x ∧ W x ≤ Wb x) →
      (∀ x, Ul x ≤ U₂ x ∧ U₂ x ≤ Ub x ∧ Wl x ≤ W₂ x ∧ W₂ x ≤ Wb x) →
      (∀ x, U x ≤ U₂ x ∧ W x ≤ W₂ x) →
      ∀ x, (step (U, W)).1 x ≤ (step (U₂, W₂)).1 x ∧ (step (U, W)).2 x ≤ (step (U₂, W₂)).2 x := by
    intro U W U₂ W₂ hU hW hU₂ hW₂ hb hb₂ hle x
    have ib := inbox hb
    have ib₂ := inbox hb₂
    constructor
    · exact greenOp_mono hD₁ h1m h1p ((measurable_const.mul hU).add (hF₁m hU hW))
        ((measurable_const.mul hU₂).add (hF₁m hU₂ hW₂)) (fun s => hbd₁ _ _ (ib s).1 (ib s).2)
        (fun s => hbd₁ _ _ (ib₂ s).1 (ib₂ s).2)
        (fun s => hH₁ _ _ _ _ (ib s).1.1 (hle s).1 (ib₂ s).1.2 (ib s).2.1 (hle s).2 (ib₂ s).2.2)
        x
    · exact greenOp_mono hD₂ h2m h2p ((measurable_const.mul hW).add (hF₂m hU hW))
        ((measurable_const.mul hW₂).add (hF₂m hU₂ hW₂)) (fun s => hbd₂ _ _ (ib s).1 (ib s).2)
        (fun s => hbd₂ _ _ (ib₂ s).1 (ib₂ s).2)
        (fun s => hH₂ _ _ _ _ (ib s).1.1 (hle s).1 (ib₂ s).1.2 (ib s).2.1 (hle s).2 (ib₂ s).2.2)
        x
  -- the iteration and its invariant
  set seq : ℕ → (ℝ → ℝ) × (ℝ → ℝ) := fun n => step^[n] (Ub, Wb) with hseq
  have hsucc : ∀ n, seq (n + 1) = step (seq n) := fun n => by
    simp only [hseq]; rw [Function.iterate_succ_apply']
  have inv : ∀ n, Measurable (seq n).1 ∧ Measurable (seq n).2 ∧
      (∀ x, Ul x ≤ (seq n).1 x ∧ (seq n).1 x ≤ Ub x ∧ Wl x ≤ (seq n).2 x ∧
        (seq n).2 x ≤ Wb x) ∧ Antitone (seq n).1 ∧ Antitone (seq n).2 ∧
      ∀ x, (seq (n + 1)).1 x ≤ (seq n).1 x ∧ (seq (n + 1)).2 x ≤ (seq n).2 x := by
    -- facts about `step Φ` for an admissible `Φ`
    have good : ∀ {U W : ℝ → ℝ}, Measurable U → Measurable W →
        (∀ x, Ul x ≤ U x ∧ U x ≤ Ub x ∧ Wl x ≤ W x ∧ W x ≤ Wb x) → Antitone U → Antitone W →
        Measurable (step (U, W)).1 ∧ Measurable (step (U, W)).2 ∧
        (∀ x, Ul x ≤ (step (U, W)).1 x ∧ (step (U, W)).1 x ≤ Ub x ∧
          Wl x ≤ (step (U, W)).2 x ∧ (step (U, W)).2 x ≤ Wb x) ∧
        Antitone (step (U, W)).1 ∧ Antitone (step (U, W)).2 := by
      intro U W hU hW hb haU haW
      have ib := inbox hb
      have hm1 : Measurable fun s => σ₁ * U s + F₁ (U s) (W s) :=
        (measurable_const.mul hU).add (hF₁m hU hW)
      have hm2 : Measurable fun s => σ₂ * W s + F₂ (U s) (W s) :=
        (measurable_const.mul hW).add (hF₂m hU hW)
      have hup := stepMono hU hW hUb.1.measurable hWb.1.measurable hb hbUb
        (fun x => ⟨(hb x).2.1, (hb x).2.2.2⟩)
      have hlo := stepMono hUl.1.measurable hWl.1.measurable hU hW hbUl hb
        (fun x => ⟨(hb x).1, (hb x).2.2.1⟩)
      refine ⟨(continuous_greenOp h1m h1p hm1 fun s => hbd₁ _ _ (ib s).1 (ib s).2).measurable,
        (continuous_greenOp h2m h2p hm2 fun s => hbd₂ _ _ (ib s).1 (ib s).2).measurable,
        fun x => ⟨(hcUl x).trans (hlo x).1, (hup x).1.trans (hcU x),
          (hcWl x).trans (hlo x).2, (hup x).2.trans (hcW x)⟩, ?_, ?_⟩
      · exact greenOp_antitone hD₁ h1m h1p hm1 (fun s => hbd₁ _ _ (ib s).1 (ib s).2)
          (fun s t hst => hH₁ _ _ _ _ (ib t).1.1 (haU hst) (ib s).1.2 (ib t).2.1 (haW hst)
            (ib s).2.2)
      · exact greenOp_antitone hD₂ h2m h2p hm2 (fun s => hbd₂ _ _ (ib s).1 (ib s).2)
          (fun s t hst => hH₂ _ _ _ _ (ib t).1.1 (haU hst) (ib s).1.2 (ib t).2.1 (haW hst)
            (ib s).2.2)
    intro n
    induction n with
    | zero =>
      have g0 := good hUb.1.measurable hWb.1.measurable hbUb hantiU hantiW
      refine ⟨hUb.1.measurable, hWb.1.measurable, hbUb, hantiU, hantiW, fun x => ?_⟩
      rw [hsucc]
      exact ⟨(g0.2.2.1 x).2.1, (g0.2.2.1 x).2.2.2⟩
    | succ n ih =>
      obtain ⟨hm1, hm2, hb, ha1, ha2, hdec⟩ := ih
      have g1 := good hm1 hm2 hb ha1 ha2
      rw [← hsucc] at g1
      obtain ⟨hm1', hm2', hb', ha1', ha2'⟩ := g1
      refine ⟨hm1', hm2', hb', ha1', ha2', fun x => ?_⟩
      have := stepMono hm1' hm2' hm1 hm2 hb' hb hdec x
      simp only [Prod.mk.eta] at this
      rw [← hsucc, ← hsucc] at this
      exact this
  -- the limit
  set U : ℝ → ℝ := fun x => ⨅ n, (seq n).1 x with hU
  set W : ℝ → ℝ := fun x => ⨅ n, (seq n).2 x with hW
  have hbdd1 : ∀ x, BddBelow (range fun n => (seq n).1 x) := fun x =>
    ⟨Ul x, by rintro _ ⟨n, rfl⟩; exact ((inv n).2.2.1 x).1⟩
  have hbdd2 : ∀ x, BddBelow (range fun n => (seq n).2 x) := fun x =>
    ⟨Wl x, by rintro _ ⟨n, rfl⟩; exact ((inv n).2.2.1 x).2.2.1⟩
  have hanti1 : ∀ x, Antitone fun n => (seq n).1 x := fun x =>
    antitone_nat_of_succ_le fun n => ((inv n).2.2.2.2.2 x).1
  have hanti2 : ∀ x, Antitone fun n => (seq n).2 x := fun x =>
    antitone_nat_of_succ_le fun n => ((inv n).2.2.2.2.2 x).2
  have hlim1 : ∀ x, Tendsto (fun n => (seq n).1 x) atTop (𝓝 (U x)) := fun x =>
    tendsto_atTop_ciInf (hanti1 x) (hbdd1 x)
  have hlim2 : ∀ x, Tendsto (fun n => (seq n).2 x) atTop (𝓝 (W x)) := fun x =>
    tendsto_atTop_ciInf (hanti2 x) (hbdd2 x)
  have hbU : ∀ x, Ul x ≤ U x ∧ U x ≤ Ub x ∧ Wl x ≤ W x ∧ W x ≤ Wb x := by
    intro x
    refine ⟨le_ciInf fun n => ((inv n).2.2.1 x).1, ?_, le_ciInf fun n => ((inv n).2.2.1 x).2.2.1,
      ?_⟩
    · have := ciInf_le (hbdd1 x) 0
      simpa [hseq] using this
    · have := ciInf_le (hbdd2 x) 0
      simpa [hseq] using this
  have hmU : Measurable U := Measurable.iInf fun n => (inv n).1
  have hmW : Measurable W := Measurable.iInf fun n => (inv n).2.1
  have haU : Antitone U := fun x y hxy =>
    ciInf_mono (hbdd1 y) fun n => (inv n).2.2.2.1 hxy
  have haW : Antitone W := fun x y hxy =>
    ciInf_mono (hbdd2 y) fun n => (inv n).2.2.2.2.1 hxy
  have ibU := inbox hbU
  -- the limit is a fixed point
  have hfix : ∀ x, U x = (step (U, W)).1 x ∧ W x = (step (U, W)).2 x := by
    intro x
    have hn1 : Tendsto (fun n => (seq (n + 1)).1 x) atTop (𝓝 (U x)) :=
      (hlim1 x).comp (tendsto_add_atTop_nat 1)
    have hn2 : Tendsto (fun n => (seq (n + 1)).2 x) atTop (𝓝 (W x)) :=
      (hlim2 x).comp (tendsto_add_atTop_nat 1)
    have hF1lim : ∀ s, Tendsto (fun n => σ₁ * (seq n).1 s + F₁ ((seq n).1 s) ((seq n).2 s))
        atTop (𝓝 (σ₁ * U s + F₁ (U s) (W s))) := fun s =>
      ((hlim1 s).const_mul σ₁).add
        ((hF₁.tendsto (U s, W s)).comp ((hlim1 s).prodMk_nhds (hlim2 s)))
    have hF2lim : ∀ s, Tendsto (fun n => σ₂ * (seq n).2 s + F₂ ((seq n).1 s) ((seq n).2 s))
        atTop (𝓝 (σ₂ * W s + F₂ (U s) (W s))) := fun s =>
      ((hlim2 s).const_mul σ₂).add
        ((hF₂.tendsto (U s, W s)).comp ((hlim1 s).prodMk_nhds (hlim2 s)))
    have t1 := tendsto_greenOp (D := D₁) h1m h1p
      (fun n => (measurable_const.mul (inv n).1).add (hF₁m (inv n).1 (inv n).2.1))
      (fun n s => hbd₁ _ _ (inbox (inv n).2.2.1 s).1 (inbox (inv n).2.2.1 s).2) hF1lim x
    have t2 := tendsto_greenOp (D := D₂) h2m h2p
      (fun n => (measurable_const.mul (inv n).2.1).add (hF₂m (inv n).1 (inv n).2.1))
      (fun n s => hbd₂ _ _ (inbox (inv n).2.2.1 s).1 (inbox (inv n).2.2.1 s).2) hF2lim x
    have e1 : ∀ n, (seq (n + 1)).1 x =
        greenOp D₁ ρ1m ρ1p (fun s => σ₁ * (seq n).1 s + F₁ ((seq n).1 s) ((seq n).2 s)) x :=
      fun n => by rw [hsucc]; rfl
    have e2 : ∀ n, (seq (n + 1)).2 x =
        greenOp D₂ ρ2m ρ2p (fun s => σ₂ * (seq n).2 s + F₂ ((seq n).1 s) ((seq n).2 s)) x :=
      fun n => by rw [hsucc]; rfl
    simp only [e1] at hn1
    simp only [e2] at hn2
    exact ⟨tendsto_nhds_unique hn1 t1, tendsto_nhds_unique hn2 t2⟩
  -- regularity and the equations
  have hm1 : Measurable fun s => σ₁ * U s + F₁ (U s) (W s) :=
    (measurable_const.mul hmU).add (hF₁m hmU hmW)
  have hm2 : Measurable fun s => σ₂ * W s + F₂ (U s) (W s) :=
    (measurable_const.mul hmW).add (hF₂m hmU hmW)
  have hUeq : U = greenOp D₁ ρ1m ρ1p (fun s => σ₁ * U s + F₁ (U s) (W s)) :=
    funext fun x => (hfix x).1
  have hWeq : W = greenOp D₂ ρ2m ρ2p (fun s => σ₂ * W s + F₂ (U s) (W s)) :=
    funext fun x => (hfix x).2
  have hUc : Continuous U := by
    rw [hUeq]; exact continuous_greenOp h1m h1p hm1 fun s => hbd₁ _ _ (ibU s).1 (ibU s).2
  have hWc : Continuous W := by
    rw [hWeq]; exact continuous_greenOp h2m h2p hm2 fun s => hbd₂ _ _ (ibU s).1 (ibU s).2
  have hc1 : Continuous fun s => σ₁ * U s + F₁ (U s) (W s) :=
    (continuous_const.mul hUc).add (hF₁c hUc hWc)
  have hc2 : Continuous fun s => σ₂ * W s + F₂ (U s) (W s) :=
    (continuous_const.mul hWc).add (hF₂c hUc hWc)
  obtain ⟨d1, d1', ode1⟩ := greenOp_ode hD₁.ne' h1m h1p hr1m hr1p hc1
    (fun s => hbd₁ _ _ (ibU s).1 (ibU s).2)
  obtain ⟨d2, d2', ode2⟩ := greenOp_ode hD₂.ne' h2m h2p hr2m hr2p hc2
    (fun s => hbd₂ _ _ (ibU s).1 (ibU s).2)
  refine ⟨U, W, greenOpDecomp' D₁ ρ1m ρ1p (fun s => σ₁ * U s + F₁ (U s) (W s)),
    greenOpDecomp'' D₁ ρ1m ρ1p (fun s => σ₁ * U s + F₁ (U s) (W s)),
    greenOpDecomp' D₂ ρ2m ρ2p (fun s => σ₂ * W s + F₂ (U s) (W s)),
    greenOpDecomp'' D₂ ρ2m ρ2p (fun s => σ₂ * W s + F₂ (U s) (W s)), haU, haW, hbU,
    fun x => by have := d1 x; rwa [← hUeq] at this, d1',
    fun x => by have := d2 x; rwa [← hWeq] at this, d2', fun x => ?_, fun x => ?_⟩
  · have := ode1 x
    rw [← hUeq] at this
    linarith
  · have := ode2 x
    rw [← hWeq] at this
    linarith

end ReactionDiffusionLib.ODE

end
