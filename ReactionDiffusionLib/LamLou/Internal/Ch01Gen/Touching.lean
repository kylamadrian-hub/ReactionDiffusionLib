/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenStrictSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalStrictSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution

/-!
# Touching functions: generic predicates and closure properties

The generalized (touching) inequalities of Lam–Lou, Definition 1.1.1(3)–(6), all have the shape
"for every `X₀ ∈ Γ` there are an open `V ∋ X₀` and `θ ∈ C^{2,1}(V)` with `θ ≤ u` on `V ∩ R`,
`θ(X₀) = u(X₀)` and a condition `Q X₀ θ`". This file names that shape (`IsTouchedBelow`,
`IsTouchedAbove`), identifies the predicates of the statements with it (`Iff.rfl`), and proves:

* `IsTouchedBelow.mono`: restriction of `Γ`, `R` and weakening of `Q` (in particular restriction
  of generalized sub/supersolutions to subdomains and subintervals,
  `IsParabolicGenSubsolution.mono`);
* `isTouchedAbove_iff_neg`, `isParabolicGenSupersolution_iff_neg`,
  `isParabolicGenBoundarySupersolution_iff_neg`: supersolutions are negatives of subsolutions;
* classical ⇒ generalized: `IsParabolicClassicalSubsolution.genSubsolution` etc., and
  `genBoundarySubsolution_of_classical` (for open `Ω`);
* `isParabolicGenSubsolution_add_c_iff`: moving a zeroth-order term between `c` and `f`;
* `IsParabolicGenSubsolution.time_mul`: multiplication by a positive `C¹` weight `g(t)`;
* `IsParabolicGenSubsolution.add_C21`: adding a `C^{2,1}` function.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Gen

open Filter Set Topology

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `u` is touched from below at every point of `Γ`, relative to the comparison set `R`, by a
`C^{2,1}` function satisfying `Q`. -/
@[expose] def IsTouchedBelow (Γ R : Set (E × ℝ)) (Q : E × ℝ → (E × ℝ → ℝ) → Prop)
    (u : E × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ Γ, ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
    (∀ X ∈ V ∩ R, θ X ≤ u X) ∧ θ X₀ = u X₀ ∧ Q X₀ θ

/-- `u` is touched from above at every point of `Γ`, relative to `R`, by a `C^{2,1}` function
satisfying `Q`. -/
@[expose] def IsTouchedAbove (Γ R : Set (E × ℝ)) (Q : E × ℝ → (E × ℝ → ℝ) → Prop)
    (u : E × ℝ → ℝ) : Prop :=
  ∀ X₀ ∈ Γ, ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
    (∀ X ∈ V ∩ R, u X ≤ θ X) ∧ θ X₀ = u X₀ ∧ Q X₀ θ

variable {S Γ R : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c : E × ℝ → ℝ} {f : E × ℝ → ℝ → E → ℝ} {p : E × ℝ → E} {p0 g : E × ℝ → ℝ}
  {u : E × ℝ → ℝ}

theorem isParabolicGenSubsolution_iff :
    IsParabolicGenSubsolution S a b c f u ↔ IsTouchedBelow S S
      (fun X₀ θ => parabolicOp a b c θ X₀ ≤ f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1))
      u := Iff.rfl

theorem isParabolicGenSupersolution_iff :
    IsParabolicGenSupersolution S a b c f u ↔ IsTouchedAbove S S
      (fun X₀ θ => f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1) ≤ parabolicOp a b c θ X₀)
      u := Iff.rfl

theorem isParabolicGenStrictSubsolution_iff :
    IsParabolicGenStrictSubsolution S a b c f u ↔ IsTouchedBelow S S
      (fun X₀ θ => parabolicOp a b c θ X₀ < f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1))
      u := Iff.rfl

theorem isParabolicGenStrictSupersolution_iff :
    IsParabolicGenStrictSupersolution S a b c f u ↔ IsTouchedAbove S S
      (fun X₀ θ => f X₀ (θ X₀) (gradient (fun y => θ (y, X₀.2)) X₀.1) < parabolicOp a b c θ X₀)
      u := Iff.rfl

theorem isParabolicGenBoundarySubsolution_iff :
    IsParabolicGenBoundarySubsolution Γ R p p0 g u ↔ IsTouchedBelow Γ R
      (fun X₀ θ => fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 (p X₀) + p0 X₀ * θ X₀ ≤ g X₀) u :=
  Iff.rfl

theorem isParabolicGenBoundarySupersolution_iff :
    IsParabolicGenBoundarySupersolution Γ R p p0 g u ↔ IsTouchedAbove Γ R
      (fun X₀ θ => g X₀ ≤ fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 (p X₀) + p0 X₀ * θ X₀) u :=
  Iff.rfl

/-- Restriction of `Γ` and `R`, weakening of the condition. -/
theorem IsTouchedBelow.mono {Γ' R' : Set (E × ℝ)} {Q Q' : E × ℝ → (E × ℝ → ℝ) → Prop}
    (h : IsTouchedBelow Γ R Q u) (hΓ : Γ' ⊆ Γ) (hR : R' ⊆ R)
    (hQ : ∀ X₀ ∈ Γ', ∀ θ, Q X₀ θ → Q' X₀ θ) : IsTouchedBelow Γ' R' Q' u := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQX⟩ := h X₀ (hΓ hX₀)
  exact ⟨V, hX₀V, θ, hθ, fun X hX => hle X ⟨hX.1, hR hX.2⟩, heq, hQ X₀ hX₀ θ hQX⟩

/-- Restriction of `Γ` and `R`, weakening of the condition. -/
theorem IsTouchedAbove.mono {Γ' R' : Set (E × ℝ)} {Q Q' : E × ℝ → (E × ℝ → ℝ) → Prop}
    (h : IsTouchedAbove Γ R Q u) (hΓ : Γ' ⊆ Γ) (hR : R' ⊆ R)
    (hQ : ∀ X₀ ∈ Γ', ∀ θ, Q X₀ θ → Q' X₀ θ) : IsTouchedAbove Γ' R' Q' u := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQX⟩ := h X₀ (hΓ hX₀)
  exact ⟨V, hX₀V, θ, hθ, fun X hX => hle X ⟨hX.1, hR hX.2⟩, heq, hQ X₀ hX₀ θ hQX⟩

/-- **Restriction to a subset** (subdomain, subinterval) of a generalized subsolution. -/
theorem IsParabolicGenSubsolution.mono {S' : Set (E × ℝ)}
    (h : IsParabolicGenSubsolution S a b c f u) (hS : S' ⊆ S) :
    IsParabolicGenSubsolution S' a b c f u :=
  IsTouchedBelow.mono h hS hS fun _ _ _ h => h

/-- **Restriction to a subset** (subdomain, subinterval) of a generalized supersolution. -/
theorem IsParabolicGenSupersolution.mono {S' : Set (E × ℝ)}
    (h : IsParabolicGenSupersolution S a b c f u) (hS : S' ⊆ S) :
    IsParabolicGenSupersolution S' a b c f u :=
  IsTouchedAbove.mono h hS hS fun _ _ _ h => h

/-- A strict generalized subsolution is a generalized subsolution. -/
theorem IsParabolicGenStrictSubsolution.genSubsolution
    (h : IsParabolicGenStrictSubsolution S a b c f u) : IsParabolicGenSubsolution S a b c f u :=
  IsTouchedBelow.mono h subset_rfl subset_rfl fun _ _ _ h => h.le

/-- A strict generalized supersolution is a generalized supersolution. -/
theorem IsParabolicGenStrictSupersolution.genSupersolution
    (h : IsParabolicGenStrictSupersolution S a b c f u) :
    IsParabolicGenSupersolution S a b c f u :=
  IsTouchedAbove.mono h subset_rfl subset_rfl fun _ _ _ h => h.le

/-- **Negation.** Touching from above is touching of `−u` from below by `−θ`. -/
theorem isTouchedAbove_iff_neg {Q : E × ℝ → (E × ℝ → ℝ) → Prop} :
    IsTouchedAbove Γ R Q u ↔
      IsTouchedBelow Γ R (fun X₀ θ => Q X₀ (fun X => -θ X)) (fun X => -u X) := by
  constructor
  · intro h X₀ hX₀
    obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQ⟩ := h X₀ hX₀
    refine ⟨V, hX₀V, fun X => -θ X, IsC21On.neg hθ, fun X hX => neg_le_neg (hle X hX), ?_, ?_⟩
    · simp only [heq]
    · simpa only [neg_neg] using hQ
  · intro h X₀ hX₀
    obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQ⟩ := h X₀ hX₀
    refine ⟨V, hX₀V, fun X => -θ X, IsC21On.neg hθ, fun X hX => ?_, ?_, hQ⟩
    · have := hle X hX
      linarith
    · simp only [heq, neg_neg]

/-- **Negation of generalized supersolutions.** `u` is a generalized supersolution of
`u_t + L u ≥ f(x, t, u, Du)` iff `−u` is a generalized subsolution of
`v_t + L v ≤ −f(x, t, −v, −Dv)`. -/
theorem isParabolicGenSupersolution_iff_neg :
    IsParabolicGenSupersolution S a b c f u ↔
      IsParabolicGenSubsolution S a b c (fun X s q => -f X (-s) (-q)) (fun X => -u X) := by
  rw [isParabolicGenSupersolution_iff, isTouchedAbove_iff_neg, isParabolicGenSubsolution_iff]
  refine Iff.of_eq ?_
  congr 1
  funext X₀ θ
  dsimp only
  rw [parabolicOp_neg, gradient_slice_neg]
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Negation of generalized boundary supersolutions.** -/
theorem isParabolicGenBoundarySupersolution_iff_neg :
    IsParabolicGenBoundarySupersolution Γ R p p0 g u ↔
      IsParabolicGenBoundarySubsolution Γ R p p0 (fun X => -g X) (fun X => -u X) := by
  rw [isParabolicGenBoundarySupersolution_iff, isTouchedAbove_iff_neg,
    isParabolicGenBoundarySubsolution_iff]
  refine Iff.of_eq ?_
  congr 1
  funext X₀ θ
  dsimp only
  rw [fderiv_slice_neg, neg_apply]
  exact propext ⟨fun h => by linarith, fun h => by linarith⟩

/-- A function equal near each point of `Γ` (on `V ∩ R`) to a `C^{2,1}` function satisfying `Q`
is touched from below. -/
theorem isTouchedBelow_of_eqOn {Q : E × ℝ → (E × ℝ → ℝ) → Prop} (hΓR : Γ ⊆ R)
    (h : ∀ X₀ ∈ Γ, ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
      EqOn θ u (V ∩ R) ∧ Q X₀ θ) : IsTouchedBelow Γ R Q u := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, heq, hQ⟩ := h X₀ hX₀
  exact ⟨V, hX₀V, θ, hθ, fun X hX => (heq hX).le, heq ⟨hX₀V, hΓR hX₀⟩, hQ⟩

/-- Touching from above by equality. -/
theorem isTouchedAbove_of_eqOn {Q : E × ℝ → (E × ℝ → ℝ) → Prop} (hΓR : Γ ⊆ R)
    (h : ∀ X₀ ∈ Γ, ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
      EqOn θ u (V ∩ R) ∧ Q X₀ θ) : IsTouchedAbove Γ R Q u := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, heq, hQ⟩ := h X₀ hX₀
  exact ⟨V, hX₀V, θ, hθ, fun X hX => (heq hX).ge, heq ⟨hX₀V, hΓR hX₀⟩, hQ⟩

/-- **Classical ⇒ generalized** (Remark 1.1.2(2)), subsolutions. -/
theorem IsParabolicClassicalSubsolution.genSubsolution
    (h : IsParabolicClassicalSubsolution S a b c f u) : IsParabolicGenSubsolution S a b c f u :=
  isTouchedBelow_of_eqOn subset_rfl h

/-- **Classical ⇒ generalized**, supersolutions. -/
theorem IsParabolicClassicalSupersolution.genSupersolution
    (h : IsParabolicClassicalSupersolution S a b c f u) :
    IsParabolicGenSupersolution S a b c f u :=
  isTouchedAbove_of_eqOn subset_rfl h

/-- **Classical ⇒ generalized**, strict subsolutions. -/
theorem IsParabolicClassicalStrictSubsolution.genStrictSubsolution
    (h : IsParabolicClassicalStrictSubsolution S a b c f u) :
    IsParabolicGenStrictSubsolution S a b c f u :=
  isTouchedBelow_of_eqOn subset_rfl h

/-- At a boundary point of an **open** `Ω`, the space derivative of a `C^{2,1}` function `θ`
agreeing with `u` on `V ∩ (Ω̄ × [0, T])` is the continuous extension `Du` of the derivative of `u`.
-/
theorem fderiv_slice_eq_of_eqOn {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ} {V : Set (E × ℝ)}
    {θ : E × ℝ → ℝ} (hθ : IsC21On V θ) {X₀ : E × ℝ} (hX₀V : X₀ ∈ V) (hx₀ : X₀.1 ∈ closure Ω)
    (ht₀ : X₀.2 ∈ Icc 0 T) (heq : EqOn θ u (V ∩ (closure Ω ×ˢ Icc 0 T)))
    {Du : E × ℝ → E →L[ℝ] ℝ} (hDu : ContinuousOn Du (closure Ω ×ˢ Icc 0 T))
    (hDuu : ∀ X ∈ Ω ×ˢ Icc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) :
    fderiv ℝ (fun y => θ (y, X₀.2)) X₀.1 = Du X₀ := by
  set W := {y : E | (y, X₀.2) ∈ V}
  have hW : IsOpen W := isOpen_slice (IsC21On.isOpen hθ) X₀.2
  -- agreement on `Ω ∩ W`
  have hagree : ∀ y ∈ Ω ∩ W, fderiv ℝ (fun z => θ (z, X₀.2)) y = Du (y, X₀.2) := by
    intro y hy
    refine ((hDuu (y, X₀.2) ⟨hy.1, ht₀⟩).congr_of_eventuallyEq ?_).fderiv
    filter_upwards [(hΩ.inter hW).mem_nhds hy] with z hz
    exact heq ⟨hz.2, subset_closure hz.1, ht₀⟩
  have hcl : X₀.1 ∈ closure (Ω ∩ W) := by
    rw [inter_comm]
    exact hW.inter_closure ⟨hX₀V, hx₀⟩
  have : (𝓝[Ω ∩ W] X₀.1).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have h1 : Tendsto (fderiv ℝ (fun z => θ (z, X₀.2))) (𝓝[Ω ∩ W] X₀.1)
      (𝓝 (fderiv ℝ (fun z => θ (z, X₀.2)) X₀.1)) :=
    (IsC21On.differentiableAt_fderiv_slice hθ hX₀V).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun y => Du (y, X₀.2)) (𝓝[Ω ∩ W] X₀.1) (𝓝 (Du X₀)) := by
    have h0 : ContinuousWithinAt Du (closure Ω ×ˢ Icc 0 T) (X₀.1, X₀.2) := hDu _ ⟨hx₀, ht₀⟩
    have hc : ContinuousWithinAt (fun y => Du (y, X₀.2)) (closure Ω) X₀.1 :=
      ContinuousWithinAt.comp (f := fun y : E => (y, X₀.2)) h0
        (Continuous.continuousWithinAt (by fun_prop)) fun y hy => ⟨hy, ht₀⟩
    exact (hc.mono (inter_subset_left.trans subset_closure)).tendsto
  exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hagree)) h2

/-- **Classical ⇒ generalized at the boundary**, for **open** `Ω`: if near every point of
`∂Ω × (0, T]` the function `u` agrees on `Ω̄ × [0, T]` with a `C^{2,1}` function, a classical
boundary subsolution `Du·p + p⁰u ≤ g` is a generalized one. -/
theorem genBoundarySubsolution_of_classical {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ}
    (hloc : ∀ X₀ ∈ frontier Ω ×ˢ Ioc 0 T, ∃ V : Set (E × ℝ), X₀ ∈ V ∧
      ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧ EqOn θ u (V ∩ (closure Ω ×ˢ Icc 0 T)))
    (hcl : IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 g u) :
    IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T)
      p p0 g u := by
  obtain ⟨-, Du, hDu, hDuu, hbd⟩ := hcl
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, heq⟩ := hloc X₀ hX₀
  have hx₀ : X₀.1 ∈ closure Ω := frontier_subset_closure hX₀.1
  have ht₀ : X₀.2 ∈ Icc 0 T := Ioc_subset_Icc_self hX₀.2
  have hθu : θ X₀ = u X₀ := heq ⟨hX₀V, hx₀, ht₀⟩
  refine ⟨V, hX₀V, θ, hθ, fun X hX => (heq hX).le, hθu, ?_⟩
  rw [fderiv_slice_eq_of_eqOn hΩ hθ hX₀V hx₀ ht₀ heq hDu hDuu, hθu]
  exact hbd X₀ hX₀

/-- **Moving a zeroth-order term.** Replacing `c` by `c + μ` and `f` by `f − μ s` does not change
the class of generalized subsolutions. -/
theorem isParabolicGenSubsolution_add_c_iff (μ : E × ℝ → ℝ) :
    IsParabolicGenSubsolution S a b (fun X => c X + μ X) (fun X s q => f X s q - μ X * s) u ↔
      IsParabolicGenSubsolution S a b c f u := by
  rw [isParabolicGenSubsolution_iff, isParabolicGenSubsolution_iff]
  refine Iff.of_eq ?_
  congr 1
  funext X₀ θ
  rw [parabolicOp_add_c]
  exact propext (sub_le_sub_iff_right _)

/-- **Time weights.** If `u` is a generalized subsolution and `g > 0` is a `C¹` function of `t`,
then `g(t) u` is a generalized subsolution of the transformed inequality
`w_t + L w ≤ g f(x, t, w/g, Dw/g) + g' w/g` (Lam–Lou use `g = e^{-λ t}`). -/
theorem IsParabolicGenSubsolution.time_mul (h : IsParabolicGenSubsolution S a b c f u)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgpos : ∀ t, 0 < g t) :
    IsParabolicGenSubsolution S a b c
      (fun X s q => g X.2 * f X (s / g X.2) ((g X.2)⁻¹ • q) + deriv g X.2 * (s / g X.2))
      (fun X => g X.2 * u X) := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := h X₀ hX₀
  have hg0 : g X₀.2 ≠ 0 := (hgpos X₀.2).ne'
  refine ⟨V, hX₀V, fun X => g X.2 * θ X, IsC21On.time_mul hθ hg, fun X hX =>
    mul_le_mul_of_nonneg_left (hle X hX) (hgpos X.2).le, by dsimp only; rw [heq], ?_⟩
  dsimp only
  rw [parabolicOp_time_mul hθ hX₀V (hg.differentiable (by norm_num) X₀.2),
    gradient_slice_const_mul, inv_smul_smul₀ hg0, mul_div_cancel_left₀ _ hg0]
  have := mul_le_mul_of_nonneg_left hineq (hgpos X₀.2).le
  linarith

/-- **Adding a `C^{2,1}` function.** If `u` is a generalized subsolution and `ψ ∈ C^{2,1}(W)`,
`S ⊆ W`, then `u + ψ` is a generalized subsolution of
`w_t + L w ≤ f(x, t, w − ψ, Dw − Dψ) + ψ_t + L ψ`. -/
theorem IsParabolicGenSubsolution.add_C21 (h : IsParabolicGenSubsolution S a b c f u)
    {W : Set (E × ℝ)} {ψ : E × ℝ → ℝ} (hψ : IsC21On W ψ) (hSW : S ⊆ W) :
    IsParabolicGenSubsolution S a b c
      (fun X s q => f X (s - ψ X) (q - gradient (fun y => ψ (y, X.2)) X.1) +
        parabolicOp a b c ψ X)
      (fun X => u X + ψ X) := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := h X₀ hX₀
  have hθ' : IsC21On (V ∩ W) θ := IsC21On.inter hθ (IsC21On.isOpen hψ)
  have hψ' : IsC21On (V ∩ W) ψ :=
    IsC21On.mono hψ ((IsC21On.isOpen hθ).inter (IsC21On.isOpen hψ)) inter_subset_right
  have hX₀' : X₀ ∈ V ∩ W := ⟨hX₀V, hSW hX₀⟩
  refine ⟨V ∩ W, hX₀', fun X => θ X + ψ X, IsC21On.add hθ' hψ', fun X hX =>
    add_le_add_left (hle X ⟨hX.1.1, hX.2⟩) _, by dsimp only; rw [heq], ?_⟩
  dsimp only
  rw [parabolicOp_add hθ' hψ' hX₀', gradient_slice_add hθ' hψ' hX₀', add_sub_cancel_right,
    add_sub_cancel_right]
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Gen

end
