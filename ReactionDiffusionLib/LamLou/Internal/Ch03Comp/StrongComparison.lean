/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.Growth
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.Reduction
import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.Comparison

/-!
# The strong comparison principle for competitive systems of two equations (internal)

Lam–Lou, Theorem 3.3.4, second part (p. 70). The book linearizes the differences (3.24) and
applies the scalar strong maximum principle. Lean route:

* the difference of a generalized subsolution and a generalized supersolution is a generalized
  subsolution with the difference of the right-hand sides (`isParabolicGenSubsolution_sub`: the
  difference of the touching functions touches from below);
* by the first part, `w₀ = u₁ − u₂ ≤ 0` and `w₁ = v₂ − v₁ ≤ 0`; the right-hand side of `w₀` is
  `f₁(u₁, v₁) − f₁(u₂, v₂) ≤ c₀ w₀` with the bounded difference quotient
  `c₀ = (f₁(u₁, v₁) − f₁(u₂, v₁)) / (u₁ − u₂)` (monotonicity of `f₁` in `v`), and similarly for
  `w₁`; the interior strong maximum principle with a bounded (not necessarily continuous)
  zeroth-order coefficient (`eq_zero_of_sub_le_mul`) gives: a zero of `w_k` at `(x₀, t₀)` forces
  `w_k ≡ 0` on `Ω × (0, t₀]`;
* if `w₀ ≡ 0` on `Ω × (0, t₀]`, the touching function of `w₀` has a parabolic local maximum, so
  `f₁(u₁, v₁) − f₁(u₁, v₂) ≥ 0`; strict monotonicity of `f₁` in `v` on `[0, ∞)` (from
  `∂_v f₁ < 0` and `u₁, v₂ ≥ 0`) gives `v₁ = v₂`; symmetrically for `w₁`. Both pairs then agree
  on `Ω × [0, t₀]`, contradicting `(u₁, v₁) ≢ (u₂, v₂)` at `t = 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_4_ii`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Comp

open Set Filter Topology Metric ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The difference of a generalized subsolution and a generalized supersolution (right-hand
sides independent of `u` and `∇u`) is a generalized subsolution with the difference of the
right-hand sides. -/
theorem isParabolicGenSubsolution_sub {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {g₁ g₂ u v : E × ℝ → ℝ}
    (hu : IsParabolicGenSubsolution S a b c (fun X _ _ => g₁ X) u)
    (hv : IsParabolicGenSupersolution S a b c (fun X _ _ => g₂ X) v) :
    IsParabolicGenSubsolution S a b c (fun X _ _ => g₁ X - g₂ X) (fun X => u X - v X) := by
  intro X₀ hX₀
  obtain ⟨Vu, hXu, θu, hθu, hleu, hequ, hinu⟩ := hu X₀ hX₀
  obtain ⟨Vv, hXv, θv, hθv, hlev, heqv, hinv⟩ := hv X₀ hX₀
  have hθu' : IsC21On (Vu ∩ Vv) θu := IsC21On.inter hθu (IsC21On.isOpen hθv)
  have hθv' : IsC21On (Vu ∩ Vv) θv := IsC21On.mono hθv
    ((IsC21On.isOpen hθu).inter (IsC21On.isOpen hθv)) inter_subset_right
  have hX' : X₀ ∈ Vu ∩ Vv := ⟨hXu, hXv⟩
  refine ⟨Vu ∩ Vv, hX', fun X => θu X - θv X, IsC21On.sub hθu' hθv',
    fun X hX => sub_le_sub (hleu X ⟨hX.1.1, hX.2⟩) (hlev X ⟨hX.1.2, hX.2⟩),
    by simp only [hequ, heqv], ?_⟩
  rw [Ch01Gen.parabolicOp_sub hθu' hθv' hX']
  simp only at hinu hinv ⊢
  linarith

/-- **Interior strong maximum principle with a bounded zeroth-order coefficient.** If `w ≤ 0` in
`Ω_T` is a generalized subsolution of `w_t + L w ≤ g` (with `c = 0`), `g ≤ c w` in `Ω_T` for a
function `c` bounded on `Ω̄_T`, and `w(X₀) = 0` at `X₀ ∈ Ω_T`, then `w ≡ 0` on `Ω × (0, t₀]`. -/
theorem eq_zero_of_sub_le_mul {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} (hset : IsParabolicSetting Ω T a b (fun _ => 0)) {c w g : E × ℝ → ℝ}
    {Λc : ℝ} (hcb : ∀ X ∈ closure Ω ×ˢ Icc 0 T, |c X| ≤ Λc)
    (hw_cont : ContinuousOn w (closure Ω ×ˢ Icc 0 T)) (hnp : ∀ X ∈ Ω ×ˢ Ioc 0 T, w X ≤ 0)
    (hw : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b (fun _ => 0) (fun X _ _ => g X) w)
    (hg : ∀ X ∈ Ω ×ˢ Ioc 0 T, g X ≤ c X * w X) {X₀ : E × ℝ} (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T)
    (hz : w X₀ = 0) : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, w X = 0 := by
  obtain ⟨hΩsc, hT, ha, hbc, hcc, lam0, hlam0, hell⟩ := hset
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨hΩs, hΩc⟩ := hΩsc
  obtain ⟨hΩo, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩs
  have hKc : IsCompact (closure Ω ×ˢ Icc 0 T) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  obtain ⟨Λ, Λ₁, Λ₂, -, -, hbd⟩ := Ch01Hopf.exists_coeff_bounds hKc ha hbc hcc
  have hsub : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c (fun _ _ _ => 0) w := by
    intro Y hY
    obtain ⟨V, hYV, θ, hθ, hle, heq, hineq⟩ := hw Y hY
    refine ⟨V, hYV, θ, hθ, hle, heq, ?_⟩
    have h := Ch01Gen.parabolicOp_add_c a b (fun _ => 0) c θ Y
    simp only [zero_add] at h
    rw [h, heq]
    have := hg Y hY
    simp only at hineq
    linarith
  have hd : Ch01Hopf.SMPData Ω T a b c w lam0 Λ Λ₁ (max Λc 0) :=
    ⟨hΩo, hlam0, le_max_right _ _, hell,
      fun X hX => ⟨(hbd X hX).1, (hbd X hX).2.1, (hcb X hX).trans (le_max_left _ _)⟩,
      hw_cont, hsub, Ch03Max.nonpos_closure hT hw_cont hnp⟩
  have h := Ch01Hopf.eq_zero_of_eq_zero_interior hd hΩc.isPreconnected hX₀.1 hX₀.2.1 hX₀.2.2
    (by simpa using hz)
  intro X hX
  simpa using h X.1 hX.1 X.2 hX.2

/-- A Lipschitz bound for `z ↦ f(X, z)` on a ball, uniform in `X` in a compact set, from the
continuity of the derivative. -/
theorem exists_lipschitz_bound {K : Set (E × ℝ)} (hK : IsCompact K) {f : E × ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ X ∈ K, Differentiable ℝ (fun z : ℝ × ℝ => f X z.1 z.2))
    (hfC : ContinuousOn
      (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f w.1 z.1 z.2) w.2) (K ×ˢ univ))
    (R : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ X ∈ K, ∀ z z' : ℝ × ℝ, ‖z‖ ≤ R → ‖z'‖ ≤ R →
      |f X z.1 z.2 - f X z'.1 z'.2| ≤ B * ‖z - z'‖ := by
  obtain ⟨B, hB⟩ := (hK.prod (isCompact_closedBall (0 : ℝ × ℝ) R)).exists_bound_of_continuousOn
    (hfC.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max B 0, le_max_right _ _, fun X hX z z' hz hz' => ?_⟩
  have hmem : ∀ y : ℝ × ℝ, ‖y‖ ≤ R → y ∈ closedBall (0 : ℝ × ℝ) R := fun y hy => by
    simpa using hy
  have h := (convex_closedBall (0 : ℝ × ℝ) R).norm_image_sub_le_of_norm_fderiv_le
    (f := fun y : ℝ × ℝ => f X y.1 y.2) (C := max B 0) (fun y _ => (hf X hX).differentiableAt)
    (fun y hy => (hB (X, y) ⟨hX, hy⟩).trans (le_max_left _ _)) (hmem z' hz') (hmem z hz)
  simpa [Real.norm_eq_abs] using h

/-- The difference quotient `(F(s) − F(s')) / (s − s')` (`0` if `s = s'`) times `s − s'`. -/
theorem div_mul_sub_eq {s s' : ℝ} (F : ℝ → ℝ) :
    (F s - F s') / (s - s') * (s - s') = F s - F s' := by
  rcases eq_or_ne s s' with rfl | h
  · simp
  · exact div_mul_cancel₀ _ (sub_ne_zero.2 h)

/-- The bound `|(F(s) − F(s')) / (s − s')| ≤ B` from `|F(s) − F(s')| ≤ B |s − s'|`. -/
theorem abs_div_sub_le {s s' B A : ℝ} (hB : 0 ≤ B) (h : |A| ≤ B * |s - s'|) :
    |A / (s - s')| ≤ B := by
  rcases eq_or_ne s s' with rfl | hs
  · simpa using hB
  · rw [abs_div]
    exact (div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hs))).2 h

/-- Strict antitonicity on `[0, ∞)` from a negative derivative there. -/
theorem strictAntiOn_Ici_of_deriv_neg {F : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hF' : ∀ x, 0 ≤ x → deriv F x < 0) : StrictAntiOn F (Ici 0) :=
  strictAntiOn_of_deriv_neg (convex_Ici 0) hF.continuous.continuousOn fun x hx => by
    rw [interior_Ici] at hx
    exact hF' x (le_of_lt hx)

/-- **Lam–Lou, Theorem 3.3.4, second part** (internal form of `lamlou_thm_3_3_4_ii`). -/
theorem thm_3_3_4_ii {Ω : Set E} {T : ℝ}
    {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : Fin 2 → E × ℝ → E}
    {p0 : Fin 2 → E × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f₁ f₂ : E × ℝ → ℝ → ℝ → ℝ}
    (hf₁ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₁ X z.1 z.2))
    (hf₂ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (fun z : ℝ × ℝ => f₂ X z.1 z.2))
    (hf₁C : ContinuousOn
      (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f₁ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf₂C : ContinuousOn
      (fun w : (E × ℝ) × (ℝ × ℝ) => fderiv ℝ (fun z : ℝ × ℝ => f₂ w.1 z.1 z.2) w.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf₁v : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ s : ℝ, Antitone (fun w => f₁ X s w))
    (hf₂u : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ w : ℝ, Antitone (fun s => f₂ X s w))
    {g₁ g₂ u₁ v₁ u₂ v₂ : E × ℝ → ℝ}
    (hu₁c : ContinuousOn u₁ (closure Ω ×ˢ Icc 0 T))
    (hv₁c : ContinuousOn v₁ (closure Ω ×ˢ Icc 0 T))
    (hu₂c : ContinuousOn u₂ (closure Ω ×ˢ Icc 0 T))
    (hv₂c : ContinuousOn v₂ (closure Ω ×ˢ Icc 0 T))
    (hu₁ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₁ X) (v₁ X)) u₁)
    (hv₁ : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₁ X) (v₁ X)) v₁)
    (hu₁B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) g₁ u₁)
    (hv₁B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) g₂ v₁)
    (hu₂ : IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => f₁ X (u₂ X) (v₂ X)) u₂)
    (hv₂ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => f₂ X (u₂ X) (v₂ X)) v₂)
    (hu₂B : IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 0) (p0 0) g₁ u₂)
    (hv₂B : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p 1) (p0 1) g₂ v₂)
    (h0 : ∀ x ∈ Ω, u₁ (x, 0) ≤ u₂ (x, 0) ∧ v₂ (x, 0) ≤ v₁ (x, 0))
    (hf₁v' : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun w' => f₁ X s w') w < 0)
    (hf₂u' : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ s w : ℝ, 0 ≤ s → 0 ≤ w →
      deriv (fun s' => f₂ X s' w) s < 0)
    (hnn : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u₁ X ∧ 0 ≤ v₂ X)
    (hne : ∃ x ∈ Ω, u₁ (x, 0) ≠ u₂ (x, 0) ∨ v₁ (x, 0) ≠ v₂ (x, 0)) :
    ∀ X ∈ Ω ×ˢ Ioc 0 T, u₁ X < u₂ X ∧ v₂ X < v₁ X := by
  have hord := thm_3_3_4_i hset hf₁ hf₂ hf₁C hf₂C hf₁v hf₂u hu₁c hv₁c hu₂c hv₂c hu₁ hv₁ hu₁B
    hv₁B hu₂ hv₂ hu₂B hv₂B h0
  set Kc := closure Ω ×ˢ Icc 0 T with hKc
  have hΩ : IsOpen Ω := (hset 0).1.1.isOpen
  have hKcc : IsCompact Kc := by
    obtain ⟨⟨hΩsc, -⟩, -⟩ := hset 0
    rw [isSmoothConnectedDomain_def] at hΩsc
    obtain ⟨-, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩsc.1
    exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod
      isCompact_Icc
  have hsub : Ω ×ˢ Ioc 0 T ⊆ Kc := prod_mono subset_closure Ioc_subset_Icc_self
  -- a common bound `R` of the four functions on `Ω̄_T`
  obtain ⟨R₁, hR₁⟩ := hKcc.exists_bound_of_continuousOn hu₁c
  obtain ⟨R₂, hR₂⟩ := hKcc.exists_bound_of_continuousOn hv₁c
  obtain ⟨R₃, hR₃⟩ := hKcc.exists_bound_of_continuousOn hu₂c
  obtain ⟨R₄, hR₄⟩ := hKcc.exists_bound_of_continuousOn hv₂c
  set R := max (max R₁ R₂) (max R₃ R₄) with hR
  have hpair : ∀ X ∈ Kc, ∀ s w : E × ℝ → ℝ, (s = u₁ ∨ s = u₂) → (w = v₁ ∨ w = v₂) →
      ‖((s X, w X) : ℝ × ℝ)‖ ≤ R := by
    intro X hX s w hs hw
    have hs' : |s X| ≤ R := by
      rcases hs with h | h <;> rw [h]
      · exact (by simpa using hR₁ X hX : |u₁ X| ≤ R₁).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · exact (by simpa using hR₃ X hX : |u₂ X| ≤ R₃).trans
          ((le_max_left _ _).trans (le_max_right _ _))
    have hw' : |w X| ≤ R := by
      rcases hw with h | h <;> rw [h]
      · exact (by simpa using hR₂ X hX : |v₁ X| ≤ R₂).trans
          ((le_max_right _ _).trans (le_max_left _ _))
      · exact (by simpa using hR₄ X hX : |v₂ X| ≤ R₄).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    rw [Prod.norm_def]
    exact max_le (by simpa [Real.norm_eq_abs] using hs') (by simpa [Real.norm_eq_abs] using hw')
  obtain ⟨B₁, hB₁0, hB₁⟩ := exists_lipschitz_bound hKcc hf₁ hf₁C R
  obtain ⟨B₂, hB₂0, hB₂⟩ := exists_lipschitz_bound hKcc hf₂ hf₂C R
  -- the differences and their right-hand sides
  set w₀ : E × ℝ → ℝ := fun X => u₁ X - u₂ X with hw₀
  set w₁ : E × ℝ → ℝ := fun X => v₂ X - v₁ X with hw₁
  set G₀ : E × ℝ → ℝ := fun X => f₁ X (u₁ X) (v₁ X) - f₁ X (u₂ X) (v₂ X) with hG₀
  set G₁ : E × ℝ → ℝ := fun X => f₂ X (u₂ X) (v₂ X) - f₂ X (u₁ X) (v₁ X) with hG₁
  set c₀ : E × ℝ → ℝ := fun X =>
    (f₁ X (u₁ X) (v₁ X) - f₁ X (u₂ X) (v₁ X)) / (u₁ X - u₂ X) with hc₀
  set c₁ : E × ℝ → ℝ := fun X =>
    (f₂ X (u₂ X) (v₂ X) - f₂ X (u₂ X) (v₁ X)) / (v₂ X - v₁ X) with hc₁
  have hW₀ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 0) (b 0) (fun _ => 0)
      (fun X _ _ => G₀ X) w₀ := isParabolicGenSubsolution_sub hu₁ hu₂
  have hW₁ : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a 1) (b 1) (fun _ => 0)
      (fun X _ _ => G₁ X) w₁ := isParabolicGenSubsolution_sub hv₂ hv₁
  have hw₀c : ContinuousOn w₀ Kc := hu₁c.sub hu₂c
  have hw₁c : ContinuousOn w₁ Kc := hv₂c.sub hv₁c
  have hw₀np : ∀ X ∈ Ω ×ˢ Ioc 0 T, w₀ X ≤ 0 := fun X hX => sub_nonpos.2 (hord X hX).1
  have hw₁np : ∀ X ∈ Ω ×ˢ Ioc 0 T, w₁ X ≤ 0 := fun X hX => sub_nonpos.2 (hord X hX).2
  have hc₀b : ∀ X ∈ Kc, |c₀ X| ≤ B₁ := by
    intro X hX
    refine abs_div_sub_le hB₁0 ?_
    have h := hB₁ X hX (u₁ X, v₁ X) (u₂ X, v₁ X) (hpair X hX _ _ (.inl rfl) (.inl rfl))
      (hpair X hX _ _ (.inr rfl) (.inl rfl))
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  have hc₁b : ∀ X ∈ Kc, |c₁ X| ≤ B₂ := by
    intro X hX
    refine abs_div_sub_le hB₂0 ?_
    have h := hB₂ X hX (u₂ X, v₂ X) (u₂ X, v₁ X) (hpair X hX _ _ (.inr rfl) (.inr rfl))
      (hpair X hX _ _ (.inr rfl) (.inl rfl))
    simpa [Prod.norm_def, Real.norm_eq_abs] using h
  have hG₀le : ∀ X ∈ Ω ×ˢ Ioc 0 T, G₀ X ≤ c₀ X * w₀ X := by
    intro X hX
    have h1 := div_mul_sub_eq (s := u₁ X) (s' := u₂ X) (fun s => f₁ X s (v₁ X))
    have h2 := hf₁v X hX (u₂ X) (hord X hX).2
    simp only [hG₀, hc₀, hw₀] at h1 h2 ⊢
    linarith
  have hG₁le : ∀ X ∈ Ω ×ˢ Ioc 0 T, G₁ X ≤ c₁ X * w₁ X := by
    intro X hX
    have h1 := div_mul_sub_eq (s := v₂ X) (s' := v₁ X) (fun w => f₂ X (u₂ X) w)
    have h2 := hf₂u X hX (v₁ X) (hord X hX).1
    simp only [hG₁, hc₁, hw₁] at h1 h2 ⊢
    linarith
  -- strict monotonicity on `[0, ∞)`
  have hanti₁ : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ s, 0 ≤ s → StrictAntiOn (fun w => f₁ X s w) (Ici 0) :=
    fun X hX s hs => strictAntiOn_Ici_of_deriv_neg
      ((hf₁ X (hsub hX)).comp ((differentiable_const s).prodMk differentiable_id))
      fun w hw => hf₁v' X hX s w hs hw
  have hanti₂ : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ w, 0 ≤ w → StrictAntiOn (fun s => f₂ X s w) (Ici 0) :=
    fun X hX w hw => strictAntiOn_Ici_of_deriv_neg
      ((hf₂ X (hsub hX)).comp (differentiable_id.prodMk (differentiable_const w)))
      fun s hs => hf₂u' X hX s w hs hw
  have hpsd : ∀ k : Fin 2, ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a k X i j * ξ i * ξ j :=
    fun k X hX => psd_of_setting (hset k).1 hX
  -- both differences vanish on `Ω × (0, t₀]` as soon as one of them does
  have hboth : ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, (w₀ X₀ = 0 ∨ w₁ X₀ = 0) →
      ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, w₀ X = 0 ∧ w₁ X = 0 := by
    intro X₀ hX₀ hz
    have hT' : ∀ X ∈ Ω ×ˢ Ioc 0 X₀.2, X ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
      ⟨hX.1, hX.2.1, hX.2.2.trans hX₀.2.2⟩
    rcases hz with hz | hz
    · have hz₀ := eq_zero_of_sub_le_mul (hset 0).1 hc₀b hw₀c hw₀np hW₀ hG₀le hX₀ hz
      have hg := Ch03Comp.zero_le_of_vanish hΩ hX₀.2.2 (hpsd 0) hW₀ hz₀
      refine fun X hX => ⟨hz₀ X hX, ?_⟩
      have hXT := hT' X hX
      have hu : u₁ X = u₂ X := sub_eq_zero.1 (hz₀ X hX)
      have hgX : 0 ≤ G₀ X := hg X hX
      by_contra hne'
      have hlt : v₂ X < v₁ X := lt_of_le_of_ne (hord X hXT).2 fun h => hne' (by simp [hw₁, h])
      have := hanti₁ X hXT (u₁ X) (hnn X hXT).1 (mem_Ici.2 (hnn X hXT).2)
        (mem_Ici.2 ((hnn X hXT).2.trans hlt.le)) hlt
      simp only [hG₀, ← hu] at hgX this
      linarith
    · have hz₁ := eq_zero_of_sub_le_mul (hset 1).1 hc₁b hw₁c hw₁np hW₁ hG₁le hX₀ hz
      have hg := Ch03Comp.zero_le_of_vanish hΩ hX₀.2.2 (hpsd 1) hW₁ hz₁
      refine fun X hX => ⟨?_, hz₁ X hX⟩
      have hXT := hT' X hX
      have hv : v₂ X = v₁ X := sub_eq_zero.1 (hz₁ X hX)
      have hgX : 0 ≤ G₁ X := hg X hX
      by_contra hne'
      have hlt : u₁ X < u₂ X := lt_of_le_of_ne (hord X hXT).1 fun h => hne' (by simp [hw₀, h])
      have := hanti₂ X hXT (v₂ X) (hnn X hXT).2 (mem_Ici.2 (hnn X hXT).1)
        (mem_Ici.2 ((hnn X hXT).1.trans hlt.le)) hlt
      simp only [hG₁, hv] at hgX this
      linarith
  intro X₀ hX₀
  by_contra hcon
  have hz : w₀ X₀ = 0 ∨ w₁ X₀ = 0 := by
    rcases not_and_or.1 hcon with h | h
    · exact .inl (sub_eq_zero.2 (le_antisymm (hord X₀ hX₀).1 (not_lt.1 h)))
    · exact .inr (sub_eq_zero.2 (le_antisymm (hord X₀ hX₀).2 (not_lt.1 h)))
  have hb := hboth X₀ hX₀ hz
  have hc0 := eq_zero_Icc hw₀c hX₀.2.1 hX₀.2.2 fun X hX => (hb X hX).1
  have hc1 := eq_zero_Icc hw₁c hX₀.2.1 hX₀.2.2 fun X hX => (hb X hX).2
  obtain ⟨x, hx, hx'⟩ := hne
  have hmem : ((x, 0) : E × ℝ) ∈ Ω ×ˢ Icc 0 X₀.2 := ⟨hx, le_rfl, hX₀.2.1.le⟩
  have e0 := hc0 _ hmem
  have e1 := hc1 _ hmem
  simp only [hw₀, hw₁, sub_eq_zero] at e0 e1
  rcases hx' with h | h
  · exact h e0
  · exact h e1.symm

end ReactionDiffusionLib.LamLou.Internal.Ch03Comp

end
