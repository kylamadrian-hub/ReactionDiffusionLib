/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Core
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator

/-!
# Monotone solutions from sub- and superequilibria (Lam–Lou, Corollary 1.2.4(1))

For time-independent coefficients, a classical solution `u` of (1.13) whose initial value is a
generalized subequilibrium is nondecreasing in time (Sattinger). The book compares `u(·, · + τ)`
with `u` by Corollary 1.2.1; here `u` is only `C^{1,0}` up to `∂Ω`, so the comparison is run
through the core `le_of_data` with mixed local data: touching functions for the equilibrium,
classical `C^{1,0}` data for `u` (`isBdrySub_of_classical`), and the time translate
`u(·, · + τ)` (`isC21On_shift`, `parabolicOp_shift`). The gradient of `u(·, t)` is bounded on
`Ω̄ × [t₁, T]` for `t₁ > 0`, which is the gradient bound required by the core.

Main statements: `monotoneOn_of_subequilibrium`, `antitoneOn_of_superequilibrium`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Time translation -/

/-- The time translate of a `C^{2,1}` function is `C^{2,1}`. -/
theorem isC21On_shift {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hθ : IsC21On V θ) (τ : ℝ) :
    IsC21On {X : E × ℝ | (X.1, X.2 + τ) ∈ V} (fun X => θ (X.1, X.2 + τ)) := by
  obtain ⟨hV, h1, h2, h3⟩ := hθ
  have hs : Continuous fun X : E × ℝ => (X.1, X.2 + τ) := by fun_prop
  have hs' : ContDiff ℝ 1 fun X : E × ℝ => (X.1, X.2 + τ) := by fun_prop
  refine ⟨hV.preimage hs, h1.comp hs'.contDiffOn fun X hX => hX, fun X hX => h2 _ hX, ?_⟩
  exact h3.comp hs.continuousOn fun X hX => hX

/-- `θ_t + L θ` of a time translate, for time-independent coefficients. -/
theorem parabolicOp_shift (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ)
    (θ : E × ℝ → ℝ) (τ : ℝ) (X : E × ℝ) :
    parabolicOp (fun Y => a Y.1) (fun Y => b Y.1) (fun Y => c Y.1)
        (fun Y => θ (Y.1, Y.2 + τ)) X =
      parabolicOp (fun Y => a Y.1) (fun Y => b Y.1) (fun Y => c Y.1) θ (X.1, X.2 + τ) := by
  simp only [parabolicOp]
  rw [deriv_comp_add_const (fun r => θ (X.1, r)) τ X.2]

/-- The norm of the gradient of a function agreeing with `u` near `X₀`. -/
theorem norm_gradient_slice_eq {Ω : Set E} (hΩ : IsOpen Ω) {I : Set ℝ} {V : Set (E × ℝ)}
    {θ u : E × ℝ → ℝ} (hθ : IsC21On V θ) {X₀ : E × ℝ} (hX₀V : X₀ ∈ V) (hX₀ : X₀ ∈ Ω ×ˢ I)
    (heq : EqOn θ u (V ∩ (Ω ×ˢ I))) {D : E →L[ℝ] ℝ}
    (hD : HasFDerivAt (fun y => u (y, X₀.2)) D X₀.1) :
    ‖gradient (fun y => θ (y, X₀.2)) X₀.1‖ = ‖D‖ := by
  have hV : {y : E | (y, X₀.2) ∈ V} ∈ 𝓝 X₀.1 :=
    slice_mem_nhds (IsC21On.isOpen hθ) (by simpa using hX₀V)
  have hev : (fun y => θ (y, X₀.2)) =ᶠ[𝓝 X₀.1] fun y => u (y, X₀.2) := by
    filter_upwards [hV, hΩ.mem_nhds hX₀.1] with y hy hyΩ
    exact heq ⟨hy, hyΩ, hX₀.2⟩
  rw [gradient, (hD.congr_of_eventuallyEq hev).fderiv, LinearIsometryEquiv.norm_map]

/-! ### Interior data -/

section Data

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {T T' τ : ℝ} {u : E × ℝ → ℝ}

/-- A classical subsolution, translated in time by `τ ≥ 0`, gives interior subsolution data;
the gradient is that of `u` at `(x₀, t₀ + τ)`. -/
theorem isIntSub_of_classical (hΩ : IsOpen Ω) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T)
    (hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    {Du : E × ℝ → E →L[ℝ] ℝ}
    (hDu : ∀ X ∈ Ω ×ˢ Ioc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    {X₀ : E × ℝ} (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T') (bdd : Prop) {R : ℝ}
    (hR : bdd → ‖Du (X₀.1, X₀.2 + τ)‖ ≤ R) :
    IsIntSub (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
      (fun X s q => f X.1 s q) (fun X => u (X.1, X.2 + τ)) X₀ bdd R := by
  have hmaps : ∀ X ∈ Ω ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
    ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  obtain ⟨V, hY₀V, θ, hθ, heq, hineq⟩ := hsub _ (hmaps X₀ hX₀)
  refine ⟨{X | (X.1, X.2 + τ) ∈ V}, hY₀V, fun X => θ (X.1, X.2 + τ), isC21On_shift hθ τ,
    fun X hX => (heq ⟨hX.1, hmaps X hX.2⟩).le, heq ⟨hY₀V, hmaps X₀ hX₀⟩, ?_, fun h => ?_⟩
  · rw [parabolicOp_shift]
    exact hineq
  · exact (norm_gradient_slice_eq (θ := θ) hΩ hθ hY₀V (hmaps X₀ hX₀) heq
      (hDu _ (hmaps X₀ hX₀))).trans_le (hR h)

/-- A classical supersolution, translated in time by `τ ≥ 0`, gives interior supersolution
data. -/
theorem isIntSuper_of_classical (hΩ : IsOpen Ω) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T)
    (hsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u)
    {Du : E × ℝ → E →L[ℝ] ℝ}
    (hDu : ∀ X ∈ Ω ×ˢ Ioc 0 T, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    {X₀ : E × ℝ} (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T') (bdd : Prop) {R : ℝ}
    (hR : bdd → ‖Du (X₀.1, X₀.2 + τ)‖ ≤ R) :
    IsIntSuper (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
      (fun X s q => f X.1 s q) (fun X => u (X.1, X.2 + τ)) X₀ bdd R := by
  have hmaps : ∀ X ∈ Ω ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
    ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  obtain ⟨V, hY₀V, θ, hθ, heq, hineq⟩ := hsup _ (hmaps X₀ hX₀)
  refine ⟨{X | (X.1, X.2 + τ) ∈ V}, hY₀V, fun X => θ (X.1, X.2 + τ), isC21On_shift hθ τ,
    fun X hX => (heq ⟨hX.1, hmaps X hX.2⟩).ge, heq ⟨hY₀V, hmaps X₀ hX₀⟩, ?_, fun h => ?_⟩
  · rw [parabolicOp_shift]
    exact hineq
  · exact (norm_gradient_slice_eq (θ := θ) hΩ hθ hY₀V (hmaps X₀ hX₀) heq
      (hDu _ (hmaps X₀ hX₀))).trans_le (hR h)

/-- A generalized subequilibrium gives interior subsolution data. -/
theorem isIntSub_of_subequilibrium {g : E → ℝ}
    (hsub : IsObliqueGenSubequilibrium Ω a b c p p0 f g) {X₀ : E × ℝ}
    (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T') (R : ℝ) :
    IsIntSub (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
      (fun X s q => f X.1 s q) (fun X => g X.1) X₀ False R := by
  obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, hint, -⟩ := hsub X₀.1 (subset_closure hX₀.1)
  refine ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
    fun X hX => hle X.1 ⟨hX.1.1, subset_closure hX.2.1⟩, heq, ?_, False.elim⟩
  rw [parabolicOp_comp_fst]
  exact hint hX₀.1

/-- A generalized superequilibrium gives interior supersolution data. -/
theorem isIntSuper_of_superequilibrium {g : E → ℝ}
    (hsup : IsObliqueGenSuperequilibrium Ω a b c p p0 f g) {X₀ : E × ℝ}
    (hX₀ : X₀ ∈ Ω ×ˢ Ioc 0 T') (R : ℝ) :
    IsIntSuper (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
      (fun X s q => f X.1 s q) (fun X => g X.1) X₀ False R := by
  obtain ⟨V, hV, hx₀V, φ, hφ, hle, heq, hint, -⟩ := hsup X₀.1 (subset_closure hX₀.1)
  refine ⟨V ×ˢ univ, ⟨hx₀V, mem_univ _⟩, fun X => φ X.1, isC21On_comp_fst hV hφ,
    fun X hX => hle X.1 ⟨hX.1.1, subset_closure hX.2.1⟩, heq, ?_, False.elim⟩
  rw [parabolicOp_comp_fst]
  exact hint hX₀.1

/-! ### Boundary data -/

/-- Classical `C^{1,0}` data with `B u ≤ 0` give boundary subsolution data at time `s`. -/
theorem isBdrySub_of_classical {I : Set ℝ} {pp : E × ℝ → E} {pp0 : E × ℝ → ℝ}
    (hcl : IsParabolicClassicalBoundarySubsolution Ω I I pp pp0 (fun _ => 0) u) {z : E} {s : ℝ}
    (hz : z ∈ frontier Ω) (hs : s ∈ I) :
    IsBdrySub Ω (pp (z, s)) (pp0 (z, s)) (fun x => u (x, s)) z := by
  obtain ⟨hu, Du, hDu, hDuu, hB⟩ := hcl
  refine ⟨fun _ => 0, fun x => u (x, s), 0, fun x => Du (x, s), hasFDerivAt_const 0 z,
    hu.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hx, hs⟩),
    hDu.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hx, hs⟩),
    fun x hx => hDuu (x, s) ⟨hx, hs⟩, Eventually.of_forall fun x => by simp, by simp, ?_⟩
  simpa using hB (z, s) ⟨hz, hs⟩

/-- Classical `C^{1,0}` data with `B u ≥ 0` give boundary supersolution data at time `s`. -/
theorem isBdrySuper_of_classical {I : Set ℝ} {pp : E × ℝ → E} {pp0 : E × ℝ → ℝ}
    (hcl : IsParabolicClassicalBoundarySupersolution Ω I I pp pp0 (fun _ => 0) u) {z : E}
    {s : ℝ} (hz : z ∈ frontier Ω) (hs : s ∈ I) :
    IsBdrySuper Ω (pp (z, s)) (pp0 (z, s)) (fun x => u (x, s)) z := by
  obtain ⟨hu, Du, hDu, hDuu, hB⟩ := hcl
  refine ⟨fun _ => 0, fun x => u (x, s), 0, fun x => Du (x, s), hasFDerivAt_const 0 z,
    hu.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hx, hs⟩),
    hDu.comp (Continuous.continuousOn (by fun_prop)) (fun x hx => ⟨hx, hs⟩),
    fun x hx => hDuu (x, s) ⟨hx, hs⟩, Eventually.of_forall fun x => by simp, by simp, ?_⟩
  simpa using hB (z, s) ⟨hz, hs⟩

/-- A generalized subequilibrium gives boundary subsolution data. -/
theorem isBdrySub_of_subequilibrium {g : E → ℝ}
    (hsub : IsObliqueGenSubequilibrium Ω a b c p p0 f g) {z : E} (hz : z ∈ frontier Ω) :
    IsBdrySub Ω (p z) (p0 z) g z := by
  obtain ⟨V, hV, hzV, φ, hφ, hle, heq, -, hB⟩ := hsub z (frontier_subset_closure hz)
  refine ⟨φ, fun _ => 0, fderiv ℝ φ z, fun _ => 0,
    ((hφ.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by norm_num)).hasFDerivAt,
    continuousOn_const, continuousOn_const, fun x _ => hasFDerivAt_const 0 x, ?_,
    by simpa using heq, by simpa using hB hz⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hzV), self_mem_nhdsWithin] with x hxV hx
  simpa using hle x ⟨hxV, hx⟩

/-- A generalized superequilibrium gives boundary supersolution data. -/
theorem isBdrySuper_of_superequilibrium {g : E → ℝ}
    (hsup : IsObliqueGenSuperequilibrium Ω a b c p p0 f g) {z : E} (hz : z ∈ frontier Ω) :
    IsBdrySuper Ω (p z) (p0 z) g z := by
  obtain ⟨V, hV, hzV, φ, hφ, hle, heq, -, hB⟩ := hsup z (frontier_subset_closure hz)
  refine ⟨φ, fun _ => 0, fderiv ℝ φ z, fun _ => 0,
    ((hφ.contDiffAt (hV.mem_nhds hzV)).differentiableAt (by norm_num)).hasFDerivAt,
    continuousOn_const, continuousOn_const, fun x _ => hasFDerivAt_const 0 x, ?_,
    by simpa using heq, by simpa using hB hz⟩
  filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hzV), self_mem_nhdsWithin] with x hxV hx
  simpa using hle x ⟨hxV, hx⟩

end Data

/-! ### The autonomous comparison -/

/-- The core `le_of_data` for time-independent coefficients and nonlinearity, with the
hypotheses of Lam–Lou §1.2 on `f` (continuity, differentiability in `s`, `∂_s f` bounded above
on bounded sets) and boundary data for `B = p · D + p^0` at every boundary point. -/
theorem le_of_data_autonomous {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E}
    {c p0 : E → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {f : E → ℝ → E → ℝ}
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M, ∀ ξ : E,
      deriv (fun σ => f x σ ξ) s ≤ K)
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
  refine le_of_data hΩ hT (ha.comp continuousOn_fst hfst) (hb.comp continuousOn_fst hfst)
    (hc.comp continuousOn_fst hfst)
    (fun X hX ξ => le_trans (by positivity) (hell X.1 hX.1 ξ))
    (hf_cont.comp (f := fun z : (E × ℝ) × ℝ × E => (z.1.1, z.2.1, z.2.2))
      (Continuous.continuousOn (by fun_prop)) (by intro z hz; exact ⟨hz.1.1, mem_univ _⟩))
    (fun M => ?_) hw₁ hw₂ h0 hint
    (fun X₀ hX₀ => Or.inr ⟨p X₀.1, p0 X₀.1, hp X₀.1 hX₀.1, hp0 X₀.1 hX₀.1,
      (hbd X₀ hX₀).1.sub_super (hbd X₀ hX₀).2⟩)
  obtain ⟨K, hK⟩ := hf_s M
  refine ⟨K, fun X hX q s₁ hs₁ s₂ hs₂ hle => ?_⟩
  have hd : Differentiable ℝ (fun σ => f X.1 σ q) :=
    (hf_diff X.1 hX.1).comp (differentiable_id.prodMk (differentiable_const q))
  exact (convex_Icc (-M) M).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (fun s hs => hK X.1 hX.1 s (interior_subset hs) q) s₂ hs₂ s₁ hs₁ hle

/-! ### Corollary 1.2.4(1) -/

section Sattinger

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {T : ℝ} {u : E × ℝ → ℝ}

/-- Continuity of a time translate. -/
theorem continuousOn_shift (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) {τ T' : ℝ}
    (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T) :
    ContinuousOn (fun X => u (X.1, X.2 + τ)) (closure Ω ×ˢ Icc 0 T') :=
  hu.comp (Continuous.continuousOn (by fun_prop)) fun X hX =>
    ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩

/-- A bound for a function continuous on `Ω̄ × (0, T]`, on `Ω̄ × [t₁, T]`, `t₁ > 0`. -/
theorem exists_norm_le_of_continuousOn (hΩ : IsSmoothConnectedDomain Ω)
    {Du : E × ℝ → E →L[ℝ] ℝ} (hDu : ContinuousOn Du (closure Ω ×ˢ Ioc 0 T)) {t₁ : ℝ}
    (ht₁ : 0 < t₁) : ∃ R, ∀ X ∈ closure Ω ×ˢ Icc t₁ T, ‖Du X‖ ≤ R :=
  ((isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure.prod
    isCompact_Icc).exists_bound_of_continuousOn
    (hDu.mono (prod_mono subset_rfl fun _ ht => ⟨ht₁.trans_le ht.1, ht.2⟩))

/-- **Lam–Lou, Corollary 1.2.4(1), subequilibrium case**, internal form. -/
theorem monotoneOn_of_subequilibrium (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M, ∀ ξ : E,
      deriv (fun σ => f x σ ξ) s ≤ K)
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
  have step1 := le_of_data_autonomous hset hf_cont hf_diff hf_s hT.le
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
  have step2 := le_of_data_autonomous hset hf_cont hf_diff hf_s (T := T - (t - s))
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

/-- **Lam–Lou, Corollary 1.2.4(1), superequilibrium case**, internal form. -/
theorem antitoneOn_of_superequilibrium (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M, ∀ ξ : E,
      deriv (fun σ => f x σ ξ) s ≤ K)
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
  have step1 := le_of_data_autonomous hset hf_cont hf_diff hf_s hT.le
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
  have step2 := le_of_data_autonomous hset hf_cont hf_diff hf_s (T := T - (t - s))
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

end ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

end
