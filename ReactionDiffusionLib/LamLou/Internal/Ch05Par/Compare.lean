/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Weak

/-!
# Comparison for the logistic equation with classical data

For the autonomous logistic problem
`u_t − aⁱʲDᵢⱼu − bⁱDᵢu = u (m(x) − g(x) u)` in `Ω × (0, T]`, `pⁱDᵢu + p₀u = 0` on `∂Ω × (0, T]`
(Lam–Lou, (5.11), with the general operators of Remark 5.2.3 and a heterogeneous crowding
coefficient `g`), a classical subsolution lies below a classical supersolution if it does so at
`t = 0`. Both are `C^{2,1}` in `Ω × (0, T]` and `C^{1,0}` up to `∂Ω × (0, T]`
(`IsParabolicClassicalSubsolution`, `IsParabolicClassicalBoundarySubsolution` with
`I = J = (0, T]`, as in Corollary 1.2.4). The proof is the comparison core
`Ch01Cmp.le_of_data_autonomous` with classical data on both sides.

Also: time translates of classical sub- and supersolutions, the zero solution, and
nonnegativity of solutions with nonnegative initial data.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.le_of_logistic`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.nonneg_of_logistic`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Filter Set Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Cmp ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {p0 m g : E → ℝ}

/-! ### The logistic nonlinearity -/

/-- Continuity of `F(x, s) = s (m(x) − g(x) s)` on `Ω̄ × ℝ × ℝ^N`. -/
theorem logistic_continuousOn (hm : ContinuousOn m (closure Ω))
    (hg : ContinuousOn g (closure Ω)) :
    ContinuousOn (fun z : E × ℝ × E => z.2.1 * (m z.1 - g z.1 * z.2.1)) (closure Ω ×ˢ univ) := by
  have h1 : ContinuousOn (fun z : E × ℝ × E => m z.1) (closure Ω ×ˢ univ) :=
    hm.comp continuousOn_fst fun z hz => hz.1
  have h2 : ContinuousOn (fun z : E × ℝ × E => g z.1) (closure Ω ×ˢ univ) :=
    hg.comp continuousOn_fst fun z hz => hz.1
  have h3 : ContinuousOn (fun z : E × ℝ × E => z.2.1) (closure Ω ×ˢ univ) :=
    (continuous_fst.comp continuous_snd).continuousOn
  exact h3.mul (h1.sub (h2.mul h3))

/-- `∂_s F(x, s) = m(x) − 2 g(x) s`. -/
theorem logistic_deriv (x : E) (s : ℝ) :
    deriv (fun σ => σ * (m x - g x * σ)) s = m x - 2 * g x * s := by
  have h : HasDerivAt (fun σ => σ * (m x - g x * σ))
      (1 * (m x - g x * s) + s * (0 - g x * 1)) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_const s (m x)).sub ((hasDerivAt_id s).const_mul (g x)))
  rw [h.deriv]
  ring

/-- `∂_s F` is bounded above on `Ω̄ × [−M, M]`. -/
theorem logistic_deriv_le (hΩc : IsCompact (closure Ω)) (hm : ContinuousOn m (closure Ω))
    (hg : ContinuousOn g (closure Ω)) (M : ℝ) :
    ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M, ∀ _ξ : E,
      deriv (fun σ => σ * (m x - g x * σ)) s ≤ K := by
  obtain ⟨Am, hAm⟩ := hΩc.exists_bound_of_continuousOn hm
  obtain ⟨Ag, hAg⟩ := hΩc.exists_bound_of_continuousOn hg
  refine ⟨Am + 2 * (Ag * |M|), fun x hx s hs _ => ?_⟩
  rw [logistic_deriv]
  have h1 := hAm x hx
  have h2 := hAg x hx
  rw [Real.norm_eq_abs] at h1 h2
  have hsM : |s| ≤ |M| :=
    abs_le.2 ⟨by linarith [le_abs_self M, hs.1], by linarith [le_abs_self M, hs.2]⟩
  have h3 : |g x * s| ≤ Ag * |M| := by
    rw [abs_mul]
    exact mul_le_mul h2 hsM (abs_nonneg _) ((abs_nonneg _).trans h2)
  have h4 := le_abs_self (m x)
  have h5 := neg_abs_le (g x * s)
  linarith

/-! ### Time translates -/

/-- The time translate of a classical subsolution (autonomous problem). -/
theorem isParabolicClassicalSubsolution_shift {c : E → ℝ} {f : E → ℝ → E → ℝ} {T T' τ : ℝ}
    {u : E × ℝ → ℝ}
    (hsub : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T) :
    IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) (fun X => u (X.1, X.2 + τ)) := by
  have hmaps : ∀ X ∈ Ω ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
    ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  intro X₀ hX₀
  obtain ⟨V, hY₀V, θ, hθ, heq, hineq⟩ := hsub _ (hmaps X₀ hX₀)
  refine ⟨{X | (X.1, X.2 + τ) ∈ V}, hY₀V, fun X => θ (X.1, X.2 + τ), isC21On_shift hθ τ,
    fun X hX => heq ⟨hX.1, hmaps X hX.2⟩, ?_⟩
  rw [parabolicOp_shift]
  exact hineq

/-- The time translate of a classical supersolution (autonomous problem). -/
theorem isParabolicClassicalSupersolution_shift {c : E → ℝ} {f : E → ℝ → E → ℝ}
    {T T' τ : ℝ} {u : E × ℝ → ℝ}
    (hsup : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) u) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T) :
    IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T') (fun X => a X.1) (fun X => b X.1)
      (fun X => c X.1) (fun X s q => f X.1 s q) (fun X => u (X.1, X.2 + τ)) := by
  have hmaps : ∀ X ∈ Ω ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ Ω ×ˢ Ioc 0 T := fun X hX =>
    ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  intro X₀ hX₀
  obtain ⟨V, hY₀V, θ, hθ, heq, hineq⟩ := hsup _ (hmaps X₀ hX₀)
  refine ⟨{X | (X.1, X.2 + τ) ∈ V}, hY₀V, fun X => θ (X.1, X.2 + τ), isC21On_shift hθ τ,
    fun X hX => heq ⟨hX.1, hmaps X hX.2⟩, ?_⟩
  rw [parabolicOp_shift]
  exact hineq

/-- The time translate of classical `C^{1,0}` boundary data `B u ≤ 0`. -/
theorem isParabolicClassicalBoundarySubsolution_shift {T T' τ : ℝ} {u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T) :
    IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T') (Ioc 0 T') (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) (fun X => u (X.1, X.2 + τ)) := by
  have hmaps : ∀ {A : Set E}, ∀ X ∈ A ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ A ×ˢ Ioc 0 T :=
    fun X hX => ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  obtain ⟨hu, Du, hDu, hDuu, hB⟩ := h
  have hs : Continuous fun X : E × ℝ => (X.1, X.2 + τ) := by fun_prop
  exact ⟨hu.comp hs.continuousOn fun X hX => hmaps X hX, fun X => Du (X.1, X.2 + τ),
    hDu.comp hs.continuousOn fun X hX => hmaps X hX, fun X hX => hDuu _ (hmaps X hX),
    fun X hX => hB _ (hmaps X hX)⟩

/-- The time translate of classical `C^{1,0}` boundary data `B u ≥ 0`. -/
theorem isParabolicClassicalBoundarySupersolution_shift {T T' τ : ℝ} {u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u) (hτ : 0 ≤ τ) (hT' : T' + τ ≤ T) :
    IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T') (Ioc 0 T') (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) (fun X => u (X.1, X.2 + τ)) := by
  have hmaps : ∀ {A : Set E}, ∀ X ∈ A ×ˢ Ioc 0 T', (X.1, X.2 + τ) ∈ A ×ˢ Ioc 0 T :=
    fun X hX => ⟨hX.1, by linarith [hX.2.1], by linarith [hX.2.2]⟩
  obtain ⟨hu, Du, hDu, hDuu, hB⟩ := h
  have hs : Continuous fun X : E × ℝ => (X.1, X.2 + τ) := by fun_prop
  exact ⟨hu.comp hs.continuousOn fun X hX => hmaps X hX, fun X => Du (X.1, X.2 + τ),
    hDu.comp hs.continuousOn fun X hX => hmaps X hX, fun X hX => hDuu _ (hmaps X hX),
    fun X hX => hB _ (hmaps X hX)⟩

/-! ### The comparison principle -/

/-- **Comparison for the logistic equation** (classical sub- and supersolution, oblique
boundary condition): `u ≤ v` at `t = 0` in `Ω` gives `u ≤ v` on `Ω̄ × [0, T]`. -/
theorem le_of_logistic (hset : IsObliqueEllipticSetting Ω a b (fun _ => 0) p p0)
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω)) {T : ℝ} (hT : 0 ≤ T)
    {u v : E × ℝ → ℝ} (hu_c : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_c : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) u)
    (huB : IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) u)
    (hv : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) v)
    (hvB : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) v)
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ v (x, 0)) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ v X := by
  have hΩ := hset.1
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  obtain ⟨-, Du, hDu, hDuu, -⟩ := id huB
  have hsh : (fun X : E × ℝ => u (X.1, X.2 + 0)) = u := funext fun X => by simp
  have hsh' : (fun X : E × ℝ => v (X.1, X.2 + 0)) = v := funext fun X => by simp
  refine le_of_data_autonomous (c := fun _ => 0) (f := fun x s _ => s * (m x - g x * s)) hset
    (logistic_continuousOn hm hg) (fun x _ => by fun_prop)
    (logistic_deriv_le hΩc hm hg) hT hu_c hv_c h0 ?_ ?_
  · intro t₁ ht₁
    obtain ⟨R, hR⟩ := exists_norm_le_of_continuousOn hΩ hDu ht₁
    refine ⟨R, fun X₀ hX₀ ht => ⟨True, False, Or.inl trivial, ?_, ?_⟩⟩
    · have h := isIntSub_of_classical (c := fun _ => 0) (f := fun x s _ => s * (m x - g x * s))
        (τ := 0) hΩo le_rfl (by simp) hu hDuu hX₀ True (R := R)
        (fun _ => by simpa using hR _ ⟨subset_closure hX₀.1, ht, hX₀.2.2⟩)
      rwa [hsh] at h
    · obtain ⟨-, Dv, -, hDvv, -⟩ := id hvB
      have h := isIntSuper_of_classical (c := fun _ => 0)
        (f := fun x s _ => s * (m x - g x * s)) (τ := 0) hΩo le_rfl (by simp) hv hDvv hX₀ False
        (R := R) False.elim
      rwa [hsh'] at h
  · intro X₀ hX₀
    exact ⟨isBdrySub_of_classical huB hX₀.1 hX₀.2, isBdrySuper_of_classical hvB hX₀.1 hX₀.2⟩

/-! ### The zero solution and nonnegativity -/

/-- The zero function is a classical subsolution. -/
theorem isParabolicClassicalSubsolution_zero (T : ℝ) :
    IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) (fun _ => 0) := fun X₀ _ =>
  ⟨univ, mem_univ _, fun _ => 0, isC21On_comp_snd isOpen_univ contDiff_const, fun _ _ => rfl,
    by rw [parabolicOp_const]; simp⟩

/-- The zero function satisfies `B 0 = 0` classically. -/
theorem isParabolicClassicalBoundarySubsolution_zero (I : Set ℝ) :
    IsParabolicClassicalBoundarySubsolution Ω I I (fun X => p X.1) (fun X => p0 X.1)
      (fun _ => 0) (fun _ => 0) :=
  ⟨continuousOn_const, fun _ => 0, continuousOn_const, fun X _ => hasFDerivAt_const 0 _,
    fun X _ => by simp⟩

/-- **Nonnegativity**: a classical supersolution with `v(·, 0) ≥ 0` in `Ω` is `≥ 0` on
`Ω̄ × [0, T]`. -/
theorem nonneg_of_logistic (hset : IsObliqueEllipticSetting Ω a b (fun _ => 0) p p0)
    (hm : ContinuousOn m (closure Ω)) (hg : ContinuousOn g (closure Ω)) {T : ℝ} (hT : 0 ≤ T)
    {v : E × ℝ → ℝ} (hv_c : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (hv : IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun X => a X.1) (fun X => b X.1)
      (fun _ => 0) (fun X s _ => s * (m X.1 - g X.1 * s)) v)
    (hvB : IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => p X.1)
      (fun X => p0 X.1) (fun _ => 0) v)
    (h0 : ∀ x ∈ Ω, 0 ≤ v (x, 0)) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ v X :=
  le_of_logistic hset hm hg hT continuousOn_const hv_c (isParabolicClassicalSubsolution_zero T)
    (isParabolicClassicalBoundarySubsolution_zero _) hv hvB h0

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
