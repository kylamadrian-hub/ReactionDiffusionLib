/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Neumann
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521
public import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone

/-!
# Lam–Lou, Theorem 5.2.2, second part (internal proof in the form of the statement)

In the book: if `μ_1 < 0`, (5.11) has exactly one positive equilibrium `θ_d`; it satisfies
(5.14) `0 < θ_d(x) ≤ sup_Ω m` for `x ∈ Ω̄` and is globally asymptotically stable among all
nonnegative, nontrivial solutions of (5.11).

`lamlou_thm_5_2_2_ii_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_thm_5_2_2_ii` (not imported). Ingredients:
existence (`Ch05.neumann_exists_equilibrium`, for the continuous extension `m'` of `m` to `Ω̄`),
uniqueness (`Ch05.neumann_eq_of_isEquilibrium`), the bound (5.14)
(`Ch05.neumann_le_const_of_isEquilibrium`), and the convergence
`Ch05Par.tendstoUniformlyOn_of_equilibrium` (no parabolic existence theorem is needed: the
statement is about given solutions).

Also part 1 (`μ_1 ≥ 0`: extinction), in the form of the statement `lamlou_thm_5_2_2_i`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_thm_5_2_2_ii_internal`
* `ReactionDiffusionLib.LamLou.Internal.Ch05Par.lamlou_thm_5_2_2_i_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05Par

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Classical subsolutions only see the nonlinearity on `S`. -/
theorem isParabolicClassicalSubsolution_congr_f {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {f f' : E × ℝ → ℝ → E → ℝ} (hff : ∀ X ∈ S, ∀ s ξ, f X s ξ = f' X s ξ) {u : E × ℝ → ℝ}
    (h : IsParabolicClassicalSubsolution S a b c f u) :
    IsParabolicClassicalSubsolution S a b c f' u := fun X₀ hX₀ => by
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  exact ⟨V, hV, θ, hθ, heq, by rwa [← hff X₀ hX₀]⟩

/-- Classical supersolutions only see the nonlinearity on `S`. -/
theorem isParabolicClassicalSupersolution_congr_f {S : Set (E × ℝ)}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    {f f' : E × ℝ → ℝ → E → ℝ} (hff : ∀ X ∈ S, ∀ s ξ, f X s ξ = f' X s ξ) {u : E × ℝ → ℝ}
    (h : IsParabolicClassicalSupersolution S a b c f u) :
    IsParabolicClassicalSupersolution S a b c f' u := fun X₀ hX₀ => by
  obtain ⟨V, hV, θ, hθ, heq, hineq⟩ := h X₀ hX₀
  exact ⟨V, hV, θ, hθ, heq, by rwa [← hff X₀ hX₀]⟩

/-- **Lam–Lou, Theorem 5.2.2, part 2** (p. 101), in the exact form of the statement
`ReactionDiffusionLib.LamLou.lamlou_thm_5_2_2_ii`. -/
theorem lamlou_thm_5_2_2_ii_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ :
    IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {d : ℝ} (hd : 0 < d) {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix
        (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hμ1_neg : μ1 < 0) :
    ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
        Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x -
            s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x) ∧
      (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
          Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x -
              s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ') →
        (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
      (∀ x ∈ closure Ω, 0 < θ x ∧ θ x ≤ sSup (m '' Ω)) ∧
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => -inwardUnitNormal
              Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
              -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
      ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
      TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  have hΩc : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  obtain ⟨x₀, hx₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  -- the continuous extension `m'` of `m`
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨K, hK⟩ := hm
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hm'm.symm hμ1
  have hcongr : ∀ w : E → ℝ, EqOn (fun x => m' x - w x) (fun x => m x - w x) Ω :=
    fun w x hx => by simp only [hm'm hx]
  -- existence
  obtain ⟨θ, hθ, hpos⟩ := Ch05.neumann_exists_equilibrium (g := fun _ => 1) hΩ hα hα1 hd hm'c
    ⟨K, Ch05.holderOnWith_congr hm'm hK⟩ continuousOn_const ⟨0, Ch05.holderOnWith_const _ _⟩
    (fun _ _ => one_pos) hμ1' hμ1_neg
  have hθ' : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => m' x - θ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ := by
    simpa only [one_mul] using hθ
  have hθm := Ch05.isObliqueClassicalSolution_congr_c (hcongr θ) hθ'
  have hθc : ContinuousOn θ (closure Ω) := hθ.2.1
  have hθ_nn : ∀ x ∈ closure Ω, 0 ≤ θ x := fun x hx => (hpos x hx).le
  have hθ_ne : ∃ x ∈ closure Ω, θ x ≠ 0 :=
    ⟨x₀, subset_closure hx₀, (hpos x₀ (subset_closure hx₀)).ne'⟩
  refine ⟨θ, Ch05.subSuper_iff_classical_one.2 hθm, ?_, ?_, ?_, ?_⟩
  · -- positivity
    obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_of_continuousOn hΩc hθc hpos
    exact ⟨δ, hδ, fun x hx => hδle x (subset_closure hx)⟩
  · -- uniqueness
    intro θ₂ h₂ ⟨δ₂, hδ₂, hδ₂le⟩
    have h₂m := Ch05.subSuper_iff_classical_one.1 h₂
    have h₂' := Ch05.isObliqueClassicalSolution_congr_c (fun x hx => (hcongr θ₂ hx).symm) h₂m
    have h₂c : ContinuousOn θ₂ (closure Ω) := h₂m.2.1
    have h₂nn : ∀ x ∈ closure Ω, 0 ≤ θ₂ x := fun x hx =>
      le_on_closure (fun y hy => hδ₂.le.trans (hδ₂le y hy)) continuousOn_const h₂c hx
    have h₂ne : ∃ x ∈ closure Ω, θ₂ x ≠ 0 :=
      ⟨x₀, subset_closure hx₀, (hδ₂.trans_le (hδ₂le x₀ hx₀)).ne'⟩
    have h₂g : IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun x => m' x - (fun _ => (1 : ℝ)) x * θ₂ x) (fun x => -inwardUnitNormal Ω x) 0 0 θ₂ := by
      simpa only [one_mul] using h₂'
    exact Ch05.neumann_eq_of_isEquilibrium hΩ hd hm'c continuousOn_const (fun _ _ => one_pos) h₂g
      hθ h₂nn h₂ne hθ_nn hθ_ne
  · -- (5.14)
    have hbdd : BddAbove (m '' Ω) := by
      obtain ⟨C, hC⟩ := hΩc.exists_bound_of_continuousOn hm'c
      refine ⟨C, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [← hm'm hx]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC x (subset_closure hx)))
    have hmM : ∀ M : ℝ, sSup (m '' Ω) ≤ M → ∀ x ∈ Ω, m' x ≤ (fun _ => (1 : ℝ)) x * M :=
      fun M hM x hx => by
        rw [one_mul, hm'm hx]
        exact (le_csSup hbdd (mem_image_of_mem m hx)).trans hM
    have hMpos : 0 < sSup (m '' Ω) := by
      by_contra hle
      push Not at hle
      have h := Ch05.neumann_le_const_of_isEquilibrium hΩ hd hm'c continuousOn_const
        (fun _ _ => one_pos) hθ hθ_nn hθ_ne (half_pos (hpos x₀ (subset_closure hx₀)))
        (hmM _ (hle.trans (half_pos (hpos x₀ (subset_closure hx₀))).le)) x₀ (subset_closure hx₀)
      linarith [h.2, hpos x₀ (subset_closure hx₀)]
    exact Ch05.neumann_le_const_of_isEquilibrium hΩ hd hm'c continuousOn_const
      (fun _ _ => one_pos) hθ hθ_nn hθ_ne hMpos (hmM _ le_rfl)
  · -- global asymptotic stability
    rintro u ⟨hu_c, hu⟩ ⟨h0, hne⟩
    have hff : ∀ T : ℝ, ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ (s : ℝ) (ξ : E),
        s * (m X.1 - s) = s * (m' X.1 - (fun _ => (1 : ℝ)) X.1 * s) := fun T X hX s ξ => by
      rw [hm'm hX.1, one_mul]
    have hset := Ch05.isObliqueEllipticSetting_neumann hΩ hd (m := fun _ => 0) continuousOn_const
    have h := tendstoUniformlyOn_of_equilibrium (g := fun _ => 1) hset hm'c continuousOn_const
      (fun _ _ => one_pos) hθ hpos hu_c (fun T hT => ?_) (fun x hx => h0 x (subset_closure hx))
      hne
    · exact h.mono subset_closure
    obtain ⟨h1, h2, h3, h4⟩ := hu T hT
    exact ⟨isParabolicClassicalSubsolution_congr_f (hff T) h1,
      isParabolicClassicalSupersolution_congr_f (hff T) h2, h3, h4⟩

/-- **Lam–Lou, Theorem 5.2.2, part 1** (p. 101), in the form of the statement
`lamlou_thm_5_2_2_i` (with `u(·, 0) ≥ 0` and uniform convergence on `Ω`): "If `μ_1 ≥ 0`, then
`u(x, t) → 0` as `t → ∞`" for every nonnegative classical solution. -/
theorem lamlou_thm_5_2_2_i_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ :
    IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    {d : ℝ} (hd : 0 < d) {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix
        (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0 μ1)
    (hμ1_nonneg : 0 ≤ μ1) :
    ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T →
          IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
              ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
          IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X => -inwardUnitNormal
              Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
          IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
              -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
      (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
      TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω := by
  rintro u ⟨hu_c, hu⟩ h0
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨K, hK⟩ := hm
  have hμ1' := DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hm'm.symm hμ1
  have hff : ∀ T : ℝ, ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ (s : ℝ) (ξ : E),
      s * (m X.1 - s) = s * (m' X.1 - (fun _ => (1 : ℝ)) X.1 * s) := fun T X hX s ξ => by
    rw [hm'm hX.1, one_mul]
  have h := neumann_tendstoUniformlyOn_zero_of_principalEigenvalue_nonneg (g := fun _ => 1) hΩ hα
    hα1 hd hm'c ⟨K, Ch05.holderOnWith_congr hm'm hK⟩ continuousOn_const (fun _ _ => one_pos) hμ1'
    hμ1_nonneg u hu_c (fun T hT => ?_) (fun x hx => h0 x (subset_closure hx))
  · exact h.mono subset_closure
  obtain ⟨h1, h2, h3, h4⟩ := hu T hT
  exact ⟨isParabolicClassicalSubsolution_congr_f (hff T) h1,
    isParabolicClassicalSupersolution_congr_f (hff T) h2, h3, h4⟩

end ReactionDiffusionLib.LamLou.Internal.Ch05Par

end
