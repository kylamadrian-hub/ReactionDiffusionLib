/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.SysSub
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Internal.Comparison.Data
import ReactionDiffusionLib.LamLou.Internal.Comparison.Eigenvalue

/-!
# Lemmas 3.2.9 and 3.2.10 of Lam–Lou (internal form)

Generalized super- and subequilibria in the sense of Definition 1.2.2
(`IsObliqueGenSuperequilibrium`, `IsObliqueGenSubequilibrium`, any right-hand side `f`) give
local data `Comparison.IsSuperDatumAt`, `Comparison.IsSubDatumAt` at a point `x₀` for every `μ`
with `μ w(x₀) ≤ f(x₀, ·, ·)` (resp. `≥`). With the componentwise right-hand side
`∑_l c_{kl}(x) w_l(x) + λ w_k(x)`, `sys_le_of_superDatum` and `sys_le_of_subDatum` give
Lemmas 3.2.9 and 3.2.10.

`IsSysPrincipal` has, by definition, the body of
`IsObliqueSystemPrincipalEigenvalue`, and
`sys_lem_3_2_9`, `sys_lem_3_2_10` have the binders of `lamlou_lem_3_2_9`,
`lamlou_lem_3_2_10`, so that the results transfer by `Iff.rfl`.

## Main statements

* `isSuperDatumAt_of_genSuperequilibrium`, `isSubDatumAt_of_genSubequilibrium`
* `IsSysPrincipal`, `setting_sys_data`
* `sys_lem_3_2_9`, `sys_lem_3_2_10`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2, p. 10; Lemmas 3.2.9 and 3.2.10, pp. 65–66.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {N K : ℕ}

/-- **Generalized superequilibria give local supersolution data** at `x₀ ∈ Ω̄`, for every `μ`
with `μ w(x₀) ≤ f(x₀, s, ξ)` for all `s`, `ξ`. -/
theorem isSuperDatumAt_of_genSuperequilibrium {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩo : IsOpen Ω) {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    {f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsObliqueGenSuperequilibrium Ω a b c p p0 f w)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ closure Ω) {μ : ℝ}
    (hμ : ∀ s ξ, μ * w x₀ ≤ f x₀ s ξ) : IsSuperDatumAt Ω a b c p p0 μ w x₀ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, hL, hB⟩ := hw x₀ hx₀
  obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
  have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
  constructor
  · intro hx₀Ω η hη
    have hcont : ContinuousAt (nonDivergenceOp a b c θ') x₀ :=
      (continuousOn_nonDivergenceOp ha hb hc hθ'2).continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont η hη
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀Ω
    have hρ : 0 < min r (min r2 r3) := lt_min hr (lt_min hr2 hr3)
    have hρr : ball x₀ (min r (min r2 r3)) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρ2 : ∀ x ∈ ball x₀ (min r (min r2 r3)), dist x x₀ < r2 := fun x hx =>
      lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
    have hρΩ : ball x₀ (min r (min r2 r3)) ⊆ Ω := (ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans hr3Ω
    refine ⟨_, hρ, hρΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => ?_, hθx₀.trans hθ0, ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    · rw [(heq x (hρr hx)).eq_of_nhds]
      exact hwθ x ⟨hrV (hρr hx), subset_closure (hρΩ hx)⟩
    · rw [strongOp_classD]
      have h1 := hr2' (hρ2 x hx)
      rw [Real.dist_eq] at h1
      have h2 : μ * θ x₀ ≤ -nonDivergenceOp a b c θ x₀ := by
        rw [hθ0]; exact (hμ _ _).trans (hL hx₀Ω)
      rw [← nonDivergenceOp_congr a b c (heq x₀ (mem_ball_self hr)), ← hθx₀] at h2
      linarith [(abs_lt.1 h1).2]
  · intro hfr
    refine ⟨r, hr, θ', classD θ', hθ'2.continuous.continuousOn,
      fun i => (continuous_classD hθ'2 i).continuousOn, fun x _ => hasFDerivAt_classD hθ'2 x,
      fun x hx => ?_, hθx₀.trans hθ0, ?_⟩
    · rw [(heq x hx.2).eq_of_nhds]
      exact hwθ x ⟨hrV hx.2, hx.1⟩
    · simp only [classD]
      rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq, hθx₀]
      exact hB hfr

/-- **Generalized subequilibria give local subsolution data** at `x₀ ∈ Ω̄`, for every `μ`
with `f(x₀, s, ξ) ≤ μ w(x₀)` for all `s`, `ξ`. -/
theorem isSubDatumAt_of_genSubequilibrium {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩo : IsOpen Ω) {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    {f : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {w : EuclideanSpace ℝ (Fin N) → ℝ} (hw : IsObliqueGenSubequilibrium Ω a b c p p0 f w)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ closure Ω) {μ : ℝ}
    (hμ : ∀ s ξ, f x₀ s ξ ≤ μ * w x₀) : IsSubDatumAt Ω a b c p p0 μ w x₀ := by
  have hq1 : (1 : ℝ≥0∞) ≤ ((N + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  obtain ⟨V, hV, hx₀V, θ, hθ2, hwθ, hθ0, hL, hB⟩ := hw x₀ hx₀
  obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hx₀V hθ2
  have hθx₀ : θ' x₀ = θ x₀ := (heq x₀ (mem_ball_self hr)).eq_of_nhds
  constructor
  · intro hx₀Ω η hη
    have hcont : ContinuousAt (nonDivergenceOp a b c θ') x₀ :=
      (continuousOn_nonDivergenceOp ha hb hc hθ'2).continuousAt (closure_mem_nhds hΩo hx₀Ω)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont η hη
    obtain ⟨r3, hr3, hr3Ω⟩ := Metric.isOpen_iff.1 hΩo x₀ hx₀Ω
    have hρ : 0 < min r (min r2 r3) := lt_min hr (lt_min hr2 hr3)
    have hρr : ball x₀ (min r (min r2 r3)) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρ2 : ∀ x ∈ ball x₀ (min r (min r2 r3)), dist x x₀ < r2 := fun x hx =>
      lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_left _ _))
    have hρΩ : ball x₀ (min r (min r2 r3)) ⊆ Ω := (ball_subset_ball
      ((min_le_right _ _).trans (min_le_right _ _))).trans hr3Ω
    refine ⟨_, hρ, hρΩ, θ', classD θ', classD2 θ',
      hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
      fun x hx => ?_, hθx₀.trans hθ0, ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
    · rw [(heq x (hρr hx)).eq_of_nhds]
      exact hwθ x ⟨hrV (hρr hx), subset_closure (hρΩ hx)⟩
    · rw [strongOp_classD]
      have h1 := hr2' (hρ2 x hx)
      rw [Real.dist_eq] at h1
      have h2 : -nonDivergenceOp a b c θ x₀ ≤ μ * θ x₀ := by
        rw [hθ0]; exact (hL hx₀Ω).trans (hμ _ _)
      rw [← nonDivergenceOp_congr a b c (heq x₀ (mem_ball_self hr)), ← hθx₀] at h2
      linarith [(abs_lt.1 h1).1]
  · intro hfr
    refine ⟨r, hr, θ', classD θ', hθ'2.continuous.continuousOn,
      fun i => (continuous_classD hθ'2 i).continuousOn, fun x _ => hasFDerivAt_classD hθ'2 x,
      fun x hx => ?_, hθx₀.trans hθ0, ?_⟩
    · rw [(heq x hx.2).eq_of_nhds]
      exact hwθ x ⟨hrV hx.2, hx.1⟩
    · simp only [classD]
      rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq, hθx₀]
      exact hB hfr

/-- `λ₁` is a principal eigenvalue of (3.11) in the sense of Theorem 3.2.5 (the body of
`IsObliqueSystemPrincipalEigenvalue`). -/
@[expose] def IsSysPrincipal (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ)
    (b : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ)
    (p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ) (lam1 : ℝ) : Prop :=
  ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
    (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ1 k)
      (fun x => ∑ l, C x k l * φ1 l x + lam1 * φ1 k x)) ∧
    (∀ k, ∀ x ∈ closure Ω, 0 < φ1 k x) ∧
    (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun x => ∑ l, C x k l * φ l x + lam1 * φ k x)) →
        ∃ r : ℝ, ∀ k, ∀ x ∈ closure Ω, φ k x = r * φ1 k x) ∧
    (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (ψ k)
        (fun x => ∑ l, C x k l * ψ l x + lam1 * ψ k x + φ1 k x)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → μ ≠ (lam1 : ℂ) →
      lam1 + δ ≤ μ.re) ∧
    ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ k)
        (fun x => ∑ l, C x k l * φ l x + μ * φ k x)) →
      (∀ k, ∀ x ∈ closure Ω, 0 ≤ φ k x) → (∃ k, ∃ x ∈ Ω, φ k x ≠ 0) → μ = lam1

/-- The standing setting of the components in the form used by `sys_le_of_superDatum`. -/
theorem setting_sys_data {Ω : Set (EuclideanSpace ℝ (Fin N))} (hK : 1 ≤ K)
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)) :
    IsSmoothConnectedDomain Ω ∧ ∃ lamE B : ℝ, 0 < lamE ∧
      (∀ k, ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lamE * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a k x i j * ξ i * ξ j) ∧
      ∀ k, ∀ x ∈ Ω, (∀ i j, |a k x i j| ≤ B) ∧ ‖b k x‖ ≤ B ∧ |(0 : ℝ)| ≤ B := by
  refine ⟨(hset ⟨0, hK⟩).1, ?_⟩
  choose lamk Bk hlamk hell hB using fun k => setting_data (hset k)
  obtain ⟨lamE, hlamE, hle⟩ := exists_pos_le_of_pos lamk hlamk
  refine ⟨lamE, ∑ k, |Bk k|, hlamE, fun k x hx ξ => ?_, fun k x hx => ?_⟩
  · have h1 := hell k x hx ξ
    have h2 := mul_le_mul_of_nonneg_right (hle k) (sq_nonneg ‖ξ‖)
    linarith
  · have hk : Bk k ≤ ∑ k, |Bk k| := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |Bk k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    obtain ⟨h1, h2, h3⟩ := hB k x hx
    exact ⟨fun i j => (h1 i j).trans hk, h2.trans hk,
      by rw [abs_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩

/-- **Lam–Lou, Lemma 3.2.9** (internal form; binders of `lamlou_lem_3_2_9`). -/
theorem sys_lem_3_2_9 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (_hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (_hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) {lam1 : ℝ}
    (hlam1 : IsSysPrincipal Ω a b C p p0 lam1)
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hw_cont : ∀ k, ContinuousOn (w k) (closure Ω))
    (hw_pos : ∀ k, ∀ x ∈ closure Ω, 0 < w k x)
    (hw : ∀ k, IsObliqueGenSuperequilibrium Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)
      (fun x _ _ => ∑ l, C x k l * w l x + lam * w k x) (w k)) :
    lam ≤ lam1 := by
  obtain ⟨hΩ, lamE, B, hlamE, hell, hB⟩ := setting_sys_data hK hset
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨φ1, hφ1, hφ1pos, -⟩ := hlam1
  refine sys_le_of_superDatum hK hΩ hlamE hell hB hC
    (fun k l hkl x hx => by
      obtain ⟨ε, hε, h⟩ := hcoop k l hkl
      exact hε.le.trans (h x hx))
    (fun k => (hset k).2.2.2.2.2.1) (fun k => (hset k).2.2.2.2.2.2) hφ1 hφ1pos hw_cont hw_pos
    fun k x₀ hx₀ => ⟨(∑ l, C x₀ k l * w l x₀ + lam * w k x₀) / w k x₀,
      (div_mul_cancel₀ _ (hw_pos k x₀ hx₀).ne').ge,
      isSuperDatumAt_of_genSuperequilibrium hΩo (hset k).2.1 (hset k).2.2.1 (hset k).2.2.2.1
        (hw k) hx₀ fun _ _ => (div_mul_cancel₀ _ (hw_pos k x₀ hx₀).ne').le⟩

/-- **Lam–Lou, Lemma 3.2.10** (internal form; binders of `lamlou_lem_3_2_10`). -/
theorem sys_lem_3_2_10 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (_hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (_hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω))
    (hcoop : ∀ k l, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x k l) {lam1 : ℝ}
    (hlam1 : IsSysPrincipal Ω a b C p p0 lam1)
    {w : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} {lam : ℝ}
    (hw_cont : ∀ k, ContinuousOn (w k) (closure Ω))
    (hw_nonneg : ∀ k, ∀ x ∈ closure Ω, 0 ≤ w k x) (hw_ne : ∃ k, ∃ x ∈ closure Ω, w k x ≠ 0)
    (hw : ∀ k, IsObliqueGenSubequilibrium Ω (a k) (b k) (fun _ => 0) (p k) (p0 k)
      (fun x _ _ => ∑ l, C x k l * w l x + lam * w k x) (w k)) :
    lam1 ≤ lam := by
  obtain ⟨hΩ, lamE, B, hlamE, hell, hB⟩ := setting_sys_data hK hset
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨φ1, hφ1, hφ1pos, -⟩ := hlam1
  refine sys_le_of_subDatum hK hΩ hlamE hell hB hC
    (fun k l hkl x hx => by
      obtain ⟨ε, hε, h⟩ := hcoop k l hkl
      exact hε.le.trans (h x hx))
    (fun k => (hset k).2.2.2.2.2.1) (fun k => (hset k).2.2.2.2.2.2) hφ1 hφ1pos hw_cont
    hw_nonneg hw_ne
    fun k x₀ hx₀ hpos => ⟨(∑ l, C x₀ k l * w l x₀ + lam * w k x₀) / w k x₀,
      (div_mul_cancel₀ _ hpos.ne').le,
      isSubDatumAt_of_genSubequilibrium hΩo (hset k).2.1 (hset k).2.2.1 (hset k).2.2.2.1
        (hw k) hx₀ fun _ _ => (div_mul_cancel₀ _ hpos.ne').ge⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
