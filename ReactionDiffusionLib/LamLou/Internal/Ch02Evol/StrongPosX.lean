/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Bump
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Strong positivity of the period map on `X` (internal)

For `y ∈ X = closure (liftSet …)` with `y ≥ 0`, `y ≢ 0`: `periodOp y > 0` on `Ω̄`
(`periodOp_pos`). Proof: below `y` there is a nonzero bump `0 ≤ ψ ≤ y` with compact support in
`Ω` (a scaled `ContDiffBump` around a point of `Ω` where `y > 0`); `ψ` is liftable
(`mem_liftSet_of_compactSupport`), so `periodOp ψ > 0` by the strong positivity of class
solutions (`evolLin_pos`), and `periodOp (y − ψ) ≥ 0` by positivity on `X`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology Metric TauCeti TauCeti.PDE
open scoped ENNReal NNReal RealInnerProductSpace

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- A nonzero `C²` bump `0 ≤ ψ ≤ y` with compact support in `Ω` below a nonnegative `y ≢ 0`. -/
theorem exists_bump_le (hΩ : IsOpen Ω) (y : C(closure Ω, ℝ)) (hy : ∀ x, 0 ≤ y x)
    (hne : ∃ x, y x ≠ 0) :
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ω ∧ (∀ x : closure Ω, 0 ≤ ψ x ∧ ψ x ≤ y x) ∧ ∃ x : closure Ω, 0 < ψ x := by
  set f := PrincipalEigen.extendClosure Ω y with hf
  have hfc := PrincipalEigen.continuousOn_extendClosure y
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨x₀, hx₀, hfx₀⟩ := PrincipalEigen.exists_mem_ne_zero_of_continuousOn_closure hfc x₁.2
    (by rw [PrincipalEigen.extendClosure_of_mem y x₁.2]; exact hx₁)
  have hx₀c : x₀ ∈ closure Ω := subset_closure hx₀
  rw [PrincipalEigen.extendClosure_of_mem y hx₀c] at hfx₀
  set m := y ⟨x₀, hx₀c⟩ with hm
  have hm0 : 0 < m := lt_of_le_of_ne (hy _) (Ne.symm hfx₀)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  have hcw := hfc x₀ hx₀c
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨r₂, hr₂, hb₂⟩ := hcw (m / 2) (by positivity)
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  let B : ContDiffBump x₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun x => m / 2 * B x, contDiff_const.mul (B.contDiff (n := 2)),
    B.hasCompactSupport.mul_left, ?_, fun x => ⟨?_, ?_⟩, ⟨⟨x₀, hx₀c⟩, ?_⟩⟩
  · refine (tsupport_mul_subset_right).trans ?_
    rw [B.tsupport_eq]
    exact (closedBall_subset_ball (by simp only [B]; linarith [min_le_left r₁ r₂])).trans hb₁
  · exact mul_nonneg (by positivity) B.nonneg
  · by_cases hx : (x : EuclideanSpace ℝ (Fin N)) ∈ ball x₀ r₂
    · have h1 := hb₂ x.2 hx
      rw [PrincipalEigen.extendClosure_of_mem y x.2, PrincipalEigen.extendClosure_of_mem y hx₀c,
        Real.dist_eq] at h1
      have h2 : m / 2 * B x ≤ m / 2 := mul_le_of_le_one_right (by positivity) B.le_one
      have h3 := (abs_lt.1 h1).1
      have h4 : y ⟨x, x.2⟩ = y x := rfl
      linarith
    · have h0 : B x = 0 := B.zero_of_le_dist (by
        simp only [B]
        rw [mem_ball, not_lt] at hx
        linarith [min_le_right r₁ r₂])
      simp [h0, hy x]
  · simp only
    rw [B.one_of_mem_closedBall (mem_closedBall_self (by simp only [B]; positivity))]
    linarith

variable [CompactSpace (closure Ω)]

/-- **Strong positivity of the period map on `X`.** -/
theorem periodOp_pos (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (hΩc : IsSmoothConnectedDomain Ω) {lam0 Λ' κ' : ℝ} (hlam0 : 0 < lam0) (hκ' : 0 < κ')
    (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ') ∧ ‖b X‖ ≤ Λ' ∧ |c X| ≤ Λ')
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ' * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ' ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ' * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (y : absSpace (liftSet Ω β γ q T)) (hy : ∀ x, 0 ≤ (y : C(closure Ω, ℝ)) x)
    (hne : ∃ x, (y : C(closure Ω, ℝ)) x ≠ 0) (x : closure Ω) : 0 < periodOp S y x := by
  obtain ⟨ψ, hψ2, hψs, hψsupp, hψle, x₁, hψpos⟩ := exists_bump_le S.hΩ y hy hne
  have hmem := mem_liftSet_of_compactSupport S hψ2 hψs hψsupp
  set u : liftSet Ω β γ q T := ⟨_, hmem⟩ with hu
  set z : absSpace (liftSet Ω β γ q T) := y - absIncl _ u with hz
  have hz0 : ∀ x, 0 ≤ (z : C(closure Ω, ℝ)) x := fun x => by
    simp only [hz, Submodule.coe_sub, coe_absIncl, ContinuousMap.sub_apply, hu]
    exact sub_nonneg.2 (hψle x).2
  have hyz : y = absIncl _ u + z := by rw [hz]; abel
  have h1 : 0 < periodOp S (absIncl _ u) x := by
    rw [periodOp_coe]
    exact evolLin_pos S.evol hΩc S.hT hlam0 hκ' ω hω hell hbd ham hbm hcm hobl hmod
      (Submodule.inclusion S.liftSet_le_initSet u) (fun x => (hψle x).1)
      ⟨x₁, hψpos.ne'⟩ x
  have h2 := periodOp_nonneg S z hz0 x
  rw [hyz, map_add, ContinuousMap.add_apply]
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
