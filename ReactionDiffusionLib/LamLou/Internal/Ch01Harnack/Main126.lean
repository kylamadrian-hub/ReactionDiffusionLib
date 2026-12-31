/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Lagged

/-!
# The Harnack principle with a constant independent of `T` (internal)

`lamlou_126`, with exactly the type of `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_6`. For
`N ≥ 1` and `t < T`: the lagged inequality `u(z, t − ℓ) ≤ C u(y, t)` for all `z` (`lagged`) and
the forward bound `u(x, t) ≤ e^{Λ⁺ ℓ} sup_z u(z, t − ℓ)` (`mp_step`) give
`u(x, t) ≤ e^{Λ⁺ ℓ} C u(y, t)` (`same_time`); the case `t = T` follows by continuity. For
`N = 0` the space is a point; if `Ω` is not a smooth connected domain the setting is void.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.same_time`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.lamlou_126`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

open MeasureTheory Set Filter Metric Topology TauCeti TauCeti.PDE

/-- Passing an inequality to the limit `t ↑ T`. -/
theorem le_at_T {f g : ℝ → ℝ} {a T C : ℝ} (haT : a < T)
    (hf : ContinuousWithinAt f (Ioo a T) T) (hg : ContinuousWithinAt g (Ioo a T) T)
    (H : ∀ t ∈ Ioo a T, f t ≤ C * g t) : f T ≤ C * g T := by
  have hcl : T ∈ closure (Ioo a T) := by
    rw [closure_Ioo haT.ne]; exact ⟨haT.le, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl hf (continuousWithinAt_const.mul hg) H

/-- Continuity in time at `T` of `u(z, ·)`. -/
theorem cwa_time {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {a T : ℝ} (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) (ha : 0 ≤ a) (haT : a < T)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ Ω) :
    ContinuousWithinAt (fun t => u (z, t)) (Ioo a T) T :=
  ((hu.comp (Continuous.prodMk_right z).continuousOn fun _ ht => ⟨subset_closure hz, ht⟩) T
    ⟨by linarith, le_rfl⟩).mono fun _ ht => ⟨by linarith [ht.1], ht.2.le⟩

/-- **Same-time Harnack inequality for `t < T`**, `N ≥ 1`. -/
theorem same_time {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) (δ₁ : ℝ) (hδ₁ : 0 < δ₁) (lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ)
      (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), HData Ω T lam Λ κ ω a b p c p0 u →
      ∀ t : ℝ, δ₁ ≤ t → t < T → ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C * u (y, t) := by
  obtain ⟨ℓ, hℓ, hℓδ, C, hC, H⟩ := lagged hN hΩ κ hκ ω hω δ₁ hδ₁ lam Λ hlam
  refine ⟨Real.exp (max Λ 0 * ℓ) * C, by positivity, ?_⟩
  intro T a b p c p0 u hd t ht htT x hx y hy
  have hM : ∀ z ∈ Ω, u (z, t - ℓ) ≤ C * u (y, t) := fun z hz =>
    H T a b p c p0 u hd (t - ℓ) t (by linarith) (by linarith) (by linarith) htT z hz y hy
  have key := mp_step hΩ hd hlam hκ hω (τ := t - ℓ) (W := ℓ) (by linarith) hℓ.le
    (by linarith) hM x hx
  rw [sub_add_cancel] at key
  rwa [mul_assoc]

/-- **Lam–Lou, Theorem 1.2.6** (internal), with exactly the type of
`ReactionDiffusionLib.LamLou.lamlou_thm_1_2_6`. -/
theorem lamlou_126 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (δ₀ : ℝ) (hδ₀ : 0 < δ₀)
    (lam0 Λ κ : ℝ) (hlam0 : 0 < lam0) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, δ₀ ≤ T →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      IsParabolicObliqueSetting Ω T a b c p p0 →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0 (fun _ => 0) u →
      ∀ t ∈ Icc δ₀ T, ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C * u (y, t) := by
  by_cases hΩ : IsSmoothConnectedDomain Ω
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro T _ a b p c p0 hset
    obtain ⟨⟨hΩ', -⟩, -⟩ := hset
    exact absurd hΩ' hΩ
  rcases Nat.eq_zero_or_pos N with hN | hN
  · refine ⟨1, one_pos, ?_⟩
    intro T _ a b p c p0 _ _ _ _ _ u _ _ _ _ _ t _ x _ y _
    subst hN
    rw [Subsingleton.elim y x, one_mul]
  obtain ⟨C, hC, H⟩ := same_time hN hΩ κ hκ ω hω (δ₀ / 2) (by positivity) lam0 Λ hlam0
  refine ⟨C, hC, ?_⟩
  intro T hT a b p c p0 hset hell hbd hobl hmod u hu hsol hpos hBsub hBsup t ht x hx y hy
  obtain ⟨⟨-, -, hac, hbc, hcc, -⟩, -, hp0⟩ := hset
  have hd : HData Ω T lam0 Λ κ ω a b p c p0 u :=
    { ha := hac, hb := hbc, hc := hcc, hell := hell, hbd := hbd,
      hobl := fun X hX => ⟨(hobl X hX).1, (hobl X hX).2.1, hp0 X hX, (hobl X hX).2.2⟩,
      hmod := hmod, hu := hu, hsol := hsol, hpos := hpos, hBsub := hBsub, hBsup := hBsup }
  rcases ht.2.lt_or_eq with htT | htT
  · exact H T a b p c p0 u hd t (by linarith [ht.1]) htT x hx y hy
  · rw [htT]
    exact le_at_T (a := δ₀ / 2) (by linarith) (cwa_time hu (by positivity) (by linarith) hx)
      (cwa_time hu (by positivity) (by linarith) hy)
      fun t' ht' => H T a b p c p0 u hd t' ht'.1.le ht'.2 x hx y hy

end ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

end
