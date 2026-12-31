/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompLift
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.HolderSrc
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.HolderBall

/-!
# Hölder bound and compactness of the period map of (2.35) (internal)

Lam–Lou §2.3. `holderBall_of_src`: under an `EvolSetting` on `(0, T)`
(zero-order coefficient `0`) there is `Kc` such that every source solution `w` on `[0, T]` with
liftable initial value `u₀`, `‖u₀‖ ≤ B`, and continuous source `|F| ≤ G` has
`w(·, T) ∈ holderBall Ω̄ (e^{kT} (B + G T)) (Kc (B + G)) (2/3)`, a compact subset of `C(Ω̄)`
(`Ch02Evol.isCompact_holderBall`). Proof: `w = h + z` on `Ω̄ × [0, T]` (uniqueness
`IsSrcSol.eqOn`), `h` the homogeneous solution of `lift_solution` (Hölder bound
`Ch02Evol.holder_at_T`), `z` the zero-initial source solution with a Hölder bound
(`Ch03Per.exists_isSrcSol_zero_holder`); the sup bound is `IsSrcSol.abs_le`.

`IsCompSol.holderBall_at`: for the competition system with `|m|, |u_k| ≤ B` on
`Ω̄ × [0, T]` and liftable data the source of `u_i` is bounded by `G = |σ_i| B (3 B)`, so the
time-`T` values of all such solutions lie in one compact Hölder ball: the period map sends
bounded sets of nonnegative liftable data to precompact sets.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.holderBall_of_src`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.holderBall_at`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **Hölder bound at the final time for source solutions with liftable data.** See the module
docstring. -/
theorem holderBall_of_src
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p (fun _ => 0) p0) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (u₀ : C(closure Ω, ℝ)) (F w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (B G : ℝ), u₀ ∈ liftSet Ω β γ q T → ‖u₀‖ ≤ B → 0 ≤ G →
      ContinuousOn F (closure Ω ×ˢ Icc 0 T) → (∀ X ∈ closure Ω ×ˢ Icc 0 T, |F X| ≤ G) →
      IsSrcSol Ω a b p (fun _ => 0) p0 0 T F w → (∀ x : closure Ω, w (x, 0) = u₀ x) →
      ∀ v : C(closure Ω, ℝ), (∀ x : closure Ω, v x = w (x, T)) →
        v ∈ holderBall (closure Ω) (Real.exp (k * T) * (B + G * T)) (Kc * (B + G))
          (2 / 3) := by
  have hT := S.hT
  have hk := S.evol.hk
  obtain ⟨K1, hK1⟩ := holder_at_T S.ivp S.hΩ2 S.hΩ S.hΩb S.hq S.hT
  obtain ⟨K2, hK2⟩ := exists_isSrcSol_zero_holder S
  set R := Real.exp (k * T) with hR
  have hR0 : 0 < R := Real.exp_pos _
  refine ⟨|K1| * R + |K2|, by positivity, fun u₀ F w B G hu₀ hB hG hF hFG hw hw0 v hv => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  obtain ⟨u, ut, ux, uxx, g, U, hu, hpde, hbc, hg4, hUc, hUae, hsol, h0, hIm, -⟩ :=
    S.lift_solution hu₀
  obtain ⟨z, hz, hz0, hzh⟩ := hK2 F G hF hG hFG
  -- the homogeneous part
  have hsup : ∀ X ∈ closure Ω ×ˢ Icc 0 T, |(U X).re| ≤ R * ‖u₀‖ := by
    intro X hX
    have h1 := hsol.abs_le S.evol (norm_nonneg _) (fun y hy => by
      rw [h0 ⟨y, hy⟩, ← Real.norm_eq_abs]
      exact u₀.norm_coe_le_norm ⟨y, hy⟩) X.1 hX.1 X.2 hX.2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hR, Real.exp_le_exp, sub_zero]
    exact mul_le_mul_of_nonneg_left hX.2.2 hk
  have hnorm : ∀ X ∈ Ω ×ˢ Ioc 0 T, ‖U X‖ ≤ R * ‖u₀‖ := by
    intro X hX
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
    have : U X = ((U X).re : ℂ) := Complex.ext rfl (by simp [hIm X hXc])
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hsup X hXc
  have hhol := hK1 u ut ux uxx g U _ (by positivity) hu hpde hbc hg4 hUc hUae hnorm
  -- the decomposition `w = Re U + z`
  have hsum : IsSrcSol Ω a b p (fun _ => 0) p0 0 T F (fun X => (U X).re + z X) :=
    ((Ch03Per.IsEvolSol.isSrcSol hsol).add hz).congr_src fun X _ => zero_add _
  have hdec := IsSrcSol.eqOn S.evol hw hsum (fun x hx => by
    rw [hw0 ⟨x, hx⟩, h0 ⟨x, hx⟩, hz0 x hx, add_zero])
  have hwT : ∀ x : closure Ω, w ((x : EuclideanSpace ℝ (Fin N)), T) =
      (U ((x : EuclideanSpace ℝ (Fin N)), T)).re + z ((x : EuclideanSpace ℝ (Fin N)), T) :=
    fun x => hdec x x.2 T ⟨hT.le, le_rfl⟩
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [hv, hwT]
    have h1 := hw.abs_le S.evol (M := B) (G := G) hB0 hG
      (fun X hX => hFG X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩)
      (fun y hy => by
        rw [hw0 ⟨y, hy⟩, ← Real.norm_eq_abs]
        exact (u₀.norm_coe_le_norm ⟨y, hy⟩).trans hB) x x.2 T ⟨hT.le, le_rfl⟩
    rw [← hwT x, sub_zero] at *
    exact h1
  · rw [hv, hv, hwT, hwT]
    have hd : 0 ≤ dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) :=
      Real.rpow_nonneg dist_nonneg _
    have h1 := hhol x x.2 y y.2
    have h2 := hzh x x.2 y y.2
    have e : (U ((x : EuclideanSpace ℝ (Fin N)), T)).re + z ((x : EuclideanSpace ℝ (Fin N)), T) -
        ((U ((y : EuclideanSpace ℝ (Fin N)), T)).re + z ((y : EuclideanSpace ℝ (Fin N)), T)) =
        ((U ((x : EuclideanSpace ℝ (Fin N)), T)).re - (U ((y : EuclideanSpace ℝ (Fin N)), T)).re) +
        (z ((x : EuclideanSpace ℝ (Fin N)), T) - z ((y : EuclideanSpace ℝ (Fin N)), T)) := by ring
    rw [e]
    have hdist : dist x y = dist (x : EuclideanSpace ℝ (Fin N)) y := rfl
    rw [hdist]
    have hK1' : K1 * (R * ‖u₀‖) ≤ |K1| * R * (B + G) := by
      calc K1 * (R * ‖u₀‖) ≤ |K1| * (R * ‖u₀‖) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ |K1| * (R * (B + G)) := by gcongr; linarith
        _ = |K1| * R * (B + G) := by ring
    have hK2' : K2 * G ≤ |K2| * (B + G) :=
      mul_le_mul (le_abs_self _) (by linarith) hG (abs_nonneg _)
    calc _ ≤ |(U ((x : EuclideanSpace ℝ (Fin N)), T)).re -
            (U ((y : EuclideanSpace ℝ (Fin N)), T)).re| +
          |z ((x : EuclideanSpace ℝ (Fin N)), T) - z ((y : EuclideanSpace ℝ (Fin N)), T)| :=
          abs_add_le _ _
      _ ≤ K1 * (R * ‖u₀‖) * dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) +
          K2 * G * dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) := add_le_add h1 h2
      _ ≤ |K1| * R * (B + G) * dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) +
          |K2| * (B + G) * dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) := by
          gcongr
      _ = (|K1| * R + |K2|) * (B + G) * dist (x : EuclideanSpace ℝ (Fin N)) y ^ (2 / 3 : ℝ) := by
          ring

/-- **Compactness of the period map of the competition system.** See the module docstring. -/
theorem IsCompSol.holderBall_at
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (i : Fin 2)
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k (a i) (b i) (p i) (fun _ => 0)
      (p0 i)) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (u₀ : C(closure Ω, ℝ)) (B : ℝ),
      ContinuousOn m (closure Ω ×ˢ Icc 0 T) → IsCompSol Ω a b p p0 σ m 0 T u →
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, |m X| ≤ B ∧ ∀ l, |u l X| ≤ B) →
      u₀ ∈ liftSet Ω β γ q T → (∀ x : closure Ω, u i (x, 0) = u₀ x) →
      ∀ v : C(closure Ω, ℝ), (∀ x : closure Ω, v x = u i (x, T)) →
        v ∈ holderBall (closure Ω)
          (Real.exp (k * T) * (|B| + |σ i| * (3 * B ^ 2) * T))
          (Kc * (|B| + |σ i| * (3 * B ^ 2))) (2 / 3) := by
  obtain ⟨Kc, hKc, h⟩ := holderBall_of_src S
  refine ⟨Kc, hKc, fun σ m u u₀ B hm hu hB hu₀ hu0 v hv => ?_⟩
  have hF : ContinuousOn (fun X => compSrc σ m i X (fun l => u l X))
      (closure Ω ×ˢ Icc 0 T) :=
    (continuousOn_const.mul (hu i).cont).mul ((hm.sub (hu 0).cont).sub (hu 1).cont)
  have hu₀B : ‖u₀‖ ≤ |B| := by
    refine (ContinuousMap.norm_le _ (abs_nonneg B)).2 fun x => ?_
    rw [Real.norm_eq_abs, ← hu0 x]
    have hT := S.hT
    exact ((hB _ ⟨x.2, le_rfl, hT.le⟩).2 i).trans (le_abs_self B)
  refine h u₀ _ (u i) |B| _ hu₀ hu₀B (by positivity) hF (fun X hX => ?_) (hu i) hu0 v hv
  obtain ⟨h1, h2⟩ := hB X hX
  have hu0' := h2 0
  have hu1' := h2 1
  have hui := h2 i
  simp only [compSrc]
  rw [abs_mul, abs_mul]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h1
  have e3 : |m X - u 0 X - u 1 X| ≤ 3 * B := by
    rw [abs_le] at h1 hu0' hu1' ⊢
    constructor <;> linarith
  calc |σ i| * |u i X| * |m X - u 0 X - u 1 X| ≤ |σ i| * B * (3 * B) := by gcongr
    _ = |σ i| * (3 * B ^ 2) := by ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
