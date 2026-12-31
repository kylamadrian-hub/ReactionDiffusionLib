/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BepCore
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryChoice
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.L35Aux

/-!
# Expansion of positivity at a boundary point (internal)

At a boundary point `x'` with inward unit normal `ν`, trapped between the paraboloids
`⟪x − x', ν⟫ = ± K ‖x − x'‖²`, put `κ' = min κ 1`, `θ = κ'/4`, `z = x' + s ν`,
`ρ = s (1 + θ²/4)`, `η = θ²/4`. If the oblique vector `p` is within `κκ'/32` of an oblique
`P₀` at the boundary points of `B̄(x', 2θs)`, then (`dir_geom`, `norm_sub_le_of_trap`) the
hypotheses of `bep_core` hold with `e = P₀/|P₀|`, `μ = 2Λ`, and positivity of `v` on
`B(z, ρ/8)` at time `t₀` spreads to `Ω̄ ∩ B(x', θ s/4)` (`cutoff_ge_of_trap`): `bep_point`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bep_point`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The barrier radius `ρ = s (1 + θ²/4)`, `θ = min κ 1 / 4`. -/
@[expose] def bepRho (κ s : ℝ) : ℝ := s * (1 + (min κ 1 / 4) ^ 2 / 4)

/-- The margin `η = θ²/4`. -/
@[expose] def bepEta (κ : ℝ) : ℝ := (min κ 1 / 4) ^ 2 / 4

/-- For unit vectors, `‖d − e‖ ≤ 1` gives `⟪e, P⟫ ≥ ‖P‖/2` for `d = P/‖P‖`. -/
theorem inner_ge_half {e P : 𝔼} (he : ‖e‖ = 1) (hP : P ≠ 0)
    (hde : ‖‖P‖⁻¹ • P - e‖ ≤ 1) : ‖P‖ / 2 ≤ ⟪e, P⟫ := by
  have hPp : 0 < ‖P‖ := norm_pos_iff.2 hP
  have hd1 : ‖‖P‖⁻¹ • P‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hPp.ne']
  have h1 := @norm_sub_sq_real _ _ _ (‖P‖⁻¹ • P) e
  rw [hd1, he] at h1
  have h2 : ‖‖P‖⁻¹ • P - e‖ ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hde 2; simpa using this
  have h3 : 1 / 2 ≤ ⟪‖P‖⁻¹ • P, e⟫ := by nlinarith
  rw [real_inner_smul_left, real_inner_comm] at h3
  have := mul_le_mul_of_nonneg_left h3 hPp.le
  rw [← mul_assoc, mul_inv_cancel₀ hPp.ne', one_mul] at this
  linarith

/-- **Expansion of positivity at a boundary point.** -/
theorem bep_point (hN : 0 < n) {κ lam Λ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ Nb : ℝ, 1 ≤ Nb ∧ ∃ γ₁ : ℝ, 0 < γ₁ ∧
      ∀ (Ω : Set 𝔼) (x' : 𝔼) (r₀ K s t₀ k : ℝ) (P0 : 𝔼)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ)
        (Dv : 𝔼 × ℝ → 𝔼 →L[ℝ] ℝ),
      IsSmoothBoundedDomain Ω → x' ∈ frontier Ω → ‖inwardUnitNormal Ω x'‖ = 1 →
      (∀ x ∈ ball x' r₀, x ∈ closure Ω →
        -(K * ‖x - x'‖ ^ 2) ≤ ⟪x - x', inwardUnitNormal Ω x'⟫) →
      (∀ x ∈ ball x' r₀, K * ‖x - x'‖ ^ 2 < ⟪x - x', inwardUnitNormal Ω x'⟫ → x ∈ Ω) →
      0 < s → s ≤ 1 / 2 → s * K ≤ 1 / 4 → 3 * s ≤ r₀ → 0 ≤ k →
      CoeffBdOn ((Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
        Ioo t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb)) lam Λ a b c →
      (∀ X ∈ (frontier Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
          Ioc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb),
        κ * ‖p X‖ ≤ ⟪p X, -inwardUnitNormal Ω X.1⟫ ∧ κ ≤ ‖p X‖ ∧ 0 ≤ p0 X ∧
          p0 X ≤ Λ * ⟪p X, -inwardUnitNormal Ω X.1⟫) →
      κ ≤ ‖P0‖ → κ * ‖P0‖ ≤ ⟪P0, -inwardUnitNormal Ω x'⟫ →
      (∀ X ∈ (frontier Ω ∩ closedBall x' (2 * (min κ 1 / 4) * s)) ×ˢ
          Ioc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb), ‖p X - P0‖ ≤ κ * min κ 1 / 32) →
      ContinuousOn v (closure (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
        Icc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb)) →
      (∀ X ∈ closure (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
        Icc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb), 0 ≤ v X) →
      (∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
          Ioo t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb) →
        LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q' a b c (fun _ => 0)
          (fun X => -v X)) →
      ContinuousOn Dv (closure (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
        Ioc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb)) →
      (∀ X ∈ (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
          Ioc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb),
        HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ (frontier Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)) ×ˢ
          Ioc t₀ (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb),
        0 ≤ Dv X (p X) + p0 X * v X) →
      (∀ x ∈ closure (Ω ∩ ball (x' + s • inwardUnitNormal Ω x') (2 * bepRho κ s)),
        ‖x - (x' + s • inwardUnitNormal Ω x')‖ < bepRho κ s / 8 → k ≤ v (x, t₀)) →
      ∀ x ∈ closure Ω, ‖x - x'‖ < min κ 1 / 4 * s / 4 →
      ∀ t ∈ Icc (t₀ + bepRho κ s ^ 2 * (63 / 64 - bepEta κ / 2) / Nb)
        (t₀ + bepRho κ s ^ 2 * (63 / 64) / Nb), γ₁ * k ≤ v (x, t) := by
  obtain ⟨Nb, hNb1, γ₀, hγ₀, hcore⟩ := bep_core hN hlam hΛ (by positivity : (0 : ℝ) ≤ 2 * Λ)
  set κ' := min κ 1 with hκ'
  set θ := κ' / 4 with hθ
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := min_le_right _ _
  have hκ'κ : κ' ≤ κ := min_le_left _ _
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by linarith
  have hη0 : 0 < bepEta κ := by unfold bepEta; positivity
  have hη1 : bepEta κ ≤ 1 := by
    unfold bepEta
    have : (κ' / 4) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    linarith
  refine ⟨Nb, hNb1, γ₀ * bepEta κ ^ 4, by positivity, ?_⟩
  intro Ω x' r₀ K s t₀ k P0 a b p c p0 v Dv hΩ hx' hν hlow hin hs hs1 hsK hsr₀ hk hco hobl
    hP0 hP0ν hPP hvc hv0 hsub hDc hDd hBv hinit x hx hxx' t ht
  set ν := inwardUnitNormal Ω x' with hνdef
  set z := x' + s • ν with hz
  set ρ := bepRho κ s with hρdef
  have hρs : ρ = s * (1 + θ ^ 2 / 4) := rfl
  have hθ2 : θ ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hθ0.le (show θ ≤ 1 / 4 by linarith) 2
    linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  have hρ0 : 0 < ρ := by rw [hρs]; positivity
  have hsρ : s ≤ ρ := by rw [hρs]; exact le_mul_of_one_le_right hs.le (by linarith [sq_nonneg θ])
  have hρ1 : ρ ≤ 1 := by
    rw [hρs]
    calc s * (1 + θ ^ 2 / 4) ≤ (1 / 2) * 2 :=
          mul_le_mul hs1 (by linarith) (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hρs2 : ρ ≤ s * (1 + θ ^ 2 / 2) := by
    rw [hρs]; exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg θ]) hs.le
  have hP0p : 0 < ‖P0‖ := hκ.trans_le hP0
  set e : 𝔼 := ‖P0‖⁻¹ • P0 with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hP0p.ne']
  -- the target point
  have hxr₀ : x ∈ ball x' r₀ := by
    rw [mem_ball, dist_eq_norm]
    have : θ * s / 4 < r₀ := by
      have := mul_le_of_le_one_left hs.le hθ1
      linarith
    linarith
  have hcut := cutoff_ge_of_trap hs hθ0 hθ1 hsK hν (hlow x hxr₀ hx) hxx'
  rw [← hρs] at hcut
  have hxz2 : ‖x - z‖ ^ 2 ≤ ρ ^ 2 * (1 - bepEta κ) := by
    have h1 : ‖x - z‖ ^ 2 / ρ ^ 2 ≤ 1 - θ ^ 2 / 4 := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    have : bepEta κ = θ ^ 2 / 4 := rfl
    rw [this]; linarith
  have hxz : ‖x - z‖ ≤ ρ := by
    have h1 : ‖x - z‖ ^ 2 ≤ ρ ^ 2 :=
      hxz2.trans (mul_le_of_le_one_right (sq_nonneg ρ) (by linarith))
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0.le two_ne_zero).1 h1
  have hxcl : x ∈ closure (Ω ∩ ball z (2 * ρ)) :=
    closure_inter_closedBall_subset (by linarith) ⟨hx, by rw [mem_closedBall, dist_eq_norm]⟩
  refine hcore Ω z e ρ t₀ k (bepEta κ) a b p c p0 v Dv hΩ hρ0 hρ1 he1 hk hη0 hη1 hco ?_ ?_
    hvc hv0 hsub hDc hDd hBv hinit x hxcl hxz2 t ht
  · intro X hX
    obtain ⟨h1, h2, h3, -⟩ := hobl X hX
    refine ⟨?_, h3⟩
    have : κ * κ ≤ κ * ‖p X‖ := mul_le_mul_of_nonneg_left h2 hκ.le
    linarith [mul_pos hκ hκ]
  · intro X hX
    obtain ⟨⟨hyf, hyz⟩, hXt⟩ := hX
    set y := X.1 with hy
    have hyz' : ‖y - z‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hyz
    have hyG : y ∈ ball z (2 * ρ) := by
      rw [mem_ball, dist_eq_norm]; linarith
    obtain ⟨hPn, hP, hp00, hp0Λ⟩ := hobl X ⟨⟨hyf, hyG⟩, hXt⟩
    have hyx' : ‖y - x'‖ < r₀ := by
      have h1 : ‖y - x'‖ ≤ ‖y - z‖ + ‖z - x'‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub y z x'; linarith
      have h2 : ‖z - x'‖ = s := by
        rw [hz, add_sub_cancel_left, norm_smul, hν, Real.norm_of_nonneg hs.le, mul_one]
      have h3 := mul_le_mul_of_nonneg_left (show 1 + θ ^ 2 / 2 ≤ 1 + 1 / 32 by linarith) hs.le
      linarith
    have htr : ⟪y - x', ν⟫ ≤ K * ‖y - x'‖ ^ 2 := by
      by_contra hc
      push Not at hc
      have hyΩ := hin y (by rwa [mem_ball, dist_eq_norm]) hc
      rw [hΩ.isOpen.frontier_eq] at hyf
      exact hyf.2 hyΩ
    have hy2 := norm_sub_le_of_trap hs hθ0.le hθ1 hsK hν htr (hyz'.trans hρs2)
    have hPP' := hPP X ⟨⟨hyf, by rw [mem_closedBall, dist_eq_norm]; linarith⟩, hXt⟩
    obtain ⟨-, -, -, -, hn1⟩ := Ch01Hopf.exists_small_ball_at_frontier hΩ hyf one_pos
    have hρ2s : ρ ≤ 2 * s := by
      have := mul_le_mul_of_nonneg_left (show 1 + θ ^ 2 / 2 ≤ 2 by linarith) hs.le
      linarith
    obtain ⟨-, -, hdir⟩ := dir_geom (σ := 0) hs hκ'0 hκ'κ hn1 hP hP0 hPn hP0ν hPP' hy2
      (by linarith) (by positivity)
    rw [zero_smul, add_zero, ← hz] at hdir
    have hPp : 0 < ‖p X‖ := hκ.trans_le hP
    constructor
    · rw [real_inner_smul_left] at hdir
      have h1 : 0 < ‖p X‖⁻¹ * ⟪p X, y - z⟫ := lt_of_lt_of_le (by positivity) hdir
      rw [real_inner_comm]
      exact (pos_of_mul_pos_right h1 (inv_nonneg.2 hPp.le)).le
    · have hde : ‖‖p X‖⁻¹ • p X - e‖ ≤ 1 := by
        refine (norm_div_sub_div_le (norm_pos_iff.1 hPp) (norm_pos_iff.1 hP0p)).trans ?_
        rw [div_le_iff₀ hP0p]
        have : κ * κ' ≤ κ := mul_le_of_le_one_right hκ.le hκ'1
        linarith
      have hhalf := inner_ge_half he1 (norm_pos_iff.1 hPp) hde
      have hPnle : ⟪p X, -inwardUnitNormal Ω y⟫ ≤ ‖p X‖ := by
        have := real_inner_le_norm (p X) (-inwardUnitNormal Ω y)
        rwa [norm_neg, hn1, mul_one] at this
      have : Λ * ⟪p X, -inwardUnitNormal Ω y⟫ ≤ Λ * ‖p X‖ :=
        mul_le_mul_of_nonneg_left hPnle hΛ
      have := mul_le_mul_of_nonneg_left hhalf hΛ
      linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
