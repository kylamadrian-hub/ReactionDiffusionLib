/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryStrong
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryExcl
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.L35Aux
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution

/-!
# The boundary local maximum principle at one point (internal)

Húska 2006, Lemma 3.5, at a point `X = (x, t)` of `Q_{α₂ r}(X₀)`: with `s = r/3`,
`x̃ = x₀ + s n(x₀)`, `ρ = s (1 + θ²/4)` (`θ = min κ 1 / 4`), a backward time window
`[t₁, t₁ + ρ²] ∋ t` inside `(t₀ − r², t₀)`, and `F = {y ∈ B̄_ρ(x̃) : dist(y, Ωᶜ) ≥ σ}` for a small
`σ` (depending on `X` and `v`), `bdry_strong_lmp` applies: the lateral exclusion condition is
`bdry_excl` with `d = p/|p|` (oblique boundary condition `p · Dv + p⁰ v ≤ 0`, `p⁰, v ≥ 0`), the
uniform continuity of `Dv` near `∂Ω` and the continuity modulus `ω` of `p`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.lem35_point`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function Metric MeasureTheory Set Topology TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

/-- **The boundary local maximum principle at one point.** -/
theorem lem35_point {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩo : IsOpen Ω) {κ r₀ K δω : ℝ} {ω : ℝ → ℝ} (hκ : 0 < κ) (hr₀ : 0 < r₀)
    (hK : 1 ≤ K)
    (htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      (∀ x ∈ ball y r₀, x ∈ closure Ω → -(K * ‖x - y‖ ^ 2) ≤ ⟪x - y, inwardUnitNormal Ω y⟫) ∧
      (∀ x ∈ ball y r₀, K * ‖x - y‖ ^ 2 < ⟪x - y, inwardUnitNormal Ω y⟫ → x ∈ Ω) ∧
      (∀ x ∈ ball y r₀, ⟪x - y, inwardUnitNormal Ω y⟫ < -(K * ‖x - y‖ ^ 2) → x ∉ closure Ω))
    (hωs : ∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32)
    {lam0 Λ C : ℝ} {j : ℕ}
    (hstr : ∀ (ρ R' t₁ : ℝ) (c : EuclideanSpace ℝ (Fin N))
      (F : Set (EuclideanSpace ℝ (Fin N))) (Q : Set (EuclideanSpace ℝ (Fin N) × ℝ))
      (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (cc v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
      (Dv : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin N)) (t : ℝ),
      0 < ρ → ρ ≤ 1 → ρ ≤ R' → R' ≤ 8 / min κ 1 * ρ → IsCompact F → F ⊆ closedBall c ρ →
      IsOpen Q → F ×ˢ Icc t₁ (t₁ + ρ ^ 2) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |cc X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      AEStronglyMeasurable cc (volume.restrict Q) →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q a b cc (fun _ => 0) v →
      ContinuousOn v Q → ContinuousOn Dv Q →
      (∀ X ∈ Q, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      x ∈ F → t ∈ Icc t₁ (t₁ + ρ ^ 2) →
      ((1 / 2) * ((min κ 1 / 4) ^ 2 / 4) ^ 2) ^ (j + 1) ≤
        ((t - t₁) / ρ ^ 2 * (1 - ‖x - c‖ ^ 2 / ρ ^ 2) ^ 2) ^ (j + 1) →
      (∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ContDiff ℝ 2 (uncurry u) →
        (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), ‖fderiv ℝ (fun y => u y z.2) z.1 - Dv z‖ ≤ ε) →
        ∀ m : ℝ, ((1 / 2) * ((min κ 1 / 4) ^ 2 / 4) ^ 2) ^ (j + 1) * v (x, t) / 2 ≤ m →
        (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), cutoffV c ρ t₁ j u z.1 z.2 ≤ m) →
        ∀ y ∈ F, y ∉ interior F → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
        ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ < m / (8 * R') →
        m / 8 < cutoffV c ρ t₁ j u y τ →
        (∀ y' ∈ F, cutoffV c ρ t₁ j u y' τ ≤ cutoffV c ρ t₁ j u y τ + ⟪ξ, y' - y⟫) → False) →
      ENNReal.ofReal (v (x, t)) ≤ ENNReal.ofReal C *
        ENNReal.ofReal (ρ ^ (-((N : ℝ) + 2) / (((N : ℝ) + 1) / (j + 1)))) *
          eLpNorm (fun X => max (v X) 0) (ENNReal.ofReal (((N : ℝ) + 1) / (j + 1)))
            (volume.restrict (interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2))))
    {r : ℝ} (hr : 0 < r) (hrr₀ : r ≤ r₀ / 2) (hrK : r ≤ 3 / (4 * K)) (hrδ : r < δω)
    (hr1 : r ≤ 1) (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ) (hX₀ : x₀ ∈ frontier Ω)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hell : ∀ X ∈ (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀,
      (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j)
      (volume.restrict ((Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i)
      (volume.restrict ((Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀)))
    (hcm : AEStronglyMeasurable c
      (volume.restrict ((Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀)))
    (hobl : ∀ X ∈ (frontier Ω ∩ closedBall x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ (frontier Ω ∩ closedBall x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀,
      ∀ Y ∈ (frontier Ω ∩ closedBall x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (hv : ContinuousOn v (closure ((Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀)))
    (hv0 : ∀ X ∈ (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀, 0 ≤ v X)
    (hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) v)
    (hB : LamLou.IsParabolicClassicalBoundarySubsolution (Ω ∩ ball x₀ r)
      (Ioo (t₀ - r ^ 2) t₀) (Ioo (t₀ - r ^ 2) t₀) ((frontier Ω ×ˢ univ).indicator p)
      ((frontier Ω ×ˢ univ).indicator p0) (fun _ => 0) v)
    (x : EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hX : (x, t) ∈ (Ω ∩ ball x₀ (min κ 1 / 4 / 12 * r)) ×ˢ
      Ioo (t₀ - (min κ 1 / 4 / 12 * r) ^ 2) t₀) :
    ENNReal.ofReal (v (x, t)) ≤ ENNReal.ofReal C *
      ENNReal.ofReal ((r / 3 * (1 + (min κ 1 / 4) ^ 2 / 4)) ^
        (-((N : ℝ) + 2) / (((N : ℝ) + 1) / (j + 1)))) *
      eLpNorm v (ENNReal.ofReal (((N : ℝ) + 1) / (j + 1)))
        (volume.restrict ((Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀)) := by
  classical
  rcases le_or_gt (v (x, t)) 0 with hvX | hvX
  · rw [ENNReal.ofReal_eq_zero.2 hvX]; exact zero_le
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = min κ 1 := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = κ' / 4 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = r / 3 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = s * (1 + θ ^ 2 / 4) := ⟨_, rfl⟩
  have hκ'0 : 0 < κ' := hκ' ▸ lt_min hκ one_pos
  have hκ'1 : κ' ≤ 1 := hκ' ▸ min_le_right _ _
  have hκ'κ : κ' ≤ κ := hκ' ▸ min_le_left _ _
  obtain ⟨hs0, hθ0, hθ1, hsK, hsρ, hρ2s, hρ1, hrr, hρsr, hθs, hρ0⟩ :=
    l35_arith hr hκ'0 hκ'1 hK hrK hr1 hs hθ hρ
  have hK0 : 0 < K := by linarith
  have hr3 : r = 3 * s := by rw [hs]; ring
  have hαr : min κ 1 / 4 / 12 * r = θ * s / 4 := by rw [hθ, hs, hκ']; ring
  rw [hαr] at hX
  obtain ⟨⟨hxΩ, hxb⟩, htl, htu⟩ := hX
  have hgoalρ : r / 3 * (1 + (min κ 1 / 4) ^ 2 / 4) = ρ := by rw [hρ, hs, hθ, hκ']
  rw [hgoalρ]
  -- boundary data
  obtain ⟨hBc, Du, hDuc, hDuD, hDuB⟩ := hB
  have hne : (Ωᶜ).Nonempty := ⟨x₀, by rw [hΩo.frontier_eq] at hX₀; exact hX₀.2⟩
  set U := (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ with hU
  have hUo : IsOpen U := (hΩo.inter isOpen_ball).prod isOpen_Ioo
  set ν₀ := inwardUnitNormal Ω x₀ with hν₀def
  obtain ⟨hν₀, htrlow₀, htrin₀, -⟩ := htrap x₀ hX₀
  set xc := x₀ + s • ν₀ with hxc
  have hxcx₀ : ‖xc - x₀‖ = s := by
    rw [hxc, add_sub_cancel_left, norm_smul, hν₀, mul_one, Real.norm_of_nonneg hs0.le]
  set R' := 8 / κ' * ρ with hR'
  have hR'0 : 0 < R' := by positivity
  have hρR' : ρ ≤ R' := by
    rw [hR']
    have : 1 ≤ 8 / κ' := by rw [le_div_iff₀ hκ'0]; linarith
    exact le_mul_of_one_le_left hρ0.le this
  set γ := s * κ' / 8 with hγ
  have hγ0 : 0 < γ := by positivity
  have hρR : ρ ^ 2 ≤ 2 * γ * R' := by
    have e : 2 * γ * R' = 2 * s * ρ := by rw [hγ, hR']; field_simp
    have := mul_le_mul_of_nonneg_right hρ2s hρ0.le
    rw [e, sq]; linarith
  set η₀ := ((1 / 2) * (θ ^ 2 / 4) ^ 2) ^ (j + 1) with hη₀
  have hη₀0 : 0 < η₀ := by positivity
  set m₀ := η₀ * v (x, t) / 2 with hm₀
  have hm₀0 : 0 < m₀ := by positivity
  set δ := γ * m₀ / (4 * ρ ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the time window `[t₁, t₁ + ρ²]`
  set t₁ := min (t + ρ ^ 2 / 2) ((t + t₀) / 2) - ρ ^ 2 with ht₁
  have hT : t₁ + ρ ^ 2 = min (t + ρ ^ 2 / 2) ((t + t₀) / 2) := by rw [ht₁]; ring
  have hTt : t < t₁ + ρ ^ 2 := by
    rw [hT]; exact lt_min (by linarith [sq_pos_of_pos hρ0]) (by linarith)
  have hTt₀ : t₁ + ρ ^ 2 < t₀ := by
    rw [hT]; exact (min_le_right _ _).trans_lt (by linarith)
  have htt₁ : ρ ^ 2 / 2 ≤ t - t₁ := by
    have := min_le_left (t + ρ ^ 2 / 2) ((t + t₀) / 2)
    rw [ht₁]; linarith
  have ht₁r : t₀ - r ^ 2 < t₁ := by
    have h1 : t₁ ≥ t - ρ ^ 2 := by linarith
    linarith
  have hIcc : Icc t₁ (t₁ + ρ ^ 2) ⊆ Ioo (t₀ - r ^ 2) t₀ :=
    fun τ hτ => ⟨ht₁r.trans_le hτ.1, hτ.2.trans_lt hTt₀⟩
  -- uniform continuity of `Du` near `x₀`
  set Kc := (closure Ω ∩ closedBall x₀ s) ×ˢ Icc t₁ (t₁ + ρ ^ 2) with hKc
  have hKcc : IsCompact Kc :=
    ((isCompact_closedBall x₀ s).inter_left isClosed_closure).prod isCompact_Icc
  have hKcU : Kc ⊆ closure (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ :=
    prod_mono (closure_inter_closedBall_subset (by linarith)) hIcc
  obtain ⟨σu, hσu, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hKcc.uniformContinuousOn_of_continuous (hDuc.mono hKcU)) (δ / 2) (half_pos hδ0)
  -- the parameter `σ`
  have hxd : 0 < infDist x Ωᶜ := by
    have hcl : IsClosed Ωᶜ := hΩo.isClosed_compl
    exact (hcl.notMem_iff_infDist_pos hne).1 (fun h => h hxΩ)
  set ρ₀ := min (1 / (2 * K)) (r₀ / 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  set σ := min (min (infDist x Ωᶜ) (ρ₀ / 2)) (min (σu / 2) (s * κ' ^ 2 / 64)) with hσ
  have hσ0 : 0 < σ := lt_min (lt_min hxd (by positivity)) (lt_min (by positivity) (by positivity))
  have hσx : σ ≤ infDist x Ωᶜ := (min_le_left _ _).trans (min_le_left _ _)
  have hσρ₀ : σ < ρ₀ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hσu' : σ < σu := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hσθ : σ ≤ s * κ' ^ 2 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  have hσθ' : σ ≤ s * θ ^ 2 / 4 := by rw [hθ]; linarith
  have hσκ : σ ≤ s * κ' / 8 := by
    have h1 : κ' ^ 2 ≤ κ' := pow_le_of_le_one hκ'0.le hκ'1 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hs0.le
    linarith
  -- the set `F`
  set F := bdrySet Ω xc ρ σ with hF
  have hFc : IsCompact F := isCompact_bdrySet Ω xc ρ σ
  have hFΩ : F ⊆ Ω := bdrySet_subset xc ρ hσ0
  have hFb : F ⊆ ball x₀ r := by
    intro z hz
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖z - xc‖ ≤ ρ := by rw [← dist_eq_norm]; exact hz.1
    calc ‖z - x₀‖ = ‖(z - xc) + (xc - x₀)‖ := by congr 1; abel
      _ ≤ ‖z - xc‖ + ‖xc - x₀‖ := norm_add_le _ _
      _ < r := by rw [hxcx₀]; linarith
  have hcut : θ ^ 2 / 4 ≤ 1 - ‖x - xc‖ ^ 2 / ρ ^ 2 := by
    have hxr₀ : x ∈ ball x₀ r₀ := by
      rw [mem_ball, dist_eq_norm]
      have : ‖x - x₀‖ < θ * s / 4 := by rw [← dist_eq_norm]; exact hxb
      have h2 := mul_le_mul_of_nonneg_right hθ1 hs0.le
      linarith
    have h := cutoff_ge_of_trap hs0 hθ0 (by linarith) hsK hν₀
      (htrlow₀ x hxr₀ (subset_closure hxΩ)) (by rw [← dist_eq_norm]; exact hxb)
    rwa [← hρ] at h
  have hxF : x ∈ F := by
    refine ⟨?_, hσx⟩
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖x - xc‖ ^ 2 / ρ ^ 2 ≤ 1 := by have := sq_nonneg θ; linarith
    rw [div_le_one (by positivity)] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hρ0.le (by norm_num : (2 : ℕ) ≠ 0)).1
      (by linarith)
  set Cyl := F ×ˢ Icc t₁ (t₁ + ρ ^ 2) with hCyl
  have hCylU : Cyl ⊆ U := prod_mono (subset_inter hFΩ hFb) hIcc
  obtain ⟨Q, hQo, hCylQ, hQcl, hQc⟩ :=
    exists_open_between_and_isCompact_closure (hFc.prod isCompact_Icc) hUo hCylU
  have hQU : Q ⊆ U := subset_closure.trans hQcl
  have hres : volume.restrict Q ≤ volume.restrict U := Measure.restrict_mono hQU le_rfl
  have hUcl : U ⊆ closure (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ :=
    prod_mono subset_closure le_rfl
  -- the bound `η₀ ≤ …`
  have hη : ((1 / 2) * ((min κ 1 / 4) ^ 2 / 4) ^ 2) ^ (j + 1) ≤
      ((t - t₁) / ρ ^ 2 * (1 - ‖x - xc‖ ^ 2 / ρ ^ 2) ^ 2) ^ (j + 1) := by
    rw [← hκ', ← hθ]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 / 2 ≤ (t - t₁) / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : (θ ^ 2 / 4) ^ 2 ≤ (1 - ‖x - xc‖ ^ 2 / ρ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcut 2
    exact mul_le_mul h1 h2 (by positivity) (by linarith)
  -- the interior uniform ball and the direction field
  have hib : ∀ y ∈ frontier Ω, ball (y + ρ₀ • inwardUnitNormal Ω y) ρ₀ ⊆ Ω := fun y hy =>
    ball_subset_of_trap hK0 hρ₀0 (min_le_left _ _) (min_le_right _ _) (htrap y hy).1
      (htrap y hy).2.2.1
  have htrap' : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      ∀ z ∈ ball y r₀, ⟪z - y, inwardUnitNormal Ω y⟫ < -(K * ‖z - y‖ ^ 2) → z ∉ closure Ω :=
    fun y hy => ⟨(htrap y hy).1, (htrap y hy).2.2.2⟩
  have hexcl : ∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ, ContDiff ℝ 2 (uncurry u) →
      (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), ‖fderiv ℝ (fun y => u y z.2) z.1 - Du z‖ ≤ ε) →
      ∀ m : ℝ, ((1 / 2) * ((min κ 1 / 4) ^ 2 / 4) ^ 2) ^ (j + 1) * v (x, t) / 2 ≤ m →
      (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), cutoffV xc ρ t₁ j u z.1 z.2 ≤ m) →
      ∀ y ∈ F, y ∉ interior F → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
      ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ < m / (8 * R') →
      m / 8 < cutoffV xc ρ t₁ j u y τ →
      (∀ y' ∈ F, cutoffV xc ρ t₁ j u y' τ ≤ cutoffV xc ρ t₁ j u y τ + ⟪ξ, y' - y⟫) →
        False := by
    refine ⟨δ / 2, half_pos hδ0, fun u hu hgr m hm _ => ?_⟩
    have hmm : m₀ ≤ m := by rw [hm₀, hη₀, hθ, hκ']; exact hm
    have hδm : 4 * ρ ^ 2 * δ ≤ γ * m := by
      have e : 4 * ρ ^ 2 * δ = γ * m₀ := by rw [hδ]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hmm hγ0.le
    refine bdry_excl j hΩo hne hσ0 hσρ₀ hr₀ hK0 hρ0 hγ0 hR'0 hρR hδ0.le hδm hu htrap' hib ?_
    intro y hyf hyc hzF τ hτ
    set n := inwardUnitNormal Ω y with hn
    have hn1 : ‖n‖ = 1 := (htrap y hyf).1
    have hyc' : ‖y - xc‖ ≤ s * (1 + θ ^ 2 / 2) := by
      have : ρ + σ ≤ s * (1 + θ ^ 2 / 2) := by rw [hρ]; linarith
      linarith
    have hsθ2 : s * θ ^ 2 ≤ s / 16 := by
      have h1 : θ ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hθ0.le hθ1 2
      have h2 := mul_le_mul_of_nonneg_left h1 hs0.le
      linarith
    have hsκ1 : s * κ' ≤ s := mul_le_of_le_one_right hs0.le hκ'1
    have hyx₀3 : ‖y - x₀‖ ≤ 3 * s := by
      calc ‖y - x₀‖ = ‖(y - xc) + (xc - x₀)‖ := by congr 1; abel
        _ ≤ ‖y - xc‖ + ‖xc - x₀‖ := norm_add_le _ _
        _ ≤ 3 * s := by rw [hxcx₀]; linarith
    have hyr₀ : y ∈ ball x₀ r₀ := by rw [mem_ball, dist_eq_norm]; linarith
    have hyΩ : y ∉ Ω := by rw [hΩo.frontier_eq] at hyf; exact hyf.2
    have htr : ⟪y - x₀, ν₀⟫ ≤ K * ‖y - x₀‖ ^ 2 := by
      by_contra h; push Not at h; exact hyΩ (htrin₀ y hyr₀ h)
    have hy0 := norm_sub_le_of_trap hs0 hθ0.le (by linarith) hsK hν₀ htr hyc'
    have hyr : ‖y - x₀‖ ≤ r := by linarith
    have hτ' : τ ∈ Ioo (t₀ - r ^ 2) t₀ := hIcc (Ioc_subset_Icc_self hτ)
    have hYm : (y, τ) ∈ (frontier Ω ∩ closedBall x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ :=
      ⟨⟨hyf, by rw [mem_closedBall, dist_eq_norm]; exact hyr⟩, hτ'⟩
    have hX₀m : (x₀, τ) ∈ (frontier Ω ∩ closedBall x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ :=
      ⟨⟨hX₀, mem_closedBall_self hr.le⟩, hτ'⟩
    obtain ⟨hPn, hP, hp0, -⟩ := hobl (y, τ) hYm
    obtain ⟨hP0ν, hP0, -, -⟩ := hobl (x₀, τ) hX₀m
    have hPP : ‖p (y, τ) - p (x₀, τ)‖ ≤ κ * κ' / 32 := by
      have hd : dist (y, τ) (x₀, τ) = ‖y - x₀‖ := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm]; exact max_eq_left (norm_nonneg _)
      rcases eq_or_lt_of_le (norm_nonneg (y - x₀)) with h | h
      · have hyx : y = x₀ := sub_eq_zero.1 (norm_eq_zero.1 h.symm)
        rw [hyx, sub_self, norm_zero]; positivity
      · have h5 := (hmod _ hYm _ hX₀m).1
        rw [hd] at h5
        refine h5.trans ?_
        rw [hκ']
        exact (hωs _ h (by linarith)).le
    obtain ⟨hd1, hdn, hdγ⟩ := dir_geom (P := p (y, τ)) (P0 := p (x₀, τ)) hs0 hκ'0 hκ'κ hn1
      hP hP0 hPn hP0ν hPP (by rw [← hθ]; exact hy0) (by linarith) hσκ
    refine ⟨_, hd1, hdn, hdγ, ?_⟩
    -- the derivative along `d`
    set z := y + σ • n with hz
    have hzy : ‖z - y‖ = σ := by
      rw [hz, add_sub_cancel_left, norm_smul, hn1, mul_one, Real.norm_of_nonneg hσ0.le]
    have hyK : (y, τ) ∈ Kc :=
      ⟨⟨frontier_subset_closure hyf, by rw [mem_closedBall, dist_eq_norm]; linarith⟩,
        Ioc_subset_Icc_self hτ⟩
    have hzK : (z, τ) ∈ Kc := by
      refine ⟨⟨subset_closure (hFΩ hzF), ?_⟩, Ioc_subset_Icc_self hτ⟩
      rw [mem_closedBall, dist_eq_norm]
      calc ‖z - x₀‖ = ‖(z - y) + (y - x₀)‖ := by congr 1; abel
        _ ≤ ‖z - y‖ + ‖y - x₀‖ := norm_add_le _ _
        _ ≤ s := by rw [hzy]; linarith
    have h1 : ‖Du (z, τ) - Du (y, τ)‖ ≤ δ / 2 := by
      have hdist : dist (z, τ) (y, τ) < σu := by
        rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_left (norm_nonneg _), hzy]
        exact hσu'
      rw [← dist_eq_norm]; exact (hunif _ hzK _ hyK hdist).le
    have h2 := hgr (z, τ) ⟨hzF, Ioc_subset_Icc_self hτ⟩
    have hyU : (y, τ) ∈ frontier (Ω ∩ ball x₀ r) ×ˢ Ioo (t₀ - r ^ 2) t₀ :=
      ⟨frontier_inter_ball_subset hΩo hyf (mem_ball.2 (by rw [dist_eq_norm]; linarith)), hτ'⟩
    have hBy := hDuB (y, τ) hyU
    have hmem : (y, τ) ∈ frontier Ω ×ˢ (univ : Set ℝ) := ⟨hyf, mem_univ _⟩
    rw [indicator_of_mem hmem, indicator_of_mem hmem] at hBy
    have hvy : 0 ≤ v (y, τ) := by
      refine nonneg_of_mem_closure hv hv0 ?_
      rw [hU, closure_prod_eq]
      exact ⟨frontier_subset_closure hyU.1, subset_closure hτ'⟩
    have h3 := dir_sign hBy hp0 hvy
    have h4 := deriv_dir_le hd1 h2 h1 h3
    linarith
  -- apply the local maximum principle on `F × [t₁, t₁ + ρ²]`
  have key := hstr ρ R' t₁ xc F Q a b c v Du x t hρ0 hρ1 hρR' (by rw [hR', hκ'])
    hFc (bdrySet_subset_closedBall Ω xc ρ σ) hQo hCylQ
    (fun X hX => hell X (hQU hX)) (fun X hX => hbd X (hQU hX))
    (fun i k => (ham i k).mono_measure hres) (fun i => (hbm i).mono_measure hres)
    (hcm.mono_measure hres) (hsub Q hQo hQc hQcl) (hv.mono (hQU.trans subset_closure))
    (hDuc.mono (hQU.trans hUcl)) (fun X hX => hDuD X (hQU hX)) hxF ⟨by linarith, hTt.le⟩
    hη hexcl
  refine key.trans ?_
  gcongr
  have hUm : MeasurableSet U := hUo.measurableSet
  have hOU : interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2) ⊆ U :=
    (Set.prod_mono interior_subset Ioc_subset_Icc_self).trans hCylU
  calc eLpNorm (fun X => max (v X) 0) (ENNReal.ofReal (((N : ℝ) + 1) / (j + 1)))
        (volume.restrict (interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2)))
      ≤ eLpNorm (fun X => max (v X) 0) (ENNReal.ofReal (((N : ℝ) + 1) / (j + 1)))
        (volume.restrict U) := eLpNorm_mono_measure _ (Measure.restrict_mono hOU le_rfl)
    _ = eLpNorm v (ENNReal.ofReal (((N : ℝ) + 1) / (j + 1))) (volume.restrict U) :=
        eLpNorm_congr_ae (ae_restrict_of_forall_mem hUm fun X hX => max_eq_left (hv0 X hX))

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
