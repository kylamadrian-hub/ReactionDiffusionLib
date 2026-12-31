/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryGeom
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ContactPDE
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The lateral exclusion condition near an oblique boundary (internal)

For the set `F = {x ∈ B̄_ρ(c) : dist(x, Ωᶜ) ≥ σ}` and the localized function
`v = cutoffV c ρ t₁ j u`, the lateral exclusion condition of `domain_abp` holds provided that at
every boundary point `y` near `c` there is a unit direction `d` pointing out of `Ω`
(`⟪d, n(y)⟫ < 0`) along which the cutoff decreases at the rate `⟪d, y + σ n(y) − c⟫ ≥ γ` while
`u` increases at most at the rate `δ` (`D_x u(y + σ n(y)) d ≤ δ`), and `4 ρ² δ ≤ γ m`,
`ρ² ≤ 2 γ R'`. This is where the oblique boundary condition `p · Du + p⁰ u ≤ 0` enters (with
`d = p/|p|`, Húska 2006, proof of Lemma 3.5: `M* w ≥ 0` on `S ∩ ∂P`, p. 551).

A contact point `x ∈ F \ interior F` with `v(x) > m/8` satisfies `‖x − c‖ < ρ` and
`dist(x, Ωᶜ) = σ`, so `x = y + σ n(y)` (`exists_frontier_eq_add_smul`), and the segment from `x`
in the direction `−d` stays in `F` (`ball_sub_smul_subset`); Fermat's principle on this segment
gives `D v(x) d ≥ −‖ξ‖`, while the cutoff gives
`D v(x) d ≤ −(2j + 2)(2γ/ρ²) v(x) + δ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bdry_excl`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Function Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- The approximating spatial set `F = {x ∈ B̄_ρ(c) : σ ≤ dist(x, Ωᶜ)}`. -/
@[expose] def bdrySet (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N))
    (ρ σ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x ∈ closedBall c ρ ∧ σ ≤ infDist x Ωᶜ}

theorem isCompact_bdrySet (Ω : Set (EuclideanSpace ℝ (Fin N))) (c : EuclideanSpace ℝ (Fin N))
    (ρ σ : ℝ) : IsCompact (bdrySet Ω c ρ σ) := by
  refine (isCompact_closedBall c ρ).of_isClosed_subset ?_ fun x hx => hx.1
  exact isClosed_closedBall.inter (isClosed_le continuous_const (continuous_infDist_pt _))

theorem bdrySet_subset_closedBall (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (c : EuclideanSpace ℝ (Fin N)) (ρ σ : ℝ) : bdrySet Ω c ρ σ ⊆ closedBall c ρ :=
  fun _ hx => hx.1

theorem bdrySet_subset {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : EuclideanSpace ℝ (Fin N))
    (ρ : ℝ) {σ : ℝ} (hσ : 0 < σ) : bdrySet Ω c ρ σ ⊆ Ω := by
  intro x hx
  by_contra h
  have := infDist_zero_of_mem (show x ∈ Ωᶜ from h)
  linarith [hx.2]

/-- Points of `F` outside its interior with `‖x − c‖ < ρ` are at distance exactly `σ`. -/
theorem infDist_eq_of_not_mem_interior {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {c x : EuclideanSpace ℝ (Fin N)} {ρ σ : ℝ} (hx : x ∈ bdrySet Ω c ρ σ)
    (hxi : x ∉ interior (bdrySet Ω c ρ σ)) (hxc : ‖x - c‖ < ρ) : infDist x Ωᶜ = σ := by
  refine le_antisymm ?_ hx.2
  by_contra hlt
  push Not at hlt
  apply hxi
  rw [mem_interior]
  refine ⟨{z | dist z c < ρ ∧ σ < infDist z Ωᶜ}, fun z hz => ⟨mem_closedBall.2 hz.1.le, hz.2.le⟩,
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_infDist_pt _)), ?_, hlt⟩
  rwa [dist_eq_norm]

theorem contDiff_slice' {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hu : ContDiff ℝ 2 (uncurry u))
    (t : ℝ) : ContDiff ℝ 2 (fun y => u y t) :=
  hu.comp (contDiff_id.prodMk contDiff_const)

/-- The derivative of the spatial slice of the cutoff. -/
theorem hasFDerivAt_cutoffV_slice {c : EuclideanSpace ℝ (Fin N)} {ρ t₁ τ : ℝ} (j : ℕ)
    {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin N)}
    {L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ} (hu : HasFDerivAt (fun y => u y τ) L x) :
    ∃ L' : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ, HasFDerivAt (fun y => cutoffV c ρ t₁ j u y τ) L' x ∧
      ∀ w, L' w = ((τ - t₁) / ρ ^ 2) ^ (j + 1) *
        (((2 * j + 2 : ℕ) : ℝ) * (1 - ‖x - c‖ ^ 2 / ρ ^ 2) ^ (2 * j + 1) * u x τ *
            (-(2 / ρ ^ 2) * ⟪x - c, w⟫) +
          (1 - ‖x - c‖ ^ 2 / ρ ^ 2) ^ (2 * j + 2) * L w) := by
  have hn := ((hasFDerivAt_id x).sub_const c).norm_sq
  have hζ := (hn.const_mul ((ρ ^ 2)⁻¹)).const_sub 1
  have hp := ((hζ.pow (2 * j + 2)).mul hu).const_mul (((τ - t₁) / ρ ^ 2) ^ (j + 1))
  refine ⟨_, hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_), fun w => ?_⟩
  · simp only [cutoffV, id, Pi.mul_apply]
    ring
  · rw [show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    simp only [smul_apply, add_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, neg_apply, nsmul_eq_mul, id, ContinuousLinearMap.id_apply]
    push_cast
    ring

/-- The arithmetic of the contradiction in `bdry_excl`. -/
theorem excl_arith {k v ξn δ m γ ρ R' : ℝ} (hk : 2 ≤ k) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hR' : 0 < R') (hm : 0 < m) (hρR : ρ ^ 2 ≤ 2 * γ * R') (hδ : 4 * ρ ^ 2 * δ ≤ γ * m)
    (hv8 : m / 8 < v) (hcut : k * (2 * γ / ρ ^ 2) * v ≤ ξn + δ) (hξ : ξn < m / (8 * R')) :
    False := by
  have hA : 0 < 2 * γ / ρ ^ 2 := by positivity
  have hv : 0 < v := by linarith
  have h1 : 2 * (2 * γ / ρ ^ 2 * v) ≤ k * (2 * γ / ρ ^ 2 * v) :=
    mul_le_mul_of_nonneg_right hk (by positivity)
  have h2 : 2 * (2 * γ / ρ ^ 2 * (m / 8)) < 2 * (2 * γ / ρ ^ 2 * v) := by
    have := mul_lt_mul_of_pos_left hv8 hA
    linarith
  have h3 : m / (8 * R') ≤ 2 * γ / ρ ^ 2 * (m / 8) := by
    rw [div_le_iff₀ (by positivity)]
    have e : 2 * γ / ρ ^ 2 * (m / 8) * (8 * R') = m * (2 * γ * R') / ρ ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hρR hm.le
  have h4 : δ ≤ 2 * γ / ρ ^ 2 * (m / 8) := by
    have e : 2 * γ / ρ ^ 2 * (m / 8) = γ * m / (4 * ρ ^ 2) := by field_simp; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have h5 : k * (2 * γ / ρ ^ 2) * v = k * (2 * γ / ρ ^ 2 * v) := by ring
  linarith

/-- **The lateral exclusion condition.** -/
theorem bdry_excl {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin N)} {ρ σ ρ₀ r₀ K R' γ δ m t₁ : ℝ} (j : ℕ)
    (hΩo : IsOpen Ω) (hne : (Ωᶜ).Nonempty) (hσ : 0 < σ) (hσρ₀ : σ < ρ₀) (hr₀ : 0 < r₀)
    (hK : 0 < K) (hρ : 0 < ρ) (hγ : 0 < γ) (hR' : 0 < R') (hρR : ρ ^ 2 ≤ 2 * γ * R')
    (hδ0 : 0 ≤ δ) (hδ : 4 * ρ ^ 2 * δ ≤ γ * m) (hu : ContDiff ℝ 2 (uncurry u))
    (htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      ∀ z ∈ ball y r₀, ⟪z - y, inwardUnitNormal Ω y⟫ < -(K * ‖z - y‖ ^ 2) → z ∉ closure Ω)
    (hib : ∀ y ∈ frontier Ω, ball (y + ρ₀ • inwardUnitNormal Ω y) ρ₀ ⊆ Ω)
    (hdir : ∀ y ∈ frontier Ω, ‖y - c‖ ≤ ρ + σ →
      y + σ • inwardUnitNormal Ω y ∈ bdrySet Ω c ρ σ → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
      ∃ d : EuclideanSpace ℝ (Fin N), ‖d‖ = 1 ∧ ⟪d, inwardUnitNormal Ω y⟫ < 0 ∧
        γ ≤ ⟪d, y + σ • inwardUnitNormal Ω y - c⟫ ∧
        fderiv ℝ (fun x => u x τ) (y + σ • inwardUnitNormal Ω y) d ≤ δ) :
    ∀ x ∈ bdrySet Ω c ρ σ, x ∉ interior (bdrySet Ω c ρ σ) → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
      ∀ ξ : EuclideanSpace ℝ (Fin N), ‖ξ‖ < m / (8 * R') →
      m / 8 < cutoffV c ρ t₁ j u x τ →
      (∀ y ∈ bdrySet Ω c ρ σ, cutoffV c ρ t₁ j u y τ ≤ cutoffV c ρ t₁ j u x τ + ⟪ξ, y - x⟫) →
      False := by
  intro x hxF hxi τ hτ ξ hξ hv8 hcon
  set F := bdrySet Ω c ρ σ with hF
  have hm : 0 < m := by
    have h1 : 0 < m / (8 * R') := (norm_nonneg ξ).trans_lt hξ
    have : 0 < 8 * R' := by positivity
    exact (div_pos_iff_of_pos_right this).1 h1
  have hvpos : 0 < cutoffV c ρ t₁ j u x τ := by linarith
  -- `‖x − c‖ < ρ`
  have hxc : ‖x - c‖ < ρ := by
    have h1 : ‖x - c‖ ≤ ρ := by rw [← dist_eq_norm]; exact hxF.1
    refine lt_of_le_of_ne h1 fun h => ?_
    have := cutoffV_sphere hρ j u (t₁ := t₁) (c := c) (x := x) (by rw [mem_sphere_iff_norm, h]) τ
    linarith
  obtain ⟨y, hyf, hxy, hball⟩ := exists_frontier_eq_add_smul hΩo hne hσ hr₀ hK
    (infDist_eq_of_not_mem_interior hxF hxi hxc) htrap
  set ν := inwardUnitNormal Ω y with hν
  have hν1 : ‖ν‖ = 1 := (htrap y hyf).1
  have hyc : ‖y - c‖ ≤ ρ + σ := by
    have : y - c = (x - c) - σ • ν := by rw [hxy]; abel
    rw [this]
    calc ‖(x - c) - σ • ν‖ ≤ ‖x - c‖ + ‖σ • ν‖ := norm_sub_le _ _
      _ = ‖x - c‖ + σ := by rw [norm_smul, hν1, Real.norm_of_nonneg hσ.le, mul_one]
      _ ≤ ρ + σ := by linarith
  obtain ⟨d, hd1, hdν, hdγ, hdδ⟩ := hdir y hyf hyc (hxy ▸ hxF) τ hτ
  rw [← hxy] at hdγ hdδ
  -- the segment `x − s d`, `0 ≤ s ≤ s₀`, lies in `F`
  set s₀ : ℝ := min (ρ - ‖x - c‖) (2 * (ρ₀ - σ) * (-⟪d, ν⟫)) with hs₀
  have hs₀pos : 0 < s₀ := lt_min (by linarith) (by
    have : 0 < -⟪d, ν⟫ := by linarith
    have : 0 < ρ₀ - σ := by linarith
    positivity)
  have hseg : segment ℝ x (x + (-s₀) • d) ⊆ F := by
    intro z hz
    obtain ⟨θ, hθ, rfl⟩ := (segment_eq_image' ℝ x (x + (-s₀) • d)).subset hz |> fun h =>
      (mem_image _ _ _).1 h
    have hz' : x + θ • (x + (-s₀) • d - x) = x - (θ * s₀) • d := by
      rw [add_sub_cancel_left, smul_smul]; module
    rw [hz']
    have hθs : θ * s₀ ≤ s₀ := mul_le_of_le_one_left hs₀pos.le hθ.2
    have hθs0 : 0 ≤ θ * s₀ := mul_nonneg hθ.1 hs₀pos.le
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm]
      calc ‖x - (θ * s₀) • d - c‖ = ‖(x - c) - (θ * s₀) • d‖ := by congr 1; abel
        _ ≤ ‖x - c‖ + ‖(θ * s₀) • d‖ := norm_sub_le _ _
        _ = ‖x - c‖ + θ * s₀ := by rw [norm_smul, hd1, Real.norm_of_nonneg hθs0, mul_one]
        _ ≤ ρ := by linarith [min_le_left (ρ - ‖x - c‖) (2 * (ρ₀ - σ) * (-⟪d, ν⟫))]
    · have hb := ball_sub_smul_subset (τ := θ * s₀) hσρ₀ hν1 hd1 hxy (hib y hyf) hθs0
        (hθs.trans (min_le_right _ _))
      rw [le_infDist hne]
      intro z hz
      by_contra hlt
      push Not at hlt
      exact hz (hb (mem_ball.2 (by rwa [dist_comm])))
  -- Fermat's principle on the segment
  set Lu := fderiv ℝ (fun y => u y τ) x with hLu
  have huτ : HasFDerivAt (fun y => u y τ) Lu x :=
    ((contDiff_slice' hu τ).differentiable (by norm_num) x).hasFDerivAt
  obtain ⟨L, hvd, hLw⟩ := hasFDerivAt_cutoffV_slice (c := c) (ρ := ρ) (t₁ := t₁) j huτ
  have hW : HasFDerivAt (fun y => cutoffV c ρ t₁ j u y τ - ⟪ξ, y⟫) (L - innerSL ℝ ξ) x :=
    hvd.sub (innerSL ℝ ξ).hasFDerivAt
  have hmaxW : IsLocalMaxOn (fun y => cutoffV c ρ t₁ j u y τ - ⟪ξ, y⟫) F x := by
    refine IsMaxOn.isLocalMaxOn (isMaxOn_iff.2 fun y hy => ?_)
    have := hcon y hy
    rw [inner_sub_right] at this
    linarith
  have hferm := hmaxW.hasFDerivWithinAt_nonpos hW.hasFDerivWithinAt
    (mem_posTangentConeAt_of_segment_subset hseg)
  have hferm' : (L - innerSL ℝ ξ) ((-s₀) • d) = -s₀ * (L d - ⟪ξ, d⟫) := by
    rw [map_smul, smul_eq_mul, sub_apply, innerSL_apply_apply]
  rw [hferm'] at hferm
  -- the sizes of the factors
  set S := ((τ - t₁) / ρ ^ 2) ^ (j + 1) with hS
  set ζ := 1 - ‖x - c‖ ^ 2 / ρ ^ 2 with hζ
  have hS0 : 0 < S := by
    have : 0 < (τ - t₁) / ρ ^ 2 := div_pos (by linarith [hτ.1]) (by positivity)
    positivity
  have hS1 : S ≤ 1 := by
    refine pow_le_one₀ (div_nonneg (by linarith [hτ.1]) (by positivity)) ?_
    rw [div_le_one (by positivity)]; linarith [hτ.2]
  have hζ0 : 0 < ζ := by
    have : ‖x - c‖ ^ 2 / ρ ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      exact pow_lt_pow_left₀ hxc (norm_nonneg _) (by norm_num)
    linarith
  have hζ1 : ζ ≤ 1 := by
    have : 0 ≤ ‖x - c‖ ^ 2 / ρ ^ 2 := by positivity
    linarith
  have hv_eq : cutoffV c ρ t₁ j u x τ = S * (ζ ^ (2 * j + 2) * u x τ) := rfl
  have hux : 0 < u x τ := by
    rw [hv_eq] at hvpos
    have := pos_of_mul_pos_right hvpos hS0.le
    exact pos_of_mul_pos_right this (by positivity)
  have hinner : ⟪d, x - c⟫ = ⟪x - c, d⟫ := real_inner_comm _ _
  -- `D v(x) d ≤ −(2j + 2)(2γ/ρ²) v + δ` and `D v(x) d ≥ −‖ξ‖`
  have hLd : L d ≤ -(((2 * j + 2 : ℕ) : ℝ) * (2 * γ / ρ ^ 2)) *
      cutoffV c ρ t₁ j u x τ + δ := by
    rw [hLw d]
    have hγ' : γ ≤ ⟪x - c, d⟫ := by rw [← hinner]; exact hdγ
    have hζp : ζ ^ (2 * j + 2) ≤ ζ ^ (2 * j + 1) :=
      pow_le_pow_of_le_one hζ0.le hζ1 (by omega)
    have hk : (0 : ℝ) < ((2 * j + 2 : ℕ) : ℝ) := by positivity
    have h1 : S * (ζ ^ (2 * j + 2) * Lu d) ≤ δ := by
      rcases le_total (Lu d) 0 with h | h
      · have : S * (ζ ^ (2 * j + 2) * Lu d) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hS0.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
        linarith
      · calc S * (ζ ^ (2 * j + 2) * Lu d) ≤ 1 * (1 * Lu d) := by
              gcongr
              · exact pow_le_one₀ hζ0.le hζ1
          _ = Lu d := by ring
          _ ≤ δ := hdδ
    have h2 : S * (((2 * j + 2 : ℕ) : ℝ) * ζ ^ (2 * j + 1) * u x τ *
        (-(2 / ρ ^ 2) * ⟪x - c, d⟫)) ≤
        -(((2 * j + 2 : ℕ) : ℝ) * (2 * γ / ρ ^ 2)) * (S * (ζ ^ (2 * j + 2) * u x τ)) := by
      have e : 2 / ρ ^ 2 * ⟪x - c, d⟫ ≥ 2 * γ / ρ ^ 2 := by
        rw [mul_comm, ← mul_div_assoc, ge_iff_le]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hA : 0 ≤ S * (((2 * j + 2 : ℕ) : ℝ) * u x τ) := by positivity
      have hB : ζ ^ (2 * j + 2) * (2 * γ / ρ ^ 2) ≤ ζ ^ (2 * j + 1) * (2 / ρ ^ 2 * ⟪x - c, d⟫) :=
        mul_le_mul hζp e (by positivity) (by positivity)
      nlinarith
    rw [← hv_eq] at h2
    have : S * (((2 * j + 2 : ℕ) : ℝ) * ζ ^ (2 * j + 1) * u x τ *
        (-(2 / ρ ^ 2) * ⟪x - c, d⟫) + ζ ^ (2 * j + 2) * Lu d) =
        S * (((2 * j + 2 : ℕ) : ℝ) * ζ ^ (2 * j + 1) * u x τ *
        (-(2 / ρ ^ 2) * ⟪x - c, d⟫)) + S * (ζ ^ (2 * j + 2) * Lu d) := by ring
    linarith
  have hLd' : -‖ξ‖ ≤ L d := by
    have h2 : 0 ≤ L d - ⟪ξ, d⟫ := by
      by_contra hneg
      push Not at hneg
      have : 0 < -s₀ * (L d - ⟪ξ, d⟫) := by
        rw [neg_mul, ← mul_neg]; exact mul_pos hs₀pos (neg_pos.2 hneg)
      linarith
    have h3 : -‖ξ‖ ≤ ⟪ξ, d⟫ := by
      have := neg_abs_le ⟪ξ, d⟫
      have h4 := abs_real_inner_le_norm ξ d
      rw [hd1, mul_one] at h4
      linarith
    linarith
  have hk2 : (2 : ℝ) ≤ ((2 * j + 2 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  exact excl_arith hk2 hγ hρ hR' hm hρR hδ hv8 (by linarith) hξ

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
