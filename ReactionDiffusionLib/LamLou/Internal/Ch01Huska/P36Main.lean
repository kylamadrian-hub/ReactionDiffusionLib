/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Final
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.L35Main
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The boundary weak Harnack inequality (internal)

`huska_p36`: our statement modelled on Húska 2006, Proposition 3.6. The scale `r₁` collects the
uniform boundary data of `Ω` (quadratic trap `r₀, K`, Lipschitz constant `L` of the normal, layer
estimate `r₂, C_L`) and the modulus `ω` (`ω < κ min(κ, 1)/32` on `(0, δ_ω)`); for given
`λ₀, Λ`, the exponent `q ≤ q₀` (`cell_est_q`) is small enough for the Whitney sum to converge
(`(g^{−32})^q ≤ 3/2`), and the estimate at each scale is `p36_final`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.huska_p36`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Set Filter Topology Metric MeasureTheory TauCeti.PDE
open scoped ENNReal RealInnerProductSpace

theorem huska_p36 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ lam0 Λ : ℝ, 0 < lam0 → ∃ q : ℝ, 0 < q ∧ ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ X₀ : EuclideanSpace ℝ (Fin N) × ℝ, X₀.1 ∈ frontier Ω →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ∀ ξ : EuclideanSpace ℝ (Fin N), lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j)
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i)
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2))) →
      AEStronglyMeasurable c
        (volume.restrict ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ∀ Y ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn v (closure ((Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)) →
      (∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2, 0 ≤ v X) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2 →
        IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) (fun X => -v X)) →
      IsParabolicClassicalBoundarySupersolution (Ω ∩ ball X₀.1 (4 * r))
        (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2) (Ioo (X₀.2 - (4 * r) ^ 2) X₀.2)
        ((frontier Ω ×ˢ univ).indicator p) ((frontier Ω ×ˢ univ).indicator p0)
        (fun _ => 0) v →
      ∀ Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ENNReal.ofReal (r ^ (-((N : ℝ) + 2) / q)) *
            eLpNorm v (ENNReal.ofReal q)
              (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - 3 * r ^ 2) (X₀.2 - 2 * r ^ 2))) ≤
          ENNReal.ofReal (C₃ * v Y) := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    refine ⟨1, one_pos, fun lam0 Λ _ => ⟨1, one_pos, 1, one_pos, ?_⟩⟩
    intro r _ _ X₀ hX₀
    rw [frontier_fin_zero Ω] at hX₀
    exact (notMem_empty _ hX₀).elim
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩb.isOpen
  obtain ⟨r₀, K, hr₀, hK, htrap⟩ := exists_uniform_trap hΩ hN
  obtain ⟨Lnn, hLip⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  set L : ℝ := (Lnn : ℝ) with hL
  have hL0 : 0 ≤ L := Lnn.2
  obtain ⟨r₂, hr₂, CL, hCL, hlayer⟩ := exists_layer_bound hΩ hN
  have hκ' : 0 < min κ 1 := lt_min hκ one_pos
  have hε : 0 < κ * min κ 1 / 32 := by positivity
  obtain ⟨δω, hδω, hδωs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hω (Iio_mem_nhds hε))
  have hωs : ∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32 := fun d h1 h2 => hδωs ⟨h1, h2⟩
  have hK0 : 0 < K := by linarith
  set r₁ : ℝ := min (min 1 (r₀ / 4)) (min (32 / K) (min (1 / (8192 * K))
    (min (1 / (5 * L + 1)) (min (8 * δω) r₂)))) with hr₁
  have hr₁0 : 0 < r₁ := by
    have : (0 : ℝ) < δω := hδω
    refine lt_min (lt_min one_pos (by positivity)) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) hr₂))))
  refine ⟨r₁, hr₁0, fun lam0 Λ hlam => ?_⟩
  set Λ' : ℝ := max Λ 0 with hΛ'
  have hΛ'0 : 0 ≤ Λ' := le_max_right _ _
  obtain ⟨h₀, C, q₀, hh₀, hC, hq₀, hcell⟩ := cell_est_q hN hlam hΛ'0
  obtain ⟨g, g', c₀, hg0, hg1, hg'0, hg'1, hc₀, hpt⟩ := p36_pt hN hκ hlam hΛ'0
  set A : ℕ := 64 * (N + 1) * (⌈h₀⌉₊ + 1) with hA
  set Ap : ℝ := (A : ℝ) with hAp
  have hAp1 : 1 ≤ Ap := by
    have h1 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (⌈h₀⌉₊ : ℝ) := Nat.cast_nonneg _
    rw [hAp, hA]; push_cast; nlinarith
  have hAp0 : 0 < Ap := by linarith
  have hceil : h₀ ≤ (⌈h₀⌉₊ : ℝ) := Nat.le_ceil h₀
  have hAp2 : 44 * √(N : ℝ) ≤ Ap := by
    have hs : √(N : ℝ) ≤ N + 1 := by
      have h1 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    rw [hAp, hA]; push_cast
    have : (0 : ℝ) ≤ ⌈h₀⌉₊ := Nat.cast_nonneg _
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hAp3 : Ap ≤ 8 * 4 ^ A := by
    have : (A : ℝ) ≤ 4 ^ A := by
      have := Nat.lt_pow_self (n := A) (by norm_num : 1 < 4)
      exact_mod_cast this.le
    rw [hAp]; linarith
  have hAp4 : 64 * h₀ ≤ Ap ^ 2 := by
    have h1 : 64 * h₀ ≤ Ap := by
      rw [hAp, hA]; push_cast
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      nlinarith
    nlinarith
  set q : ℝ := min q₀ (Real.log (3 / 2) / (32 * (Real.log g⁻¹ + 1))) with hq
  have hlg : 0 ≤ Real.log g⁻¹ := Real.log_nonneg (one_le_inv₀ hg0 |>.mpr hg1)
  have hl32 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hq0 : 0 < q := lt_min hq₀ (by positivity)
  have hratio : (g⁻¹ ^ 32) ^ q ≤ 3 / 2 := by
    have hgi : 0 < g⁻¹ ^ 32 := by positivity
    rw [Real.rpow_def_of_pos hgi, Real.log_pow]
    have h1 : q ≤ Real.log (3 / 2) / (32 * (Real.log g⁻¹ + 1)) := min_le_right _ _
    have h2 : (32 : ℕ) * Real.log g⁻¹ * q ≤ Real.log (3 / 2) := by
      push_cast
      rw [le_div_iff₀ (by positivity)] at h1
      nlinarith
    calc Real.exp ((32 : ℕ) * Real.log g⁻¹ * q) ≤ Real.exp (Real.log (3 / 2)) :=
          Real.exp_le_exp.mpr h2
      _ = 3 / 2 := Real.exp_log (by norm_num)
  refine ⟨q, hq0, 1 / (c₀ * g ^ 219 * g' ^ A) * (4 * ((h₀ + C) / h₀) * (6 * (CL + 1))) ^ (1 / q),
    by have : 0 < h₀ := by linarith
       positivity, ?_⟩
  intro r hr hrr₁ X₀ hX₀ a b p c p0 hell hbd ham hbm hcm hobl hmod v hvc hv0 hsub hB Y hY
  have hr1 : r ≤ 1 := hrr₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₀ : 4 * r ≤ r₀ := by
    have := hrr₁.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have hrK : r ≤ 32 / K := hrr₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK' : r ≤ 1 / (8192 * K) :=
    hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hrL : r ≤ 1 / (5 * L + 1) := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hrδ : r ≤ 8 * δω := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hrr₂ : r ≤ r₂ := hrr₁.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hs : P36Scale Ω r₀ K L r X₀.1 := by
    refine ⟨htrap, fun x hx y hy => ?_, hΩo, ⟨X₀.1, by
      rw [hΩo.frontier_eq] at hX₀; exact hX₀.2⟩, hK, hL0, hr₀, hr, hr1, hrr₀, ?_, ?_, ?_, hX₀⟩
    · have := hLip.dist_le_mul x hx y hy
      rw [dist_eq_norm, dist_eq_norm] at this
      rw [show inwardUnitNormal Ω x - inwardUnitNormal Ω y =
        -(-inwardUnitNormal Ω x - -inwardUnitNormal Ω y) by abel, norm_neg]
      exact this
    · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      rw [le_div_iff₀ hK0] at hrK
      linarith
    · rw [le_div_iff₀ (by positivity)] at hrK'
      linarith
    · rw [le_div_iff₀ (by positivity)] at hrL
      nlinarith
  have hbd' : ∀ X ∈ (Ω ∩ ball X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
      (∀ i j, |a X i j| ≤ Λ') ∧ ‖b X‖ ≤ Λ' ∧ |c X| ≤ Λ' := fun X hX =>
    ⟨fun i j => ((hbd X hX).1 i j).trans (le_max_left _ _),
      (hbd X hX).2.1.trans (le_max_left _ _), (hbd X hX).2.2.trans (le_max_left _ _)⟩
  have hobl' : ∀ X ∈ (frontier Ω ∩ closedBall X₀.1 (4 * r)) ×ˢ Ioo (X₀.2 - (4 * r) ^ 2) X₀.2,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ' * inner ℝ (p X) (-inwardUnitNormal Ω X.1) := by
    intro X hX
    obtain ⟨h1, h2, h3, h4⟩ := hobl X hX
    refine ⟨h1, h2, h3, h4.trans ?_⟩
    have : 0 ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) :=
      le_trans (mul_nonneg hκ.le (norm_nonneg _)) h1
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) this
  have h : P36Hyp Ω κ lam0 Λ' ω r X₀ a b p c p0 v :=
    ⟨hΩ, hκ, hlam, hr, hX₀, hell, hbd', ham, hbm, hobl', hmod, hvc, hv0, hsub, hB⟩
  have hδ : r / 16 < δω := by have : (0 : ℝ) < δω := hδω; linarith
  exact p36_final hs h hg0 hg1 hg'0 hc₀ hh₀ hC hq0 hCL hratio hY
    (fun δ hδ' => hlayer X₀.1 hX₀ r hr hrr₂ δ hδ')
    (fun w ts m ρ₀ hw hwx hts0 hts1 hm hLg h0 =>
      hpt Ω ω r r₀ K L δω X₀ a b p c p0 v hs h hωs hδ w ts m ρ₀ A hw hwx hts0 hts1 hm hLg h0 Y hY)
    (fun x₀c τ ρ y_top t_top B M hρ0 hρ1 hcyl hyc ht5 ht12 hBm hBpre hM hP0 hPM hBD =>
      hcell _ a b c v x₀c τ ρ y_top t_top B q M h.coeff (hvc.mono subset_closure) hv0 hsub hρ0
        hρ1 hcyl hyc ht5 ht12 hBm hBpre hq0 (min_le_left _ _) hM hP0 hPM hBD)
    hAp0 hAp1 hAp2 hAp3 hAp4

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
