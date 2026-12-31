/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryGeom
public import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of a boundary layer (internal)

Towards Húska 2006, Proposition 3.6 (boundary weak Harnack inequality) by a Whitney
decomposition of `Ω ∩ B(x₀, r)`: the layer `{x ∈ Ω ∩ B(x₀, 2r) : dist(x, Ωᶜ) ≤ δ}` has measure
at most `C (δ/r) r^N`, uniformly in `x₀ ∈ ∂Ω` and small `r`.

Proof (no charts): on every line parallel to the normal `ν₀ = n(x₀)`, the layer lies in an
interval of length `4δ` (`layer_line`: if `x'` is in the layer, `x' = y + d n(y)` for a boundary
point `y` with `n(y)` close to `ν₀`, and the exterior quadratic trap at `y` puts
`x' − s ν₀ ∉ Ω̄` for `4d ≤ s ≤ 4r`). Hence the translates of the layer by `5δk ν₀`,
`k < ⌊r/(5δ)⌋`, are pairwise disjoint subsets of `B(x₀, 3r)`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.layer_line`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.volume_layer_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Metric MeasureTheory Set Topology TauCeti.PDE
open scoped ENNReal NNReal RealInnerProductSpace

variable {N : ℕ}

/-- The boundary layer `{x ∈ Ω ∩ B(x₀, R) : dist(x, Ωᶜ) ≤ δ}`. -/
@[expose] def bdryLayer (Ω : Set (EuclideanSpace ℝ (Fin N))) (x₀ : EuclideanSpace ℝ (Fin N))
    (R δ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x | x ∈ Ω ∩ ball x₀ R ∧ infDist x Ωᶜ ≤ δ}

theorem measurableSet_bdryLayer {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω)
    (x₀ : EuclideanSpace ℝ (Fin N)) (R δ : ℝ) : MeasurableSet (bdryLayer Ω x₀ R δ) :=
  ((hΩo.inter isOpen_ball).measurableSet).inter
    (isClosed_le (continuous_infDist_pt _) continuous_const).measurableSet

/-- Unit vectors at distance `≤ 1/2` have inner product `≥ 3/4`. -/
theorem inner_ge_of_norm_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : ‖u - w‖ ≤ 1 / 2) : 3 / 4 ≤ ⟪u, w⟫ := by
  have h1 : ‖u - w‖ ^ 2 = 2 - 2 * ⟪u, w⟫ := by rw [@norm_sub_sq_real, hu, hw]; ring
  have h2 : ‖u - w‖ ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    linarith [show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
  linarith

/-- The arithmetic of the exterior trap in `layer_line`. -/
theorem layer_arith {d s c K nrm : ℝ} (hd : 0 < d) (hds : 4 * d ≤ s) (hc : 3 / 4 ≤ c)
    (hK : 0 < K) (hsK : 8 * K * s < 1) (hnrm : nrm ≤ d + s) (hnrm0 : 0 ≤ nrm) :
    d - s * c < -(K * nrm ^ 2) := by
  have hs : 0 < s := by linarith
  have h1 : nrm ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ hnrm0 (by linarith) 2
  have h2 : K * nrm ^ 2 ≤ K * (4 * s ^ 2) := by
    have : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    rw [this] at h1; exact mul_le_mul_of_nonneg_left h1 hK.le
  have h3 : K * (4 * s ^ 2) < s / 2 := by
    have : K * (4 * s ^ 2) = (8 * K * s) * (s / 2) := by ring
    rw [this]
    have := mul_lt_mul_of_pos_right hsK (by positivity : 0 < s / 2)
    linarith
  have h4 : s * (3 / 4) ≤ s * c := mul_le_mul_of_nonneg_left hc hs.le
  linarith

/-- **Lines parallel to the normal meet the layer in an interval of length `4δ`.** -/
theorem layer_line {Ω : Set (EuclideanSpace ℝ (Fin N))} {r₀ K L : ℝ}
    {x₀ x x' : EuclideanSpace ℝ (Fin N)} {r δ s : ℝ} (hΩo : IsOpen Ω) (hr₀ : 0 < r₀) (hK : 0 < K)
    (htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      ∀ z ∈ ball y r₀, ⟪z - y, inwardUnitNormal Ω y⟫ < -(K * ‖z - y‖ ^ 2) → z ∉ closure Ω)
    (hL : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y - inwardUnitNormal Ω x₀‖ ≤ L * ‖y - x₀‖)
    (hL0 : 0 ≤ L) (hX₀ : x₀ ∈ frontier Ω) (hrr₀ : 5 * r < r₀)
    (hrK : 32 * K * r < 1) (hrL : 6 * L * r ≤ 1) (hδr : δ ≤ r)
    (hx : x ∈ bdryLayer Ω x₀ (2 * r) δ) (hx' : x' ∈ bdryLayer Ω x₀ (2 * r) δ)
    (hs : 4 * δ < s) (hxx' : x' = x + s • inwardUnitNormal Ω x₀) : False := by
  set ν₀ := inwardUnitNormal Ω x₀ with hν₀
  have hν₀1 : ‖ν₀‖ = 1 := (htrap x₀ hX₀).1
  have hne : (Ωᶜ).Nonempty := ⟨x₀, by rw [hΩo.frontier_eq] at hX₀; exact hX₀.2⟩
  obtain ⟨⟨hx'Ω, hx'b⟩, hx'd⟩ := hx'
  obtain ⟨⟨hxΩ, hxb⟩, -⟩ := hx
  set d := infDist x' Ωᶜ with hd
  have hd0 : 0 < d := (hΩo.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx'Ω)
  obtain ⟨y, hyf, hx'y, -⟩ := exists_frontier_eq_add_smul hΩo hne hd0 hr₀ hK rfl htrap
  set ν := inwardUnitNormal Ω y with hν
  have hν1 : ‖ν‖ = 1 := (htrap y hyf).1
  have hyx' : ‖x' - y‖ = d := by
    rw [hx'y, add_sub_cancel_left, norm_smul, hν1, mul_one, Real.norm_of_nonneg hd0.le]
  have hx'x₀ : ‖x' - x₀‖ < 2 * r := by rw [← dist_eq_norm]; exact hx'b
  have hxx₀ : ‖x - x₀‖ < 2 * r := by rw [← dist_eq_norm]; exact hxb
  have hyx₀ : ‖y - x₀‖ ≤ 3 * r := by
    calc ‖y - x₀‖ = ‖(x' - x₀) - (x' - y)‖ := by congr 1; abel
      _ ≤ ‖x' - x₀‖ + ‖x' - y‖ := norm_sub_le _ _
      _ ≤ 3 * r := by rw [hyx']; linarith
  have hνν₀ : 3 / 4 ≤ ⟪ν₀, ν⟫ := by
    refine inner_ge_of_norm_sub_le hν₀1 hν1 ?_
    rw [norm_sub_rev]
    refine (hL y hyf).trans ?_
    have := mul_le_mul_of_nonneg_left hyx₀ hL0
    linarith
  have hs4 : s ≤ 4 * r := by
    have h1 : s • ν₀ = x' - x := by rw [hxx']; abel
    have h2 : ‖s • ν₀‖ = s := by
      rw [norm_smul, hν₀1, mul_one, Real.norm_of_nonneg (by linarith [hd0])]
    have h3 : ‖x' - x‖ < 4 * r := by
      calc ‖x' - x‖ = ‖(x' - x₀) - (x - x₀)‖ := by congr 1; abel
        _ ≤ ‖x' - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
        _ < 4 * r := by linarith
    rw [← h2, h1]; exact h3.le
  -- the exterior trap at `y`
  have hxy : x - y = d • ν - s • ν₀ := by
    rw [show x = x' - s • ν₀ by rw [hxx']; abel, hx'y]; abel
  have hnrm : ‖x - y‖ ≤ d + s := by
    rw [hxy]
    calc ‖d • ν - s • ν₀‖ ≤ ‖d • ν‖ + ‖s • ν₀‖ := norm_sub_le _ _
      _ = d + s := by
        rw [norm_smul, norm_smul, hν1, hν₀1, mul_one, mul_one, Real.norm_of_nonneg hd0.le,
          Real.norm_of_nonneg (by linarith)]
  have hinner : ⟪x - y, ν⟫ = d - s * ⟪ν₀, ν⟫ := by
    rw [hxy, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν1]
    ring
  have hball : x ∈ ball y r₀ := by
    rw [mem_ball, dist_eq_norm]; linarith
  refine (htrap y hyf).2 x hball ?_ (subset_closure hxΩ)
  rw [hinner]
  have h8 := mul_le_mul_of_nonneg_left hs4 (by positivity : (0 : ℝ) ≤ 8 * K)
  exact layer_arith hd0 (by linarith) hνν₀ hK (by linarith) hnrm (norm_nonneg _)

/-- **The volume of the boundary layer.** -/
theorem volume_layer_le {Ω : Set (EuclideanSpace ℝ (Fin N))} {r₀ K L : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin N)} {r δ : ℝ} (hΩo : IsOpen Ω) (hr₀ : 0 < r₀) (hK : 0 < K)
    (htrap : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y‖ = 1 ∧
      ∀ z ∈ ball y r₀, ⟪z - y, inwardUnitNormal Ω y⟫ < -(K * ‖z - y‖ ^ 2) → z ∉ closure Ω)
    (hL : ∀ y ∈ frontier Ω, ‖inwardUnitNormal Ω y - inwardUnitNormal Ω x₀‖ ≤ L * ‖y - x₀‖)
    (hL0 : 0 ≤ L) (hX₀ : x₀ ∈ frontier Ω) (hr : 0 < r) (hrr₀ : 5 * r < r₀)
    (hrK : 32 * K * r < 1) (hrL : 6 * L * r ≤ 1) (hδ : 0 < δ) :
    volume (bdryLayer Ω x₀ (2 * r) δ) ≤ ENNReal.ofReal (10 * 3 ^ N *
      (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal * (δ / r) * r ^ N) := by
  set V := (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hVe : volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hball : ∀ ρ : ℝ, 0 < ρ → volume (ball x₀ ρ) = ENNReal.ofReal (ρ ^ N * V) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin, hVe,
      ← ENNReal.ofReal_mul (by positivity)]
  set A := bdryLayer Ω x₀ (2 * r) δ with hA
  have hAm : MeasurableSet A := measurableSet_bdryLayer hΩo x₀ _ δ
  rcases lt_or_ge (r / 5) δ with hbig | hsmall
  · -- a thick layer: compare with the ball
    refine (measure_mono (fun x hx => hx.1.2 : A ⊆ ball x₀ (2 * r))).trans ?_
    rw [hball _ (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * r) ^ N = 2 ^ N * r ^ N := mul_pow _ _ _
    have h2 : (2 : ℝ) ^ N ≤ 3 ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
    have h3 : 1 / 5 < δ / r := by rw [lt_div_iff₀ hr]; linarith
    rw [h1]
    have h4 : (2 : ℝ) ^ N * r ^ N * V ≤ 3 ^ N * r ^ N * V := by gcongr
    have h5 : 3 ^ N * r ^ N * V ≤ 10 * 3 ^ N * V * (δ / r) * r ^ N := by
      have : 0 ≤ 3 ^ N * r ^ N * V := by positivity
      nlinarith
    linarith
  -- a thin layer: disjoint translates inside `B(x₀, 3r)`
  set ν₀ := inwardUnitNormal Ω x₀ with hν₀
  have hν₀1 : ‖ν₀‖ = 1 := (htrap x₀ hX₀).1
  set M : ℕ := ⌊r / (5 * δ)⌋₊ with hM
  have hy1 : 1 ≤ r / (5 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast hy1)
  have hMr : (M : ℝ) * (5 * δ) ≤ r :=
    (le_div_iff₀ (by positivity)).1 (Nat.floor_le (by positivity))
  have hMge : r / (10 * δ) ≤ M := by
    have h1 := Nat.lt_floor_add_one (r / (5 * δ))
    have h2 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have e : r / (10 * δ) = r / (5 * δ) / 2 := by field_simp; ring
    rw [e]; rw [← hM] at h1; linarith
  set T : ℕ → Set (EuclideanSpace ℝ (Fin N)) := fun k =>
    (· + -((5 * δ * k) • ν₀)) ⁻¹' A with hT
  have hTm : ∀ k, volume (T k) = volume A := fun k => measure_preimage_add_right _ _ _
  have hTsub : ∀ k ∈ Finset.range M, T k ⊆ ball x₀ (3 * r) := by
    intro k hk z hz
    have hk' : (k : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.1 hk).le
    have h1 : ‖z + -((5 * δ * k) • ν₀) - x₀‖ < 2 * r := by
      rw [← dist_eq_norm]; exact hz.1.2
    have h2 : ‖(5 * δ * k) • ν₀‖ ≤ r := by
      rw [norm_smul, hν₀1, mul_one, Real.norm_of_nonneg (by positivity)]
      nlinarith
    rw [mem_ball, dist_eq_norm]
    calc ‖z - x₀‖ = ‖(z + -((5 * δ * k) • ν₀) - x₀) + (5 * δ * k) • ν₀‖ := by congr 1; abel
      _ ≤ ‖z + -((5 * δ * k) • ν₀) - x₀‖ + ‖(5 * δ * k) • ν₀‖ := norm_add_le _ _
      _ < 3 * r := by linarith
  have hlt : ∀ k k' : ℕ, k < k' → ∀ z, z ∈ T k → z ∈ T k' → False := by
    intro k k' hkk' z hz hz'
    have hs : 4 * δ < 5 * δ * k' - 5 * δ * k := by
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hkk'
      nlinarith
    have e : z + -((5 * δ * k) • ν₀) =
        (z + -((5 * δ * k') • ν₀)) + (5 * δ * k' - 5 * δ * k) • ν₀ := by
      rw [sub_smul]; abel
    exact layer_line hΩo hr₀ hK htrap hL hL0 hX₀ hrr₀ hrK hrL (by linarith) hz' hz hs e
  have hdisj : PairwiseDisjoint (↑(Finset.range M)) T := by
    intro k _ k' _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz hz'
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt k k' h z hz hz'
    · exact hlt k' k h z hz' hz
  have hU := measure_biUnion_finset (μ := volume) hdisj
    (fun k _ => hAm.preimage (measurable_add_const _))
  have hsum : (M : ℝ≥0∞) * volume A ≤ ENNReal.ofReal ((3 * r) ^ N * V) := by
    rw [← hball _ (by positivity)]
    calc (M : ℝ≥0∞) * volume A = ∑ k ∈ Finset.range M, volume (T k) := by
          simp only [hTm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = volume (⋃ k ∈ Finset.range M, T k) := hU.symm
      _ ≤ volume (ball x₀ (3 * r)) := measure_mono (iUnion₂_subset hTsub)
  have hM0 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hfin : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top M
  have hle : ENNReal.ofReal ((3 * r) ^ N * V) ≤ (M : ℝ≥0∞) *
      ENNReal.ofReal (10 * 3 ^ N * V * (δ / r) * r ^ N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (3 * r) ^ N * V = r / (10 * δ) * (10 * 3 ^ N * V * (δ / r) * r ^ N) := by
      rw [mul_pow]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hMge (by positivity)
  exact (ENNReal.mul_le_mul_iff_right hM0 hfin).1 (hsum.trans hle)

/-- **The layer bound, uniformly in the boundary point.** -/
theorem exists_layer_bound {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    (hN : 0 < N) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ frontier Ω, ∀ r : ℝ, 0 < r → r ≤ r₂ →
      ∀ δ : ℝ, 0 < δ →
        volume (bdryLayer Ω x₀ (2 * r) δ) ≤ ENNReal.ofReal (C * (δ / r) * r ^ N) := by
  have hΩo : IsOpen Ω := (isSmoothBoundedDomain_iff.mp (isSmoothConnectedDomain_iff.mp hΩ).1).1
  obtain ⟨r₀, K, hr₀, hK, htrap⟩ := exists_uniform_trap hΩ hN
  obtain ⟨L, hLip⟩ :=
    DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hK0 : 0 < K := by linarith
  have hL0 : (0 : ℝ) ≤ L := L.2
  set r₂ := min (r₀ / 10) (min (1 / (64 * K)) (1 / (6 * (L + 1)))) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨r₂, hr₂0, 10 * 3 ^ N * (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal,
    by positivity, fun x₀ hX₀ r hr hrr₂ δ hδ => ?_⟩
  have h1 : r ≤ r₀ / 10 := hrr₂.trans (min_le_left _ _)
  have h2 : r ≤ 1 / (64 * K) := hrr₂.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : r ≤ 1 / (6 * (L + 1)) := hrr₂.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrK : 32 * K * r < 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * K)).1 h2
    nlinarith
  have hrL : 6 * L * r ≤ 1 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (L + 1))).1 h3
    nlinarith
  have hL : ∀ y ∈ frontier Ω,
      ‖inwardUnitNormal Ω y - inwardUnitNormal Ω x₀‖ ≤ L * ‖y - x₀‖ := by
    intro y hy
    have := hLip.dist_le_mul y hy x₀ hX₀
    rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev] at this
    exact this
  exact volume_layer_le hΩo hr₀ hK0 (fun y hy => ⟨(htrap y hy).1, (htrap y hy).2.2.2⟩) hL hL0
    hX₀ hr (by linarith) hrK hrL hδ

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
