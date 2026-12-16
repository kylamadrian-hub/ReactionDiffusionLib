/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.ZeroClass

/-!
# Functions vanishing like the distance to the boundary lie in `W̊^1_p(Ω)`

Let `Ω ⊆ ℝ^d` be bounded and open, `F ∈ L_p(Ω)` with `L_p(Ω)`-limits `F = lim φ_n`,
`F_i = lim D_i φ_n` of functions `φ_n` with continuous partial derivatives on `Ω`, and assume
`|F| ≤ dist(·, ∂Ω) G` on `Ω` with `G ∈ L_p(Ω)`. Then `F ∈ W̊^1_p(Ω)` with derivatives `F_i`
(`isW1pZeroOnWith_of_vanishing`, `1 ≤ p < ∞`).

Proof: the cut-offs `χ_j = ρ_j ⋆ ℓ_j`, with `ℓ_j = min 1 (max 0 (dist(·, Ωᶜ)/r_j − 2))`, are
smooth, vanish where `dist(·, Ωᶜ) < r_j`, equal `1` where `dist(·, Ωᶜ) > 4 r_j`, and
`|Dχ_j| ≤ r_j⁻¹` (`cutoff`). The functions `χ_j φ_n` have compact support in `Ω`, hence lie in
`W̊^1_p(Ω)` (`isW1pZeroOnWith_of_compactSupport`). The cut-off errors `(χ_j − 1) F`,
`(χ_j − 1) F_i` and the commutator `(D_i χ_j) F`, bounded by `4 · 1_{dist ≤ 4 r_j} G`, tend to
`0` in `L_p(Ω)` by dominated convergence; then `n` is chosen after `j`. This is the elliptic
counterpart of
`ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingFactor`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §7.5.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 8.1.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Function Metric
open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The Lipschitz profile `min 1 (max 0 (dist(x, Ωᶜ)/r − 2))`. -/
noncomputable def cutLip (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  min 1 (max 0 (infDist x Ωᶜ / r - 2))

theorem norm_euclideanSingle (i : Fin d) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}

theorem abs_cutLip_sub_le {r : ℝ} (hr : 0 < r) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖cutLip Ω r x - cutLip Ω r y‖ ≤ r⁻¹ * ‖x - y‖ := by
  rw [Real.norm_eq_abs, cutLip, cutLip]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (by positivity) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le
    (by rw [sub_self, abs_zero]; positivity) ?_))
  have h1 : |infDist x Ωᶜ - infDist y Ωᶜ| ≤ ‖x - y‖ := by
    have := (lipschitz_infDist_pt (s := Ωᶜ)).dist_le_mul x y
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this
  calc |infDist x Ωᶜ / r - 2 - (infDist y Ωᶜ / r - 2)| = r⁻¹ * |infDist x Ωᶜ - infDist y Ωᶜ| := by
        rw [sub_sub_sub_cancel_right, ← sub_div, abs_div, abs_of_pos hr, div_eq_inv_mul]
    _ ≤ r⁻¹ * ‖x - y‖ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem continuous_cutLip {r : ℝ} (_hr : 0 < r) : Continuous (cutLip Ω r) := by
  unfold cutLip
  exact continuous_const.min (continuous_const.max
    (((continuous_infDist_pt _).div_const r).sub continuous_const))

theorem norm_cutLip_le (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ‖cutLip Ω r x‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le, cutLip]
  exact ⟨by linarith [le_min (zero_le_one' ℝ) (le_max_left 0 (infDist x Ωᶜ / r - 2))],
    min_le_left _ _⟩

theorem cutLip_eq_zero {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : infDist x Ωᶜ ≤ 2 * r) : cutLip Ω r x = 0 := by
  have : infDist x Ωᶜ / r - 2 ≤ 0 := by
    rw [sub_nonpos, div_le_iff₀ hr]; linarith
  simp [cutLip, max_eq_left this]

theorem cutLip_eq_one {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 3 * r ≤ infDist x Ωᶜ) : cutLip Ω r x = 1 := by
  have : 1 ≤ infDist x Ωᶜ / r - 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith
  rw [cutLip, max_eq_right (zero_le_one.trans this), min_eq_left this]

/-- The smooth cut-off `χ_j = ρ_j ⋆ ℓ_j`. -/
noncomputable def cutoff (Ω : Set (EuclideanSpace ℝ (Fin d))) (j : ℕ) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  moll j (cutLip Ω (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)

theorem contDiff_cutoff (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff Ω j) :=
  contDiff_moll (continuous_cutLip (mollBump j).rOut_pos).locallyIntegrable j

theorem norm_cutoff_le (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ‖cutoff Ω j x‖ ≤ 1 :=
  norm_moll_le (norm_cutLip_le _) j x

theorem cutoff_eq_zero {j : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : infDist x Ωᶜ < (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut) :
    cutoff Ω j x = 0 := by
  refine moll_eq_zero fun y hy => cutLip_eq_zero (mollBump j).rOut_pos ?_
  have h1 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := y) (y := x)
  rw [mem_ball] at hy
  linarith

theorem cutoff_eq_one {j : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : 4 * (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut < infDist x Ωᶜ) :
    cutoff Ω j x = 1 := by
  have hr := (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut_pos
  have key : ∀ y ∈ ball x (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut,
      cutLip Ω (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut y = 1 := fun y hy => by
    refine cutLip_eq_one hr ?_
    have h1 := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x) (y := y)
    rw [mem_ball, dist_comm] at hy
    linarith
  rw [cutoff, moll_eq_of_forall_ball fun y hy => (key y hy).trans
    (key x (mem_ball_self hr)).symm, key x (mem_ball_self hr)]

theorem norm_fderiv_cutoff_le (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (cutoff Ω j) x‖ ≤ ((mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)⁻¹ := by
  have hr := (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut_pos
  have hlip : LipschitzWith (Real.toNNReal ((mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)⁻¹)
      (cutoff Ω j) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    exact norm_moll_sub_le (continuous_cutLip hr) (abs_cutLip_sub_le hr) j x y
  have := norm_fderiv_le_of_lipschitz ℝ (x₀ := x) hlip
  rwa [Real.coe_toNNReal _ (by positivity)] at this

theorem fderiv_cutoff_eq_zero {j : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : infDist x Ωᶜ < (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut ∨
      4 * (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut < infDist x Ωᶜ) :
    fderiv ℝ (cutoff Ω j) x = 0 := by
  rcases hx with hx | hx
  · have : cutoff Ω j =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt (continuous_infDist_pt _) continuous_const).mem_nhds hx]
        with y hy using cutoff_eq_zero hy
    rw [this.fderiv_eq, fderiv_const_apply]
  · have : cutoff Ω j =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt _)).mem_nhds hx]
        with y hy using cutoff_eq_one hy
    rw [this.fderiv_eq, fderiv_const_apply]

theorem tsupport_cutoff_subset (j : ℕ) :
    tsupport (cutoff Ω j) ⊆
      {x | (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut ≤ infDist x Ωᶜ} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le continuous_const (continuous_infDist_pt _))
  by_contra h
  exact hx (cutoff_eq_zero (not_le.1 h))

theorem subset_of_infDist_pos {r : ℝ} (hr : 0 < r) :
    {x : EuclideanSpace ℝ (Fin d) | r ≤ infDist x Ωᶜ} ⊆ Ω := fun x hx => by
  by_contra h
  have : infDist x Ωᶜ = 0 := infDist_zero_of_mem h
  simp only [mem_ofPred_eq, this] at hx
  linarith

theorem isCompact_tsupport_cutoff (hΩb : Bornology.IsBounded Ω) (j : ℕ) :
    IsCompact (tsupport (cutoff Ω j)) :=
  isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    (hΩb.subset ((tsupport_cutoff_subset j).trans (subset_of_infDist_pos (mollBump j).rOut_pos)))

theorem tsupport_cutoff_subset_open (j : ℕ) : tsupport (cutoff Ω j) ⊆ Ω :=
  (tsupport_cutoff_subset j).trans (subset_of_infDist_pos (mollBump j).rOut_pos)

/-- For `x ∈ Ω`, eventually `χ_j(x) = 1` and `Dχ_j(x) = 0`. -/
theorem eventually_cutoff_eq_one (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∀ᶠ j in atTop, cutoff Ω j x = 1 ∧ fderiv ℝ (cutoff Ω j) x = 0 := by
  have hpos : 0 < infDist x Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).1 (fun h => h hx)
  have h4 : Tendsto (fun j : ℕ => 4 * (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)
      atTop (𝓝 0) := by simpa using tendsto_mollBump_rOut.const_mul 4
  filter_upwards [h4.eventually (gt_mem_nhds hpos)] with j hj
  exact ⟨cutoff_eq_one hj, fderiv_cutoff_eq_zero (Or.inr hj)⟩

/-- `|D_e χ_j(x)| dist(x, Ωᶜ) ≤ 4` for a unit vector `e`. -/
theorem abs_fderiv_cutoff_mul_infDist_le (j : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ (cutoff Ω j) x (EuclideanSpace.single i 1)| * infDist x Ωᶜ ≤ 4 := by
  have hr := (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut_pos
  by_cases hx : 4 * (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut < infDist x Ωᶜ
  · rw [fderiv_cutoff_eq_zero (Or.inr hx)]; simp
  · push Not at hx
    have h1 : |fderiv ℝ (cutoff Ω j) x (EuclideanSpace.single i 1)| ≤
        ((mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)⁻¹ := by
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (cutoff Ω j) x).le_opNorm _).trans ?_
      rw [norm_euclideanSingle, mul_one]
      exact norm_fderiv_cutoff_le j x
    calc |fderiv ℝ (cutoff Ω j) x (EuclideanSpace.single i 1)| * infDist x Ωᶜ ≤
          ((mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut)⁻¹ *
            (4 * (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut) :=
          mul_le_mul h1 hx infDist_nonneg (by positivity)
      _ = 4 := by field_simp

theorem eLpNorm_add4_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (a b c e : α → ℂ) :
    eLpNorm (a + b + c + e) p μ ≤ eLpNorm a p μ + eLpNorm b p μ + eLpNorm c p μ +
      eLpNorm e p μ :=
  (eLpNorm_add_le hp1).trans (add_le_add_left ((eLpNorm_add_le hp1).trans
    (add_le_add_left (eLpNorm_add_le hp1) _)) _)

/-- **Vanishing lemma.** On a bounded open `Ω ≠ ℝ^d`, a function `F` with `|F| ≤ dist(·, Ωᶜ) G`,
`G ∈ L_p(Ω)`, which is the `L_p(Ω)`-limit (with first derivatives) of functions with continuous
partial derivatives on `Ω`, lies in `W̊^1_p(Ω)` (`1 ≤ p < ∞`). -/
theorem isW1pZeroOnWith_of_vanishing (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {F : EuclideanSpace ℝ (Fin d) → ℂ} {Fx : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hF : MemLp F p (volume.restrict Ω)) (hFx : ∀ i, MemLp (Fx i) p (volume.restrict Ω))
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : MemLp G p (volume.restrict Ω))
    (hFG : ∀ᵐ x ∂(volume.restrict Ω), ‖F x‖ ≤ infDist x Ωᶜ * G x)
    {φ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {φ' : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hφd : ∀ n i, ∀ x ∈ Ω,
      HasDerivAt (fun s : ℝ => φ n (x + s • EuclideanSpace.single i 1)) (φ' n i x) 0)
    (hφc : ∀ n, ContinuousOn (φ n) Ω) (hφ'c : ∀ n i, ContinuousOn (φ' n i) Ω)
    (hφF : Tendsto (fun n => eLpNorm (φ n - F) p (volume.restrict Ω)) atTop (𝓝 0))
    (hφFx : ∀ i, Tendsto (fun n => eLpNorm (φ' n i - Fx i) p (volume.restrict Ω)) atTop
      (𝓝 0)) :
    IsW1pZeroOnWith p Ω F Fx := by
  set μ := volume.restrict Ω with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hΩf : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  set r : ℕ → ℝ := fun j => (mollBump (E := EuclideanSpace ℝ (Fin d)) j).rOut with hr_def
  have hr : ∀ j, 0 < r j := fun j => (mollBump j).rOut_pos
  set χ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := cutoff Ω with hχ_def
  set Dχ : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun j i x => fderiv ℝ (χ j) x (EuclideanSpace.single i 1) with hDχ_def
  have hχc : ∀ j, Continuous (χ j) := fun j => (contDiff_cutoff j).continuous
  have hDχc : ∀ j i, Continuous (Dχ j i) := fun j i =>
    ((contDiff_cutoff j).continuous_fderiv (by simp)).clm_apply continuous_const
  have hχ1 : ∀ j x, |χ j x| ≤ 1 := fun j x => by
    simpa [Real.norm_eq_abs] using norm_cutoff_le (Ω := Ω) j x
  have hDχb : ∀ j i x, |Dχ j i x| ≤ (r j)⁻¹ := fun j i x => by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ (χ j) x).le_opNorm _).trans ?_
    rw [norm_euclideanSingle, mul_one]
    exact norm_fderiv_cutoff_le j x
  have hφm : ∀ n, AEStronglyMeasurable (φ n) μ := fun n =>
    (hφc n).aestronglyMeasurable hΩ.measurableSet
  have hφ'm : ∀ n i, AEStronglyMeasurable (φ' n i) μ := fun n i =>
    (hφ'c n i).aestronglyMeasurable hΩ.measurableSet
  have hlim1 : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, χ j x = 1 ∧ fderiv ℝ (χ j) x = 0 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    exact eventually_cutoff_eq_one hΩ hΩc hx
  -- membership of the approximants `χ_j φ_n`
  have hmem : ∀ j n, IsW1pZeroOnWith p Ω (fun x => (χ j x : ℂ) * φ n x)
      (fun i x => (Dχ j i x : ℂ) * φ n x + (χ j x : ℂ) * φ' n i x) := fun j n => by
    refine isW1pZeroOnWith_of_compactSupport hΩ hΩf hp1 hp (isCompact_tsupport_cutoff hΩb j)
      (tsupport_cutoff_subset_open j) (fun x hx => by
        simp [hχ_def, image_eq_zero_of_notMem_tsupport hx]) (fun i x hx => ?_)
      ((Complex.continuous_ofReal.comp (hχc j)).continuousOn.mul (hφc n))
      (fun i => ((Complex.continuous_ofReal.comp (hDχc j i)).continuousOn.mul (hφc n)).add
        ((Complex.continuous_ofReal.comp (hχc j)).continuousOn.mul (hφ'c n i)))
    set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hd : HasFDerivAt (χ j) (fderiv ℝ (χ j) x) (x + (0 : ℝ) • e) := by
      simpa using ((contDiff_cutoff j).differentiable (by simp) x).hasFDerivAt
    have h1 := (hd.comp_hasDerivAt (0 : ℝ) hline).ofReal_comp.mul (hφd n i x hx)
    convert h1 using 1
    · rfl
    · simp [hDχ_def, e]
  -- the error terms
  have hT2 := tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hF (B := 2)
    (c := fun j x => χ j x - 1) (fun j => ((hχc j).sub continuous_const).aestronglyMeasurable)
    (fun j => ae_of_all _ fun x => (abs_sub _ _).trans (by
      linarith [hχ1 j x, (abs_one : |(1 : ℝ)| = 1)]))
    (by
      filter_upwards [hlim1] with x hx
      exact tendsto_nhds_of_eventually_eq (by filter_upwards [hx] with j hj; simp [hj.1]))
  have hD4 := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp (hFx i) (B := 2)
    (c := fun j x => χ j x - 1) (fun j => ((hχc j).sub continuous_const).aestronglyMeasurable)
    (fun j => ae_of_all _ fun x => (abs_sub _ _).trans (by
      linarith [hχ1 j x, (abs_one : |(1 : ℝ)| = 1)]))
    (by
      filter_upwards [hlim1] with x hx
      exact tendsto_nhds_of_eventually_eq (by filter_upwards [hx] with j hj; simp [hj.1]))
  have hD2' := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hG.ofReal (B := 4)
    (c := fun j x => |Dχ j i x| * infDist x Ωᶜ)
    (fun j => ((hDχc j i).abs.mul (continuous_infDist_pt _)).aestronglyMeasurable)
    (fun j => ae_of_all _ fun x => by
      rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) infDist_nonneg)]
      exact abs_fderiv_cutoff_mul_infDist_le j x i)
    (by
      filter_upwards [hlim1] with x hx
      exact tendsto_nhds_of_eventually_eq (by
        filter_upwards [hx] with j hj; simp [hDχ_def, hj.2]))
  have hD2 : ∀ i, Tendsto (fun j => eLpNorm (fun x => (Dχ j i x : ℂ) * F x) p μ) atTop
      (𝓝 0) := fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD2' i)
      (fun j => bot_le) fun j => eLpNorm_mono_ae ((Complex.continuous_ofReal.comp
        (hDχc j i)).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards [hFG] with x hx
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_abs, abs_of_nonneg infDist_nonneg, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hx.trans (mul_le_mul_of_nonneg_left ?_ infDist_nonneg))
      (abs_nonneg _)
    exact (le_abs_self _).trans (by simp)
  refine isW1pZeroOnWith_of_approx hp1 fun ε hε => ?_
  set q : ℝ≥0∞ := ε / 2 / 2 with hq_def
  have hq : 0 < q := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  have hqq : q + q = ε / 2 := ENNReal.add_halves _
  obtain ⟨j, hj1, hj2, hj3⟩ := ((ENNReal.tendsto_nhds_zero.1 hT2 q hq).and
    ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hD2 i) q hq).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hD4 i) q hq))).exists
  have hφF' : Tendsto (fun n => ENNReal.ofReal (r j)⁻¹ * eLpNorm (φ n - F) p μ) atTop
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hφF (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨n, hn1, hn2, hn3⟩ := ((ENNReal.tendsto_nhds_zero.1 hφF q hq).and
    ((ENNReal.tendsto_nhds_zero.1 hφF' q hq).and
      (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφFx i) q hq))).exists
  refine ⟨_, _, hmem j n, ?_, fun i => ?_⟩
  · have hsplit : (fun x => (χ j x : ℂ) * φ n x) - F =
        (fun x => (χ j x : ℂ) * (φ n - F) x) + fun x => ((χ j x - 1 : ℝ) : ℂ) * F x := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
    rw [hsplit]
    have e1 : eLpNorm (fun x => (χ j x : ℂ) * (φ n - F) x) p μ ≤ q := by
      refine (eLpNorm_ofReal_mul_le zero_le_one ?_ (ae_of_all _ fun x => hχ1 j x)).trans ?_
      · exact (Complex.continuous_ofReal.comp (hχc j)).aestronglyMeasurable.mul
          ((hφm n).sub hF.aestronglyMeasurable)
      · simpa using hn1
    calc _ ≤ q + q := (eLpNorm_add_le hp1).trans (add_le_add e1 hj1)
      _ ≤ ε := by rw [hqq]; exact ENNReal.half_le_self
  · have hsplit : (fun x => (Dχ j i x : ℂ) * φ n x + (χ j x : ℂ) * φ' n i x) - Fx i =
        (fun x => (Dχ j i x : ℂ) * (φ n - F) x) + (fun x => (Dχ j i x : ℂ) * F x) +
          (fun x => (χ j x : ℂ) * (φ' n i - Fx i) x) +
          fun x => ((χ j x - 1 : ℝ) : ℂ) * Fx i x := by
      funext x; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
    rw [hsplit]
    have e1 : eLpNorm (fun x => (Dχ j i x : ℂ) * (φ n - F) x) p μ ≤ q :=
      (eLpNorm_ofReal_mul_le (inv_nonneg.2 (hr j).le)
        ((Complex.continuous_ofReal.comp (hDχc j i)).aestronglyMeasurable.mul
          ((hφm n).sub hF.aestronglyMeasurable)) (ae_of_all _ fun x => hDχb j i x)).trans hn2
    have e3 : eLpNorm (fun x => (χ j x : ℂ) * (φ' n i - Fx i) x) p μ ≤ q := by
      refine (eLpNorm_ofReal_mul_le zero_le_one ?_ (ae_of_all _ fun x => hχ1 j x)).trans ?_
      · exact (Complex.continuous_ofReal.comp (hχc j)).aestronglyMeasurable.mul
          ((hφ'm n i).sub (hFx i).aestronglyMeasurable)
      · simpa using hn3 i
    calc _ ≤ q + q + q + q := (eLpNorm_add4_le hp1 _ _ _ _).trans
          (add_le_add (add_le_add (add_le_add e1 (hj2 i)) e3) (hj3 i))
      _ = ε := by
          rw [show q + q + q + q = (q + q) + (q + q) by ring, hqq, ENNReal.add_halves]

end ReactionDiffusionLib.EllipticOblique.Internal

end
