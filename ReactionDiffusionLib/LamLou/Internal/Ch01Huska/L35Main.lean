/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.L35Point
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryGeom
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The boundary local maximum principle (internal)

Húska 2006, Lemma 3.5, in the form of the statement `LamLou.huska_lem_3_5`: for `N = 0`
the boundary is empty; for `N > 0`, `lem35_point` at each point of `Q_{α₂ r}(X₀)` with the
exponent `q_j = (N + 1)/(j + 1) ≤ q`, `j = ⌈(N + 1)/q⌉₊`, followed by Hölder's inequality on
`Q_r(X₀)` (`|Q_r(X₀)| ≤ |B_1| r^{N+2}`) and the scaling `ρ = r (1 + θ²/4)/3`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.huska_l35`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function Metric MeasureTheory Set Topology TauCeti.PDE
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ}

theorem frontier_fin_zero (Ω : Set (EuclideanSpace ℝ (Fin 0))) : frontier Ω = ∅ := by
  have hsub : ∀ y z : EuclideanSpace ℝ (Fin 0), y = z := fun y z => PiLp.ext fun i => i.elim0
  rcases Set.eq_empty_or_nonempty Ω with h | ⟨x, hx⟩
  · rw [h, frontier_empty]
  · have : Ω = univ := eq_univ_of_forall fun y => hsub x y ▸ hx
    rw [this, frontier_univ]

/-- The measure of `Q_r(X₀)`. -/
theorem volume_cyl_le {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {x₀ : EuclideanSpace ℝ (Fin N)}
    {t₀ r : ℝ} (hr : 0 < r) (hU : U ⊆ ball x₀ r ×ˢ Ioo (t₀ - r ^ 2) t₀) :
    volume U ≤ ENNReal.ofReal
      ((volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal * r ^ (N + 2)) := by
  refine (measure_mono hU).trans (le_of_eq ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball_of_pos _ _ hr,
    finrank_euclideanSpace_fin, Real.volume_Ioo, ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

/-- **Hölder's inequality on `Q_r(X₀)`.** -/
theorem eLpNorm_cyl_le {U : Set (EuclideanSpace ℝ (Fin N) × ℝ)} {x₀ : EuclideanSpace ℝ (Fin N)}
    {t₀ r : ℝ} (hr : 0 < r) (hU : U ⊆ ball x₀ r ×ˢ Ioo (t₀ - r ^ 2) t₀)
    {v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hv : AEStronglyMeasurable v (volume.restrict U))
    {q qj : ℝ} (hqj : 0 < qj) (hqjq : qj ≤ q) :
    eLpNorm v (ENNReal.ofReal qj) (volume.restrict U) ≤
      eLpNorm v (ENNReal.ofReal q) (volume.restrict U) * ENNReal.ofReal
        (((volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal * r ^ (N + 2)) ^
          (1 / qj - 1 / q)) := by
  have hq : 0 < q := hqj.trans_le hqjq
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqjq) hv).trans ?_
  rw [ENNReal.toReal_ofReal hqj.le, ENNReal.toReal_ofReal hq.le, Measure.restrict_apply_univ]
  have he : 0 ≤ 1 / qj - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hqj hqjq)
  gcongr
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) he]
  exact ENNReal.rpow_le_rpow (volume_cyl_le hr hU) he

/-- The scaling of the constants. -/
theorem l35_scale {C B V r qj q : ℝ} (hB : 0 < B) (hV : 0 ≤ V) (hr : 0 < r) (hqj : 0 < qj)
    (hq : 0 < q) :
    C * (r / 3 * B) ^ (-((N : ℝ) + 2) / qj) * (V * r ^ (N + 2)) ^ (1 / qj - 1 / q) =
      C * (B / 3) ^ (-((N : ℝ) + 2) / qj) * V ^ (1 / qj - 1 / q) *
        r ^ (-((N : ℝ) + 2) / q) := by
  have e1 : r / 3 * B = r * (B / 3) := by ring
  rw [e1, Real.mul_rpow hr.le (by positivity), Real.mul_rpow hV (by positivity),
    ← Real.rpow_natCast r (N + 2), ← Real.rpow_mul hr.le]
  have e2 : r ^ (-((N : ℝ) + 2) / qj) * r ^ ((((N + 2 : ℕ) : ℝ)) * (1 / qj - 1 / q)) =
      r ^ (-((N : ℝ) + 2) / q) := by
    rw [← Real.rpow_add hr]
    congr 1
    push_cast
    field_simp
    ring
  rw [← e2]
  ring

/-- **The boundary local maximum principle** (the statement of `LamLou.huska_lem_3_5`). -/
theorem huska_l35 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ α₂ : ℝ, 0 < α₂ ∧ α₂ < 1 ∧
      ∀ lam0 Λ : ℝ, 0 < lam0 → ∀ q : ℝ, 0 < q → ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ X₀ : EuclideanSpace ℝ (Fin N) × ℝ, X₀.1 ∈ frontier Ω →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j)
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i)
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2))) →
      AEStronglyMeasurable c
        (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) →
      (∀ X ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ∀ Y ∈ (frontier Ω ∩ closedBall X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) →
      ∀ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn v (closure ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) →
      (∀ X ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2, 0 ≤ v X) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2 →
        LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) v) →
      LamLou.IsParabolicClassicalBoundarySubsolution (Ω ∩ ball X₀.1 r)
        (Ioo (X₀.2 - r ^ 2) X₀.2)
        (Ioo (X₀.2 - r ^ 2) X₀.2) ((frontier Ω ×ˢ univ).indicator p)
        ((frontier Ω ×ˢ univ).indicator p0) (fun _ => 0) v →
      ∀ X ∈ (Ω ∩ ball X₀.1 (α₂ * r)) ×ˢ Ioo (X₀.2 - (α₂ * r) ^ 2) X₀.2,
        ENNReal.ofReal (v X) ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (r ^ (-((N : ℝ) + 2) / q)) *
          eLpNorm v (ENNReal.ofReal q)
            (volume.restrict ((Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    refine ⟨1, one_pos, 1 / 2, by norm_num, by norm_num, fun lam0 Λ _ q _ => ⟨1, one_pos, ?_⟩⟩
    intro r _ _ X₀ hX₀
    rw [frontier_fin_zero Ω] at hX₀
    exact (notMem_empty _ hX₀).elim
  have hΩo : IsOpen Ω := (isSmoothBoundedDomain_iff.mp (isSmoothConnectedDomain_iff.mp hΩ).1).1
  obtain ⟨r₀, K, hr₀, hK, htrap⟩ := exists_uniform_trap hΩ hN
  have hκ' : 0 < min κ 1 := lt_min hκ one_pos
  have hε : 0 < κ * min κ 1 / 32 := by positivity
  obtain ⟨δω, hδω, hδωs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hω (Iio_mem_nhds hε))
  have hωs : ∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32 := fun d h1 h2 => hδωs ⟨h1, h2⟩
  have hK0 : 0 < K := by linarith
  have hδω' : 0 < δω := hδω
  refine ⟨min (min (r₀ / 2) (3 / (4 * K))) (min (δω / 2) 1),
    lt_min (lt_min (by positivity) (div_pos (by norm_num) (by positivity)))
      (lt_min (by positivity) one_pos),
    min κ 1 / 4 / 12, by positivity, ?_, ?_⟩
  · have : min κ 1 ≤ 1 := min_le_right _ _
    linarith
  intro lam0 Λ hlam q hq
  set j : ℕ := ⌈((N : ℝ) + 1) / q⌉₊ with hj
  set qj : ℝ := ((N : ℝ) + 1) / (j + 1) with hqj
  have hqj0 : 0 < qj := by positivity
  have hqjq : qj ≤ q := by
    rw [hqj, div_le_iff₀ (by positivity)]
    have h1 : ((N : ℝ) + 1) / q ≤ j := Nat.le_ceil _
    rw [div_le_iff₀ hq] at h1
    nlinarith
  obtain ⟨C, hC, hstr⟩ := bdry_strong_lmp hN hlam (R₀ := 1) one_pos
    (L := 8 / min κ 1) (by positivity) (η₀ := ((1 / 2) * ((min κ 1 / 4) ^ 2 / 4) ^ 2) ^ (j + 1))
    (by positivity) j (Λ := Λ)
  set B : ℝ := 1 + (min κ 1 / 4) ^ 2 / 4 with hB
  have hB0 : 0 < B := by positivity
  set V : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C * (B / 3) ^ (-((N : ℝ) + 2) / qj) * (V + 1) ^ (1 / qj - 1 / q), by positivity, ?_⟩
  intro r hr hr₁ X₀ hX₀ a b p c p0 hell hbd ham hbm hcm hobl hmod v hv hv0 hsub hB' X hX
  have hr1 := hr₁.trans (min_le_left _ _)
  have hr2 := hr₁.trans (min_le_right _ _)
  have hpt := lem35_point hΩo hκ hr₀ hK htrap hωs hstr hr
    ((hr1.trans (min_le_left _ _))) (hr1.trans (min_le_right _ _))
    ((hr2.trans (min_le_left _ _)).trans_lt (half_lt_self hδω')) (hr2.trans (min_le_right _ _))
    X₀.1 X₀.2 hX₀ a b p c p0 hell hbd ham hbm hcm hobl hmod v hv hv0 hsub hB' X.1 X.2 hX
  refine hpt.trans ?_
  set U := (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2 with hU
  have hUm : MeasurableSet U := ((hΩo.inter isOpen_ball).prod isOpen_Ioo).measurableSet
  have hUb : U ⊆ ball X₀.1 r ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2 := prod_mono inter_subset_right le_rfl
  have hvm : AEStronglyMeasurable v (volume.restrict U) :=
    (hv.mono subset_closure).aestronglyMeasurable hUm
  have hH := eLpNorm_cyl_le hr hUb hvm hqj0 hqjq
  have he : 0 ≤ 1 / qj - 1 / q := sub_nonneg.2 (one_div_le_one_div_of_le hqj0 hqjq)
  have hVV : (V * r ^ (N + 2)) ^ (1 / qj - 1 / q) ≤ ((V + 1) * r ^ (N + 2)) ^ (1 / qj - 1 / q) :=
    Real.rpow_le_rpow (by positivity) (by gcongr; linarith) he
  have hsc := l35_scale (C := C) (N := N) hB0 (by linarith : (0 : ℝ) ≤ V + 1) hr hqj0
    (hqj0.trans_le hqjq)
  calc ENNReal.ofReal C * ENNReal.ofReal ((r / 3 * B) ^ (-((N : ℝ) + 2) / qj)) *
        eLpNorm v (ENNReal.ofReal qj) (volume.restrict U)
      ≤ ENNReal.ofReal C * ENNReal.ofReal ((r / 3 * B) ^ (-((N : ℝ) + 2) / qj)) *
        (eLpNorm v (ENNReal.ofReal q) (volume.restrict U) *
          ENNReal.ofReal (((V + 1) * r ^ (N + 2)) ^ (1 / qj - 1 / q))) := by
        gcongr
        exact hH.trans (by gcongr)
    _ = ENNReal.ofReal (C * (r / 3 * B) ^ (-((N : ℝ) + 2) / qj) *
          ((V + 1) * r ^ (N + 2)) ^ (1 / qj - 1 / q)) *
          eLpNorm v (ENNReal.ofReal q) (volume.restrict U) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hC.le]
        ring
    _ = _ := by
        rw [hsc, ENNReal.ofReal_mul (by positivity)]

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
