/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data
import ReactionDiffusionLib.LamLou.Huska06.Huska_L3_1
import ReactionDiffusionLib.LamLou.Huska06.Huska_L3_5
import ReactionDiffusionLib.LamLou.Huska06.Huska_P3_7
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Main
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryGeom

/-!
# The three steps of the global Harnack chain (internal)

Under `HData` (the hypotheses of Lam–Lou, Theorem 1.2.6 on `Ω × (0, T)`):

* `int_step`: the interior Harnack inequality with lag on a time window `[τ, τ + W]` of fixed
  length (Húska 2006, Proposition 3.7, applied to the translated data);
* `mp_step`: `u(·, τ + W) ≤ e^{Λ⁺ W} M` if `u(·, τ) ≤ M` (Húska 2006, Lemma 3.1, translated);
* `bdry_step`: near `x₀ ∈ ∂Ω`, `u(x, s) ≤ C₅ u(y, t)` for `x ∈ Ω ∩ B(x₀, α₂ r)` at an earlier
  time window and `y ∈ Ω ∩ B(x₀, r)` at a later one (the boundary local maximum principle,
  Húska 2006, Lemma 3.5, combined with the boundary weak Harnack inequality, Proposition 3.6,
  with the same exponent `q`).

Geometry: `exists_interior_pt` (a point at distance `h` from `x₀ ∈ ∂Ω` whose distance to `∂Ω`
is at least `h`, from the uniform interior ball) and `exists_nearest`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.int_step`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.mp_step`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.bdry_step`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

open MeasureTheory Set Filter Metric Topology TauCeti TauCeti.PDE
open scoped RealInnerProductSpace

theorem cyl_ioc {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {α β T : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ T) : (Ω ∩ V) ×ˢ Ioo α β ⊆ Ω ×ˢ Ioc 0 T :=
  fun _ hX => ⟨hX.1.1, hα.trans_lt hX.2.1, hX.2.2.le.trans hβ⟩

theorem cyl_ioo {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {α β T : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ T) : (Ω ∩ V) ×ˢ Ioo α β ⊆ Ω ×ˢ Ioo 0 T :=
  fun _ hX => ⟨hX.1.1, hα.trans_lt hX.2.1, hX.2.2.trans_le hβ⟩

theorem cyl_cl {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {α β T : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ T) : (Ω ∩ V) ×ˢ Ioo α β ⊆ closure Ω ×ˢ Icc 0 T :=
  fun _ hX => ⟨subset_closure hX.1.1, (hα.trans_lt hX.2.1).le, hX.2.2.le.trans hβ⟩

theorem fcyl {N : ℕ} {Ω V : Set (EuclideanSpace ℝ (Fin N))} {α β T : ℝ} (hα : 0 ≤ α)
    (hβ : β ≤ T) : (frontier Ω ∩ V) ×ˢ Ioo α β ⊆ frontier Ω ×ˢ Icc 0 T :=
  fun _ hX => ⟨hX.1.1, (hα.trans_lt hX.2.1).le, hX.2.2.le.trans hβ⟩

theorem bsup_mono {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {I J I' J' : Set ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 g u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hI : I' ⊆ I) (hJ : J' ⊆ J)
    (h : IsParabolicClassicalBoundarySupersolution Ω I J p p0 g u) :
    IsParabolicClassicalBoundarySupersolution Ω I' J' p p0 g u := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  exact ⟨hc.mono (prod_mono le_rfl hI), Du, hDc.mono (prod_mono le_rfl hI),
    fun X hX => hDd X ⟨hX.1, hI hX.2⟩, fun X hX => hBi X ⟨hX.1, hJ hX.2⟩⟩

/-- **Interior step**: Húska's Proposition 3.7 on a translated window of length `W`. -/
theorem int_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    (δ : ℝ) (hδ : 0 < δ) (W lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (T κ : ℝ) (ω : ℝ → ℝ)
      (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), HData Ω T lam Λ κ ω a b p c p0 u →
      ∀ τ : ℝ, 0 ≤ τ → τ + W ≤ T → ∀ s t : ℝ, τ + δ ^ 2 ≤ s → δ ^ 2 ≤ t - s → t ≤ τ + W →
      ∀ x ∈ Ω, δ < infDist x (frontier Ω) → ∀ y ∈ Ω, δ < infDist y (frontier Ω) →
        u (y, s) ≤ C₄ * u (x, t) := by
  obtain ⟨C₄, hC₄, H⟩ := huska_prop_3_7 hΩ δ hδ W lam Λ hlam
  refine ⟨C₄, hC₄, ?_⟩
  intro T κ ω a b p c p0 u hd τ hτ hW s t hs hst ht x hx hxd y hy hyd
  have hs' := hd.shift hτ hW
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) W) := hΩo.measurableSet.prod measurableSet_Ioo
  have hsub : Ω ×ˢ Ioo (0 : ℝ) W ⊆ closure Ω ×ˢ Icc 0 W :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have := H _ _ _ (fun X hX => hs'.hell X ⟨hX.1, hX.2.1, hX.2.2.le⟩)
    (fun X hX => hs'.hbd X ⟨hX.1, hX.2.1, hX.2.2.le⟩) (aesm_a hs'.ha hΩm hsub)
    (aesm_b hs'.hb hΩm hsub) (aesm_c hs'.hc hΩm hsub) _ hs'.hu hs'.hsol hs'.hpos
    (s - τ) (t - τ) (by linarith) (by linarith) (by linarith) x hx hxd y hy hyd
  simpa using this

/-- **Forward bound** from Húska's Lemma 3.1 on a translated window. -/
theorem mp_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsSmoothConnectedDomain Ω)
    {T lam Λ κ : ℝ} {ω : ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hd : HData Ω T lam Λ κ ω a b p c p0 u) (hlam : 0 < lam) (hκ : 0 < κ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {τ W M : ℝ} (hτ : 0 < τ) (hW0 : 0 ≤ W) (hW : τ + W ≤ T)
    (hM : ∀ x ∈ Ω, u (x, τ) ≤ M) :
    ∀ x ∈ Ω, u (x, τ + W) ≤ Real.exp (max Λ 0 * W) * M := by
  have hs' := hd.shift hτ.le hW
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) W) := hΩo.measurableSet.prod measurableSet_Ioo
  have hsub : Ω ×ˢ Ioo (0 : ℝ) W ⊆ closure Ω ×ˢ Icc 0 W :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hM' : ∀ x ∈ Ω, |u ((x, 0) + ((0 : EuclideanSpace ℝ (Fin N)), τ))| ≤ M := by
    intro x hx
    have h0 : 0 ≤ u (x, τ) := hd.hpos _ ⟨hx, hτ, by linarith⟩
    simpa [abs_of_nonneg h0] using hM x hx
  have H := huska_lem_3_1 hΩ W lam Λ κ (max Λ 0) hlam hκ ω hω _ _ _ _ _
    (fun X hX => hs'.hell X ⟨hX.1, hX.2.1, hX.2.2.le⟩)
    (fun X hX => hs'.hbd X ⟨hX.1, hX.2.1, hX.2.2.le⟩) (aesm_a hs'.ha hΩm hsub)
    (aesm_b hs'.hb hΩm hsub) (aesm_c hs'.hc hΩm hsub)
    (fun X hX => hs'.hobl X ⟨hX.1, hX.2.1.le, hX.2.2⟩)
    (fun X hX Y hY => hs'.hmod X ⟨hX.1, hX.2.1.le, hX.2.2⟩ Y ⟨hY.1, hY.2.1.le, hY.2.2⟩)
    (fun X hX => ((le_abs_self _).trans (hs'.hbd X ⟨hX.1, hX.2.1, hX.2.2.le⟩).2.2).trans
      (le_max_left _ _)) _ hs'.hu hs'.hsol
    (bsub_mono Ioc_subset_Icc_self le_rfl hs'.hBsub)
    (bsup_mono Ioc_subset_Icc_self le_rfl hs'.hBsup) M hM'
  intro x hx
  have h1 := (le_abs_self _).trans (H W ⟨hW0, le_rfl⟩ x hx)
  simpa [add_comm] using h1

/-- `Ω ≠ ℝ^N` for bounded `Ω`, `N ≥ 1`. -/
theorem ne_univ_of_bdd {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hN : 0 < N)
    (hΩ : Bornology.IsBounded Ω) : Ω ≠ univ := by
  rintro rfl
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have := hR (mem_univ (EuclideanSpace.single (⟨0, hN⟩ : Fin N) (|R| + 1)))
  have hn : ‖EuclideanSpace.single (⟨0, hN⟩ : Fin N) (|R| + 1)‖ = |R| + 1 := by
    simp [abs_of_pos (by positivity : (0 : ℝ) < |R| + 1)]
  rw [mem_closedBall, dist_zero_right, hn] at this
  linarith [le_abs_self R]

/-- **Nearest boundary point.** -/
theorem exists_nearest {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (hN : 0 < N) (x : EuclideanSpace ℝ (Fin N)) :
    ∃ y ∈ frontier Ω, infDist x (frontier Ω) = dist x y := by
  obtain ⟨hb, hc⟩ := isSmoothConnectedDomain_iff.mp hΩ
  have hne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨hc.nonempty, ne_univ_of_bdd hN hb.isBounded⟩
  have hcpt : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hcpt.exists_infDist_eq_dist hne x

/-- **Interior points near the boundary**, from the uniform interior ball. -/
theorem exists_interior_pt {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (hN : 0 < N) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ frontier Ω, ∀ h : ℝ, 0 < h → h ≤ R →
      ∃ w ∈ Ω, ‖w - y‖ ≤ h ∧ h ≤ infDist w (frontier Ω) := by
  obtain ⟨r₀, K, hr₀, hK, htrap⟩ := Ch01Huska.exists_uniform_trap hΩ hN
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  refine ⟨min (1 / (2 * K)) (r₀ / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro y hy h hh hhR
  obtain ⟨hn, -, hin, -⟩ := htrap y hy
  have hball := Ch01Huska.ball_subset_of_trap (by linarith) hh (hhR.trans (min_le_left _ _))
    (hhR.trans (min_le_right _ _)) hn hin
  refine ⟨y + h • inwardUnitNormal Ω y, hball (mem_ball_self hh), ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_smul, hn, Real.norm_of_nonneg hh.le, mul_one]
  · refine (le_infDist ⟨y, hy⟩).2 fun z hz => ?_
    by_contra hlt
    rw [not_le, dist_comm] at hlt
    have hzΩ : z ∈ Ω := hball (mem_ball.2 hlt)
    rw [hΩo.frontier_eq] at hz
    exact hz.2 hzΩ

/-- **Boundary step**: the boundary local maximum principle (Húska's Lemma 3.5) and the
boundary weak Harnack inequality (Proposition 3.6) with the same exponent `q`. -/
theorem bdry_step {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) (κ : ℝ) (hκ : 0 < κ) (ω : ℝ → ℝ)
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∃ α₂ : ℝ, 0 < α₂ ∧ α₂ < 1 ∧ ∀ lam Λ : ℝ, 0 < lam →
      ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ x₀ ∈ frontier Ω, ∀ (T : ℝ)
      (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c p0 u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), HData Ω T lam Λ κ ω a b p c p0 u →
      ∀ τ : ℝ, 16 * r ^ 2 ≤ τ → τ ≤ T →
      ∀ x ∈ Ω ∩ ball x₀ (α₂ * r), ∀ s ∈ Ioo (τ - 2 * r ^ 2 - (α₂ * r) ^ 2) (τ - 2 * r ^ 2),
      ∀ y ∈ Ω ∩ ball x₀ r, ∀ t ∈ Ioo (τ - r ^ 2) τ, u (x, s) ≤ C₅ * u (y, t) := by
  obtain ⟨ra, hra, α₂, hα0, hα1, HL⟩ := huska_lem_3_5 hΩ κ hκ ω hω
  obtain ⟨rb, hrb, HP⟩ := Ch01Huska.huska_p36 hΩ κ hκ ω hω
  refine ⟨min ra rb, lt_min hra hrb, α₂, hα0, hα1, fun lam Λ hlam => ?_⟩
  obtain ⟨q, hq, C₃, hC₃, HP'⟩ := HP lam Λ hlam
  obtain ⟨C₂, hC₂, HL'⟩ := HL lam Λ hlam q hq
  refine ⟨C₂ * C₃, mul_pos hC₂ hC₃, ?_⟩
  intro r hr hr₁ x₀ hx₀ T a b p c p0 u hd τ hτ hτT x hx s hs y hy t ht
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hr2 : 0 < r ^ 2 := by positivity
  have e16 : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
  have h0 : 0 ≤ τ - (4 * r) ^ 2 := by linarith
  have h1 : 0 ≤ τ - 2 * r ^ 2 - r ^ 2 := by linarith
  have h2 : τ - 2 * r ^ 2 ≤ T := by linarith
  -- the local maximum principle at `(x₀, τ - 2r²)`
  have HL2 := HL' r hr (hr₁.trans (min_le_left _ _)) (x₀, τ - 2 * r ^ 2) hx₀
  dsimp only at HL2
  have hm5 : MeasurableSet ((Ω ∩ ball x₀ r) ×ˢ Ioo (τ - 2 * r ^ 2 - r ^ 2) (τ - 2 * r ^ 2)) :=
    (hΩo.inter isOpen_ball).measurableSet.prod measurableSet_Ioo
  have hI5 : Ioo (τ - 2 * r ^ 2 - r ^ 2) (τ - 2 * r ^ 2) ⊆ Icc 0 T :=
    fun t ht => ⟨(h1.trans_lt ht.1).le, ht.2.le.trans h2⟩
  have hJ5 : Ioo (τ - 2 * r ^ 2 - r ^ 2) (τ - 2 * r ^ 2) ⊆ Ioc 0 T :=
    fun t ht => ⟨h1.trans_lt ht.1, ht.2.le.trans h2⟩
  have hL := HL2 a b p c p0 (fun X hX => hd.hell X (cyl_ioc h1 h2 hX))
    (fun X hX => hd.hbd X (cyl_ioc h1 h2 hX)) (aesm_a hd.ha hm5 (cyl_cl h1 h2))
    (aesm_b hd.hb hm5 (cyl_cl h1 h2)) (aesm_c hd.hc hm5 (cyl_cl h1 h2))
    (fun X hX => hd.hobl X (fcyl h1 h2 hX))
    (fun X hX Y hY => hd.hmod X (fcyl h1 h2 hX) Y (fcyl h1 h2 hY)) u
    (hd.hu.mono (closure_cyl_subset h1 h2)) (fun X hX => hd.hpos X (cyl_ioc h1 h2 hX))
    (fun Q' hQo hQc hQs => strongSol_sub (hd.hsol Q' hQo hQc (hQs.trans (cyl_ioo h1 h2))))
    (bsub_local hI5 hJ5 hd.hBsub) (x, s) ⟨hx, hs⟩
  rw [show τ - 2 * r ^ 2 - r ^ 2 = τ - 3 * r ^ 2 by ring] at hL
  -- the weak Harnack inequality at `(x₀, τ)`
  have HP2 := HP' r hr (hr₁.trans (min_le_right _ _)) (x₀, τ) hx₀
  dsimp only at HP2
  have hm6 : MeasurableSet ((Ω ∩ ball x₀ (4 * r)) ×ˢ Ioo (τ - (4 * r) ^ 2) τ) :=
    (hΩo.inter isOpen_ball).measurableSet.prod measurableSet_Ioo
  have hI6 : Ioo (τ - (4 * r) ^ 2) τ ⊆ Icc 0 T :=
    fun t ht => ⟨(h0.trans_lt ht.1).le, ht.2.le.trans hτT⟩
  have hJ6 : Ioo (τ - (4 * r) ^ 2) τ ⊆ Ioc 0 T :=
    fun t ht => ⟨h0.trans_lt ht.1, ht.2.le.trans hτT⟩
  have hP := HP2 a b p c p0 (fun X hX => hd.hell X (cyl_ioc h0 hτT hX))
    (fun X hX => hd.hbd X (cyl_ioc h0 hτT hX)) (aesm_a hd.ha hm6 (cyl_cl h0 hτT))
    (aesm_b hd.hb hm6 (cyl_cl h0 hτT)) (aesm_c hd.hc hm6 (cyl_cl h0 hτT))
    (fun X hX => hd.hobl X (fcyl h0 hτT hX))
    (fun X hX Y hY => hd.hmod X (fcyl h0 hτT hX) Y (fcyl h0 hτT hY)) u
    (hd.hu.mono (closure_cyl_subset h0 hτT)) (fun X hX => hd.hpos X (cyl_ioc h0 hτT hX))
    (fun Q' hQo hQc hQs => strongSol_sub (Ch01Huska.strongSol_neg
      (hd.hsol Q' hQo hQc (hQs.trans (cyl_ioo h0 hτT)))))
    (bsup_local hI6 hJ6 hd.hBsup) (y, t) ⟨hy, ht⟩
  have huy : 0 ≤ u (y, t) := hd.hpos _ ⟨hy.1, by linarith [ht.1], ht.2.le.trans hτT⟩
  have key : ENNReal.ofReal (u (x, s)) ≤ ENNReal.ofReal (C₂ * C₃ * u (y, t)) := by
    calc ENNReal.ofReal (u (x, s)) ≤ _ := hL
      _ = ENNReal.ofReal C₂ * (ENNReal.ofReal (r ^ (-((N : ℝ) + 2) / q)) *
          eLpNorm u (ENNReal.ofReal q) (volume.restrict
            ((Ω ∩ ball x₀ r) ×ˢ Ioo (τ - 3 * r ^ 2) (τ - 2 * r ^ 2)))) := by rw [mul_assoc]
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (C₃ * u (y, t)) := by gcongr
      _ = ENNReal.ofReal (C₂ * C₃ * u (y, t)) := by
        rw [← ENNReal.ofReal_mul hC₂.le, mul_assoc]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 key

end ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

end
