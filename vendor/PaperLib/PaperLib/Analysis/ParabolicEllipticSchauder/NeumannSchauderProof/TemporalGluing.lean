module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation

/-!
# Parabolic Hölder Exponent Lowering, Horizon Clamping, and Smooth Temporal Gluing Algebra

This module develops auxiliary parabolic Hölder and $C^{2+\delta, 1+\delta/2}$ algebra for the
pure-proof under standard Lean axioms of `TauCeti.PDE.parabolic_neumann_interior_smoothing`:

1. **Quantitative parabolic Hölder exponent lowering** (`MemParabolicHolder.mono_exponent`,
   `parabolicHolderNorm_mono_exponent_le`): downgrades $C^{\delta,\delta/2}(\overline{Q_T})$ to
   $C^{\delta',\delta'/2}(\overline{Q_T})$ ($0 < \delta' \le \delta < 1$) on bounded spatial
   domains, together with slice-Lipschitz-to-Hölder lifting
   (`memParabolicHolder_of_lipschitz_slices`).
2. **Non-expansive temporal clamping** (`timeClamp`, `memParabolicHolder_timeClamp`): extends
   $C^{\delta,\delta/2}(\overline{Q_T})$ data across $t = T$ to arbitrary horizons $S > 0$ without
   increasing the parabolic Hölder norm.
3. **Smooth temporal partition-of-unity algebra in `MemParabolicC21Holder`**
   (`memParabolicC21Holder_finset_sum_smooth_time`,
   `memParabolicC21Holder_congr_of_eq_on_slab_nhd`,
   `parabolicC21HolderNorm_restrict_horizon_le`): proves closure of `MemParabolicC21Holder` under
   finite sums weighted by smooth time functions vanishing near $t = 0$, local-in-time congruence
   on open slab neighborhoods, and horizon monotonicity.

## Main declarations

* `TauCeti.PDE.parabolicHolderNorm_mono_exponent_le`,
  `TauCeti.PDE.MemParabolicHolder.mono_exponent`: quantitative parabolic Hölder exponent lowering.
* `TauCeti.PDE.memParabolicHolder_of_lipschitz_slices`,
  `TauCeti.PDE.timeClamp`, `TauCeti.PDE.memParabolicHolder_timeClamp`: Lipschitz-slice lifting and
  temporal horizon clamping.
* `TauCeti.PDE.memParabolicC21Holder_finset_sum_smooth_time`,
  `TauCeti.PDE.memParabolicC21Holder_congr_of_eq_on_slab_nhd`,
  `TauCeti.PDE.parabolicC21HolderNorm_restrict_horizon_le`: smooth-time linear combinations and
  local slab transfer in `MemParabolicC21Holder`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

section TemporalGluingAlgebra

private lemma rpow_le_max_rpow_mul_rpow_par {d B α β : ℝ} (hd : 0 < d) (hdB : d ≤ B)
    (hαβ : α ≤ β) : d ^ β ≤ max 1 (B ^ (β - α)) * d ^ α := by
  have hpos_α : 0 < d ^ α := Real.rpow_pos_of_pos hd α
  rcases le_or_gt d 1 with hle1 | hgt1
  · exact (Real.rpow_le_rpow_of_exponent_ge hd hle1 hαβ).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos_α.le))
  · rw [show d ^ β = d ^ (β - α) * d ^ α by rw [← Real.rpow_add hd, sub_add_cancel]]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow hd.le hdB (sub_nonneg.mpr hαβ)).trans (le_max_right _ _)) hpos_α.le

/-- Quantitative parabolic Hölder exponent-lowering bound on bounded spatial domains: if
$0 < \delta' \le \delta < 1$, $T > 0$, $\overline{\Omega} \subseteq \overline{B(0, R)}$, and
$g \in C^{\delta,\delta/2}(\overline{Q_T})$, then $g \in C^{\delta',\delta'/2}(\overline{Q_T})$
with $\|g\|_{C^{\delta',\delta'/2}} \le (1 + \max(1, (2R + \sqrt{T})^{\delta - \delta'}))
\|g\|_{C^{\delta,\delta/2}}$. -/
theorem parabolicHolderNorm_mono_exponent_le {n : ℕ} {δ' δ T R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hδ'0 : 0 < δ') (hδ'δ : δ' ≤ δ) (hT : 0 < T)
    (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg : MemParabolicHolder δ Ω T g) :
    MemParabolicHolder δ' Ω T g ∧
      parabolicHolderNorm δ' Ω T g ≤
        (1 + max 1 ((2 * R + Real.sqrt T) ^ (δ - δ'))) * parabolicHolderNorm δ Ω T g := by
  obtain ⟨_, hδ1, hcont, _⟩ := memParabolicHolder_iff.mp hg
  set M_g := parabolicHolderNorm δ Ω T g
  have hMg_nn : 0 ≤ M_g := by
    rw [show M_g = parabolicHolderNorm δ Ω T g from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  set K_diam : ℝ := max 1 ((2 * R + Real.sqrt T) ^ (δ - δ'))
  have hKdiam_nn : 0 ≤ K_diam := le_max_of_le_left zero_le_one
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω T), |g p| ≤ M_g :=
    fun _ hp ↦ abs_le_parabolicHolderNorm hg hp
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω T),
      ∀ q ∈ closure (parabolicCylinder Ω T) \ {p},
        |g p - g q| ≤ (K_diam * M_g) * dist p q ^ δ' := by
    intro p hp q hq
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
    obtain ⟨hqx, hqt⟩ := (mem_closure_parabolicCylinder_iff hT).mp hq.1
    have hd_pos : 0 < dist p q := dist_pos.mpr (Ne.symm hq.2)
    have hd_le : dist p q ≤ 2 * R + Real.sqrt T := by
      rw [ParabolicSpaceTime.dist_eq, dist_eq_norm]
      have hsp : ‖p.space - q.space‖ ≤ 2 * R := by
        linarith [norm_sub_le p.space q.space, hΩ_R p.space hpx, hΩ_R q.space hqx]
      have htm : Real.sqrt |p.time - q.time| ≤ Real.sqrt T :=
        Real.sqrt_le_sqrt (abs_le.mpr ⟨by linarith [hpt.1, hqt.2], by linarith [hpt.2, hqt.1]⟩)
      linarith
    calc |g p - g q|
        ≤ M_g * dist p q ^ δ := abs_sub_le_parabolicHolderNorm hg hp hq.1
      _ ≤ M_g * (K_diam * dist p q ^ δ') :=
          mul_le_mul_of_nonneg_left (rpow_le_max_rpow_mul_rpow_par hd_pos hd_le hδ'δ) hMg_nn
      _ = (K_diam * M_g) * dist p q ^ δ' := by ring
  have hhenorm : parabolicHolderENorm δ' Ω T g ≤ ENNReal.ofReal ((1 + K_diam) * M_g) := by
    rw [show (1 + K_diam) * M_g = M_g + K_diam * M_g by ring,
      ENNReal.ofReal_add hMg_nn (by positivity)]
    exact parabolicHolderENorm_le_of_bounds hsup hdiff
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ'0, hδ'δ.trans_lt hδ1, hcont,
    hhenorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [parabolicHolderNorm_apply]
  exact (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hhenorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Parabolic Hölder spaces on bounded spatial sets are monotone in the exponent: if
$0 < \delta' \le \delta < 1$ and $T > 0$, then
$C^{\delta,\delta/2}(\overline{Q_T}) \subseteq C^{\delta',\delta'/2}(\overline{Q_T})$. -/
theorem MemParabolicHolder.mono_exponent {n : ℕ} {δ' δ T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hδ'0 : 0 < δ') (hδ'δ : δ' ≤ δ) (hT : 0 < T) (hΩ : Bornology.IsBounded Ω)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg : MemParabolicHolder δ Ω T g) :
    MemParabolicHolder δ' Ω T g := by
  obtain ⟨R, _, hR⟩ := hΩ.closure.exists_pos_norm_le
  exact (parabolicHolderNorm_mono_exponent_le hδ'0 hδ'δ hT hR hg).1

/-- Lifts spatial and temporal Lipschitz bounds on $\overline{\Omega} \times [0, S]$ to
`MemParabolicHolder δ Ω S W` with an explicit norm bound. -/
theorem memParabolicHolder_of_lipschitz_slices {n : ℕ} {δ S R B_sup L_sp L_tm : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 0 < S)
    (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R)
    (hB_sup : 0 ≤ B_sup) (hL_sp : 0 ≤ L_sp) (hL_tm : 0 ≤ L_tm)
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hsup : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, |W (ofCoords x t)| ≤ B_sup)
    (hsp : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ L_sp * ‖x - y‖)
    (htm : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ L_tm * |t - s|) :
    let B_sp := L_sp * max 1 ((2 * R) ^ (1 - δ))
    let B_tm := L_tm * max 1 (S ^ (1 - δ / 2))
    MemParabolicHolder δ Ω S W ∧
      parabolicHolderNorm δ Ω S W ≤ B_sup + (B_sp + B_tm) := by
  intro B_sp B_tm
  have hBsp_nn : 0 ≤ B_sp := mul_nonneg hL_sp (le_max_of_le_left zero_le_one)
  have hBtm_nn : 0 ≤ B_tm := mul_nonneg hL_tm (le_max_of_le_left zero_le_one)
  have hsp_rpow : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      |W (ofCoords x t) - W (ofCoords y t)| ≤ B_sp * ‖x - y‖ ^ δ := by
    intro x hx y hy t ht
    rcases eq_or_lt_of_le (norm_nonneg (x - y)) with hd0 | hd_pos
    · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      subst hxy; rw [sub_self, abs_zero]
      exact mul_nonneg hBsp_nn (Real.rpow_nonneg (norm_nonneg _) δ)
    · have hdiam : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y, hΩ_R x hx, hΩ_R y hy]
      have hrpow := rpow_le_max_rpow_mul_rpow_par hd_pos hdiam hδ1.le
      rw [Real.rpow_one] at hrpow
      calc |W (ofCoords x t) - W (ofCoords y t)|
          ≤ L_sp * ‖x - y‖ := hsp x hx y hy t ht
        _ ≤ L_sp * (max 1 ((2 * R) ^ (1 - δ)) * ‖x - y‖ ^ δ) :=
            mul_le_mul_of_nonneg_left hrpow hL_sp
        _ = B_sp * ‖x - y‖ ^ δ := by dsimp [B_sp]; ring
  have htm_rpow : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S,
      |W (ofCoords x t) - W (ofCoords x s)| ≤ B_tm * |t - s| ^ (δ / 2) := by
    intro x hx t ht s hs
    rcases eq_or_lt_of_le (abs_nonneg (t - s)) with hd0 | hd_pos
    · have hts : t = s := sub_eq_zero.mp (abs_eq_zero.mp hd0.symm)
      subst hts; rw [sub_self, abs_zero]
      exact mul_nonneg hBtm_nn (Real.rpow_nonneg (abs_nonneg _) (δ / 2))
    · have hle_S : |t - s| ≤ S := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
      have hrpow := rpow_le_max_rpow_mul_rpow_par hd_pos hle_S (by linarith : δ / 2 ≤ 1)
      rw [Real.rpow_one] at hrpow
      calc |W (ofCoords x t) - W (ofCoords x s)|
          ≤ L_tm * |t - s| := htm x hx t ht s hs
        _ ≤ L_tm * (max 1 (S ^ (1 - δ / 2)) * |t - s| ^ (δ / 2)) :=
            mul_le_mul_of_nonneg_left hrpow hL_tm
        _ = B_tm * |t - s| ^ (δ / 2) := by dsimp [B_tm]; ring
  exact ⟨memParabolicHolder_of_spatial_and_time_rpow hδ0 hδ1 hS hB_sup hBsp_nn hBtm_nn
      hsup hsp_rpow htm_rpow,
    parabolicHolderNorm_le_of_spatial_and_time_rpow hδ0 hS hB_sup hBsp_nn hBtm_nn
      hsup hsp_rpow htm_rpow⟩

/-- Clamps the time coordinate of `ParabolicSpaceTime E` into `[0, T]`. -/
def timeClamp {E : Type*} (T : ℝ) (p : ParabolicSpaceTime E) : ParabolicSpaceTime E :=
  ofCoords p.space (max 0 (min p.time T))

/-- Definitional unfolding of `timeClamp`. -/
theorem timeClamp_def {E : Type*} (T : ℝ) (p : ParabolicSpaceTime E) :
    timeClamp T p = ofCoords p.space (max 0 (min p.time T)) := by rfl

private lemma continuous_timeClamp {E : Type*} [TopologicalSpace E] (T : ℝ) :
    Continuous (timeClamp T : ParabolicSpaceTime E → ParabolicSpaceTime E) := by
  have hfun : (timeClamp T : ParabolicSpaceTime E → ParabolicSpaceTime E) =
      fun p ↦ ofCoords p.space (max 0 (min p.time T)) := funext (timeClamp_def T)
  rw [hfun]
  exact continuous_ofCoords.comp (continuous_space.prodMk
    (continuous_const.max (continuous_time.min continuous_const)))

private lemma dist_timeClamp_le {E : Type*} [PseudoMetricSpace E] (T : ℝ)
    (p q : ParabolicSpaceTime E) : dist (timeClamp T p) (timeClamp T q) ≤ dist p q := by
  rw [timeClamp_def, timeClamp_def, ParabolicSpaceTime.dist_eq, ParabolicSpaceTime.dist_eq]
  simp only [space_ofCoords, time_ofCoords]
  refine add_le_add le_rfl (Real.sqrt_le_sqrt ?_)
  have h1 : |min p.time T - min q.time T| ≤ |p.time - q.time| := by
    rcases le_total p.time T with hpT | hpT <;> rcases le_total q.time T with hqT | hqT
    · simp [min_eq_left hpT, min_eq_left hqT]
    · rw [min_eq_left hpT, min_eq_right hqT]
      exact abs_le.mpr ⟨by linarith [le_abs_self (p.time - q.time), neg_le_abs (p.time - q.time)],
        by linarith [le_abs_self (p.time - q.time), neg_le_abs (p.time - q.time)]⟩
    · rw [min_eq_right hpT, min_eq_left hqT]
      exact abs_le.mpr ⟨by linarith [le_abs_self (p.time - q.time), neg_le_abs (p.time - q.time)],
        by linarith [le_abs_self (p.time - q.time), neg_le_abs (p.time - q.time)]⟩
    · simp [min_eq_right hpT, min_eq_right hqT]
  set a := min p.time T
  set b := min q.time T
  have h2 : |max 0 a - max 0 b| ≤ |a - b| := by
    rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
    · simp [max_eq_left ha, max_eq_left hb]
    · rw [max_eq_left ha, max_eq_right hb]
      exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
    · rw [max_eq_right ha, max_eq_left hb]
      exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
    · simp [max_eq_right ha, max_eq_right hb]
  exact h2.trans h1

/-- `timeClamp T` is the identity whenever `p.time ∈ [0, T]`. -/
theorem timeClamp_of_mem_Icc {E : Type*} {T : ℝ} {p : ParabolicSpaceTime E}
    (hp : p.time ∈ Icc (0 : ℝ) T) : timeClamp T p = p := by
  rw [timeClamp_def]
  ext
  · simp
  · simp [min_eq_left hp.2, max_eq_right hp.1]

private lemma timeClamp_mapsTo_closure {n : ℕ} {T S : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hT : 0 < T) (hS : 0 < S) :
    MapsTo (timeClamp T) (closure (parabolicCylinder Ω S)) (closure (parabolicCylinder Ω T)) := by
  intro p hp
  obtain ⟨hpx, _⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
  rw [mem_closure_parabolicCylinder_iff hT, timeClamp_def]
  simp only [space_ofCoords, time_ofCoords]
  exact ⟨hpx, ⟨le_max_left 0 _, max_le hT.le (min_le_right _ _)⟩⟩

/-- Precomposing with `timeClamp T` extends `g ∈ MemParabolicHolder δ Ω T` to any horizon `S > 0`
without increasing `parabolicHolderNorm`. -/
theorem memParabolicHolder_timeClamp {n : ℕ} {δ T S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hT : 0 < T) (hS : 0 < S)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg : MemParabolicHolder δ Ω T g) :
    MemParabolicHolder δ Ω S (fun p ↦ g (timeClamp T p)) ∧
      parabolicHolderNorm δ Ω S (fun p ↦ g (timeClamp T p)) ≤ parabolicHolderNorm δ Ω T g := by
  obtain ⟨hδ0, hδ1, hcont, hlt⟩ := memParabolicHolder_iff.mp hg
  have hmaps := timeClamp_mapsTo_closure (Ω := Ω) hT hS
  have henorm_le : parabolicHolderENorm δ Ω S (fun p ↦ g (timeClamp T p)) ≤
      parabolicHolderENorm δ Ω T g := by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    refine add_le_add
      (iSup₂_le fun p hp ↦ le_biSup (fun p' ↦ ENNReal.ofReal |g p'|) (hmaps hp))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦ ?_)
    by_cases h_eq : timeClamp T q = timeClamp T p
    · rw [h_eq, sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]; exact bot_le
    · have hc_pos : 0 < dist (timeClamp T p) (timeClamp T q) := dist_pos.mpr (Ne.symm h_eq)
      have hdiv : |g (timeClamp T p) - g (timeClamp T q)| / dist p q ^ δ ≤
          |g (timeClamp T p) - g (timeClamp T q)| / dist (timeClamp T p) (timeClamp T q) ^ δ :=
        div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hc_pos δ)
          (Real.rpow_le_rpow hc_pos.le (dist_timeClamp_le T p q) hδ0.le)
      exact (ENNReal.ofReal_le_ofReal hdiv).trans
        ((le_biSup (fun q' ↦ ENNReal.ofReal
            (|g (timeClamp T p) - g q'| / dist (timeClamp T p) q' ^ δ))
            (s := closure (parabolicCylinder Ω T) \ {timeClamp T p}) ⟨hmaps hq.1, h_eq⟩).trans
          (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω T) \ {p'},
            ENNReal.ofReal (|g p' - g q'| / dist p' q' ^ δ)) (hmaps hp)))
  refine ⟨memParabolicHolder_iff.mpr ⟨hδ0, hδ1,
    hcont.comp (continuous_timeClamp T).continuousOn hmaps, henorm_le.trans_lt hlt⟩, ?_⟩
  rw [parabolicHolderNorm_apply, parabolicHolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne henorm_le

private lemma parabolicHolderENorm_congr_eqOn {n : ℕ} {δ S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {g₁ g₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hEq : EqOn g₁ g₂ (closure (parabolicCylinder Ω S))) :
    parabolicHolderENorm δ Ω S g₁ = parabolicHolderENorm δ Ω S g₂ := by
  rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
  congr 1
  · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ by rw [hEq hp]
  · refine iSup_congr fun p ↦ iSup_congr fun hp ↦ iSup_congr fun q ↦ iSup_congr fun hq ↦ by
      rw [hEq hp, hEq hq.1]

private lemma memParabolicHolder_mul_smooth_time {n : ℕ} {δ S : ℝ} (hS : 0 < S)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hg : MemParabolicHolder δ Ω S g) :
    MemParabolicHolder δ Ω S (fun p ↦ φ p.time * g p) := by
  obtain ⟨hδ0, hδ1, hcont_g, _⟩ := memParabolicHolder_iff.mp hg
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hcomp : IsCompact (Icc (0 : ℝ) S) := isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn
    (hφ.iterate_deriv 1).continuous.continuousOn
  set A₀ : ℝ := max 1 M₀
  set A₁ : ℝ := max 1 M₁
  have hA₀_nn : 0 ≤ A₀ := le_max_of_le_left zero_le_one
  have hA₁_nn : 0 ≤ A₁ := le_max_of_le_left zero_le_one
  have hφ_sup : ∀ t ∈ Icc (0 : ℝ) S, |φ t| ≤ A₀ := fun t ht ↦ by
    have h := hM₀ t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_right 1 M₀)
  have hφ_lip : ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S, |φ t - φ s| ≤ A₁ * |t - s| :=
    fun t ht s hs ↦ by
      have hmv := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := A₁)
        (fun r _ ↦ hφ_cd1.differentiable one_ne_zero r)
        (fun r hr ↦ by
          have h := hM₁ r hr
          simpa only [Function.iterate_one, Real.norm_eq_abs] using h.trans (le_max_right 1 M₁))
        hs ht
      simpa only [Real.norm_eq_abs] using hmv
  set M_g := parabolicHolderNorm δ Ω S g
  have hMg_nn : 0 ≤ M_g := by
    rw [show M_g = parabolicHolderNorm δ Ω S g from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  set K_tm : ℝ := max 1 (S ^ (1 - δ / 2))
  have hKtm_nn : 0 ≤ K_tm := le_max_of_le_left zero_le_one
  have hsup : ∀ p ∈ closure (parabolicCylinder Ω S), |φ p.time * g p| ≤ A₀ * M_g :=
    fun p hp ↦ by
      obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
      rw [abs_mul]
      exact mul_le_mul (hφ_sup p.time hpt) (abs_le_parabolicHolderNorm hg hp)
        (abs_nonneg _) hA₀_nn
  have hdiff : ∀ p ∈ closure (parabolicCylinder Ω S),
      ∀ q ∈ closure (parabolicCylinder Ω S) \ {p},
        |φ p.time * g p - φ q.time * g q| ≤
          (A₀ * M_g + A₁ * K_tm * M_g) * dist p q ^ δ := by
    intro p hp q hq
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
    obtain ⟨_, hqt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hq.1
    have h1 : |φ p.time * (g p - g q)| ≤ A₀ * M_g * dist p q ^ δ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hφ_sup p.time hpt) (abs_sub_le_parabolicHolderNorm hg hp hq.1)
        (abs_nonneg _) hA₀_nn
    have h2 : |(φ p.time - φ q.time) * g q| ≤ A₁ * K_tm * M_g * dist p q ^ δ := by
      have ht_rpow : |p.time - q.time| ≤ K_tm * dist p q ^ δ := by
        rcases eq_or_lt_of_le (abs_nonneg (p.time - q.time)) with h0 | hpos
        · rw [← h0]; exact mul_nonneg hKtm_nn (Real.rpow_nonneg dist_nonneg δ)
        · have hle_S : |p.time - q.time| ≤ S :=
            abs_le.mpr ⟨by linarith [hpt.1, hqt.2], by linarith [hpt.2, hqt.1]⟩
          have hrpow := rpow_le_max_rpow_mul_rpow_par hpos hle_S (by linarith : δ / 2 ≤ 1)
          rw [Real.rpow_one] at hrpow
          have ht_sqrt : |p.time - q.time| ^ (1 / 2 : ℝ) ≤ dist p q := by
            rw [← Real.sqrt_eq_rpow]; exact sqrt_abs_time_sub_le_dist p q
          have hts_rpow : |p.time - q.time| ^ (δ / 2) ≤ dist p q ^ δ := by
            rw [show |p.time - q.time| ^ (δ / 2) = (|p.time - q.time| ^ (1 / 2 : ℝ)) ^ δ by
              rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; ring]
            exact Real.rpow_le_rpow (by positivity) ht_sqrt hδ0.le
          exact hrpow.trans (mul_le_mul_of_nonneg_left hts_rpow hKtm_nn)
      rw [abs_mul]
      calc |φ p.time - φ q.time| * |g q|
          ≤ (A₁ * |p.time - q.time|) * M_g := mul_le_mul (hφ_lip p.time hpt q.time hqt)
                (abs_le_parabolicHolderNorm hg hq.1) (abs_nonneg _) (by positivity)
        _ ≤ (A₁ * (K_tm * dist p q ^ δ)) * M_g :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_rpow hA₁_nn) hMg_nn
        _ = A₁ * K_tm * M_g * dist p q ^ δ := by ring
    calc |φ p.time * g p - φ q.time * g q|
        = |φ p.time * (g p - g q) + (φ p.time - φ q.time) * g q| := by ring_nf
      _ ≤ |φ p.time * (g p - g q)| + |(φ p.time - φ q.time) * g q| := abs_add_le _ _
      _ ≤ A₀ * M_g * dist p q ^ δ + A₁ * K_tm * M_g * dist p q ^ δ := add_le_add h1 h2
      _ = (A₀ * M_g + A₁ * K_tm * M_g) * dist p q ^ δ := by ring
  have hhenorm := parabolicHolderENorm_le_of_bounds hsup hdiff
  exact memParabolicHolder_iff.mpr ⟨hδ0, hδ1,
    (hφ.continuous.comp continuous_time).continuousOn.mul hcont_g,
    hhenorm.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)⟩

private lemma memParabolicC21Holder_mul_smooth_time {n : ℕ} {δ S r₀ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hr₀ : 0 < r₀) (hφ_zero : ∀ t ≤ r₀, φ t = 0)
    {W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hW : MemParabolicC21Holder δ Ω S W) :
    MemParabolicC21Holder δ Ω S (fun p ↦ φ p.time * W p) ∧
      ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
        DifferentiableAt ℝ (fun s ↦ φ s * W (ofCoords x s)) t := by
  obtain ⟨hδ0, hδ1, hS, hW_c2, hW_tdiff, _, _, _, _, hW_lt⟩ := memParabolicC21Holder_iff.mp hW
  have hφ_cd1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ_diff : Differentiable ℝ φ := hφ_cd1.differentiable one_ne_zero
  set F : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ φ p.time * W p
  have hgrad_pt : ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
      parabolicSpatialGrad F (ofCoords x t) i =
        φ t * parabolicSpatialGrad W (ofCoords x t) i := by
    intro i x t
    simp only [F, parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
      gradient_apply_eq_fderiv]
    change fderiv ℝ (φ t • fun y ↦ W (ofCoords y t)) x (EuclideanSpace.single i 1) =
      φ t * fderiv ℝ (fun y ↦ W (ofCoords y t)) x (EuclideanSpace.single i 1)
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  have hgrad_eq : ∀ i : Fin n,
      (fun p ↦ parabolicSpatialGrad F p i) = fun p ↦ φ p.time * parabolicSpatialGrad W p i := by
    intro i; funext p
    simpa only [ofCoords_space_time] using hgrad_pt i p.space p.time
  have hsec_eq : ∀ i j : Fin n,
      parabolicSpatialSecondPartial i j F =
        fun p ↦ φ p.time * parabolicSpatialSecondPartial i j W p := by
    intro i j; funext p
    rw [parabolicSpatialSecondPartial_apply, parabolicSpatialSecondPartial_apply,
      spatialSecondPartial_apply, spatialSecondPartial_apply]
    have hfun : (fun y ↦ gradient (fun z ↦ F (ofCoords z p.time)) y j) =
        (φ p.time • fun y ↦ gradient (fun z ↦ W (ofCoords z p.time)) y j) := by
      funext y
      simpa only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords, Pi.smul_apply,
        smul_eq_mul] using hgrad_pt j y p.time
    rw [hfun, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
  have hhasDeriv : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
      HasDerivAt (fun s ↦ φ s * W (ofCoords x s))
        (deriv φ t * W (ofCoords x t) + φ t * parabolicTimeDeriv W (ofCoords x t)) t := by
    intro x hx t ht
    by_cases ht0 : t < r₀
    · have hev_φ : φ =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds ht0] with s hs using hφ_zero s hs.le
      have hev_F : (fun s ↦ φ s * W (ofCoords x s)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds ht0] with s hs
        rw [hφ_zero s hs.le, zero_mul]
      have hdφ0 : deriv φ t = 0 := by
        rw [hev_φ.deriv_eq, deriv_const]
      rw [hdφ0, hφ_zero t ht0.le, zero_mul, zero_mul, add_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev_F
    · have ht_pos : 0 < t := hr₀.trans_le (not_lt.mp ht0)
      have hd_φ : HasDerivAt φ (deriv φ t) t := (hφ_diff t).hasDerivAt
      have hd_W : HasDerivAt (fun s ↦ W (ofCoords x s))
          (parabolicTimeDeriv W (ofCoords x t)) t := by
        rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
        exact (hW_tdiff x hx t ⟨ht_pos, ht.2⟩).hasDerivAt
      exact hd_φ.fun_mul hd_W
  have hdt_eqOn : EqOn (parabolicTimeDeriv F)
      (fun p ↦ deriv φ p.time * W p + φ p.time * parabolicTimeDeriv W p)
      (closure (parabolicCylinder Ω S)) := by
    intro p hp
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
    rw [parabolicTimeDeriv_apply]
    have hd := (hhasDeriv p.space hpx p.time hpt).deriv
    simpa only [F, time_ofCoords, ofCoords_space_time] using hd
  have hF_h : MemParabolicHolder δ Ω S F :=
    memParabolicHolder_mul_smooth_time hS hφ hW.memParabolicHolder
  have hF_grad : ∀ i : Fin n, MemParabolicHolder δ Ω S (fun p ↦ parabolicSpatialGrad F p i) := by
    intro i; rw [hgrad_eq i]
    exact memParabolicHolder_mul_smooth_time hS hφ (hW.memParabolicHolder_grad i)
  have hF_sec : ∀ i j : Fin n,
      MemParabolicHolder δ Ω S (parabolicSpatialSecondPartial i j F) := by
    intro i j; rw [hsec_eq i j]
    exact memParabolicHolder_mul_smooth_time hS hφ (hW.memParabolicHolder_secondPartial i j)
  have hF_dt_rhs : MemParabolicHolder δ Ω S
      (fun p ↦ deriv φ p.time * W p + φ p.time * parabolicTimeDeriv W p) :=
    (memParabolicHolder_add
      (memParabolicHolder_mul_smooth_time hS (hφ.iterate_deriv 1) hW.memParabolicHolder)
      (memParabolicHolder_mul_smooth_time hS hφ hW.memParabolicHolder_timeDeriv)).1
  have hgt_lt : ∀ i : Fin n, parabolicGradTimeENorm δ Ω S i F < ⊤ := by
    intro i
    have hcomp : IsCompact (Icc (0 : ℝ) S) := isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn hφ.continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ := hcomp.exists_bound_of_continuousOn
      (hφ.iterate_deriv 1).continuous.continuousOn
    set A₀ : ℝ := max 1 M₀
    set A₁ : ℝ := max 1 M₁
    have hA₀_nn : 0 ≤ A₀ := le_max_of_le_left zero_le_one
    have hA₁_nn : 0 ≤ A₁ := le_max_of_le_left zero_le_one
    have hφ_sup : ∀ t ∈ Icc (0 : ℝ) S, |φ t| ≤ A₀ := fun t ht ↦ by
      have h := hM₀ t ht; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_right 1 M₀)
    have hφ_lip : ∀ t ∈ Icc (0 : ℝ) S, ∀ s ∈ Icc (0 : ℝ) S, |φ t - φ s| ≤ A₁ * |t - s| :=
      fun t ht s hs ↦ by
        have hmv := (convex_Icc (0 : ℝ) S).norm_image_sub_le_of_norm_deriv_le (f := φ) (C := A₁)
          (fun r _ ↦ hφ_cd1.differentiable one_ne_zero r)
          (fun r hr ↦ by
            have h := hM₁ r hr
            simpa only [Function.iterate_one, Real.norm_eq_abs] using h.trans (le_max_right 1 M₁))
          hs ht
        simpa only [Real.norm_eq_abs] using hmv
    have hgtW_lt : parabolicGradTimeENorm δ Ω S i W < ⊤ := by
      rw [parabolicC21HolderENorm_apply] at hW_lt
      exact ((le_add_self.trans (Finset.single_le_sum
        (f := fun k ↦ parabolicHolderENorm δ Ω S (fun p ↦ parabolicSpatialGrad W p k) +
          parabolicGradTimeENorm δ Ω S k W) (fun _ _ ↦ bot_le) (Finset.mem_univ i))).trans
        (le_add_self.trans (le_self_add.trans le_self_add))).trans_lt hW_lt
    set M_gt : ℝ := (parabolicGradTimeENorm δ Ω S i W).toReal
    set M_gi : ℝ := parabolicHolderNorm δ Ω S (fun p ↦ parabolicSpatialGrad W p i)
    set K_tm : ℝ := max 1 (S ^ ((1 - δ) / 2))
    have hKtm_nn : 0 ≤ K_tm := le_max_of_le_left zero_le_one
    have hbound : parabolicGradTimeENorm δ Ω S i F ≤
        ENNReal.ofReal (A₀ * M_gt + A₁ * K_tm * M_gi) := by
      rw [parabolicGradTimeENorm_apply]
      refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
      have hts_pos : 0 < |t - s| := abs_sub_pos.mpr (Ne.symm hs.2)
      have hrpow_pos : 0 < |t - s| ^ ((1 + δ) / 2) := Real.rpow_pos_of_pos hts_pos _
      refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ hrpow_pos).mpr ?_)
      rw [hgrad_pt i x t, hgrad_pt i x s]
      have h1 : |φ t * (parabolicSpatialGrad W (ofCoords x t) i -
          parabolicSpatialGrad W (ofCoords x s) i)| ≤ A₀ * M_gt * |t - s| ^ ((1 + δ) / 2) := by
        have hquot_le : ENNReal.ofReal
            (|parabolicSpatialGrad W (ofCoords x t) i -
              parabolicSpatialGrad W (ofCoords x s) i| / |t - s| ^ ((1 + δ) / 2)) ≤
            parabolicGradTimeENorm δ Ω S i W := by
          rw [parabolicGradTimeENorm_apply]
          exact ((le_biSup (fun s' ↦ ENNReal.ofReal
            (|parabolicSpatialGrad W (ofCoords x t) i -
              parabolicSpatialGrad W (ofCoords x s') i| / |t - s'| ^ ((1 + δ) / 2))) hs).trans
            (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) S \ {t'}, ENNReal.ofReal
              (|parabolicSpatialGrad W (ofCoords x t') i -
                parabolicSpatialGrad W (ofCoords x s') i| / |t' - s'| ^ ((1 + δ) / 2))) ht)).trans
            (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) S, ⨆ s' ∈ Icc (0 : ℝ) S \ {t'},
              ENNReal.ofReal (|parabolicSpatialGrad W (ofCoords x' t') i -
                parabolicSpatialGrad W (ofCoords x' s') i| / |t' - s'| ^ ((1 + δ) / 2))) hx)
        have hreal := (div_le_iff₀ hrpow_pos).mp
          ((ENNReal.ofReal_le_iff_le_toReal hgtW_lt.ne).mp hquot_le)
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hφ_sup t ht) hreal (abs_nonneg _) hA₀_nn
      have h2 : |(φ t - φ s) * parabolicSpatialGrad W (ofCoords x s) i| ≤
          A₁ * K_tm * M_gi * |t - s| ^ ((1 + δ) / 2) := by
        have hle_S : |t - s| ≤ S :=
          abs_le.mpr ⟨by linarith [ht.1, hs.1.2], by linarith [ht.2, hs.1.1]⟩
        have hrpow := rpow_le_max_rpow_mul_rpow_par hts_pos hle_S
          (by linarith : (1 + δ) / 2 ≤ 1)
        rw [Real.rpow_one, show 1 - (1 + δ) / 2 = (1 - δ) / 2 by ring] at hrpow
        have hgi_le : |parabolicSpatialGrad W (ofCoords x s) i| ≤ M_gi :=
          abs_le_parabolicHolderNorm (hW.memParabolicHolder_grad i) (by
            rw [mem_closure_parabolicCylinder_iff hS, space_ofCoords, time_ofCoords]
            exact ⟨hx, hs.1⟩)
        have hMgi_nn : 0 ≤ M_gi := (abs_nonneg _).trans hgi_le
        rw [abs_mul]
        calc |φ t - φ s| * |parabolicSpatialGrad W (ofCoords x s) i|
            ≤ (A₁ * |t - s|) * M_gi :=
              mul_le_mul (hφ_lip t ht s hs.1) hgi_le (abs_nonneg _) (by positivity)
          _ ≤ (A₁ * (K_tm * |t - s| ^ ((1 + δ) / 2))) * M_gi :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hA₁_nn) hMgi_nn
          _ = A₁ * K_tm * M_gi * |t - s| ^ ((1 + δ) / 2) := by ring
      calc |φ t * parabolicSpatialGrad W (ofCoords x t) i -
              φ s * parabolicSpatialGrad W (ofCoords x s) i|
          = |φ t * (parabolicSpatialGrad W (ofCoords x t) i -
              parabolicSpatialGrad W (ofCoords x s) i) +
              (φ t - φ s) * parabolicSpatialGrad W (ofCoords x s) i| := by ring_nf
        _ ≤ |φ t * (parabolicSpatialGrad W (ofCoords x t) i -
              parabolicSpatialGrad W (ofCoords x s) i)| +
              |(φ t - φ s) * parabolicSpatialGrad W (ofCoords x s) i| := abs_add_le _ _
        _ ≤ A₀ * M_gt * |t - s| ^ ((1 + δ) / 2) +
              A₁ * K_tm * M_gi * |t - s| ^ ((1 + δ) / 2) := add_le_add h1 h2
        _ = (A₀ * M_gt + A₁ * K_tm * M_gi) * |t - s| ^ ((1 + δ) / 2) := by ring
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨memParabolicC21Holder_iff.mpr ⟨hδ0, hδ1, hS,
    fun t ht ↦ by simpa only [F, time_ofCoords] using contDiff_const.mul (hW_c2 t ht),
    fun x hx t ht ↦ by
      simpa only [F, time_ofCoords] using (hhasDeriv x hx t ⟨ht.1.le, ht.2⟩).differentiableAt,
    (memParabolicHolder_iff.mp hF_h).2.2.1,
    fun i ↦ (memParabolicHolder_iff.mp (hF_grad i)).2.2.1,
    fun i j ↦ (memParabolicHolder_iff.mp (hF_sec i j)).2.2.1,
    (memParabolicHolder_iff.mp hF_dt_rhs).2.2.1.congr hdt_eqOn, ?_⟩,
    fun x hx t ht ↦ (hhasDeriv x hx t ht).differentiableAt⟩
  rw [parabolicC21HolderENorm_apply, parabolicHolderENorm_congr_eqOn hdt_eqOn]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨(memParabolicHolder_iff.mp hF_h).2.2.2, ?_⟩, ?_⟩,
    (memParabolicHolder_iff.mp hF_dt_rhs).2.2.2⟩
  · rw [ENNReal.sum_lt_top]
    exact fun i _ ↦ ENNReal.add_lt_top.mpr ⟨(memParabolicHolder_iff.mp (hF_grad i)).2.2.2, hgt_lt i⟩
  · rw [ENNReal.sum_lt_top]
    intro i _
    rw [ENNReal.sum_lt_top]
    exact fun j _ ↦ (memParabolicHolder_iff.mp (hF_sec i j)).2.2.2

private lemma memParabolicC21Holder_zero {n : ℕ} {δ S : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 0 < S) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    MemParabolicC21Holder δ Ω S (fun _ ↦ 0) := by
  have hg0 : ∀ i : Fin n,
      (fun p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦
        parabolicSpatialGrad (fun _ ↦ (0 : ℝ)) p i) = fun _ ↦ 0 := by
    intro i; funext p
    rw [parabolicSpatialGrad_apply, gradient_apply_eq_fderiv,
      (hasFDerivAt_const (0 : ℝ) p.space).fderiv, zero_apply]
  have hs0 : ∀ i j : Fin n,
      parabolicSpatialSecondPartial i j
        (fun _ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    intro i j; funext p
    have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦
        gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) y j) = fun _ ↦ 0 := by
      funext y
      rw [gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) y).fderiv, zero_apply]
    rw [parabolicSpatialSecondPartial_apply, spatialSecondPartial_apply, hfun,
      (hasFDerivAt_const (0 : ℝ) p.space).fderiv, zero_apply]
  have hdt0 : parabolicTimeDeriv
      (fun _ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    funext p; rw [parabolicTimeDeriv_apply, deriv_const]
  refine memParabolicC21Holder_iff.mpr ⟨hδ0, hδ1, hS,
    fun _ _ ↦ contDiff_const, fun _ _ _ _ ↦ differentiableAt_const 0,
    continuousOn_const,
    fun i ↦ by rw [hg0 i]; exact continuousOn_const,
    fun i j ↦ by rw [hs0 i j]; exact continuousOn_const,
    by rw [hdt0]; exact continuousOn_const, ?_⟩
  have hgt0 : ∀ i : Fin n, parabolicGradTimeENorm δ Ω S i (fun _ ↦ 0) = 0 := by
    intro i
    rw [parabolicGradTimeENorm_apply]
    refine le_antisymm (iSup₂_le fun x _ ↦ iSup₂_le fun t _ ↦ iSup₂_le fun s _ ↦ ?_) bot_le
    have ht0 := congrFun (hg0 i) (ofCoords x t)
    have hs0' := congrFun (hg0 i) (ofCoords x s)
    dsimp only at ht0 hs0'
    rw [ht0, hs0', sub_self, abs_zero, zero_div, ENNReal.ofReal_zero]
  rw [parabolicC21HolderENorm_apply]
  simp_rw [hg0, hs0, hdt0, hgt0]
  change parabolicHolderENorm δ Ω S 0 + (∑ _ : Fin n, (parabolicHolderENorm δ Ω S 0 + 0)) +
    (∑ _ : Fin n, ∑ _ : Fin n, parabolicHolderENorm δ Ω S 0) +
    parabolicHolderENorm δ Ω S 0 < ⊤
  rw [parabolicHolderENorm_zero]; simp

private lemma memParabolicC21Holder_add {n : ℕ} {δ S : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hu₁ : MemParabolicC21Holder δ Ω S u₁) (hu₂ : MemParabolicC21Holder δ Ω S u₂)
    (ht₁ : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, DifferentiableAt ℝ (fun s ↦ u₁ (ofCoords x s)) t)
    (ht₂ : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S, DifferentiableAt ℝ (fun s ↦ u₂ (ofCoords x s)) t) :
    MemParabolicC21Holder δ Ω S (fun p ↦ u₁ p + u₂ p) := by
  obtain ⟨hδ0, hδ1, hS, hc2₁, _, _, _, _, _, hlt₁⟩ := memParabolicC21Holder_iff.mp hu₁
  obtain ⟨_, _, _, hc2₂, _, _, _, _, _, hlt₂⟩ := memParabolicC21Holder_iff.mp hu₂
  set U : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ u₁ p + u₂ p
  have hgrad_pt : ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ∈ Icc (0 : ℝ) S,
      parabolicSpatialGrad U (ofCoords x t) i =
        parabolicSpatialGrad u₁ (ofCoords x t) i + parabolicSpatialGrad u₂ (ofCoords x t) i := by
    intro i x t ht
    have hd1 : DifferentiableAt ℝ (fun y ↦ u₁ (ofCoords y t)) x :=
      (hc2₁ t ht).differentiable (by norm_num) x
    have hd2 : DifferentiableAt ℝ (fun y ↦ u₂ (ofCoords y t)) x :=
      (hc2₂ t ht).differentiable (by norm_num) x
    simp only [U, parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
      gradient_apply_eq_fderiv]
    rw [(hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, add_apply]
  have hgrad_eqOn : ∀ i : Fin n, EqOn (fun p ↦ parabolicSpatialGrad U p i)
      (fun p ↦ parabolicSpatialGrad u₁ p i + parabolicSpatialGrad u₂ p i)
      (closure (parabolicCylinder Ω S)) := by
    intro i p hp
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
    simpa only [ofCoords_space_time] using hgrad_pt i p.space p.time hpt
  have hsec_eqOn : ∀ i j : Fin n, EqOn (parabolicSpatialSecondPartial i j U)
      (fun p ↦ parabolicSpatialSecondPartial i j u₁ p + parabolicSpatialSecondPartial i j u₂ p)
      (closure (parabolicCylinder Ω S)) := by
    intro i j p hp
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
    dsimp only
    rw [parabolicSpatialSecondPartial_apply, parabolicSpatialSecondPartial_apply,
      parabolicSpatialSecondPartial_apply, spatialSecondPartial_apply,
      spatialSecondPartial_apply, spatialSecondPartial_apply]
    have hfun : (fun y ↦ gradient (fun z ↦ U (ofCoords z p.time)) y j) =
        fun y ↦ gradient (fun z ↦ u₁ (ofCoords z p.time)) y j +
          gradient (fun z ↦ u₂ (ofCoords z p.time)) y j := by
      funext y
      simpa only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords] using
        hgrad_pt j y p.time hpt
    have hc1' : ContDiff ℝ ((1 : ℕ) + 1) (fun z ↦ u₁ (ofCoords z p.time)) := by
      rw [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]; exact hc2₁ p.time hpt
    have hc2' : ContDiff ℝ ((1 : ℕ) + 1) (fun z ↦ u₂ (ofCoords z p.time)) := by
      rw [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]; exact hc2₂ p.time hpt
    have hd1 : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ u₁ (ofCoords z p.time)) y j) p.space :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p.space
        ((contDiff_gradient hc1').differentiable one_ne_zero p.space)
    have hd2 : DifferentiableAt ℝ (fun y ↦ gradient (fun z ↦ u₂ (ofCoords z p.time)) y j) p.space :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.comp p.space
        ((contDiff_gradient hc2').differentiable one_ne_zero p.space)
    rw [hfun, (hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv, add_apply]
  have hdt_eqOn : EqOn (parabolicTimeDeriv U)
      (fun p ↦ parabolicTimeDeriv u₁ p + parabolicTimeDeriv u₂ p)
      (closure (parabolicCylinder Ω S)) := by
    intro p hp
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hS).mp hp
    dsimp only
    rw [parabolicTimeDeriv_apply]
    have hd1 : HasDerivAt (fun s ↦ u₁ (ofCoords p.space s))
        (parabolicTimeDeriv u₁ (ofCoords p.space p.time)) p.time := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      exact (ht₁ p.space hpx p.time hpt).hasDerivAt
    have hd2 : HasDerivAt (fun s ↦ u₂ (ofCoords p.space s))
        (parabolicTimeDeriv u₂ (ofCoords p.space p.time)) p.time := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      exact (ht₂ p.space hpx p.time hpt).hasDerivAt
    simpa only [U, ofCoords_space_time] using (hd1.fun_add hd2).deriv
  have hU_h := (memParabolicHolder_add hu₁.memParabolicHolder hu₂.memParabolicHolder).1
  have hU_g := fun i ↦
    (memParabolicHolder_add (hu₁.memParabolicHolder_grad i) (hu₂.memParabolicHolder_grad i)).1
  have hU_s := fun i j ↦
    (memParabolicHolder_add (hu₁.memParabolicHolder_secondPartial i j)
      (hu₂.memParabolicHolder_secondPartial i j)).1
  have hU_dt :=
    (memParabolicHolder_add hu₁.memParabolicHolder_timeDeriv hu₂.memParabolicHolder_timeDeriv).1
  have hgt_le : ∀ i : Fin n, parabolicGradTimeENorm δ Ω S i U ≤
      parabolicGradTimeENorm δ Ω S i u₁ + parabolicGradTimeENorm δ Ω S i u₂ := by
    intro i
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦ ?_
    rw [hgrad_pt i x t ht, hgrad_pt i x s hs.1]
    have hdiv : |(parabolicSpatialGrad u₁ (ofCoords x t) i +
          parabolicSpatialGrad u₂ (ofCoords x t) i) -
        (parabolicSpatialGrad u₁ (ofCoords x s) i +
          parabolicSpatialGrad u₂ (ofCoords x s) i)| / |t - s| ^ ((1 + δ) / 2) ≤
        |parabolicSpatialGrad u₁ (ofCoords x t) i -
          parabolicSpatialGrad u₁ (ofCoords x s) i| / |t - s| ^ ((1 + δ) / 2) +
        |parabolicSpatialGrad u₂ (ofCoords x t) i -
          parabolicSpatialGrad u₂ (ofCoords x s) i| / |t - s| ^ ((1 + δ) / 2) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
      rw [show (parabolicSpatialGrad u₁ (ofCoords x t) i +
            parabolicSpatialGrad u₂ (ofCoords x t) i) -
          (parabolicSpatialGrad u₁ (ofCoords x s) i +
            parabolicSpatialGrad u₂ (ofCoords x s) i) =
          (parabolicSpatialGrad u₁ (ofCoords x t) i -
            parabolicSpatialGrad u₁ (ofCoords x s) i) +
          (parabolicSpatialGrad u₂ (ofCoords x t) i -
            parabolicSpatialGrad u₂ (ofCoords x s) i) by ring]
      exact abs_add_le _ _
    refine (ENNReal.ofReal_le_ofReal hdiv).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add
      (((le_biSup (fun s' ↦ ENNReal.ofReal
          (|parabolicSpatialGrad u₁ (ofCoords x t) i -
            parabolicSpatialGrad u₁ (ofCoords x s') i| / |t - s'| ^ ((1 + δ) / 2))) hs).trans
        (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) S \ {t'}, ENNReal.ofReal
          (|parabolicSpatialGrad u₁ (ofCoords x t') i -
            parabolicSpatialGrad u₁ (ofCoords x s') i| / |t' - s'| ^ ((1 + δ) / 2))) ht)).trans
        (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) S, ⨆ s' ∈ Icc (0 : ℝ) S \ {t'},
          ENNReal.ofReal (|parabolicSpatialGrad u₁ (ofCoords x' t') i -
            parabolicSpatialGrad u₁ (ofCoords x' s') i| / |t' - s'| ^ ((1 + δ) / 2))) hx))
      (((le_biSup (fun s' ↦ ENNReal.ofReal
          (|parabolicSpatialGrad u₂ (ofCoords x t) i -
            parabolicSpatialGrad u₂ (ofCoords x s') i| / |t - s'| ^ ((1 + δ) / 2))) hs).trans
        (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) S \ {t'}, ENNReal.ofReal
          (|parabolicSpatialGrad u₂ (ofCoords x t') i -
            parabolicSpatialGrad u₂ (ofCoords x s') i| / |t' - s'| ^ ((1 + δ) / 2))) ht)).trans
        (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) S, ⨆ s' ∈ Icc (0 : ℝ) S \ {t'},
          ENNReal.ofReal (|parabolicSpatialGrad u₂ (ofCoords x' t') i -
            parabolicSpatialGrad u₂ (ofCoords x' s') i| / |t' - s'| ^ ((1 + δ) / 2))) hx))
  have hgt_lt : ∀ k : Fin n,
      parabolicGradTimeENorm δ Ω S k u₁ + parabolicGradTimeENorm δ Ω S k u₂ < ⊤ := by
    intro k
    rw [parabolicC21HolderENorm_apply] at hlt₁ hlt₂
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ((le_add_self.trans (Finset.single_le_sum
        (f := fun i ↦ parabolicHolderENorm δ Ω S (fun p ↦ parabolicSpatialGrad u₁ p i) +
          parabolicGradTimeENorm δ Ω S i u₁) (fun _ _ ↦ bot_le) (Finset.mem_univ k))).trans
        (le_add_self.trans (le_self_add.trans le_self_add))).trans_lt hlt₁
    · exact ((le_add_self.trans (Finset.single_le_sum
        (f := fun i ↦ parabolicHolderENorm δ Ω S (fun p ↦ parabolicSpatialGrad u₂ p i) +
          parabolicGradTimeENorm δ Ω S i u₂) (fun _ _ ↦ bot_le) (Finset.mem_univ k))).trans
        (le_add_self.trans (le_self_add.trans le_self_add))).trans_lt hlt₂
  refine memParabolicC21Holder_iff.mpr ⟨hδ0, hδ1, hS,
    fun t ht ↦ (hc2₁ t ht).add (hc2₂ t ht),
    fun x hx t ht ↦ (ht₁ x hx t ⟨ht.1.le, ht.2⟩).fun_add (ht₂ x hx t ⟨ht.1.le, ht.2⟩),
    (memParabolicHolder_iff.mp hU_h).2.2.1,
    fun i ↦ (memParabolicHolder_iff.mp (hU_g i)).2.2.1.congr (hgrad_eqOn i),
    fun i j ↦ (memParabolicHolder_iff.mp (hU_s i j)).2.2.1.congr (hsec_eqOn i j),
    (memParabolicHolder_iff.mp hU_dt).2.2.1.congr hdt_eqOn, ?_⟩
  rw [parabolicC21HolderENorm_apply, parabolicHolderENorm_congr_eqOn hdt_eqOn]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨(memParabolicHolder_iff.mp hU_h).2.2.2, ?_⟩, ?_⟩,
    (memParabolicHolder_iff.mp hU_dt).2.2.2⟩
  · rw [ENNReal.sum_lt_top]
    intro i _
    rw [parabolicHolderENorm_congr_eqOn (hgrad_eqOn i)]
    exact ENNReal.add_lt_top.mpr
      ⟨(memParabolicHolder_iff.mp (hU_g i)).2.2.2, (hgt_le i).trans_lt (hgt_lt i)⟩
  · rw [ENNReal.sum_lt_top]
    intro i _
    rw [ENNReal.sum_lt_top]
    intro j _
    rw [parabolicHolderENorm_congr_eqOn (hsec_eqOn i j)]
    exact (memParabolicHolder_iff.mp (hU_s i j)).2.2.2

/-- Closure of `MemParabolicC21Holder δ Ω S` under finite linear combinations with `ContDiff ℝ ∞`
temporal weights vanishing in neighbourhoods of $t = 0$. -/
theorem memParabolicC21Holder_finset_sum_smooth_time {n : ℕ} {δ S : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hS : 0 < S)
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, ContDiff ℝ ∞ (φ k))
    (hφ_zero : ∀ k, ∃ r₀ > 0, ∀ t ≤ r₀, φ k t = 0)
    (W : ℕ → ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
    (hW : ∀ k, MemParabolicC21Holder δ Ω S (W k))
    (K : ℕ) :
    MemParabolicC21Holder δ Ω S (fun p ↦ ∑ k ∈ Finset.range K, φ k p.time * W k p) := by
  suffices h : ∀ M : ℕ,
      (MemParabolicC21Holder δ Ω S (fun p ↦ ∑ k ∈ Finset.range M, φ k p.time * W k p)) ∧
        ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) S,
          DifferentiableAt ℝ (fun s ↦ ∑ k ∈ Finset.range M, φ k s * W k (ofCoords x s)) t from
    (h K).1
  intro M
  induction M with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact ⟨memParabolicC21Holder_zero hδ0 hδ1 hS Ω, fun _ _ _ _ ↦ differentiableAt_const 0⟩
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    obtain ⟨r₀, hr₀, hz⟩ := hφ_zero m
    obtain ⟨hterm_m, htd_m⟩ := memParabolicC21Holder_mul_smooth_time (hφ m) hr₀ hz (hW m)
    exact ⟨memParabolicC21Holder_add ih.1 hterm_m
      (fun x hx t ht ↦ by simpa only [time_ofCoords] using ih.2 x hx t ht)
      (fun x hx t ht ↦ by simpa only [time_ofCoords] using htd_m x hx t ht),
      fun x hx t ht ↦ (ih.2 x hx t ht).fun_add (htd_m x hx t ht)⟩

/-- Monotonicity of `MemParabolicC21Holder` and `parabolicC21HolderNorm` under shrinking the time
horizon $0 < S_1 \le S_2$. -/
theorem parabolicC21HolderNorm_restrict_horizon_le {n : ℕ} {δ S₁ S₂ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hS₁ : 0 < S₁) (hS₁₂ : S₁ ≤ S₂) (hV : MemParabolicC21Holder δ Ω S₂ V) :
    MemParabolicC21Holder δ Ω S₁ V ∧
      parabolicC21HolderNorm δ Ω S₁ V ≤ parabolicC21HolderNorm δ Ω S₂ V := by
  obtain ⟨hδ0, hδ1, hS₂, hc2, htdiff, hcont, hgcont, hscont, htcont, hlt⟩ :=
    memParabolicC21Holder_iff.mp hV
  have hsub : closure (parabolicCylinder Ω S₁) ⊆ closure (parabolicCylinder Ω S₂) := fun p hp ↦ by
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hS₁).mp hp
    exact (mem_closure_parabolicCylinder_iff hS₂).mpr ⟨hpx, ⟨hpt.1, hpt.2.trans hS₁₂⟩⟩
  have hmono_h : ∀ F : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      parabolicHolderENorm δ Ω S₁ F ≤ parabolicHolderENorm δ Ω S₂ F := fun F ↦ by
    rw [parabolicHolderENorm_apply, parabolicHolderENorm_apply]
    exact add_le_add
      (iSup₂_le fun p hp ↦ le_biSup (fun p' ↦ ENNReal.ofReal |F p'|) (hsub hp))
      (iSup₂_le fun p hp ↦ iSup₂_le fun q hq ↦
        (le_biSup (fun q' ↦ ENNReal.ofReal (|F p - F q'| / dist p q' ^ δ))
          (s := closure (parabolicCylinder Ω S₂) \ {p}) ⟨hsub hq.1, hq.2⟩).trans
          (le_biSup (fun p' ↦ ⨆ q' ∈ closure (parabolicCylinder Ω S₂) \ {p'},
            ENNReal.ofReal (|F p' - F q'| / dist p' q' ^ δ)) (hsub hp)))
  have hmono_gt : ∀ i : Fin n,
      parabolicGradTimeENorm δ Ω S₁ i V ≤ parabolicGradTimeENorm δ Ω S₂ i V := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    exact iSup₂_le fun x hx ↦ iSup₂_le fun t ht ↦ iSup₂_le fun s hs ↦
      (((le_biSup (fun s' ↦ ENNReal.ofReal
          (|parabolicSpatialGrad V (ofCoords x t) i -
            parabolicSpatialGrad V (ofCoords x s') i| / |t - s'| ^ ((1 + δ) / 2)))
          (s := Icc (0 : ℝ) S₂ \ {t}) ⟨⟨hs.1.1, hs.1.2.trans hS₁₂⟩, hs.2⟩).trans
        (le_biSup (fun t' ↦ ⨆ s' ∈ Icc (0 : ℝ) S₂ \ {t'}, ENNReal.ofReal
          (|parabolicSpatialGrad V (ofCoords x t') i -
            parabolicSpatialGrad V (ofCoords x s') i| / |t' - s'| ^ ((1 + δ) / 2)))
          (s := Icc (0 : ℝ) S₂) ⟨ht.1, ht.2.trans hS₁₂⟩)).trans
        (le_biSup (fun x' ↦ ⨆ t' ∈ Icc (0 : ℝ) S₂, ⨆ s' ∈ Icc (0 : ℝ) S₂ \ {t'},
          ENNReal.ofReal (|parabolicSpatialGrad V (ofCoords x' t') i -
            parabolicSpatialGrad V (ofCoords x' s') i| / |t' - s'| ^ ((1 + δ) / 2))) hx))
  have henorm_le : parabolicC21HolderENorm δ Ω S₁ V ≤ parabolicC21HolderENorm δ Ω S₂ V := by
    rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply]
    exact add_le_add (add_le_add (add_le_add (hmono_h V)
      (Finset.sum_le_sum fun i _ ↦ add_le_add (hmono_h _) (hmono_gt i)))
      (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hmono_h _)) (hmono_h _)
  refine ⟨memParabolicC21Holder_iff.mpr ⟨hδ0, hδ1, hS₁,
    fun t ht ↦ hc2 t ⟨ht.1, ht.2.trans hS₁₂⟩,
    fun x hx t ht ↦ htdiff x hx t ⟨ht.1, ht.2.trans hS₁₂⟩,
    hcont.mono hsub,
    fun i ↦ (hgcont i).mono hsub,
    fun i j ↦ (hscont i j).mono hsub,
    htcont.mono hsub,
    henorm_le.trans_lt hlt⟩, ?_⟩
  rw [parabolicC21HolderNorm_apply, parabolicC21HolderNorm_apply]
  exact ENNReal.toReal_mono hlt.ne henorm_le

/-- Transfers `MemParabolicC21Holder` on `[0, T - τ]` from `U ∈ MemParabolicC21Holder δ Ω (T + 1)`
to any `u` agreeing with `U` on the open slab `{p | r < p.time < T + 1}` ($0 < r < \tau < T$). -/
theorem memParabolicC21Holder_congr_of_eq_on_slab_nhd {n : ℕ} {δ T τ r : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {U u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hrpos : 0 < r) (hr : r < τ) (hτT : τ < T)
    (hU : MemParabolicC21Holder δ Ω (T + 1) U)
    (heq : ∀ p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)),
      r < p.time → p.time < T + 1 → u p = U p) :
    MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) := by
  have hτ_pos : 0 < τ := hrpos.trans hr
  have hTτ : 0 < T - τ := sub_pos.mpr hτT
  have hU_sh_long : MemParabolicC21Holder δ Ω (T + 1 - τ) (fun p ↦ U (timeShift τ p)) :=
    (memParabolicInteriorC21Holder_iff.mp hU.memParabolicInteriorC21Holder).2.2.2 τ
      ⟨hτ_pos, by linarith⟩
  have hU_sh : MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ U (timeShift τ p)) :=
    (parabolicC21HolderNorm_restrict_horizon_le hTτ (by linarith) hU_sh_long).1
  obtain ⟨hδ0, hδ1, _, hc2U, htdiffU, hcontU, hgcontU, hscontU, htcontU, hltU⟩ :=
    memParabolicC21Holder_iff.mp hU_sh
  have hslice_eq : ∀ s ∈ Icc (0 : ℝ) (T - τ),
      (fun x ↦ u (timeShift τ (ofCoords x s))) = fun x ↦ U (timeShift τ (ofCoords x s)) := by
    intro s hs; funext x
    exact heq _ (by rw [time_timeShift, time_ofCoords]; linarith [hs.1])
      (by rw [time_timeShift, time_ofCoords]; linarith [hs.2])
  have hev_time : ∀ x : EuclideanSpace ℝ (Fin n), ∀ s ∈ Icc (0 : ℝ) (T - τ),
      (fun q ↦ u (timeShift τ (ofCoords x q))) =ᶠ[𝓝 s]
        fun q ↦ U (timeShift τ (ofCoords x q)) := by
    intro x s hs
    have hmem : Ioo (r - τ) (T + 1 - τ) ∈ 𝓝 s :=
      Ioo_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    filter_upwards [hmem] with q hq
    exact heq _ (by rw [time_timeShift, time_ofCoords]; linarith [hq.1])
      (by rw [time_timeShift, time_ofCoords]; linarith [hq.2])
  have hval_eqOn : EqOn (fun p ↦ u (timeShift τ p)) (fun p ↦ U (timeShift τ p))
      (closure (parabolicCylinder Ω (T - τ))) := fun p hp ↦ by
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hTτ).mp hp
    exact heq _ (by rw [time_timeShift]; linarith [hpt.1])
      (by rw [time_timeShift]; linarith [hpt.2])
  have hgrad_pt : ∀ i : Fin n, ∀ x : EuclideanSpace ℝ (Fin n), ∀ s ∈ Icc (0 : ℝ) (T - τ),
      parabolicSpatialGrad (fun q ↦ u (timeShift τ q)) (ofCoords x s) i =
        parabolicSpatialGrad (fun q ↦ U (timeShift τ q)) (ofCoords x s) i := by
    intro i x s hs
    simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords, hslice_eq s hs]
  have hgrad_eqOn : ∀ i : Fin n,
      EqOn (fun p ↦ parabolicSpatialGrad (fun q ↦ u (timeShift τ q)) p i)
        (fun p ↦ parabolicSpatialGrad (fun q ↦ U (timeShift τ q)) p i)
        (closure (parabolicCylinder Ω (T - τ))) := fun i p hp ↦ by
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hTτ).mp hp
    simpa only [ofCoords_space_time] using hgrad_pt i p.space p.time hpt
  have hsec_eqOn : ∀ i j : Fin n,
      EqOn (parabolicSpatialSecondPartial i j (fun q ↦ u (timeShift τ q)))
        (parabolicSpatialSecondPartial i j (fun q ↦ U (timeShift τ q)))
        (closure (parabolicCylinder Ω (T - τ))) := fun i j p hp ↦ by
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hTτ).mp hp
    simp only [parabolicSpatialSecondPartial_apply, hslice_eq p.time hpt]
  have hdt_eqOn : EqOn (parabolicTimeDeriv (fun q ↦ u (timeShift τ q)))
      (parabolicTimeDeriv (fun q ↦ U (timeShift τ q)))
      (closure (parabolicCylinder Ω (T - τ))) := fun p hp ↦ by
    obtain ⟨_, hpt⟩ := (mem_closure_parabolicCylinder_iff hTτ).mp hp
    simp only [parabolicTimeDeriv_apply]
    exact (hev_time p.space p.time hpt).deriv_eq
  have hgt_eq : ∀ i : Fin n,
      parabolicGradTimeENorm δ Ω (T - τ) i (fun q ↦ u (timeShift τ q)) =
        parabolicGradTimeENorm δ Ω (T - τ) i (fun q ↦ U (timeShift τ q)) := fun i ↦ by
    rw [parabolicGradTimeENorm_apply, parabolicGradTimeENorm_apply]
    refine iSup_congr fun x ↦ iSup_congr fun _ ↦ iSup_congr fun t ↦ iSup_congr fun ht ↦
      iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    rw [hgrad_pt i x t ht, hgrad_pt i x s hs.1]
  have henorm_eq : parabolicC21HolderENorm δ Ω (T - τ) (fun q ↦ u (timeShift τ q)) =
      parabolicC21HolderENorm δ Ω (T - τ) (fun q ↦ U (timeShift τ q)) := by
    rw [parabolicC21HolderENorm_apply, parabolicC21HolderENorm_apply,
      parabolicHolderENorm_congr_eqOn hval_eqOn, parabolicHolderENorm_congr_eqOn hdt_eqOn]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [parabolicHolderENorm_congr_eqOn (hgrad_eqOn i), hgt_eq i]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        parabolicHolderENorm_congr_eqOn (hsec_eqOn i j)
  exact memParabolicC21Holder_iff.mpr ⟨hδ0, hδ1, hTτ,
    fun s hs ↦ by rw [hslice_eq s hs]; exact hc2U s hs,
    fun x hx s hs ↦ (htdiffU x hx s hs).congr_of_eventuallyEq (hev_time x s ⟨hs.1.le, hs.2⟩),
    hcontU.congr hval_eqOn,
    fun i ↦ (hgcontU i).congr (hgrad_eqOn i),
    fun i j ↦ (hscontU i j).congr (hsec_eqOn i j),
    htcontU.congr hdt_eqOn,
    by rwa [henorm_eq]⟩

end TemporalGluingAlgebra

end TauCeti.PDE

end
