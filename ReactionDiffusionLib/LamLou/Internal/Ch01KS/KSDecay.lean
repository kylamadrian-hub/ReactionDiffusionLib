/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `ks_shiftParent_iter_props`,
`ks_shiftParent_geo` and the level-climbing structure of `ks_decay` follow the private
`parabolicShiftParent_iter_props`, `parabolicBox_shiftParent_geo` and
`parabolic_unit_geometric_decay` of
`PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.KrylovSafonov`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSBox

/-!
# Geometric decay of superlevel sets (internal)

Towards Lam–Lou, Theorem 1.2.5: the Krylov–Safonov measure decay. In rescaled coordinates
`X = (x₀ + ρ y, τ + ρ² s)`, let `u ≥ 0` be a continuous strong supersolution of `L₀ u ≥ 0` with
`u < 1` at a point `(y_top, t_top)` with `t_top ∈ [5 h₀, 12 h₀]` near the unit cube. Then
`|{u ≥ M^{r+1}} ∩ [0, 1)ⁿ × [0, h₀)| ≤ 2 h₀ θ^r` for all `r`.

Proof: the parabolic ink-spots covering (`TauCeti.PDE.parabolic_ink_spots_covering`, vendored
from PaperLib) with the box lemma `box_lower` (Chen, Ch. 7, Lemmas 3.1 and 3.2), on a family of
shrinking time windows. The level-climbing argument follows the proof of the private lemma
`parabolic_unit_geometric_decay` in PaperLib's `EvansKrylov/KrylovSafonov.lean` (Apache 2.0),
with the box lemma in place of its classical measure estimate.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.ks_decay`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, §3.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem KSSuper.const_mul {lam Λ c : ℝ} {U : Set (𝔼 × ℝ)} {u : 𝔼 × ℝ → ℝ}
    (h : KSSuper lam Λ U u) (hc : 0 < c) : KSSuper lam Λ U (fun X => c * u X) := by
  obtain ⟨hUo, hcont, hp, a, b, ut, ux, uxx, hell, hbd, ham, hbm, hW, hsup⟩ := h
  refine ⟨hUo, continuousOn_const.mul hcont, fun X hX => mul_nonneg hc.le (hp X hX), a, b,
    fun X => c * ut X, fun i X => c * ux i X, fun i j X => c * uxx i j X, hell, hbd, ham, hbm,
    isW21pSobolev_const_mul c hW, ?_⟩
  filter_upwards [hsup] with X hX
  have e1 : ∑ i, ∑ l, a X i l * (c * uxx i l X) = ∑ i, ∑ l, c * (a X i l * uxx i l X) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ i, b X i * (c * ux i X) = ∑ i, c * (b X i * ux i X) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  simp only [← Finset.mul_sum]
  nlinarith [mul_nonneg hc.le hX]

theorem norm_toLp_lt_of_mem_cube (hn : 0 < n) {z : Fin n → ℝ} (hz : z ∈ dyadicCube 0 0) :
    ‖(WithLp.toLp 2 z : 𝔼)‖ < √(n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h0 : (0 : Fin n → ℝ) ∈ dyadicCube (0 : ℤ) (0 : Fin n → ℤ) := by
    rw [dyadicCube_eq_pi]; intro i _; simp
  have := dist_toLp_lt_of_mem_dyadicCube hz h0
  rw [zpow_zero, one_mul, Fintype.card_fin] at this
  simpa [dist_eq_norm] using this

theorem dom_subset (hn : 0 < n) {x₀ : 𝔼} {τ ρ h₀ T₁ : ℝ} {U : Set (𝔼 × ℝ)} (hρ : 0 < ρ)
    (hh₀ : 0 < h₀) (hdomU : ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U)
    (q : ℤ × (Fin n → ℤ) × ℤ) (hq : q.1 ≤ 0) (hc : dyadicCube q.1 q.2.1 ⊆ dyadicCube 0 0)
    (hj : 0 ≤ q.2.2) :
    ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (8 * √(n : ℝ) + 1) * (2 : ℝ) ^ q.1) ×ˢ
      Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1)) T₁ ⊆ U := by
  refine (Set.prod_mono (ball_subset_ball' ?_) (Ioo_subset_Ioo_left ?_)).trans hdomU
  · have hcn := norm_toLp_lt_of_mem_cube hn (hc (centre_mem_dyadicCube q.1 q.2.1))
    have hsk1 : (2 : ℝ) ^ q.1 ≤ 1 := zpow_le_one_of_nonpos₀ one_le_two hq
    have hsk0 : (0 : ℝ) < (2 : ℝ) ^ q.1 := zpow_pos two_pos _
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have e : ‖eCenter q.1 q.2.1‖ < √(n : ℝ) := hcn
    have h1 : (8 * √(n : ℝ) + 1) * (2 : ℝ) ^ q.1 ≤ 8 * √(n : ℝ) + 1 :=
      mul_le_of_le_one_right (by positivity) hsk1
    nlinarith
  · have : (0 : ℝ) ≤ q.2.2 * parabolicStep h₀ q.1 :=
      mul_nonneg (by exact_mod_cast hj) (parabolicStep_pos hh₀ q.1).le
    nlinarith

theorem measurableSet_superlevel_ks (hn : 0 < n) {x₀ : 𝔼} {τ ρ T₁ c : ℝ} {U : Set (𝔼 × ℝ)}
    {lam Λ : ℝ} {u : 𝔼 × ℝ → ℝ} (hρ : 0 < ρ) (hU : KSSuper lam Λ U u)
    (hdomU : ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U) {t₁ : ℝ}
    (hT : τ + ρ ^ 2 * t₁ < T₁) {D : Set ((Fin n → ℝ) × ℝ)} (hD : MeasurableSet D)
    (hDsub : ∀ z ∈ D, z.1 ∈ dyadicCube 0 0 ∧ 0 ≤ z.2 ∧ z.2 ≤ t₁) :
    MeasurableSet ({z : (Fin n → ℝ) × ℝ | c ≤ u (pscale x₀ τ ρ (toE z))} ∩ D) := by
  set V := toE ⁻¹' (pscale x₀ τ ρ ⁻¹' U) with hV
  have hVo : IsOpen V := (hU.1.preimage (continuous_pscale x₀ τ ρ)).preimage continuous_toE
  have hf : ContinuousOn (fun z => u (pscale x₀ τ ρ (toE z))) V :=
    hU.2.1.comp ((continuous_pscale x₀ τ ρ).comp continuous_toE).continuousOn
      fun z hz => hz
  have hW : IsOpen (V ∩ (fun z => u (pscale x₀ τ ρ (toE z))) ⁻¹' Iio c) :=
    hf.isOpen_inter_preimage hVo isOpen_Iio
  have hDV : D ⊆ V := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := hDsub z hz
    refine hdomU ⟨?_, ?_, ?_⟩
    · simp only [pscale, toE]
      rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      have := norm_toLp_lt_of_mem_cube hn h1
      have : ρ * ‖(WithLp.toLp 2 z.1 : 𝔼)‖ < ρ * √(n : ℝ) := mul_lt_mul_of_pos_left this hρ
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    · have : 0 ≤ ρ ^ 2 * z.2 := by positivity
      have : 0 < ρ ^ 2 := by positivity
      simp only [pscale, toE]; linarith
    · have : ρ ^ 2 * z.2 ≤ ρ ^ 2 * t₁ := mul_le_mul_of_nonneg_left h3 (by positivity)
      simp only [pscale, toE]; linarith
  have e : {z : (Fin n → ℝ) × ℝ | c ≤ u (pscale x₀ τ ρ (toE z))} ∩ D =
      D \ (V ∩ (fun z => u (pscale x₀ τ ρ (toE z))) ⁻¹' Iio c) := by
    ext z
    constructor
    · intro h
      exact ⟨h.2, fun h' => absurd h.1 (not_le.mpr h'.2)⟩
    · intro h
      refine ⟨?_, h.1⟩
      by_contra hlt
      exact h.2 ⟨hDV h.1, not_le.mp hlt⟩
  rw [e]; exact hD.diff hW.measurableSet

/-! ### Level climbing (after PaperLib, `EvansKrylov/KrylovSafonov.lean`) -/

theorem ks_shiftParent_iter_props {h₀ : ℝ} (hh₀ : 0 < h₀)
    (q : ℤ × (Fin n → ℤ) × ℤ) (hq_sub : dyadicCube q.1 q.2.1 ⊆ dyadicCube (0 : ℤ) 0)
    (hj_nn : 0 ≤ q.2.2) (s : ℕ) (hs : q.1 + (s : ℤ) ≤ 0) :
    let qs := parabolicShiftParent^[s] q
    qs.1 = q.1 + (s : ℤ) ∧
      dyadicCube qs.1 qs.2.1 ⊆ dyadicCube (0 : ℤ) 0 ∧
      0 ≤ qs.2.2 ∧
      (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 - (4 / 3 : ℝ) * parabolicStep h₀ qs.1 ≤
        (q.2.2 : ℝ) * parabolicStep h₀ q.1 - (4 / 3 : ℝ) * parabolicStep h₀ q.1 := by
  induction s with
  | zero => simp [hq_sub, hj_nn]
  | succ s ih =>
    obtain ⟨hlev, hcube, hnn, hphi⟩ := ih (by omega)
    set qs := parabolicShiftParent^[s] q
    rw [Function.iterate_succ_apply' parabolicShiftParent s q]
    have hlev' : (parabolicShiftParent qs).1 = q.1 + ((s + 1 : ℕ) : ℤ) := by
      rw [parabolicShiftParent_eq]; omega
    have hcube' : dyadicCube (parabolicShiftParent qs).1 (parabolicShiftParent qs).2.1 ⊆
        dyadicCube (0 : ℤ) 0 := by
      have hqs_in_parent : dyadicCube qs.1 qs.2.1 ⊆
          dyadicCube (qs.1 + 1) (fun i ↦ qs.2.1 i / 2) := by
        intro x hx
        rw [mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hx]
      have hne : (dyadicCube (qs.1 + 1) (fun i ↦ qs.2.1 i / 2) ∩ dyadicCube (0 : ℤ) 0).Nonempty :=
        (dyadicCube_nonempty qs.1 qs.2.1).mono (subset_inter hqs_in_parent hcube)
      rw [parabolicShiftParent_eq]
      exact (dyadicCube_subset_or_disjoint (by omega : qs.1 + 1 ≤ 0) _ _).resolve_right
        (not_disjoint_iff_nonempty_inter.2 hne)
    have hnn' : 0 ≤ (parabolicShiftParent qs).2.2 := by
      rw [parabolicShiftParent_eq]; dsimp only; omega
    have hphi' : ((parabolicShiftParent qs).2.2 : ℝ) *
        parabolicStep h₀ (parabolicShiftParent qs).1 -
        (4 / 3 : ℝ) * parabolicStep h₀ (parabolicShiftParent qs).1 ≤
        (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 - (4 / 3 : ℝ) * parabolicStep h₀ qs.1 := by
      rw [parabolicShiftParent_eq]; dsimp only
      rw [parabolicStep_add_one]
      have hdiv : (4 : ℝ) * ((qs.2.2 / 4 : ℤ) : ℝ) ≤ (qs.2.2 : ℝ) := by
        have h1 : 4 * (qs.2.2 / 4) ≤ qs.2.2 := by omega
        exact_mod_cast h1
      have hhk : 0 < parabolicStep h₀ qs.1 := parabolicStep_pos hh₀ qs.1
      push_cast; nlinarith
    exact ⟨hlev', hcube', hnn', hphi'.trans hphi⟩

theorem ks_shiftParent_geo (hn : 0 < n) {h₀ : ℝ} (hh₀ : 0 < h₀)
    {q : ℤ × (Fin n → ℤ) × ℤ} {z : (Fin n → ℝ) × ℝ}
    (hz : z ∈ parabolicBox h₀ (parabolicShiftParent q)) :
    dist (WithLp.toLp 2 z.1 : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1)) <
        2 * (2 : ℝ) ^ q.1 * √(n : ℝ) ∧
    ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 ≤ z.2 ∧
    z.2 < ((q.2.2 : ℝ) + 8) * parabolicStep h₀ q.1 := by
  rw [mem_parabolicBox, parabolicShiftParent_eq] at hz
  dsimp only at hz
  have hc_in_p : (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1) ∈
      dyadicCube (q.1 + 1) (fun i ↦ q.2.1 i / 2) := by
    have hc := centre_mem_dyadicCube q.1 q.2.1
    rw [mem_dyadicCube, dyadicIndex_add_one, mem_dyadicCube.1 hc]
  have hdist := @dist_toLp_lt_of_mem_dyadicCube (Fin n) _ ⟨⟨0, hn⟩⟩ _ _ _ _ hz.1 hc_in_p
  rw [Fintype.card_fin, zpow_add_one₀ two_ne_zero] at hdist
  have hdist' : dist (WithLp.toLp 2 z.1 : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (fun i ↦ ((q.2.1 i : ℝ) + 2⁻¹) * 2 ^ q.1)) <
        2 * (2 : ℝ) ^ q.1 * √(n : ℝ) := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using hdist
  have ht := hz.2
  rw [mem_parabolicTimeInterval, parabolicStep_add_one] at ht
  have hdiv_le : (4 : ℝ) * ((q.2.2 / 4 : ℤ) : ℝ) ≤ (q.2.2 : ℝ) := by
    have h1 : 4 * (q.2.2 / 4) ≤ q.2.2 := by omega
    exact_mod_cast h1
  have hle_div : (q.2.2 : ℝ) ≤ (4 : ℝ) * ((q.2.2 / 4 : ℤ) : ℝ) + 3 := by
    have h1 : q.2.2 ≤ 4 * (q.2.2 / 4) + 3 := by omega
    exact_mod_cast h1
  have hhk : 0 < parabolicStep h₀ q.1 := parabolicStep_pos hh₀ q.1
  push_cast at ht
  exact ⟨hdist', by nlinarith, by nlinarith⟩


/-- **Geometric decay of the superlevel sets.** -/
theorem ks_decay (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ M θ : ℝ, 1 ≤ h₀ ∧ 1 < M ∧ 0 < θ ∧ θ < 1 ∧
      ∀ (x₀ : 𝔼) (τ ρ : ℝ) (U : Set (𝔼 × ℝ)) (u : 𝔼 × ℝ → ℝ) (y_top : 𝔼) (t_top T₁ : ℝ),
      KSSuper lam Λ U u → 0 < ρ → ρ ≤ 1 →
      ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U →
      τ + ρ ^ 2 * t_top < T₁ →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → u (pscale x₀ τ ρ (y_top, t_top)) < 1 →
      ∀ r : ℕ, volume ({z : (Fin n → ℝ) × ℝ | M ^ (r + 1) ≤ u (pscale x₀ τ ρ (toE z))} ∩
          (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀)) ≤
          ENNReal.ofReal (2 * h₀ * θ ^ r) := by
  have hsn_pos : (0 : ℝ) < √(n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  obtain ⟨h₀, M, μ, hh₀1, hM, hμ0, hμ_half, hbox⟩ := box_lower hn hlam hΛ
  have hh₀_pos : 0 < h₀ := by linarith
  have hμ1 : μ < 1 := lt_of_le_of_lt hμ_half (by norm_num)
  set θ := 7 / (7 + 3 * μ)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [div_lt_one (by linarith)]; linarith
  refine ⟨h₀, M, θ, hh₀1, hM, hθ0, hθ1, ?_⟩
  intro x₀ τ ρ U u y_top t_top T₁ hU hρ hρ1 hdomU hT₁ hy_top ht_top5 ht_top12 hu_top
  have hdomq : ∀ q : ℤ × (Fin n → ℤ) × ℤ, q.1 ≤ 0 → dyadicCube q.1 q.2.1 ⊆ dyadicCube 0 0 →
      0 ≤ q.2.2 → ball (x₀ + ρ • eCenter q.1 q.2.1) (ρ * (8 * √(n : ℝ) + 1) * (2 : ℝ) ^ q.1) ×ˢ
        Ioo (τ + ρ ^ 2 * (q.2.2 * parabolicStep h₀ q.1)) T₁ ⊆ U :=
    fun q hq hc hj => dom_subset hn hρ hh₀_pos hdomU q hq hc hj
  let tseq : ℕ → ℝ := fun r ↦ h₀ * (1 + (2 : ℝ)⁻¹ ^ r)
  let D : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦ dyadicCube (0 : ℤ) 0 ×ˢ Ico 0 (tseq r)
  let E : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦
    {z : (Fin n → ℝ) × ℝ | M ^ (r + 1) ≤ u (pscale x₀ τ ρ (toE z))} ∩ D r
  have htseq_le : ∀ r : ℕ, tseq r ≤ 2 * h₀ := fun r ↦ by
    have h1 : (2 : ℝ)⁻¹ ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    simp only [tseq]; nlinarith
  have htseq_succ_le : ∀ r : ℕ, tseq (r + 1) ≤ (3 / 2 : ℝ) * h₀ := fun r ↦ by
    have h1 : (2 : ℝ)⁻¹ ^ (r + 1) ≤ 1 / 2 := by
      rw [pow_succ']
      linarith [pow_le_one₀ (a := (2 : ℝ)⁻¹) (n := r) (by norm_num) (by norm_num)]
    simp only [tseq]; nlinarith
  have htseq_ge : ∀ r : ℕ, h₀ ≤ tseq r := fun r ↦ by
    simp only [tseq]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) r]
  have hD_vol : ∀ r : ℕ, volume (D r) = ENNReal.ofReal (tseq r) := fun r ↦ by
    simp only [D]
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube, zpow_zero, one_pow,
      ENNReal.ofReal_one, one_mul, Real.volume_Ico, sub_zero]
  have hE_meas : ∀ r : ℕ, MeasurableSet (E r) := fun r ↦
    measurableSet_superlevel_ks hn hρ hU hdomU hT₁ ((measurableSet_dyadicCube 0 0).prod
      measurableSet_Ico) fun z hz ↦ ⟨hz.1, hz.2.1, by linarith [hz.2.2, htseq_le r]⟩
  -- Inductive geometric bound `volume (E r) ≤ 2 * h₀ * θ ^ r`.
  have hdecay : ∀ r : ℕ, volume (E r) ≤ ENNReal.ofReal (2 * h₀ * θ ^ r) := by
    intro r
    induction r with
    | zero =>
      calc volume (E 0) ≤ volume (D 0) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (tseq 0) := hD_vol 0
        _ = ENNReal.ofReal (2 * h₀ * θ ^ 0) := by
            congr 1; simp only [tseq, pow_zero]; ring
    | succ r ih =>
      have hEF : E (r + 1) ⊆ E r := by
        intro z ⟨hu_ge, hx, ht⟩
        refine ⟨(pow_le_pow_right₀ hM.le (by omega)).trans hu_ge, hx, ht.1, ht.2.trans_le ?_⟩
        simp only [tseq, pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) r]
      have hE_fin : volume (E (r + 1)) ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := tseq (r + 1)))
          ((measure_mono inter_subset_right).trans_eq (hD_vol (r + 1)))
      have hspot : ∀ q : ℤ × (Fin n → ℤ) × ℤ,
          ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
            volume (E (r + 1) ∩ parabolicBox h₀ q) →
          parabolicBox h₀ (parabolicShiftParent q) ⊆ E r := by
        intro q hq
        have hne : (E (r + 1) ∩ parabolicBox h₀ q).Nonempty := by
          by_contra hempty
          rw [not_nonempty_iff_eq_empty.1 hempty, measure_empty] at hq; exact not_lt_zero hq
        obtain ⟨z₀, ⟨_, hz₀D⟩, hz₀Q⟩ := hne
        rw [mem_parabolicBox, mem_parabolicTimeInterval] at hz₀Q
        -- Step A: `q.1 ≤ 0`.
        have hk_le : q.1 ≤ 0 := by
          by_contra hgt; push Not at hgt
          have h1 : (1 : ℤ) ≤ q.1 := by omega
          have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ q.1 := by
            simpa using zpow_le_zpow_right₀ (a := (2 : ℝ)) one_le_two h1
          have hpow : (8 : ℝ) ≤ ((2 : ℝ) ^ q.1) ^ (n + 2) := by
            calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
              _ ≤ (2 : ℝ) ^ (n + 2) := pow_le_pow_right₀ one_le_two (by omega)
              _ ≤ ((2 : ℝ) ^ q.1) ^ (n + 2) := pow_le_pow_left₀ (by norm_num) h2k (n + 2)
          have hbig : ENNReal.ofReal (4 * h₀) ≤
              ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) := by
            rw [volume_parabolicBox, ← ENNReal.ofReal_mul (by linarith)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hmul : (1 / 2 : ℝ) * (8 * h₀) ≤ (1 - μ) * (h₀ * ((2 : ℝ) ^ q.1) ^ (n + 2)) :=
              mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
            linarith
          have hsmall : volume (E (r + 1) ∩ parabolicBox h₀ q) ≤ ENNReal.ofReal (2 * h₀) := by
            calc volume (E (r + 1) ∩ parabolicBox h₀ q)
                ≤ volume (D (r + 1)) := measure_mono (inter_subset_left.trans inter_subset_right)
              _ = ENNReal.ofReal (tseq (r + 1)) := hD_vol (r + 1)
              _ ≤ ENNReal.ofReal (2 * h₀) := ENNReal.ofReal_le_ofReal (htseq_le (r + 1))
          have hlt := (hbig.trans_lt hq).trans_le hsmall
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hlt; linarith
        have hcube_sub : dyadicCube q.1 q.2.1 ⊆ dyadicCube (0 : ℤ) 0 :=
          (dyadicCube_subset_or_disjoint hk_le q.2.1 0).resolve_right
            (not_disjoint_iff_nonempty_inter.2 ⟨z₀.1, hz₀Q.1, hz₀D.1⟩)
        have hj_nn : 0 ≤ q.2.2 := by
          have hlt0 : (0 : ℝ) < ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 :=
            lt_of_le_of_lt hz₀D.2.1 hz₀Q.2.2
          have h1 : (0 : ℝ) < (q.2.2 : ℝ) + 1 :=
            pos_of_mul_pos_left hlt0 (parabolicStep_pos hh₀_pos q.1).le
          have h2 : (-1 : ℤ) < q.2.2 := by exact_mod_cast (by linarith : (-1 : ℝ) < (q.2.2 : ℝ))
          omega
        have hj_lt : (q.2.2 : ℝ) * parabolicStep h₀ q.1 < tseq (r + 1) :=
          lt_of_le_of_lt hz₀Q.2.1 hz₀D.2.2
        have hdense_q : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ q) <
            volume ({z : (Fin n → ℝ) × ℝ | M * M ^ (r + 1) ≤ u (pscale x₀ τ ρ (toE z))} ∩
              parabolicBox h₀ q) :=
          hq.trans_le (measure_mono fun z hz ↦ ⟨by rw [← pow_succ']; exact hz.1.1, hz.2⟩)
        -- Step B: Split on coarse (`-(r + 2) < q.1`) vs fine (`q.1 ≤ -(r + 2)`).
        by_cases hfine : q.1 ≤ -((r + 2 : ℕ) : ℤ)
        · -- Fine box: shifted parent lands inside `E r`.
          intro z hz
          obtain ⟨hdist, ht_lo, ht_hi⟩ := ks_shiftParent_geo hn hh₀_pos hz
          have h8_le : 8 * parabolicStep h₀ q.1 ≤ tseq r - tseq (r + 1) := by
            have hdiff : tseq r - tseq (r + 1) = h₀ * (2 : ℝ)⁻¹ ^ (r + 1) := by
              simp only [tseq, pow_succ]; ring
            rw [hdiff, parabolicStep_eq]
            have hsq_eq : ((2 : ℝ) ^ q.1) ^ 2 = (2 : ℝ) ^ (2 * q.1) := by
              rw [sq, ← zpow_add₀ two_ne_zero, two_mul]
            have hpow_eq : (8 : ℝ) * (((2 : ℝ) ^ q.1) ^ 2) = (2 : ℝ) ^ (2 * q.1 + 3) := by
              rw [hsq_eq, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
              congr 1; omega
            have hinv_eq : (2 : ℝ)⁻¹ ^ (r + 1) = (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
              rw [zpow_neg, zpow_natCast, inv_pow]
            have h2le : (2 : ℝ) ^ (2 * q.1 + 3) ≤ (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) :=
              zpow_le_zpow_right₀ one_le_two (by omega)
            calc 8 * (h₀ * ((2 : ℝ) ^ q.1) ^ 2)
                = h₀ * (8 * ((2 : ℝ) ^ q.1) ^ 2) := by ring
              _ = h₀ * (2 : ℝ) ^ (2 * q.1 + 3) := by rw [hpow_eq]
              _ ≤ h₀ * (2 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := mul_le_mul_of_nonneg_left h2le hh₀_pos.le
              _ = h₀ * (2 : ℝ)⁻¹ ^ (r + 1) := by rw [hinv_eq]
          have hz_t_lt : z.2 < tseq r := by linarith
          have hz_t_nn : 0 ≤ z.2 := by
            have hj_r : (0 : ℝ) ≤ (q.2.2 : ℝ) := Int.cast_nonneg hj_nn
            have : (0 : ℝ) ≤ ((q.2.2 : ℝ) + 1) * parabolicStep h₀ q.1 :=
              mul_nonneg (by linarith) (parabolicStep_pos hh₀_pos q.1).le
            linarith
          have hz_cube : z.1 ∈ dyadicCube (0 : ℤ) 0 := by
            have hsp := (ks_shiftParent_iter_props hh₀_pos q hcube_sub hj_nn 1
              (by omega)).2.1
            rw [mem_parabolicBox] at hz
            simpa only [Function.iterate_one] using hsp hz.1
          have hu_gt := hbox x₀ τ ρ U u (M ^ (r + 1)) q (WithLp.toLp 2 z.1) z.2 T₁ hU hρ hρ1
            (by positivity) hk_le (hdomq q hk_le hcube_sub hj_nn)
            (by nlinarith [htseq_le r, hz_t_lt]) hdense_q hdist.le ht_lo (by linarith)
          exact ⟨hu_gt, hz_cube, hz_t_nn, hz_t_lt⟩
        · -- Coarse box: climb `-q.1 ≤ r + 1` steps to level `0`, contradicting `u x_top t_top ≤ 1`.
          exfalso; push Not at hfine
          set d : ℕ := (-q.1).toNat
          have hd_eq : q.1 = -(d : ℤ) := by omega
          have hd_le : d ≤ r + 1 := by omega
          have hclimb : ∀ s : ℕ, s ≤ d →
              ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ (parabolicShiftParent^[s] q)) <
                volume ({z : (Fin n → ℝ) × ℝ |
                    M ^ (r + 2 - s) ≤ u (pscale x₀ τ ρ (toE z))} ∩
                  parabolicBox h₀ (parabolicShiftParent^[s] q)) := by
            intro s; induction s with
            | zero => intro _; simpa [pow_succ'] using hdense_q
            | succ s ih =>
              intro hs_le
              have hprev := ih (Nat.le_of_succ_le hs_le)
              set qs := parabolicShiftParent^[s] q
              have hq1_s : q.1 + (s : ℤ) ≤ 0 := by rw [hd_eq]; omega
              obtain ⟨hqs_lev, hqs_cube, hqs_nn, hqs_phi⟩ :=
                ks_shiftParent_iter_props hh₀_pos q hcube_sub hj_nn s hq1_s
              have hqs_le0 : qs.1 ≤ 0 := by rw [hqs_lev, hd_eq]; omega
              have hqs_step_le : parabolicStep h₀ qs.1 ≤ h₀ := by
                have h := parabolicStep_mono hh₀_pos hqs_le0
                simpa [parabolicStep_eq] using h
              have hqs_a_lt : (qs.2.2 : ℝ) * parabolicStep h₀ qs.1 < (17 / 6 : ℝ) * h₀ := by
                have hpos := parabolicStep_pos hh₀_pos q.1
                linarith [htseq_succ_le r]
              rw [Function.iterate_succ_apply' parabolicShiftParent s q]
              have hsub_all : parabolicBox h₀ (parabolicShiftParent qs) ⊆
                  {z : (Fin n → ℝ) × ℝ | M ^ (r + 2 - (s + 1)) ≤ u (pscale x₀ τ ρ (toE z))} := by
                intro z hz
                obtain ⟨hdist, ht_lo, ht_hi⟩ := ks_shiftParent_geo hn hh₀_pos hz
                have hqs_le_neg1 : qs.1 ≤ -1 := by rw [hqs_lev, hd_eq]; omega
                have hhk_le_quarter : parabolicStep h₀ qs.1 ≤ h₀ / 4 := by
                  have h := parabolicStep_mono hh₀_pos hqs_le_neg1
                  rw [parabolicStep_eq h₀ (-1), show ((2 : ℝ) ^ (-1 : ℤ)) ^ 2 = 1 / 4 by norm_num]
                    at h
                  linarith
                have ht_le_top : z.2 ≤ t_top := by linarith
                have hexp_eq : M * M ^ (r + 2 - (s + 1)) = M ^ (r + 2 - s) := by
                  rw [← pow_succ']; congr 1; omega
                have hprev' : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ qs) <
                    volume ({z : (Fin n → ℝ) × ℝ |
                        M * M ^ (r + 2 - (s + 1)) ≤ u (pscale x₀ τ ρ (toE z))} ∩
                      parabolicBox h₀ qs) := by
                  simpa only [hexp_eq] using hprev
                exact hbox x₀ τ ρ U u (M ^ (r + 2 - (s + 1))) qs (WithLp.toLp 2 z.1) z.2 T₁ hU
                  hρ hρ1 (by positivity) hqs_le0 (hdomq qs hqs_le0 hqs_cube hqs_nn)
                  (by nlinarith) hprev' hdist.le ht_lo (by linarith)
              rw [inter_eq_right.2 hsub_all]
              have h1m : ENNReal.ofReal (1 - μ) < 1 := by
                rw [← ENNReal.ofReal_one]
                exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by linarith)
              have hmul_lt := ENNReal.mul_lt_mul_right
                (volume_parabolicBox_pos hh₀_pos (parabolicShiftParent qs)).ne'
                (volume_parabolicBox_ne_top h₀ (parabolicShiftParent qs)) h1m
              simpa only [mul_comm, one_mul] using hmul_lt
          -- At level `0`, step once more to `(x_top, t_top)` to get `1 < u x_top t_top`.
          set qd := parabolicShiftParent^[d] q
          have hq1_d : q.1 + (d : ℤ) ≤ 0 := by rw [hd_eq]; omega
          obtain ⟨hqd_lev, hqd_cube, hqd_nn, hqd_phi⟩ :=
            ks_shiftParent_iter_props hh₀_pos q hcube_sub hj_nn d hq1_d
          have hqd_lev0 : qd.1 = 0 := by rw [hqd_lev, hd_eq]; omega
          have hqd_m0 : qd.2.1 = 0 := by
            by_contra hne
            have hdisj := disjoint_dyadicCube (k := (0 : ℤ)) |>.2 hne
            rw [hqd_lev0] at hqd_cube
            exact (dyadicCube_nonempty 0 qd.2.1).ne_empty (hdisj.eq_bot_of_le hqd_cube)
          have hqd_j_le2 : qd.2.2 ≤ 2 := by
            have hstep0 : parabolicStep h₀ qd.1 = h₀ := by simp [hqd_lev0, parabolicStep_eq]
            rw [hstep0] at hqd_phi
            have hpos := parabolicStep_pos hh₀_pos q.1
            have h2 : (qd.2.2 : ℝ) * h₀ < 3 * h₀ := by linarith [htseq_succ_le r]
            have h4 : qd.2.2 < 3 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hh₀_pos.le
            omega
          have hdist_top : dist y_top (eCenter qd.1 qd.2.1) ≤ 2 * (2 : ℝ) ^ qd.1 * √(n : ℝ) := by
            rw [hqd_lev0, hqd_m0, zpow_zero, mul_one]; exact hy_top
          have hstep0 : parabolicStep h₀ qd.1 = h₀ := by simp [hqd_lev0, parabolicStep_eq]
          have ht_lo_top : ((qd.2.2 : ℝ) + 1) * parabolicStep h₀ qd.1 ≤ t_top := by
            rw [hstep0]; have hle : (qd.2.2 : ℝ) ≤ 2 := by exact_mod_cast hqd_j_le2
            nlinarith
          have ht_hi_top : t_top ≤ ((qd.2.2 : ℝ) + 12) * parabolicStep h₀ qd.1 := by
            rw [hstep0]; have hnn : (0 : ℝ) ≤ (qd.2.2 : ℝ) := Int.cast_nonneg hqd_nn
            nlinarith
          have hd_dense := hclimb d le_rfl
          have hexp_d : M * M ^ (r + 1 - d) = M ^ (r + 2 - d) := by
            rw [← pow_succ']; congr 1; omega
          have hd_dense' : ENNReal.ofReal (1 - μ) * volume (parabolicBox h₀ qd) <
              volume ({z : (Fin n → ℝ) × ℝ |
                  M * M ^ (r + 1 - d) ≤ u (pscale x₀ τ ρ (toE z))} ∩
                parabolicBox h₀ qd) := by
            simpa only [hexp_d] using hd_dense
          have hgt := hbox x₀ τ ρ U u (M ^ (r + 1 - d)) qd y_top t_top T₁ hU hρ hρ1
            (by positivity) (by omega) (hdomq qd (by omega) hqd_cube hqd_nn) hT₁ hd_dense'
            hdist_top ht_lo_top ht_hi_top
          have h1_le : (1 : ℝ) ≤ M ^ (r + 1 - d) := one_le_pow₀ hM.le
          linarith
      have hcov := parabolic_ink_spots_covering hh₀_pos (hE_meas (r + 1)) hEF hE_fin hμ0 hμ1 hspot
      calc volume (E (r + 1))
          ≤ ENNReal.ofReal θ * volume (E r) := hcov
        _ ≤ ENNReal.ofReal θ * ENNReal.ofReal (2 * h₀ * θ ^ r) := by gcongr
        _ = ENNReal.ofReal (2 * h₀ * θ ^ (r + 1)) := by
            rw [← ENNReal.ofReal_mul hθ0.le]
            congr 1; rw [pow_succ]; ring
  intro r
  have hsub : {z : (Fin n → ℝ) × ℝ | M ^ (r + 1) ≤ u (pscale x₀ τ ρ (toE z))} ∩
      (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀) ⊆ E r :=
    inter_subset_inter_right _ (prod_mono subset_rfl (Ico_subset_Ico_right (htseq_ge r)))
  exact (measure_mono hsub).trans (hdecay r)

/-! ### Dyadic-shell `L^{p₀}` integration and unit-scale weak Harnack -/

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
