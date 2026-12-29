/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `ks_lintegral_rpow_le` follows the
private `lintegral_rpow_le_of_geometric_decay` of
`PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.KrylovSafonov`.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSDecay
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The local forward Harnack inequality (internal)

Towards Lam–Lou, Theorem 1.2.5: for a nonnegative strong solution `u` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = 0` (bounded measurable coefficients) in
`B_{(10√n + 1)ρ}(x) × (s − (h₀ + 1)ρ², T₁)`, one has `u(x, s) ≤ H u(y, t)` whenever
`|y − x| ≤ ρ`, `(9/2) h₀ ρ² ≤ t − s ≤ 11 h₀ ρ²` and `t < T₁`, with `H` independent of `ρ ≤ 1`.

Proof: `v = e^{Λ t} u` is a supersolution of `L₀ v ≥ 0` (`ExpTransform`). The geometric decay
`ks_decay` and the layer-cake formula bound `∫ (v / v(y, t))^q` over a cylinder below `(x, s)`;
the local maximum principle `strong_lmp_cyl` (exponent `q = (n + 1)/(j + 1)`) bounds `u(x, s)` by
this integral. The layer-cake lemma `ks_lintegral_rpow_le` is the private lemma
`lintegral_rpow_le_of_geometric_decay` of PaperLib's `EvansKrylov/KrylovSafonov.lean`
(Apache 2.0), copied unchanged.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.local_harnack`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Theorem 3.5.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### The layer-cake bound (PaperLib) -/

theorem ks_lintegral_rpow_le {M θ h₀ p₀ : ℝ}
    (hM : 1 < M) (hθ0 : 0 < θ) (hh₀ : 0 < h₀)
    (hp₀ : 0 < p₀) (hρ : M ^ p₀ * θ < 1)
    {Q : Set ((Fin n → ℝ) × ℝ)} (hQ_meas : MeasurableSet Q) (hQ_vol : volume Q = ENNReal.ofReal h₀)
    {f : (Fin n → ℝ) × ℝ → ℝ} (hf_nn : ∀ z ∈ Q, 0 ≤ f z)
    (hf_meas : ∀ c : ℝ, MeasurableSet ({z | c ≤ f z} ∩ Q))
    (hdec : ∀ r : ℕ, volume ({z | M ^ (r + 1) ≤ f z} ∩ Q) ≤
      ENNReal.ofReal (2 * h₀ * θ ^ r)) :
    ∫⁻ z in Q, ENNReal.ofReal ((f z) ^ p₀) ≤
      ENNReal.ofReal (h₀ * (M ^ p₀ + 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
  set S₀ : Set ((Fin n → ℝ) × ℝ) := {z | f z < M} ∩ Q
  let S : ℕ → Set ((Fin n → ℝ) × ℝ) := fun r ↦
    {z | M ^ (r + 1) ≤ f z ∧ f z < M ^ (r + 2)} ∩ Q
  have hS₀_meas : MeasurableSet S₀ := by
    have heq : S₀ = Q \ ({z | M ≤ f z} ∩ Q) := by
      ext z
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun ⟨h3, _⟩ ↦
          not_le_of_gt (show f z < M from h1) (show M ≤ f z from h3)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨show f z < M from lt_of_not_ge fun h3 ↦ h2 ⟨h3, h1⟩, h1⟩⟩
    rw [heq]; exact hQ_meas.diff (hf_meas M)
  have hS_meas : ∀ r : ℕ, MeasurableSet (S r) := fun r ↦ by
    have heq : S r = ({z | M ^ (r + 1) ≤ f z} ∩ Q) \ ({z | M ^ (r + 2) ≤ f z} ∩ Q) := by
      ext z
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, fun ⟨h4, _⟩ ↦
          not_le_of_gt (show f z < M ^ (r + 2) from h2) (show M ^ (r + 2) ≤ f z from h4)⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, lt_of_not_ge fun h4 ↦ h3 ⟨h4, h2⟩⟩, h2⟩⟩
    rw [heq]; exact (hf_meas (M ^ (r + 1))).diff (hf_meas (M ^ (r + 2)))
  have hcov : Q ⊆ S₀ ∪ ⋃ r : ℕ, S r := by
    intro z hz
    by_cases hlt : f z < M
    · exact Or.inl ⟨hlt, hz⟩
    · push Not at hlt
      have hf_pos : 0 < f z := lt_of_lt_of_le (zero_lt_one.trans hM) hlt
      set k := ⌊Real.logb M (f z)⌋₊
      have hlog_ge1 : 1 ≤ Real.logb M (f z) := by
        rw [Real.le_logb_iff_rpow_le hM hf_pos, Real.rpow_one]; exact hlt
      have hk_pos : 1 ≤ k := Nat.le_floor (by exact_mod_cast hlog_ge1)
      have hk_le : M ^ k ≤ f z := by
        exact_mod_cast (Real.le_logb_iff_rpow_le hM hf_pos).1 (Nat.floor_le (by linarith))
      have hk_gt : f z < M ^ (k + 1) := by
        exact_mod_cast (Real.logb_lt_iff_lt_rpow hM hf_pos).1 (Nat.lt_floor_add_one _)
      refine Or.inr (mem_iUnion.2 ⟨k - 1, ⟨?_, ?_⟩, hz⟩)
      · rwa [Nat.sub_add_cancel hk_pos]
      · rwa [show k - 1 + 2 = k + 1 by omega]
  have h0 : ∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀) ≤ ENNReal.ofReal (h₀ * M ^ p₀) := by
    calc ∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)
        ≤ ∫⁻ _ in S₀, ENNReal.ofReal (M ^ p₀) :=
          setLIntegral_mono' hS₀_meas fun z hz ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf_nn z hz.2) hz.1.le hp₀.le)
      _ = ENNReal.ofReal (M ^ p₀) * volume S₀ := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (M ^ p₀) * volume Q := by gcongr; exact inter_subset_right
      _ = ENNReal.ofReal (h₀ * M ^ p₀) := by
          rw [hQ_vol, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (zero_lt_one.trans hM) p₀).le,
            mul_comm]
  have hS : ∀ r : ℕ, ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀) ≤
      ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
    intro r
    have hpow_eq : (M ^ (r + 2)) ^ p₀ = M ^ (2 * p₀) * (M ^ p₀) ^ r := by
      rw [← Real.rpow_natCast M (r + 2), ← Real.rpow_mul (zero_lt_one.trans hM).le,
        ← Real.rpow_natCast (M ^ p₀) r, ← Real.rpow_mul (zero_lt_one.trans hM).le,
        ← Real.rpow_add (zero_lt_one.trans hM)]
      congr 1; push_cast; ring
    calc ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀)
        ≤ ∫⁻ _ in S r, ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) :=
          setLIntegral_mono' (hS_meas r) fun z hz ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hf_nn z hz.2) hz.1.2.le hp₀.le)
      _ = ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * volume (S r) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * volume ({z | M ^ (r + 1) ≤ f z} ∩ Q) := by
          gcongr; exact inter_subset_inter_left _ fun _ h ↦ h.1
      _ ≤ ENNReal.ofReal ((M ^ (r + 2)) ^ p₀) * ENNReal.ofReal (2 * h₀ * θ ^ r) := by
          gcongr; exact hdec r
      _ = ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
          rw [← ENNReal.ofReal_mul (by positivity), hpow_eq, mul_pow]
          congr 1; ring
  have hsum_geom : ∑' r : ℕ, ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) =
      ENNReal.ofReal (h₀ * (2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
    set ρ := M ^ p₀ * θ
    have hρ_nn : 0 ≤ ρ := mul_nonneg (Real.rpow_pos_of_pos (zero_lt_one.trans hM) p₀).le hθ0.le
    have htsum_real : HasSum (fun r : ℕ ↦ 2 * h₀ * M ^ (2 * p₀) * ρ ^ r)
        (2 * h₀ * M ^ (2 * p₀) * (1 - ρ)⁻¹) :=
      (hasSum_geometric_of_lt_one hρ_nn hρ).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity) htsum_real.summable,
      htsum_real.tsum_eq]
    congr 1; ring
  calc ∫⁻ z in Q, ENNReal.ofReal ((f z) ^ p₀)
      ≤ ∫⁻ z in S₀ ∪ ⋃ r : ℕ, S r, ENNReal.ofReal ((f z) ^ p₀) := lintegral_mono_set hcov
    _ ≤ (∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)) +
          ∫⁻ z in ⋃ r : ℕ, S r, ENNReal.ofReal ((f z) ^ p₀) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ z in S₀, ENNReal.ofReal ((f z) ^ p₀)) +
          ∑' r : ℕ, ∫⁻ z in S r, ENNReal.ofReal ((f z) ^ p₀) := by
        gcongr; exact lintegral_iUnion_le _ _
    _ ≤ ENNReal.ofReal (h₀ * M ^ p₀) +
          ∑' r : ℕ, ENNReal.ofReal (2 * h₀ * M ^ (2 * p₀) * (M ^ p₀ * θ) ^ r) := by
        gcongr; exact hS _
    _ = ENNReal.ofReal (h₀ * M ^ p₀) +
          ENNReal.ofReal (h₀ * (2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by rw [hsum_geom]
    _ = ENNReal.ofReal (h₀ * (M ^ p₀ + 2 * M ^ (2 * p₀) / (1 - M ^ p₀ * θ))) := by
        rw [← ENNReal.ofReal_add (by positivity)
          (mul_nonneg hh₀.le (div_nonneg (by positivity) (by linarith)))]
        congr 1; ring

/-! ### Change of variables for the parabolic rescaling -/

/-- `z ↦ (x₀ + ρ z₁, τ + ρ² z₂)` from `(Fin n → ℝ) × ℝ` to `ℝⁿ × ℝ`, as a homeomorphism. -/
@[expose] def pscaleHomeomorph (x₀ : 𝔼) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((Fin n → ℝ) × ℝ) ≃ₜ (𝔼 × ℝ) where
  toFun z := pscale x₀ τ ρ (toE z)
  invFun X := (WithLp.ofLp (ρ⁻¹ • (X.1 - x₀)), (X.2 - τ) / ρ ^ 2)
  left_inv z := by
    ext
    · simp [pscale, toE, smul_smul, inv_mul_cancel₀ hρ.ne']
    · simp only [pscale, toE]; field_simp; ring
  right_inv X := by
    ext
    · simp [pscale, toE, smul_smul, mul_inv_cancel₀ hρ.ne']
    · simp only [pscale, toE]; field_simp; ring
  continuous_toFun := (continuous_pscale x₀ τ ρ).comp continuous_toE
  continuous_invFun := by
    refine Continuous.prodMk ?_ ?_
    · exact (PiLp.continuous_ofLp 2 _).comp (by fun_prop)
    · exact (continuous_snd.sub continuous_const).div_const _

theorem pscaleHomeomorph_apply (x₀ : 𝔼) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : (Fin n → ℝ) × ℝ) :
    pscaleHomeomorph x₀ τ hρ z = pscale x₀ τ ρ (toE z) := rfl

/-- **Change of variables**: `∫_B g = ρ^{n+2} ∫_{Φ⁻¹ B} g ∘ Φ` for `Φ = pscale ∘ toE`. -/
theorem lintegral_pscale (x₀ : 𝔼) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (g : 𝔼 × ℝ → ℝ≥0∞)
    {B : Set (𝔼 × ℝ)} (hB : MeasurableSet B) :
    ∫⁻ X in B, g X = ENNReal.ofReal (ρ ^ (n + 2)) *
      ∫⁻ z in (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B, g (pscale x₀ τ ρ (toE z)) := by
  set Φ := pscaleHomeomorph x₀ τ hρ with hΦ
  have hemb : MeasurableEmbedding Φ := Φ.measurableEmbedding
  have hmap : Measure.map Φ volume = ENNReal.ofReal ((ρ ^ (n + 2))⁻¹) • volume := by
    ext S hS
    rw [Measure.map_apply hemb.measurable hS, smul_apply, smul_eq_mul]
    have e : Φ ⁻¹' S = toE ⁻¹' (pscale x₀ τ ρ ⁻¹' S) := rfl
    rw [e, measurePreserving_toE.measure_preimage
      (hS.preimage (continuous_pscale x₀ τ ρ).measurable).nullMeasurableSet,
      volume_preimage_pscale x₀ τ hρ]
  have hvol : (volume : Measure (𝔼 × ℝ)) =
      ENNReal.ofReal (ρ ^ (n + 2)) • Measure.map Φ volume := by
    rw [hmap, smul_smul, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one, one_smul]
  have e2 : (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B = Φ ⁻¹' B := rfl
  conv_lhs => rw [hvol]
  rw [Measure.restrict_smul, lintegral_smul_measure, Measure.restrict_map hemb.measurable hB,
    hemb.lintegral_map, e2]
  rfl


/-! ### The weak Harnack bound -/

theorem pscale_toE_mem (hn : 0 < n) {x₀ : 𝔼} {τ ρ T₁ t₁ : ℝ} {U : Set (𝔼 × ℝ)} (hρ : 0 < ρ)
    (hdomU : ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U)
    (hT : τ + ρ ^ 2 * t₁ < T₁) {z : (Fin n → ℝ) × ℝ} (h1 : z.1 ∈ dyadicCube 0 0)
    (h2 : 0 ≤ z.2) (h3 : z.2 ≤ t₁) : pscale x₀ τ ρ (toE z) ∈ U := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  refine hdomU ⟨?_, ?_, ?_⟩
  · simp only [pscale, toE]
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    have := mul_lt_mul_of_pos_left (norm_toLp_lt_of_mem_cube hn h1) hρ
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  · have : 0 ≤ ρ ^ 2 * z.2 := mul_nonneg hρ2.le h2
    simp only [pscale, toE]; linarith
  · have : ρ ^ 2 * z.2 ≤ ρ ^ 2 * t₁ := mul_le_mul_of_nonneg_left h3 hρ2.le
    simp only [pscale, toE]; linarith

/-- The decay and the layer-cake formula: `∫_{[0,1)ⁿ × [0, h₀)} w^q ≤ C₂` in rescaled
coordinates when `w < 1` at the top point. -/
theorem ks_layer (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ C₂ : ℝ, ∃ j : ℕ, 1 ≤ h₀ ∧ 0 < C₂ ∧
      ∀ (x₀ : 𝔼) (τ ρ : ℝ) (U : Set (𝔼 × ℝ)) (w : 𝔼 × ℝ → ℝ) (y_top : 𝔼) (t_top T₁ : ℝ),
      KSSuper lam Λ U w → 0 < ρ → ρ ≤ 1 →
      ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U →
      τ + ρ ^ 2 * t_top < T₁ →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → w (pscale x₀ τ ρ (y_top, t_top)) < 1 →
      ∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀,
        ENNReal.ofReal (w (pscale x₀ τ ρ (toE z)) ^ (((n : ℝ) + 1) / (j + 1))) ≤
        ENNReal.ofReal C₂ := by
  obtain ⟨h₀, M, θ, hh₀1, hM, hθ0, hθ1, hdec⟩ := ks_decay hn hlam hΛ
  have hh₀ : 0 < h₀ := by linarith
  have hM0 : 0 < M := by linarith
  have hlogM : 0 < Real.log M := Real.log_pos hM
  have hlogθ : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  set j : ℕ := ⌈((n : ℝ) + 1) * Real.log M / (-Real.log θ)⌉₊ with hjdef
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hqdef
  have hq0 : 0 < q := by positivity
  have hqθ : M ^ q * θ < 1 := by
    have hj := Nat.le_ceil (((n : ℝ) + 1) * Real.log M / (-Real.log θ))
    rw [← hjdef, div_le_iff₀ (by linarith)] at hj
    have h1 : q * Real.log M < -Real.log θ := by
      rw [hqdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    rw [Real.rpow_def_of_pos hM0, ← Real.exp_log hθ0, ← Real.exp_add]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have h1q : 0 < 1 - M ^ q * θ := by linarith
  refine ⟨h₀, h₀ * (M ^ q + 2 * M ^ (2 * q) / (1 - M ^ q * θ)), j, hh₀1, by positivity, ?_⟩
  intro x₀ τ ρ U w y_top t_top T₁ hw hρ hρ1 hdomU hT hyc ht5 ht12 hwtop
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hT0 : τ + ρ ^ 2 * h₀ < T₁ := by
    have : ρ ^ 2 * h₀ ≤ ρ ^ 2 * t_top := mul_le_mul_of_nonneg_left (by linarith) hρ2.le
    linarith
  have hDmeas : MeasurableSet (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀) :=
    (measurableSet_dyadicCube 0 0).prod measurableSet_Ico
  have hDvol : volume (dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀) = ENNReal.ofReal h₀ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, volume_dyadicCube, zpow_zero, one_pow,
      ENNReal.ofReal_one, one_mul, Real.volume_Ico, sub_zero]
  exact ks_lintegral_rpow_le hM hθ0 hh₀ hq0 hqθ hDmeas hDvol
    (f := fun z => w (pscale x₀ τ ρ (toE z)))
    (fun z hz => hw.2.2.1 _ (pscale_toE_mem hn hρ hdomU hT0 hz.1 hz.2.1 hz.2.2.le))
    (fun c => measurableSet_superlevel_ks hn hρ hw hdomU hT0 hDmeas
      fun z hz => ⟨hz.1, hz.2.1, hz.2.2.le⟩)
    (hdec x₀ τ ρ U w y_top t_top T₁ hw hρ hρ1 hdomU hT hyc ht5 ht12 hwtop)

/-- **The weak Harnack bound**: `∫_B v^q ≤ κ^q ρ^{n+2} C₂` for every `κ > v(top)`. -/
theorem ks_weak (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ h₀ C₂ : ℝ, ∃ j : ℕ, 1 ≤ h₀ ∧ 0 < C₂ ∧
      ∀ (x₀ : 𝔼) (τ ρ : ℝ) (U : Set (𝔼 × ℝ)) (v : 𝔼 × ℝ → ℝ) (y_top : 𝔼) (t_top T₁ κ : ℝ)
        (B : Set (𝔼 × ℝ)),
      KSSuper lam Λ U v → 0 < ρ → ρ ≤ 1 →
      ball x₀ (ρ * (9 * √(n : ℝ) + 1)) ×ˢ Ioo (τ - ρ ^ 2) T₁ ⊆ U →
      τ + ρ ^ 2 * t_top < T₁ →
      dist y_top (eCenter (0 : ℤ) (0 : Fin n → ℤ)) ≤ 2 * √(n : ℝ) → 5 * h₀ ≤ t_top →
      t_top ≤ 12 * h₀ → 0 < κ → v (pscale x₀ τ ρ (y_top, t_top)) < κ → MeasurableSet B →
      (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B ⊆
        dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀ →
      ∫⁻ X in B, ENNReal.ofReal (v X ^ (((n : ℝ) + 1) / (j + 1))) ≤
        ENNReal.ofReal (κ ^ (((n : ℝ) + 1) / (j + 1)) * ρ ^ (n + 2) * C₂) := by
  obtain ⟨h₀, C₂, j, hh₀1, hC₂, hlay⟩ := ks_layer hn hlam hΛ
  refine ⟨h₀, C₂, j, hh₀1, hC₂, ?_⟩
  intro x₀ τ ρ U v y_top t_top T₁ κ B hv hρ hρ1 hdomU hT hyc ht5 ht12 hκ0 hκ hB hBD
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hqdef
  have hq0 : 0 < q := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hT0 : τ + ρ ^ 2 * h₀ < T₁ := by
    have : ρ ^ 2 * h₀ ≤ ρ ^ 2 * t_top := mul_le_mul_of_nonneg_left (by linarith) hρ2.le
    linarith
  have hw := hv.const_mul (inv_pos.mpr hκ0)
  have hwtop : κ⁻¹ * v (pscale x₀ τ ρ (y_top, t_top)) < 1 := by
    rw [inv_mul_lt_one₀ hκ0]; exact hκ
  have hL := hlay x₀ τ ρ U _ y_top t_top T₁ hw hρ hρ1 hdomU hT hyc ht5 ht12 hwtop
  rw [lintegral_pscale x₀ τ hρ _ hB]
  calc ENNReal.ofReal (ρ ^ (n + 2)) *
        ∫⁻ z in (fun z => pscale x₀ τ ρ (toE z)) ⁻¹' B,
          ENNReal.ofReal (v (pscale x₀ τ ρ (toE z)) ^ q)
      ≤ ENNReal.ofReal (ρ ^ (n + 2)) *
        ∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀,
          ENNReal.ofReal (κ ^ q) *
            ENNReal.ofReal ((κ⁻¹ * v (pscale x₀ τ ρ (toE z))) ^ q) := by
        gcongr 1
        refine (lintegral_mono_set hBD).trans (setLIntegral_mono' ((measurableSet_dyadicCube 0
          0).prod measurableSet_Ico) fun z hz => ?_)
        have h0 := hv.2.2.1 _ (pscale_toE_mem hn hρ hdomU hT0 hz.1 hz.2.1 hz.2.2.le)
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hκ0.le (by positivity),
          ← mul_assoc, mul_inv_cancel₀ hκ0.ne', one_mul]
    _ = ENNReal.ofReal (ρ ^ (n + 2)) * (ENNReal.ofReal (κ ^ q) *
        ∫⁻ z in dyadicCube (0 : ℤ) (0 : Fin n → ℤ) ×ˢ Ico 0 h₀,
            ENNReal.ofReal ((κ⁻¹ * v (pscale x₀ τ ρ (toE z))) ^ q)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (ρ ^ (n + 2)) * (ENNReal.ofReal (κ ^ q) * ENNReal.ofReal C₂) := by
        gcongr
    _ = ENNReal.ofReal (κ ^ q * ρ ^ (n + 2) * C₂) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf


/-! ### The local maximum principle at a point -/

/-- `strong_lmp_cyl` at the top point `(x, s)` of a cylinder of radius `ρ/4`, with an
`L^q` bound `e` on `u⁺` over `B_{ρ/2}(x) × (s − ρ²/8, s + ρ²/8)`. -/
theorem lmp_pointwise (hn : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (j : ℕ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (ρ : ℝ) (x : 𝔼) (s : ℝ) (U : Set (𝔼 × ℝ))
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (c u : 𝔼 × ℝ → ℝ) (e : ℝ),
      0 < ρ → ρ ≤ 1 → IsOpen U →
      ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8) ⊆ U →
      (∀ X ∈ U, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ U, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict U)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict U)) →
      AEStronglyMeasurable c (volume.restrict U) →
      LamLou.IsParabolicStrongSolution ((n : ℝ) + 1) U a b c (fun _ => 0) u →
      ContinuousOn u U → 0 ≤ e →
      ∫⁻ X in ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8),
        ENNReal.ofReal (max (u X) 0 ^ (((n : ℝ) + 1) / (j + 1))) ≤ ENNReal.ofReal e →
      u (x, s) ≤ C₁ * ((ρ / 4) ^ (-((n : ℝ) + 2) / (((n : ℝ) + 1) / (j + 1))) *
        e ^ (1 / (((n : ℝ) + 1) / (j + 1)))) := by
  obtain ⟨C₁, hC₁, hlmp⟩ := strong_lmp_cyl (Λ := Λ) (R₀ := 1) (r' := 1 / 2) hn hlam one_pos j
    (by norm_num) (by norm_num)
  refine ⟨C₁, hC₁, ?_⟩
  intro ρ x s U a b c u e hρ hρ1 hUo hOLU hell hbd ham hbm hcm hsol hcont he hint
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hqdef
  have hq0 : 0 < q := by positivity
  set OL : Set (𝔼 × ℝ) := ball x (ρ / 2) ×ˢ Ioo (s - ρ ^ 2 / 8) (s + ρ ^ 2 / 8) with hOL
  have hOLo : IsOpen OL := isOpen_ball.prod isOpen_Ioo
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hres : volume.restrict OL ≤ volume.restrict U := Measure.restrict_mono hOLU le_rfl
  have hsubOL : LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) OL a b c (fun _ => 0) u := by
    obtain ⟨ut, ux, uxx, hW, heq⟩ := hsol
    exact ⟨ut, ux, uxx, isW21pSobolev_mono hOLU hW,
      (ae_restrict_of_ae_restrict_of_subset hOLU heq).mono fun X hX => hX.le⟩
  have hR : (0 : ℝ) < ρ / 4 := by positivity
  have hcylOL : closedBall x (ρ / 4) ×ˢ Icc (s - (ρ / 4) ^ 2) (s - (ρ / 4) ^ 2 + (ρ / 4) ^ 2) ⊆
      OL := by
    refine Set.prod_mono (closedBall_subset_ball (by linarith)) ?_
    intro r hr
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hlmp' := hlmp (ρ / 4) (s - (ρ / 4) ^ 2) x OL a b c (fun _ => 0) u hR (by linarith) hOLo
    hcylOL (fun X hX => hell X (hOLU hX)) (fun X hX => hbd X (hOLU hX))
    (fun i k => (ham i k).mono_measure hres) (fun i => (hbm i).mono_measure hres)
    (hcm.mono_measure hres) hsubOL
  have huae : AEStronglyMeasurable u (volume.restrict OL) :=
    (hcont.mono hOLU).aestronglyMeasurable hOLo.measurableSet
  have hEb : eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q) (volume.restrict OL) ≤
      ENNReal.ofReal (e ^ (1 / q)) := by
    rw [← lintegral_posPart_rpow_eq_eLpNorm hq0 huae,
      ← ENNReal.ofReal_rpow_of_nonneg he (by positivity)]
    exact ENNReal.rpow_le_rpow hint (by positivity)
  set B : ℝ := C₁ * ((ρ / 4) ^ (-((n : ℝ) + 2) / q) * e ^ (1 / q)) with hB
  have hBae : ∀ᵐ X ∂(volume.restrict (ball x (1 / 2 * (ρ / 4)) ×ˢ
      Ioc (s - (ρ / 4) ^ 2 + (ρ / 4) ^ 2 - (1 / 2 * (ρ / 4)) ^ 2)
        (s - (ρ / 4) ^ 2 + (ρ / 4) ^ 2))), -B ≤ -u X := by
    filter_upwards [hlmp'] with X hX
    simp only [eLpNorm_fun_zero, mul_zero, add_zero] at hX
    have h2 : ENNReal.ofReal (u X) ≤ ENNReal.ofReal B := by
      refine hX.trans ?_
      rw [hB, ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_mul (by positivity)]
      gcongr
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
    linarith
  have hsub2 : ball x (1 / 2 * (ρ / 4)) ×ˢ
      Ioc (s - (ρ / 4) ^ 2 + (ρ / 4) ^ 2 - (1 / 2 * (ρ / 4)) ^ 2)
        (s - (ρ / 4) ^ 2 + (ρ / 4) ^ 2) ⊆ U := by
    refine Set.Subset.trans ?_ hOLU
    refine Set.prod_mono (ball_subset_ball (by linarith)) ?_
    intro r hr
    exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  have hpt2 := le_top_of_ae_le (hcont.neg) (by nlinarith) hsub2 hBae x
    (mem_ball_self (by positivity))
  rw [sub_add_cancel, Pi.neg_apply] at hpt2
  linarith

/-- The algebra of the constants in the local Harnack inequality. -/
theorem harnack_algebra {C₁ C₂ q ρ Ex κ : ℝ} (hq : 0 < q) (hρ : 0 < ρ) (hC₂ : 0 ≤ C₂)
    (hEx : 0 ≤ Ex) (hκ : 0 ≤ κ) (N : ℕ) :
    C₁ * ((ρ / 4) ^ (-((N : ℝ) + 2) / q) * (Ex ^ q * (κ ^ q * ρ ^ (N + 2) * C₂)) ^ (1 / q)) =
      C₁ * (4 : ℝ) ^ (((N : ℝ) + 2) / q) * C₂ ^ (1 / q) * Ex * κ := by
  have e1 : (Ex ^ q * (κ ^ q * ρ ^ (N + 2) * C₂)) ^ (1 / q) =
      Ex * κ * (ρ ^ (((N : ℝ) + 2) / q) * C₂ ^ (1 / q)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.rpow_rpow_inv hEx hq.ne', Real.rpow_rpow_inv hκ hq.ne', ← Real.rpow_natCast,
      ← Real.rpow_mul hρ.le]
    push_cast; ring_nf
  rw [e1]
  have e2 : (ρ / 4) ^ (-((N : ℝ) + 2) / q) * ρ ^ (((N : ℝ) + 2) / q) =
      (4 : ℝ) ^ (((N : ℝ) + 2) / q) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.div_rpow hρ.le (by norm_num)]
    have : 0 < ρ ^ (((N : ℝ) + 2) / q) := by positivity
    field_simp
  calc C₁ * ((ρ / 4) ^ (-((N : ℝ) + 2) / q) *
        (Ex * κ * (ρ ^ (((N : ℝ) + 2) / q) * C₂ ^ (1 / q))))
      = C₁ * ((ρ / 4) ^ (-((N : ℝ) + 2) / q) * ρ ^ (((N : ℝ) + 2) / q)) *
          C₂ ^ (1 / q) * Ex * κ := by ring
    _ = _ := by rw [e2]

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
