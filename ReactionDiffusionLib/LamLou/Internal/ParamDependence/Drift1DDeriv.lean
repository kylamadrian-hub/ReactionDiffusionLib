/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1DMono
public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1DCont
import Mathlib.Analysis.Complex.Exponential

/-!
# Differentiability of `μ_1` in the drift (Lam–Lou, Lemma 1.3.20)

Lam–Lou, Lemma 1.3.20 (p. 27): "If `c(x)` is nonconstant and nonincreasing, then
`∂μ_1/∂α > 0` for `α ∈ ℝ`." The proof (Lemma 8.3.7) differentiates the equation in `α`; here the
derivative is obtained from `cross_identity` and the Lipschitz dependence of the normalized
eigenfunction on `α` (Gronwall, `linear_ode_bound`):
`∂μ_1/∂α = −∫ e^{αx/d} ψψ' / ∫ e^{αx/d} ψ² > 0` (`ψ' < 0`, `drift_eigen_deriv_neg`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_eigen_close`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.exists_hasDerivAt_mu1`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.lamlou_lem_1_3_20_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

/-- **The normalized eigenfunction is Lipschitz in the drift.** In Lemma 1.3.20's setting, for an
eigenfunction `ψ` at `α` there is `C` such that for `|α' − α| ≤ 1` and every eigenfunction `v`
at `α'`, `|(ψ(0)/v(0)) v − ψ| ≤ C |α' − α|` on `Ω`. -/
theorem exists_eigen_close {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} x) 0
      (μ1 α)) (α : ℝ)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {Dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D2ψ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψc : ContinuousOn ψ (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψpos : ∀ x ∈ closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, 0 < ψ x)
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ →
      HasW2pWeakDerivs {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} q ψ Dψ D2ψ)
    (hDψc : ∀ i, ContinuousOn (Dψ i)
      (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψL : ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}),
      -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c (x 0) * ψ x) = μ1 α * ψ x)
    (hψB : ∀ x ∈ frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      ∑ i, inwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} x i *
        Dψ i x = 0) :
    ∃ C : ℝ, ∀ α' : ℝ, |α' - α| ≤ 1 →
      ∀ (v : EuclideanSpace ℝ (Fin 1) → ℝ) (Dv : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
        (D2v : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ),
      ContinuousOn v (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}) →
      (∀ x ∈ closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, 0 < v x) →
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ →
        HasW2pWeakDerivs {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} q v Dv D2v) →
      (∀ i, ContinuousOn (Dv i) (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L})) →
      (∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}),
        -(d * ∑ i, D2v i i x + α' * Dv 0 x + c (x 0) * v x) = μ1 α' * v x) →
      (∀ x ∈ frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
        ∑ i, inwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} x i *
          Dv i x = 0) →
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
        |ψ (emb1 0) / v (emb1 0) * v x - ψ x| ≤ C * |α' - α| := by
  obtain ⟨Kl, hKl⟩ := exists_lipschitz_mu1 hL hd rfl hc_cont hμ1 α
  obtain ⟨Bc, hBc⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_cont
  have hBc' : ∀ t ∈ Ioo 0 L, |c t| ≤ Bc := fun t ht => by
    simpa [Real.norm_eq_abs] using hBc t (Ioo_subset_Icc_self ht)
  obtain ⟨hΨc, hΨ1c, hΨpos, hΨd, hΨ10, -⟩ :=
    drift_real_data hL hd hc_cont hψc hψpos hψW hDψc hψL hψB
  set Ψ0 := ψ (emb1 0)
  have hΨ0 : 0 < Ψ0 := hΨpos 0 ⟨le_rfl, hL.le⟩
  set As := |α| + 1 + Bc + |μ1 α| + |Kl|
  set M := Ψ0 * Real.exp ((1 + As / d) * L)
  set A0 := |α| + Bc + |μ1 α|
  set K0 := 1 + A0 / d
  have hBc0 : 0 ≤ Bc := (abs_nonneg _).trans (hBc' (L / 2) ⟨by linarith, by linarith⟩)
  have hA0 : 0 ≤ A0 := by positivity
  have hAs : 0 ≤ As := by positivity
  have hM : 0 ≤ M := by positivity
  refine ⟨(1 + |Kl|) * M / d * Real.exp (K0 * L), ?_⟩
  intro α' hα' v Dv D2v hvc hvpos hvW hDvc hvL hvB x hx
  obtain ⟨hVc, hV1c, hVpos, hVd, hV10, -⟩ :=
    drift_real_data hL hd hc_cont hvc hvpos hvW hDvc hvL hvB
  set k := Ψ0 / v (emb1 0)
  have hk : 0 < k := div_pos hΨ0 (hVpos 0 ⟨le_rfl, hL.le⟩)
  have hkv0 : k * v (emb1 0) = Ψ0 :=
    div_mul_cancel₀ Ψ0 (hVpos 0 ⟨le_rfl, hL.le⟩).ne'
  have hμ' : |μ1 α' - μ1 α| ≤ |Kl| * |α' - α| :=
    (hKl α').trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
  -- a priori bound for the normalized `v`
  have hb1 := linear_ode_bound (L := L) (d := d) (A := As) (ε := 0) (a := α')
    (b := fun t => c t + μ1 α') (r := fun _ => 0)
    (Z₁ := fun t => k * v (emb1 t)) (Z₂ := fun t => k * Dv 0 (emb1 t)) hd hAs le_rfl
    (continuousOn_const.mul hVc) (continuousOn_const.mul hV1c)
    (fun t ht => ⟨by simpa using ((hVd t ht).1.const_mul k), by
      convert (hVd t ht).2.const_mul k using 1
      · rfl
      · ring⟩)
    (fun t ht => by
      have h1 : |α'| ≤ |α| + 1 := by
        have := abs_sub_abs_le_abs_sub α' α
        linarith
      have h2 : |c t + μ1 α'| ≤ Bc + |μ1 α| + |Kl| := by
        have h3 : |μ1 α'| ≤ |μ1 α| + |Kl| := by
          have := abs_sub_abs_le_abs_sub (μ1 α') (μ1 α)
          nlinarith [abs_nonneg Kl]
        calc |c t + μ1 α'| ≤ |c t| + |μ1 α'| := abs_add_le _ _
          _ ≤ Bc + (|μ1 α| + |Kl|) := add_le_add (hBc' t ht) h3
          _ = Bc + |μ1 α| + |Kl| := by ring
      simp only [As]
      linarith)
    (fun t _ => by simp)
  have hMb : ∀ t ∈ Icc 0 L, |k * v (emb1 t)| ≤ M ∧ |k * Dv 0 (emb1 t)| ≤ M := by
    intro t ht
    have h := hb1 t ht
    have hmax : max |k * v (emb1 0)| |k * Dv 0 (emb1 0)| = Ψ0 := by
      rw [hkv0, hV10, mul_zero, abs_zero, abs_of_pos hΨ0]
      exact max_eq_left hΨ0.le
    simp only [hmax, zero_div, zero_mul, add_zero] at h
    exact h
  set ε := (1 + |Kl|) * M * |α' - α| / d with hεdef
  have hε : 0 ≤ ε := by positivity
  have hb2 := linear_ode_bound (L := L) (d := d) (A := A0) (ε := ε) (a := α)
    (b := fun t => c t + μ1 α)
    (r := fun t => -((α' - α) * (k * Dv 0 (emb1 t)) + (μ1 α' - μ1 α) * (k * v (emb1 t))) / d)
    (Z₁ := fun t => k * v (emb1 t) - ψ (emb1 t))
    (Z₂ := fun t => k * Dv 0 (emb1 t) - Dψ 0 (emb1 t)) hd hA0 hε
    ((continuousOn_const.mul hVc).sub hΨc) ((continuousOn_const.mul hV1c).sub hΨ1c)
    (fun t ht => ⟨by exact ((hVd t ht).1.const_mul k).sub (hΨd t ht).1, by
      convert ((hVd t ht).2.const_mul k).sub (hΨd t ht).2 using 1
      · rfl
      · field_simp
        ring⟩)
    (fun t ht => by
      have := abs_add_le (c t) (μ1 α)
      simp only [A0]
      linarith [hBc' t ht])
    (fun t ht => by
      obtain ⟨h1, h2⟩ := hMb t (Ioo_subset_Icc_self ht)
      rw [abs_div, abs_of_pos hd, abs_neg, hεdef, div_le_div_iff_of_pos_right hd]
      calc |(α' - α) * (k * Dv 0 (emb1 t)) + (μ1 α' - μ1 α) * (k * v (emb1 t))|
          ≤ |(α' - α) * (k * Dv 0 (emb1 t))| + |(μ1 α' - μ1 α) * (k * v (emb1 t))| :=
            abs_add_le _ _
        _ = |α' - α| * |k * Dv 0 (emb1 t)| + |μ1 α' - μ1 α| * |k * v (emb1 t)| := by
            rw [abs_mul (α' - α), abs_mul (μ1 α' - μ1 α)]
        _ ≤ |α' - α| * M + |μ1 α' - μ1 α| * M := by gcongr
        _ ≤ |α' - α| * M + |Kl| * |α' - α| * M := by gcongr
        _ = (1 + |Kl|) * M * |α' - α| := by ring)
  have ht : x 0 ∈ Ioo 0 L := hx
  have h := (hb2 (x 0) (Ioo_subset_Icc_self ht)).1
  have hz : max |k * v (emb1 0) - ψ (emb1 0)| |k * Dv 0 (emb1 0) - Dψ 0 (emb1 0)| = 0 := by
    rw [hkv0, hV10, hΨ10]
    simp [Ψ0]
  simp only [hz, zero_mul, zero_add, emb1_coord] at h
  have hK0 : 1 ≤ K0 := by simp only [K0]; linarith [div_nonneg hA0 hd.le]
  have he : 0 ≤ Real.exp (K0 * L) - 1 := by
    linarith [Real.one_le_exp (mul_nonneg (by linarith : (0 : ℝ) ≤ K0) hL.le)]
  calc |ψ (emb1 0) / v (emb1 0) * v x - ψ x| ≤ ε / K0 * (Real.exp (K0 * L) - 1) := h
    _ ≤ ε * Real.exp (K0 * L) := by
        have h1 : ε / K0 ≤ ε := div_le_self hε hK0
        have h2 : Real.exp (K0 * L) - 1 ≤ Real.exp (K0 * L) := by linarith
        calc ε / K0 * (Real.exp (K0 * L) - 1) ≤ ε * (Real.exp (K0 * L) - 1) :=
              mul_le_mul_of_nonneg_right h1 he
          _ ≤ ε * Real.exp (K0 * L) := mul_le_mul_of_nonneg_left h2 hε
    _ = (1 + |Kl|) * M / d * Real.exp (K0 * L) * |α' - α| := by
        rw [hεdef]
        ring

/-- `emb1 0` lies in the closure of `(0, L)`; stated as membership of `emb1 (L/2)`-limits. -/
theorem emb1_mem {L : ℝ} (hL : 0 < L) :
    emb1 0 ∈ closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} := by
  have hmaps : MapsTo emb1 (Ioo 0 L) {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} :=
    fun t ht => by
      change 0 < emb1 t 0 ∧ emb1 t 0 < L
      rw [emb1_apply]
      exact ht
  have h0 : (0 : ℝ) ∈ closure (Ioo 0 L) := by
    rw [closure_Ioo hL.ne]
    exact ⟨le_rfl, hL.le⟩
  exact (closure_mono (image_subset_iff.2 hmaps))
    (image_closure_subset_closure_image continuous_emb1 (mem_image_of_mem emb1 h0))

/-- `|e^a − e^b| ≤ e^b · 2|a − b|` for `|a − b| ≤ 1`. -/
theorem abs_exp_sub_exp_le' {a b : ℝ} (h : |a - b| ≤ 1) :
    |Real.exp a - Real.exp b| ≤ Real.exp b * (2 * |a - b|) := by
  have e : Real.exp a - Real.exp b = Real.exp b * (Real.exp (a - b) - 1) := by
    rw [mul_sub, ← Real.exp_add]
    ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos b)]
  exact mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_le h) (Real.exp_pos b).le

/-- If `|f − g| ≤ ε` and `|h| ≤ H` on `Ω` (finite measure, `f h`, `g h` integrable), then
`|∫_Ω f h − ∫_Ω g h| ≤ ε H |Ω|`. -/
theorem abs_setIntegral_mul_sub_le {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : volume Ω < ⊤) {f g h : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf : IntegrableOn (fun x => f x * h x) Ω) (hg : IntegrableOn (fun x => g x * h x) Ω)
    {ε H : ℝ} (hfg : ∀ x ∈ Ω, |f x - g x| ≤ ε) (hh : ∀ x ∈ Ω, |h x| ≤ H) :
    |(∫ x in Ω, f x * h x) - ∫ x in Ω, g x * h x| ≤ ε * H * volume.real Ω := by
  rw [← integral_sub hf hg]
  have := norm_setIntegral_le_of_norm_le_const (f := fun x => f x * h x - g x * h x)
    (C := ε * H) hΩ (fun x hx => by
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul (hfg x hx) (hh x hx) (abs_nonneg _)
        ((abs_nonneg _).trans (hfg x hx)))
  simpa [Real.norm_eq_abs] using this

/-- A function that is Lipschitz at `α` (near `α`) tends to its value there. -/
theorem tendsto_of_abs_sub_le {F : ℝ → ℝ} {F0 α δ0 K : ℝ} (hδ0 : 0 < δ0)
    (h : ∀ α', |α' - α| ≤ δ0 → |F α' - F0| ≤ K * |α' - α|) : Tendsto F (𝓝 α) (𝓝 F0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  refine ⟨min δ0 (ε / (|K| + 1)), lt_min hδ0 (by positivity), fun α' hα' => ?_⟩
  rw [Real.dist_eq] at hα' ⊢
  have h1 : |α' - α| ≤ δ0 := (lt_of_lt_of_le hα' (min_le_left _ _)).le
  have h2 : |α' - α| < ε / (|K| + 1) := lt_of_lt_of_le hα' (min_le_right _ _)
  calc |F α' - F0| ≤ K * |α' - α| := h α' h1
    _ ≤ |K| * |α' - α| := mul_le_mul_of_nonneg_right (le_abs_self K) (abs_nonneg _)
    _ ≤ (|K| + 1) * |α' - α| := by nlinarith [abs_nonneg (α' - α)]
    _ < (|K| + 1) * (ε / (|K| + 1)) := by gcongr
    _ = ε := by field_simp

/-- **Lam–Lou, Lemma 1.3.20, the derivative**: `μ_1` is differentiable in `α` with
`∂μ_1/∂α = −∫ e^{αx/d} ψ ψ' / ∫ e^{αx/d} ψ² > 0`. -/
theorem exists_hasDerivAt_mu1 {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) (hc_anti : AntitoneOn c (Set.Ioo 0 L))
    (hc_ne : ∃ x ∈ Set.Ioo 0 L, ∃ y ∈ Set.Ioo 0 L, c x ≠ c y)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) (α : ℝ) :
    ∃ D : ℝ, 0 < D ∧ HasDerivAt μ1 D α := by
  subst hΩ
  set Ω := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} with hΩdef
  obtain ⟨hΩo, hΩb, hne⟩ := interval1_props hL
  have hG := neumannGreen_interval hL
  have hp : Continuous fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
  have hmaps : MapsTo (fun x : EuclideanSpace ℝ (Fin 1) => x 0) Ω (Set.Icc 0 L) :=
    fun x hx => ⟨hx.1.le, hx.2.le⟩
  have hcc := hc_cont.comp hp.continuousOn hmaps
  have hcb : Bornology.IsBounded ((fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) '' Ω) := by
    refine ((isCompact_Icc.image_of_continuousOn hc_cont).isBounded).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem c (hmaps hx)
  have hvol : volume Ω < ⊤ := hΩb.measure_lt_top
  obtain ⟨ψ, Dψ, D2ψ, hψc, hψpos, hψW, hDψc, hψL, hψB⟩ := exists_drift_eigenData (hμ1 α)
  have hneg := drift_eigen_deriv_neg hL hd hc_cont hc_anti hc_ne hψc hψpos hψW hDψc hψL hψB
  obtain ⟨C, hC⟩ := exists_eigen_close hL hd hc_cont hμ1 α hψc hψpos hψW hDψc hψL hψB
  obtain ⟨Mψ, hMψ⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hψc
  obtain ⟨M1, hM1⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn (hDψc 0)
  have hMψ' : ∀ x ∈ Ω, |ψ x| ≤ Mψ := fun x hx => by
    simpa [Real.norm_eq_abs] using hMψ x (subset_closure hx)
  have hM1' : ∀ x ∈ Ω, |Dψ 0 x| ≤ M1 := fun x hx => by
    simpa [Real.norm_eq_abs] using hM1 x (subset_closure hx)
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ' _ hne.some_mem)
  -- the eigenfunctions at `α'`, normalized at `0`
  choose V DV D2V hV using fun α' : ℝ => exists_drift_eigenData (hμ1 α')
  set W : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun β x => Real.exp (β / d * x 0) with hWdef
  set k : ℝ → ℝ := fun α' => ψ (emb1 0) / V α' (emb1 0) with hkdef
  set Pn : ℝ → ℝ := fun α' => ∫ x in Ω, W α' x * (k α' * V α' x) * ψ x with hPndef
  set Bn : ℝ → ℝ := fun α' => ∫ x in Ω, W α' x * (k α' * V α' x) * Dψ 0 x with hBndef
  set P0 := ∫ x in Ω, W α x * ψ x * ψ x with hP0def
  set B0 := ∫ x in Ω, W α x * ψ x * Dψ 0 x with hB0def
  have hWc : ∀ β, Continuous (W β) := fun β =>
    Real.continuous_exp.comp (continuous_const.mul hp)
  have hWpos : ∀ β x, 0 < W β x := fun β x => Real.exp_pos _
  have cl : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn f (closure Ω) →
      IntegrableOn f Ω := fun hf => integrableOn_of_continuousOn_closure hΩb hf
  have posint : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, ContinuousOn f (closure Ω) →
      (∀ x ∈ Ω, 0 < f x) → 0 < ∫ x in Ω, f x := fun hf hpos => by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun x hx =>
        (hpos x hx).le)) (cl hf)]
    rw [inter_eq_right.2 fun x hx => (hpos x hx).ne']
    exact hΩo.measure_pos volume hne
  have hP0 : 0 < P0 := posint (((hWc α).continuousOn.mul hψc).mul hψc) fun x hx =>
    mul_pos (mul_pos (hWpos α x) (hψpos x (subset_closure hx))) (hψpos x (subset_closure hx))
  have hB0 : B0 < 0 := by
    have h := posint (f := fun x => -(W α x * ψ x * Dψ 0 x))
      (((hWc α).continuousOn.mul hψc).mul (hDψc 0)).neg fun x hx => by
        have := mul_pos (hWpos α x) (hψpos x (subset_closure hx))
        have := hneg x hx
        nlinarith
    rw [integral_neg] at h
    linarith
  refine ⟨-B0 / P0, div_pos (by linarith) hP0, ?_⟩
  -- the slope
  have hk : ∀ α', 0 < k α' := fun α' =>
    div_pos (hψpos _ (emb1_mem hL)) ((hV α').2.1 _ (emb1_mem hL))
  have hPn : ∀ α', 0 < Pn α' := fun α' => posint
    (((hWc α').continuousOn.mul (continuousOn_const.mul (hV α').1)).mul hψc) fun x hx =>
      mul_pos (mul_pos (hWpos α' x) (mul_pos (hk α') ((hV α').2.1 x (subset_closure hx))))
        (hψpos x (subset_closure hx))
  have hslope : ∀ α', α' ≠ α → slope μ1 α α' = -Bn α' / Pn α' := by
    intro α' hne'
    obtain ⟨hvc, hvpos, hvW, hDvc, hvL, hvB⟩ := hV α'
    have hx := cross_identity hΩo hΩb hG hd hcc hcb hψc hψW hDψc hψL hψB hvc hvW hDvc hvL hvB
    have eP : Pn α' = k α' * ∫ x in Ω, Real.exp (α' / d * x 0) * V α' x * ψ x := by
      change ∫ x in Ω, W α' x * (k α' * V α' x) * ψ x = _
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by
        simp only [hWdef]
        ring
    have eB : Bn α' = k α' * ∫ x in Ω, Real.exp (α' / d * x 0) * V α' x * Dψ 0 x := by
      change ∫ x in Ω, W α' x * (k α' * V α' x) * Dψ 0 x = _
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by
        simp only [hWdef]
        ring
    have hsub : α' - α ≠ 0 := sub_ne_zero.2 hne'
    have key : (μ1 α' - μ1 α) * Pn α' = -((α' - α) * Bn α') := by
      rw [eP, eB]
      linear_combination k α' * hx
    rw [slope_def_field, div_eq_div_iff hsub (hPn α').ne']
    linear_combination key
  -- closeness of the weighted eigenfunctions
  set E1 := Real.exp ((|α| + 1) * L / d) with hE1
  set E0 := Real.exp (|α| * L / d) with hE0
  set δ0 := min 1 (d / L) with hδ0def
  have hδ0 : 0 < δ0 := lt_min one_pos (div_pos hd hL)
  set C3 := E1 * C + E0 * (2 * L / d) * Mψ with hC3
  have hclose : ∀ α', |α' - α| ≤ δ0 → ∀ x ∈ Ω,
      |W α' x * (k α' * V α' x) - W α x * ψ x| ≤ C3 * |α' - α| := by
    intro α' hα' x hx
    have h1 : |α' - α| ≤ 1 := hα'.trans (min_le_left _ _)
    have h2 : |α' - α| ≤ d / L := hα'.trans (min_le_right _ _)
    obtain ⟨hvc, hvpos, hvW, hDvc, hvL, hvB⟩ := hV α'
    have hcl : |k α' * V α' x - ψ x| ≤ C * |α' - α| :=
      hC α' h1 (V α') (DV α') (D2V α') hvc hvpos hvW hDvc hvL hvB x hx
    have hx0 : 0 < x 0 ∧ x 0 < L := hx
    have hW1 : W α' x ≤ E1 := by
      refine Real.exp_le_exp.2 ?_
      have h3 : α' ≤ |α| + 1 := by
        have := abs_sub_abs_le_abs_sub α' α
        linarith [le_abs_self α']
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
      nlinarith [abs_nonneg α]
    have hWα : W α x ≤ E0 := by
      refine Real.exp_le_exp.2 ?_
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
      have := mul_le_mul_of_nonneg_right (le_abs_self α) hx0.1.le
      have := mul_le_mul_of_nonneg_left hx0.2.le (abs_nonneg α)
      linarith
    have hab : |α' / d * x 0 - α / d * x 0| ≤ |α' - α| * L / d := by
      rw [← sub_mul, ← sub_div, abs_mul, abs_div, abs_of_pos hd, abs_of_pos hx0.1]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx0.2.le (abs_nonneg _)) hd.le
    have hab1 : |α' / d * x 0 - α / d * x 0| ≤ 1 := by
      refine hab.trans ?_
      rw [div_le_one hd]
      calc |α' - α| * L ≤ d / L * L := mul_le_mul_of_nonneg_right h2 hL.le
        _ = d := by field_simp
    have hW2 : |W α' x - W α x| ≤ E0 * (2 * L / d) * |α' - α| := by
      have h4 := abs_exp_sub_exp_le' hab1
      calc |W α' x - W α x| ≤ W α x * (2 * |α' / d * x 0 - α / d * x 0|) := h4
        _ ≤ E0 * (2 * (|α' - α| * L / d)) := by
            refine mul_le_mul hWα (by linarith) (by positivity) (Real.exp_pos _).le
        _ = E0 * (2 * L / d) * |α' - α| := by ring
    calc |W α' x * (k α' * V α' x) - W α x * ψ x|
        = |W α' x * (k α' * V α' x - ψ x) + (W α' x - W α x) * ψ x| := by ring_nf
      _ ≤ |W α' x * (k α' * V α' x - ψ x)| + |(W α' x - W α x) * ψ x| := abs_add_le _ _
      _ = W α' x * |k α' * V α' x - ψ x| + |W α' x - W α x| * |ψ x| := by
          rw [abs_mul, abs_mul, abs_of_pos (hWpos α' x)]
      _ ≤ E1 * (C * |α' - α|) + E0 * (2 * L / d) * |α' - α| * Mψ := by
          refine add_le_add (mul_le_mul hW1 hcl (abs_nonneg _) (Real.exp_pos _).le)
            (mul_le_mul hW2 (hMψ' x hx) (abs_nonneg _) (by positivity))
      _ = C3 * |α' - α| := by rw [hC3]; ring
  have iF : ∀ α', IntegrableOn (fun x => W α' x * (k α' * V α' x) * ψ x) Ω := fun α' =>
    cl (((hWc α').continuousOn.mul (continuousOn_const.mul (hV α').1)).mul hψc)
  have iFB : ∀ α', IntegrableOn (fun x => W α' x * (k α' * V α' x) * Dψ 0 x) Ω := fun α' =>
    cl (((hWc α').continuousOn.mul (continuousOn_const.mul (hV α').1)).mul (hDψc 0))
  have iG : IntegrableOn (fun x => W α x * ψ x * ψ x) Ω :=
    cl (((hWc α).continuousOn.mul hψc).mul hψc)
  have iGB : IntegrableOn (fun x => W α x * ψ x * Dψ 0 x) Ω :=
    cl (((hWc α).continuousOn.mul hψc).mul (hDψc 0))
  have hPclose : ∀ α', |α' - α| ≤ δ0 →
      |Pn α' - P0| ≤ (C3 * Mψ * volume.real Ω) * |α' - α| := fun α' hα' => by
    have h := abs_setIntegral_mul_sub_le hvol (f := fun x => W α' x * (k α' * V α' x))
      (g := fun x => W α x * ψ x) (h := ψ) (iF α') iG (hclose α' hα') hMψ'
    calc |Pn α' - P0| ≤ C3 * |α' - α| * Mψ * volume.real Ω := h
      _ = (C3 * Mψ * volume.real Ω) * |α' - α| := by ring
  have hBclose : ∀ α', |α' - α| ≤ δ0 →
      |Bn α' - B0| ≤ (C3 * M1 * volume.real Ω) * |α' - α| := fun α' hα' => by
    have h := abs_setIntegral_mul_sub_le hvol (f := fun x => W α' x * (k α' * V α' x))
      (g := fun x => W α x * ψ x) (h := Dψ 0) (iFB α') iGB (hclose α' hα') hM1'
    calc |Bn α' - B0| ≤ C3 * |α' - α| * M1 * volume.real Ω := h
      _ = (C3 * M1 * volume.real Ω) * |α' - α| := by ring
  have hPt := tendsto_of_abs_sub_le hδ0 hPclose
  have hBt := tendsto_of_abs_sub_le hδ0 hBclose
  have hlim : Tendsto (fun α' => -Bn α' / Pn α') (𝓝 α) (𝓝 (-B0 / P0)) :=
    hBt.neg.div hPt hP0.ne'
  rw [hasDerivAt_iff_tendsto_slope]
  exact (hlim.mono_left nhdsWithin_le_nhds).congr'
    (eventually_nhdsWithin_of_forall fun α' hα' => (hslope α' hα').symm)

/-- **Lam–Lou, Lemma 1.3.20** (p. 27), in the encoding of `lamlou_lem_1_3_20`: for
`Ω = (0, L)`, `c` continuous on `[0, L]`, nonincreasing and nonconstant on `(0, L)`, and `μ₁(α)`
the principal eigenvalue of the drift problem for every `α`, `μ₁` is differentiable and
`∂μ₁/∂α > 0`. -/
theorem lamlou_lem_1_3_20_internal {L d : ℝ} (hL : 0 < L) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : Ω = {x | 0 < x 0 ∧ x 0 < L})
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Set.Icc 0 L)) (hc_anti : AntitoneOn c (Set.Ioo 0 L))
    (hc_ne : ∃ x ∈ Set.Ioo 0 L, ∃ y ∈ Set.Ioo 0 L, c x ≠ c y)
    {μ1 : ℝ → ℝ}
    (hμ1 : ∀ α : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => α • EuclideanSpace.single 0 1) (fun x => c (x 0))
      (fun x => -inwardUnitNormal Ω x) 0 (μ1 α)) :
    ∀ α : ℝ, DifferentiableAt ℝ μ1 α ∧ 0 < deriv μ1 α := by
  intro α
  obtain ⟨D, hD, h⟩ := exists_hasDerivAt_mu1 hL hd hΩ hc_cont hc_anti hc_ne hμ1 α
  exact ⟨h.differentiableAt, h.deriv ▸ hD⟩

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
