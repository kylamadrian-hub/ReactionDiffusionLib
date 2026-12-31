/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeEst
import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Approx
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# `‖u_t − a'‖ = o(‖u‖)` as `d → ∞` (internal)

Lam–Lou, Remark 2.2.12 (p. 45). For a
continuous `c` with `c(·, 0) = c(·, 1)` and `|c| ≤ M`, and every `ε > 0`, there is `D` such that
for all `d ≥ D` and every positive periodic Neumann solution `u` (`PerData`) of
`u_t − d Δu − c u = ℓ u` with `|ℓ| ≤ M`: `∫∫ (u_t − a')² ≤ ε ∫∫ u²` (`eventually_time_est`).

Ingredients: `integral_e_sq_le_est` (TimeEst) with a smooth `g` near `c` made periodic in time
(`exists_periodic_near`), the Jensen bounds `∫∫ a² ≤ ∫∫ u²`, `∫∫ a'² ≤ 4M² ∫∫ u²`
(`integral_sq_avg_mul_le`) and `∫∫ (u − a)² ≤ 4M² C_P² d⁻² ∫∫ u²` (`Energy.dev_bound`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.exists_periodic_near`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_sq_avg_mul_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.eventually_time_est`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **A smooth, time-periodic uniform approximation**: for `c` continuous on `Ω̄ × [0, 1]` with
`c(·, 0) = c(·, 1)` on `Ω̄`, a smooth `g` with `g(·, 0) = g(·, 1)` and `|c − g| ≤ 3δ`
(Stone–Weierstrass, then `g = g₀ + t (g₀(·, 0) − g₀(·, 1))`). -/
theorem exists_periodic_near {Ω : Set E} (hΩb : Bornology.IsBounded Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E × ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x, g (x, 0) = g (x, 1)) ∧
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X - g X| ≤ 3 * δ := by
  obtain ⟨g₀, hg₀, hnear⟩ := Ch02Lim.exists_contDiff_near
    (hΩb.isCompact_closure.prod isCompact_Icc) hcc hδ
  refine ⟨fun X => g₀ X + X.2 * (g₀ (X.1, 0) - g₀ (X.1, 1)), ?_, fun x => ?_, fun X hX => ?_⟩
  · exact hg₀.add (contDiff_snd.mul ((hg₀.comp (contDiff_fst.prodMk contDiff_const)).sub
      (hg₀.comp (contDiff_fst.prodMk contDiff_const))))
  · simp
  · have h0 := hnear (X.1, 0) ⟨hX.1, left_mem_Icc.2 zero_le_one⟩
    have h1 := hnear (X.1, 1) ⟨hX.1, right_mem_Icc.2 zero_le_one⟩
    have hX' := hnear X hX
    rw [hc01 X.1 hX.1] at h0
    have ht0 : 0 ≤ X.2 := hX.2.1
    have ht1 : X.2 ≤ 1 := hX.2.2
    have h2 : |X.2 * (g₀ (X.1, 0) - g₀ (X.1, 1))| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg ht0]
      have h3 : |g₀ (X.1, 0) - g₀ (X.1, 1)| ≤ 2 * δ := by
        have := abs_sub_le (g₀ (X.1, 0)) (c (X.1, 1)) (g₀ (X.1, 1))
        rw [abs_sub_comm (g₀ (X.1, 0)) (c (X.1, 1))] at this
        linarith
      calc X.2 * |g₀ (X.1, 0) - g₀ (X.1, 1)| ≤ 1 * (2 * δ) :=
            mul_le_mul ht1 h3 (abs_nonneg _) zero_le_one
        _ = 2 * δ := one_mul _
    have e : c X - (g₀ X + X.2 * (g₀ (X.1, 0) - g₀ (X.1, 1))) =
        (c X - g₀ X) - X.2 * (g₀ (X.1, 0) - g₀ (X.1, 1)) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith)

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

/-- **Jensen on the slices**: `∫∫ (⨍_Ω w u(·, t))² ≤ B² ∫∫ u²` for `|w| ≤ B`. -/
theorem integral_sq_avg_mul_le (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    {w : E × ℝ → ℝ} (hwc : ContinuousOn w (closure Ω ×ˢ Icc 0 1)) {B : ℝ}
    (hw : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |w X| ≤ B) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ((∫ y in Ω, w (y, X.2) * u (y, X.2)) / volume.real Ω) ^ 2 ≤
      B ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 := by
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  have hV := volume_real_ne_zero hΩ
  have hV0 : 0 < volume.real Ω := lt_of_le_of_ne measureReal_nonneg (Ne.symm hV)
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hIc : ContinuousOn (fun t => ∫ y in Ω, w (y, t) * u (y, t)) (Icc 0 1) :=
    continuousOn_spaceInt hΩo hΩb (hwc.mul hu.cont)
  have hFc : ContinuousOn (fun X : E × ℝ => ((∫ y in Ω, w (y, X.2) * u (y, X.2)) /
      volume.real Ω) ^ 2) (closure Ω ×ˢ Icc 0 1) :=
    ((hIc.comp continuous_snd.continuousOn
      fun X (hX : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1) => hX.2).div_const _).pow 2
  rw [integral_cyl_interval (integrableOn_cyl_of_continuousOn hΩb hFc),
    integral_cyl_interval (f := fun X => u X ^ 2)
      (integrableOn_cyl_of_continuousOn hΩb (hu.cont.pow 2)),
    ← intervalIntegral.integral_const_mul]
  have hsl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun x => f (x, t)) Ω := fun t ht f hf =>
    ParamDependence.integrableOn_of_continuousOn_closure hΩb
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  refine intervalIntegral.integral_mono_on zero_le_one
    ((continuousOn_spaceInt hΩo hΩb hFc).intervalIntegrable_of_Icc zero_le_one)
    (((continuousOn_spaceInt hΩo hΩb (hu.cont.pow 2)).const_smul (B ^ 2)).intervalIntegrable_of_Icc
      zero_le_one) fun t ht => ?_
  simp only [setIntegral_const, smul_eq_mul]
  set I := ∫ y in Ω, w (y, t) * u (y, t) with hI
  have hCS := sq_integral_mul_le (μ := volume.restrict Ω) (f := fun y => w (y, t) * u (y, t))
    (g := fun _ => 1) (hsl t ht ((hwc.mul hu.cont).pow 2)) (by simp)
    ((hsl t ht (hwc.mul hu.cont)).mul_const 1)
  simp only [mul_one, one_pow, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    at hCS
  have hle : ∫ y in Ω, (w (y, t) * u (y, t)) ^ 2 ≤ B ^ 2 * ∫ y in Ω, u (y, t) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hsl t ht ((hwc.mul hu.cont).pow 2))
      ((hsl t ht (hu.cont.pow 2)).const_mul _) hΩo.measurableSet fun y hy => ?_
    have h1 := hw (y, t) ⟨subset_closure hy, ht⟩
    have h2 : w (y, t) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- The algebra of `eventually_time_est`: from `x² ≤ (δ + q) s x + (K/2) s²` with `0 ≤ q ≤ δ`,
`δ² = ε/6`, `K ≤ ε/3`, conclude `x² ≤ ε s²`. -/
theorem alg_final {x s δ q K ε : ℝ} (hq0 : 0 ≤ q) (hqδ : q ≤ δ) (hδ2 : δ ^ 2 = ε / 6)
    (hK : K ≤ ε / 3)
    (h : x ^ 2 ≤ (δ + q) * s * x + K / 2 * s ^ 2) : x ^ 2 ≤ ε * s ^ 2 := by
  have h1 : x ^ 2 ≤ (δ + q) ^ 2 * s ^ 2 + K * s ^ 2 := by
    nlinarith [sq_nonneg ((δ + q) * s - x)]
  have h2 : (δ + q) ^ 2 ≤ 4 * δ ^ 2 := by nlinarith
  have h3 : (δ + q) ^ 2 * s ^ 2 ≤ 4 * δ ^ 2 * s ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have h4 : K * s ^ 2 ≤ ε / 3 * s ^ 2 := mul_le_mul_of_nonneg_right hK (sq_nonneg _)
  rw [hδ2] at h3
  linarith

/-- **`‖u_t − a'‖ = o(‖u‖)` as `d → ∞`**, uniformly over the positive periodic Neumann solutions
of `u_t − d Δu − c u = ℓ u` with `|ℓ| ≤ M`. -/
theorem eventually_time_est (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1))
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, D ≤ d → ∀ (O : Opens (E × ℝ)) (u : E × ℝ → ℝ)
      (Du : E × ℝ → E →L[ℝ] ℝ) (uxx : Fin N → Fin N → E × ℝ → ℝ) (ut : E × ℝ → ℝ) (ℓ : ℝ),
      PerData Ω O u Du uxx ut → (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) → |ℓ| ≤ M →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) →
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2 ≤
        ε * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 := by
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (x₀, 0) ⟨subset_closure hx₀, left_mem_Icc.2 zero_le_one⟩)
  obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_C1 hΩ
  set δ : ℝ := √(ε / 6) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨g, hg, hg01, hgc⟩ := exists_periodic_near hΩb hcc hc01 (δ := δ / 3) (by positivity)
  have hgδ : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X - g X| ≤ δ := fun X hX => by
    have := hgc X hX; linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
      (f := fun X => fderiv ℝ g X ((0 : E), (1 : ℝ)))
  set B₀ := max C₀ 0
  set B₁ := max C₁ 0
  have hB₀ : 0 ≤ B₀ := le_max_right _ _
  have hB₁ : 0 ≤ B₁ := le_max_right _ _
  have hg0 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |g X| ≤ B₀ := fun X hX =>
    ((Real.norm_eq_abs _).symm.le.trans (hC₀ X hX)).trans (le_max_left _ _)
  have hg1 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |fderiv ℝ g X ((0 : E), (1 : ℝ))| ≤ B₁ := fun X hX =>
    ((Real.norm_eq_abs _).symm.le.trans (hC₁ X hX)).trans (le_max_left _ _)
  set K₁ : ℝ := 4 * M ^ 2 * CP with hK₁
  set K₂ : ℝ := 4 * (B₁ + 2 * M * B₀) * M * CP with hK₂
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨1 + K₁ / δ + 3 * K₂ / ε, by positivity, fun d hdD O u Du uxx ut ℓ hu hpos hℓ heq => ?_⟩
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hdD
  have hd1 : K₁ / δ ≤ d := by
    have : 0 ≤ 3 * K₂ / ε := by positivity
    linarith
  have hd2 : 3 * K₂ / ε ≤ d := by
    have : 0 ≤ K₁ / δ := by positivity
    linarith
  -- the estimate at `d`
  have hmain := integral_e_sq_le_est hΩ hu hpos hcc heq hd hM hℓ hg (fun x _ => hg01 x)
    hδ.le hB₀ hB₁ hgδ hg0 hg1
  set Ev := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2 with hEv
  set U := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X ^ 2 with hU
  set A := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 ^ 2 with hA
  set A' := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, sder Ω c ℓ u X.2 ^ 2 with hA'
  set P := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2 with hP
  have hU0 : 0 ≤ U := integral_nonneg fun _ => sq_nonneg _
  have hE0 : 0 ≤ Ev := integral_nonneg fun _ => sq_nonneg _
  -- the three bounds
  have hAb : A ≤ 1 ^ 2 * U := by
    have h1 := integral_sq_avg_mul_le hΩ hu (w := fun _ => 1) continuousOn_const
      (B := 1) fun _ _ => by simp
    simp only [one_mul] at h1
    refine le_trans (le_of_eq ?_) h1
    exact integral_congr_ae (Eventually.of_forall fun X => by simp only [savg_eq])
  have hA'b : A' ≤ (2 * M) ^ 2 * U := by
    have h1 := integral_sq_avg_mul_le hΩ hu (w := fun X => c X + ℓ)
      (hcc.add continuousOn_const) (B := 2 * M) fun X hX =>
        (abs_add_le _ _).trans (by linarith [hM X hX])
    exact le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun X => rfl))) h1
  have hPb : P ≤ (2 * M * CP / d) ^ 2 * U := by
    have h1 := dev_bound hΩ hu hpos hcc heq hM hℓ hCP0 hCP
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hsA : √A ≤ √U := by
    have := Real.sqrt_le_sqrt hAb; rwa [one_pow, one_mul] at this
  have hsA' : √A' ≤ 2 * M * √U := by
    have := Real.sqrt_le_sqrt hA'b
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at this
  have hsP : √P ≤ 2 * M * CP / d * √U := by
    have := Real.sqrt_le_sqrt hPb
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at this
  set x := √Ev with hx
  set s := √U with hs
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hEx : Ev = x ^ 2 := (Real.sq_sqrt hE0).symm
  have hUs : U = s ^ 2 := (Real.sq_sqrt hU0).symm
  have h2 : x ^ 2 ≤ δ * s * x + (B₁ * s + B₀ * (2 * M * s)) * (2 * M * CP / d * s) +
      2 * M * (2 * M * CP / d * s) * x := by
    rw [← hEx]
    refine hmain.trans ?_
    gcongr
  -- algebra
  set q := K₁ / d with hq
  have hq0 : 0 ≤ q := by positivity
  have hqδ : q ≤ δ := by
    rw [hq, div_le_iff₀ hd]
    rw [div_le_iff₀ hδ] at hd1
    linarith
  have h6 : K₂ / d ≤ ε / 3 := by
    rw [div_le_iff₀ hd]
    rw [div_le_iff₀ hε] at hd2
    linarith
  have h3 : x ^ 2 ≤ (δ + q) * s * x + K₂ / d / 2 * s ^ 2 := by
    have e1 : 2 * M * (2 * M * CP / d * s) = q * s := by
      rw [hq, hK₁]; field_simp; ring
    have e2 : (B₁ * s + B₀ * (2 * M * s)) * (2 * M * CP / d * s) = K₂ / d / 2 * s ^ 2 := by
      rw [hK₂]; field_simp; ring
    rw [e1, e2] at h2
    calc x ^ 2 ≤ _ := h2
      _ = _ := by ring
  have h7 := alg_final hq0 hqδ (Real.sq_sqrt (by positivity)) h6 h3
  rw [hEx, hUs]
  exact h7

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
