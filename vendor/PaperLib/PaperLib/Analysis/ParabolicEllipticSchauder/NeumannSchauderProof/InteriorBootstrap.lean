module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.ParabolicInterpolation

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping

/-!
# Temporal Cutoff Localization and Simon Dyadic Interior Parabolic Bootstrap

This module establishes the interior-in-time parabolic Schauder bootstrap at sub-half Hölder
exponents $0 < \delta' < 1 / 2$ on smooth $C^{2,\theta}$ Neumann domains:

1. **Temporal cutoff localization of classical solutions**
   (`isClassicalParabolicNeumannSolution_mul_timeCutoff`): multiplying any classical parabolic
   Neumann solution $u$ by `timeCutoff r₁ r₂` ($0 < r_1 < r_2$) produces a classical parabolic
   Neumann solution $v(x, t) = \eta(t) u(x, t)$ with zero initial datum and forcing
   $\eta(t) f(x, t) + \eta'(t) u(x, t)$.
2. **Simon dyadic absorption** (`parabolicC21HolderNorm_timeShift_le_of_solution`): combining
   `parabolic_neumann_schauder_same_exponent`, `abs_le_of_isClassicalParabolicNeumannSolution`,
   and `parabolicHolderNorm_le_add_parabolicC21HolderNorm` along $t_k = \tau / 2^k$ absorbs
   $\frac{1}{8} \|u(\cdot, \cdot + t_{k+1})\|_{C^{2+\delta',1+\delta'/2}}$ and passes $k \to \infty$
   to bound $\|u(\cdot, \cdot + \tau)\|_{C^{2+\delta',1+\delta'/2}}$ purely in terms of
   $\sup_{\overline{Q_T}} |u|$ and $\|f\|_{C^{\delta',\delta'/2}}$, independent of $u_0$.

## Main declarations

* `TauCeti.PDE.isClassicalParabolicNeumannSolution_mul_timeCutoff`: temporal cutoff localization
  for classical parabolic Neumann solutions.
* `TauCeti.PDE.parabolicC21HolderNorm_timeShift_le_of_solution`: interior-in-time parabolic
  Schauder a priori estimate at exponent $0 < \delta' < 1 / 2$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

section InteriorBootstrap

private lemma gradient_const_mul_sp {n : ℕ} (κ : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    gradient (fun y ↦ κ * φ y) x = κ • gradient φ x := by
  ext i
  rw [PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    (hφ.hasFDerivAt.const_mul κ).fderiv, smul_apply, smul_eq_mul]

/-- Multiplying a classical parabolic Neumann solution $u$ on $\Omega \times (0, T]$ by a smooth
time-only cutoff $\eta = \mathrm{timeCutoff}\,r_1\,r_2$ ($0 < r_1 < r_2$) produces a classical
parabolic Neumann solution $v(x, t) = \eta(t) u(x, t)$ with zero initial datum and forcing
$\eta(t) f(x, t) + \eta'(t) u(x, t)$. -/
theorem isClassicalParabolicNeumannSolution_mul_timeCutoff {n : ℕ} {T r₁ r₂ : ℝ}
    {D : GaussGreenBundle n}
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hr₁_pos : 0 < r₁) (hr : r₁ < r₂)
    (hsol : IsClassicalParabolicNeumannSolution D T b c f u₀ u) :
    let η := timeCutoff r₁ r₂
    IsClassicalParabolicNeumannSolution D T b c
      (fun p ↦ η p.time * f p + deriv η p.time * u p) (fun _ ↦ 0)
      (fun p ↦ η p.time * u p) := by
  intro η
  obtain ⟨hT, hu_cont, hu_c2, hu_tdiff, hu_pde, hu_bc, _⟩ :=
    isClassicalParabolicNeumannSolution_iff.mp hsol
  have hη_cont : Continuous η := (contDiff_timeCutoff r₁ r₂).continuous
  have hη_diff : Differentiable ℝ η :=
    ((contDiff_timeCutoff r₁ r₂).of_le (by norm_num)).differentiable one_ne_zero
  rw [isClassicalParabolicNeumannSolution_iff]
  refine ⟨hT, (hη_cont.comp continuous_time).continuousOn.mul hu_cont,
    fun t ht ↦ by simpa only [time_ofCoords] using contDiff_const.mul (hu_c2 t ht),
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    fun x hx t ht ↦ ?_,
    fun x _ ↦ ?_⟩
  · simpa only [time_ofCoords] using (hη_diff t).fun_mul (hu_tdiff x hx t ht)
  · have hd_η : HasDerivAt η (deriv η t) t := (hη_diff t).hasDerivAt
    have hd_u : HasDerivAt (fun s ↦ u (ofCoords x s)) (parabolicTimeDeriv u (ofCoords x t)) t := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      exact (hu_tdiff x hx t ht).hasDerivAt
    have hdt : parabolicTimeDeriv (fun p ↦ η p.time * u p) (ofCoords x t) =
        deriv η t * u (ofCoords x t) + η t * parabolicTimeDeriv u (ofCoords x t) := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      simpa only [time_ofCoords] using (hd_η.fun_mul hd_u).deriv
    have hd_sp : DifferentiableAt ℝ (fun y ↦ u (ofCoords y t)) x :=
      (hu_c2 t ht).differentiable (by norm_num) x
    have hlap : Δ (fun y ↦ η t * u (ofCoords y t)) x =
        η t * Δ (fun y ↦ u (ofCoords y t)) x := by
      change Δ (η t • fun y ↦ u (ofCoords y t)) x = η t * Δ (fun y ↦ u (ofCoords y t)) x
      rw [InnerProductSpace.laplacian_smul (η t) (hu_c2 t ht).contDiffAt, smul_eq_mul]
    have hgrad : parabolicSpatialGrad (fun p ↦ η p.time * u p) (ofCoords x t) =
        η t • parabolicSpatialGrad u (ofCoords x t) := by
      simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
        gradient_const_mul_sp (η t) hd_sp]
    have hpde0 := hu_pde x hx t ht
    simp only [parabolicNeumannOp_apply, space_ofCoords, time_ofCoords] at hpde0 ⊢
    rw [hdt, hlap, hgrad, real_inner_smul_right, ← hpde0]
    ring
  · have hd_sp : DifferentiableAt ℝ (fun y ↦ u (ofCoords y t)) x :=
      (hu_c2 t ht).differentiable (by norm_num) x
    simp only [time_ofCoords]
    rw [gradient_const_mul_sp (η t) hd_sp, real_inner_smul_left, hu_bc x hx t ht, mul_zero]
  · simp only [time_ofCoords, η, timeCutoff_of_le hr hr₁_pos.le, zero_mul]

private lemma geom_absorb_recursion {a : ℕ → ℝ} {B : ℝ}
    (hstep : ∀ k : ℕ, a k ≤ (1 / 8 : ℝ) * a (k + 1) + B * (4 : ℝ) ^ k) :
    ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * a K + 2 * B * (1 - (1 / 2 : ℝ) ^ K) := by
  intro K
  induction K with
  | zero => simp
  | succ m ih =>
    have hm := hstep m
    have hmul : (1 / 8 : ℝ) ^ m * a m ≤
        (1 / 8 : ℝ) ^ m * ((1 / 8 : ℝ) * a (m + 1) + B * (4 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    have hpow1 : (1 / 8 : ℝ) ^ m * ((1 / 8 : ℝ) * a (m + 1)) =
        (1 / 8 : ℝ) ^ (m + 1) * a (m + 1) := by
      rw [pow_succ']; ring
    have hpow2 : (1 / 8 : ℝ) ^ m * (B * (4 : ℝ) ^ m) = B * (1 / 2 : ℝ) ^ m := by
      calc (1 / 8 : ℝ) ^ m * (B * (4 : ℝ) ^ m)
          = B * ((1 / 8 : ℝ) ^ m * (4 : ℝ) ^ m) := by ring
        _ = B * ((1 / 8 : ℝ) * 4) ^ m := by rw [← mul_pow]
        _ = B * (1 / 2 : ℝ) ^ m := by norm_num
    have hgeom : 2 * B * (1 - (1 / 2 : ℝ) ^ m) + B * (1 / 2 : ℝ) ^ m =
        2 * B * (1 - (1 / 2 : ℝ) ^ (m + 1)) := by
      rw [pow_succ']; ring
    linarith

/-- **Interior-in-time parabolic Schauder bootstrap at exponent `0 < δ' < 1 / 2`**: on any
smooth $C^{2,\theta}$ Neumann domain $D$ with $0 < \delta' \le \theta$, $\delta' < 1 / 2$, $T > 0$,
and $\delta'$-Hölder regular coefficients $(b, c)$, there exists a nonnegative constant
$C_{\mathrm{boot}} \ge 0$ depending **only** on $(D, \theta, \delta', T, b, c)$ such that for
every classical solution $u \in C^{2+\delta', 1+\delta'/2}(\overline{Q_T})$ of
$\mathcal{P}_{b,c} u = f$ with homogeneous Neumann boundary condition and $f \in
C^{\delta',\delta'/2}(\overline{Q_T})$, for every $\tau \in (0, T)$ and $B_0 \ge 0$ with
$|u| \le B_0$ on $\overline{Q_T}$,
$\|u \circ \mathrm{timeShift}\,\tau\|_{C^{2+\delta', 1+\delta'/2}(\overline{Q_{T - \tau}})} \le
C_{\mathrm{boot}} (\min(1, \tau))^{-2} (B_0 + \|f\|_{C^{\delta',\delta'/2}(\overline{Q_T})})$. -/
theorem parabolicC21HolderNorm_timeShift_le_of_solution {n : ℕ} {θ δ' T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D)
    (hδ'0 : 0 < δ') (hδ'θ : δ' ≤ θ) (hδ'half : δ' < 1 / 2) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ' D.interiorSet T b c) :
    ∃ C_boot : ℝ, 0 ≤ C_boot ∧
      ∀ {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
        {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
        {u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
        {B₀ τ : ℝ},
        0 ≤ B₀ → τ ∈ Ioo (0 : ℝ) T →
        MemParabolicHolder δ' D.interiorSet T f →
        MemParabolicC21Holder δ' D.interiorSet T u →
        IsClassicalParabolicNeumannSolution D T b c f u₀ u →
        (∀ p ∈ closure (parabolicCylinder D.interiorSet T), |u p| ≤ B₀) →
        parabolicC21HolderNorm δ' D.interiorSet (T - τ) (fun p ↦ u (timeShift τ p)) ≤
          C_boot * (min 1 τ)⁻¹ ^ 2 * (B₀ + parabolicHolderNorm δ' D.interiorSet T f) := by
  set Ω := D.interiorSet
  have hδ'1 : δ' < 1 := hδ'θ.trans_lt hD.theta_lt_one
  have hDδ' : IsSmoothNeumannDomain δ' D := hD.mono_exponent hδ'0 hδ'θ
  -- Parabolic Schauder solver at exponent `δ'` on `[0, T]`
  obtain ⟨C_par0, _, hsolve⟩ :=
    parabolic_neumann_schauder_same_exponent (α := (⟨δ', hδ'0.le⟩ : NNReal))
      (NNReal.coe_lt_coe.mp hδ'0) (NNReal.coe_lt_coe.mp hδ'1) hT hDδ' hbc
  set C_par : ℝ := max 1 C_par0
  have hCpar_ge1 : 1 ≤ C_par := le_max_left _ _
  -- Universal smooth cutoff derivative bounds and interpolation constant
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := exists_timeCutoff_deriv_bounds
  obtain ⟨C_interp, hCinterp_ge1, hinterp⟩ :=
    parabolicHolderNorm_le_add_parabolicC21HolderNorm hD hδ'0 hδ'half
  -- Uniform coefficient bounds for uniqueness via weak maximum principle
  obtain ⟨hb_reg, hc_reg⟩ := isHolderRegularParabolicCoeffs_iff.mp hbc
  set M_b : ℝ := ∑ i : Fin n, parabolicHolderNorm δ' Ω T (fun p ↦ b p i)
  set M_c : ℝ := parabolicHolderNorm δ' Ω T c
  have hMb_nn : 0 ≤ M_b := Finset.sum_nonneg fun i _ ↦ by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hMc_nn : 0 ≤ M_c := by
    rw [show M_c = parabolicHolderNorm δ' Ω T c from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hb_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, ‖b (ofCoords x t)‖ ≤ M_b := by
    intro x hx t ht
    have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T) := by
      rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖b (ofCoords x t) i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖b (ofCoords x t)‖
        ≤ ∑ i : Fin n, ‖b (ofCoords x t) i‖ := by
          rw [← Real.sqrt_sq hsum_nn, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ i : Fin n, ‖b (ofCoords x t) i‖ ^ 2
              ≤ ∑ i : Fin n, ‖b (ofCoords x t) i‖ * (∑ j : Fin n, ‖b (ofCoords x t) j‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
                  (norm_nonneg _)
            _ = (∑ i : Fin n, ‖b (ofCoords x t) i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ M_b := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_le_parabolicHolderNorm (hb_reg i) hp
  have hc_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T, |c (ofCoords x t)| ≤ M_c := fun x hx t ht ↦
    abs_le_parabolicHolderNorm hc_reg (by
      rw [mem_closure_parabolicCylinder_iff hT, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩)
  -- Zero initial datum regularity
  have hzero_c2 : MemSpatialC2Holder δ' Ω (fun _ ↦ 0) :=
    MemSpatialC2Holder.of_contDiff hδ'0 hδ'1 hD.isBounded contDiff_const
  have hzero_compat : ∀ x ∈ D.boundarySet,
      ⟪gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x _
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
      ext i
      rw [PiLp.zero_apply, gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
        zero_apply]
    rw [hg0, inner_zero_left]
  have hzero_norm : spatialC2HolderNorm δ' Ω (fun _ ↦ 0) = 0 := by
    have hsp0 : spatialHolderENorm δ' Ω (fun _ ↦ 0) = 0 := by
      rw [spatialHolderENorm_apply, spatialC0ENorm_apply]; simp
    have hg0 : ∀ i : Fin n,
        (fun x : EuclideanSpace ℝ (Fin n) ↦ gradient (fun _ ↦ (0 : ℝ)) x i) = fun _ ↦ 0 := by
      intro i; funext x
      rw [gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
    have hs0 : ∀ i j : Fin n,
        spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = fun _ ↦ 0 := by
      intro i j; funext x
      rw [spatialSecondPartial_apply, hg0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv, zero_apply]
    rw [spatialC2HolderNorm_apply, spatialC2HolderENorm_apply]
    simp_rw [hg0, hs0, hsp0]
    simp
  -- Explicit single-step and dyadic constants depending ONLY on `(D, θ, δ', T, b, c)`
  set K₁ : ℝ := L₁ * max 1 (T ^ (1 - δ' / 2))
  set K₂ : ℝ := L₂ * (T ^ (1 - δ' / 2) + 2)
  have hK1_ge1 : 1 ≤ K₁ := by
    have : 1 ≤ max 1 (T ^ (1 - δ' / 2)) := le_max_left _ _
    nlinarith
  have hK2_ge2 : 2 ≤ K₂ := by
    have : 0 ≤ T ^ (1 - δ' / 2) := Real.rpow_nonneg hT.le _
    nlinarith
  set C_f : ℝ := C_par * (2 + K₁)
  set C_u : ℝ := 8 * C_par ^ 2 * K₁ ^ 2 * C_interp + C_par * (L₁ + K₂)
  set C_step : ℝ := max C_f C_u
  have hCstep_nn : 0 ≤ C_step := le_trans (by positivity) (le_max_left _ _)
  set C_boot : ℝ := 8 * C_step
  refine ⟨C_boot, by positivity, fun {f u₀ u B₀ τ} hB₀ hτ hf hu hu_sol hu_sup ↦ ?_⟩
  set M_f := parabolicHolderNorm δ' Ω T f
  have hMf_nn : 0 ≤ M_f := by
    rw [show M_f = parabolicHolderNorm δ' Ω T f from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  -- Single-step absorption lemma for any `0 < r₁ < r₂ < T`
  have hsingle : ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ → r₂ < T →
      parabolicC21HolderNorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
        (1 / 8 : ℝ) * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
          C_step * (min 1 (r₂ - r₁))⁻¹ ^ 2 * (B₀ + M_f) := by
    intro r₁ r₂ hr₁_pos hr₁₂ hr₂_lt
    set d : ℝ := min 1 (r₂ - r₁)
    have hd_pos : 0 < d := lt_min zero_lt_one (sub_pos.mpr hr₁₂)
    have hd_le1 : d ≤ 1 := min_le_left _ _
    have hd_le_diff : d ≤ r₂ - r₁ := min_le_right _ _
    have hdinv_ge1 : 1 ≤ d⁻¹ := (one_le_inv₀ hd_pos).mpr hd_le1
    set r₁' : ℝ := r₂ - d
    have hr₁'_ge : r₁ ≤ r₁' := by dsimp [r₁']; linarith
    have hr₁'_pos : 0 < r₁' := lt_of_lt_of_le hr₁_pos hr₁'_ge
    have hr₁'_lt : r₁' < r₂ := by dsimp [r₁']; linarith
    have hr₂_sub_r₁' : r₂ - r₁' = d := by dsimp [r₁']; ring
    have hTr₁'_pos : 0 < T - r₁' := sub_pos.mpr (hr₁'_lt.trans hr₂_lt)
    have hTr₂_pos : 0 < T - r₂ := sub_pos.mpr hr₂_lt
    set η : ℝ → ℝ := timeCutoff r₁' r₂
    obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁'_lt
    -- Bound `η * f` in `C^{δ', δ'/2}(Q_T)`
    have hηf := parabolicHolderNorm_mul_timeCutoff_le hδ'0 hδ'1 hT hL₁ hlip1
      (by rwa [hr₂_sub_r₁']) hf
    rw [hr₂_sub_r₁'] at hηf
    -- Bound `η' * u` in `C^{δ', δ'/2}(Q_T)`
    have hu_int : MemParabolicInteriorC21Holder δ' Ω T u := hu.memParabolicInteriorC21Holder
    have hu_sh_c21 : MemParabolicC21Holder δ' Ω (T - r₁') (fun p ↦ u (timeShift r₁' p)) :=
      (memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₁' ⟨hr₁'_pos, hr₁'_lt.trans hr₂_lt⟩
    have hu_sh_h : MemParabolicHolder δ' Ω (T - r₁') (fun p ↦ u (timeShift r₁' p)) :=
      hu_sh_c21.memParabolicHolder
    have hη'u := parabolicHolderNorm_deriv_timeCutoff_mul_le hδ'0 hδ'1 hr₁'_pos hr₁'_lt hr₂_lt
      (by rw [hr₂_sub_r₁']; exact hd_le1) hL₁ hL₂ hd1 hlip2 hB₀
      (memParabolicC21Holder_iff.mp hu).2.2.2.2.2.1 hu_sup hu_sh_h
    rw [hr₂_sub_r₁'] at hη'u
    -- Combine forcing `g := η f + η' u`
    set g : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ η p.time * f p + deriv η p.time * u p
    obtain ⟨hg_mem, hg_norm⟩ := memParabolicHolder_add hηf.1 hη'u.1
    -- Solve `P_{b,c} w = g`, `w(·, 0) = 0` at exponent `δ'`
    obtain ⟨w, hw_c21, hw_sol, hw_est⟩ := hsolve g (fun _ ↦ 0) hg_mem hzero_c2 hzero_compat
    -- Compare `w` with `v(p) = η(p.time) * u(p)` via weak maximum principle
    have hv_sol := isClassicalParabolicNeumannSolution_mul_timeCutoff hr₁'_pos hr₁'_lt hu_sol
    have hdiff_sol := hw_sol.sub hv_sol
    have hdiff_zero : ∀ p ∈ closure (parabolicCylinder Ω T), |w p - η p.time * u p| ≤ 0 := by
      intro p hp
      have hbd := abs_le_of_isClassicalParabolicNeumannSolution hD hdiff_sol hMb_nn hMc_nn
        le_rfl le_rfl hb_bd hc_bd
        (fun _ _ ↦ by simp)
        (fun _ _ _ _ ↦ by simp [g, η]) p hp
      simpa using hbd
    have hwu_eqOn_r2 : EqOn (fun p ↦ u (timeShift r₂ p)) (fun p ↦ w (timeShift r₂ p))
        (closure (parabolicCylinder Ω (T - r₂))) := by
      intro p hp
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hTr₂_pos).mp hp
      have hshift_mem : timeShift r₂ p ∈ closure (parabolicCylinder Ω T) := by
        rw [mem_closure_parabolicCylinder_iff hT, space_timeShift, time_timeShift]
        exact ⟨hpx, ⟨by linarith [hpt.1, hr₁'_pos, hr₁'_lt], by linarith [hpt.2]⟩⟩
      have hη1 : η (timeShift r₂ p).time = 1 := by
        rw [time_timeShift]; exact timeCutoff_of_ge hr₁'_lt (by linarith [hpt.1])
      have h0 := hdiff_zero (timeShift r₂ p) hshift_mem
      rw [hη1, one_mul] at h0
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp h0)).symm
    have hu_r2_c21 : MemParabolicC21Holder δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) :=
      (memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₂ ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
    have hw_r2_c21 : MemParabolicC21Holder δ' Ω (T - r₂) (fun p ↦ w (timeShift r₂ p)) :=
      (memParabolicInteriorC21Holder_iff.mp hw_c21.memParabolicInteriorC21Holder).2.2.2 r₂
        ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
    have hnorm_u_le_w : parabolicC21HolderNorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
        parabolicC21HolderNorm δ' Ω T w := by
      rw [parabolicC21HolderNorm_congr_of_eqOn hD.isOpen hu_r2_c21 hw_r2_c21 hwu_eqOn_r2]
      exact parabolicC21HolderNorm_timeShift_le hw_c21 ⟨hr₁'_pos.trans hr₁'_lt, hr₂_lt⟩
    -- Interpolate `parabolicHolderNorm δ' Ω (T - r₁') (u ∘ timeShift r₁')` with small `ε`
    set ε : ℝ := (8 * C_par * K₁ * d⁻¹)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    have hε_le1 : ε ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      calc (1 : ℝ) ≤ 8 * 1 * 1 * 1 := by norm_num
        _ ≤ 8 * C_par * K₁ * d⁻¹ :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hCpar_ge1 (by norm_num))
              hK1_ge1 zero_le_one (by positivity)) hdinv_ge1 zero_le_one (by positivity)
    have hu_sh_sup : ∀ p ∈ closure (parabolicCylinder Ω (T - r₁')), |u (timeShift r₁' p)| ≤ B₀ := by
      intro p hp
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hTr₁'_pos).mp hp
      refine hu_sup (timeShift r₁' p) ?_
      rw [mem_closure_parabolicCylinder_iff hT, space_timeShift, time_timeShift]
      exact ⟨hpx, ⟨by linarith [hpt.1, hr₁'_pos], by linarith [hpt.2]⟩⟩
    have hinterp_sh := hinterp hTr₁'_pos hB₀ hε_pos hε_le1 hu_sh_c21 hu_sh_sup
    -- Relate `u ∘ timeShift r₁'` norm to `u ∘ timeShift r₁` norm
    have hsh_mono : parabolicC21HolderNorm δ' Ω (T - r₁') (fun p ↦ u (timeShift r₁' p)) ≤
        parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) := by
      rcases hr₁'_ge.eq_or_lt with h_eq | h_lt
      · rw [← h_eq]
      · have hu_r1_c21 : MemParabolicC21Holder δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) :=
          (memParabolicInteriorC21Holder_iff.mp hu_int).2.2.2 r₁ ⟨hr₁_pos, hr₁₂.trans hr₂_lt⟩
        have hstep_r : r₁' - r₁ ∈ Ioo (0 : ℝ) (T - r₁) := ⟨sub_pos.mpr h_lt, by linarith⟩
        have h1 := parabolicC21HolderNorm_timeShift_le hu_r1_c21 hstep_r
        have hsub_eq : T - r₁ - (r₁' - r₁) = T - r₁' := by ring
        have hfun_eq : (fun p ↦ u (timeShift r₁ (timeShift (r₁' - r₁) p))) =
            (fun p ↦ u (timeShift r₁' p)) := funext fun p ↦ by
          rw [timeShift_timeShift, show r₁ + (r₁' - r₁) = r₁' by ring]
        rwa [hsub_eq, hfun_eq] at h1
    -- Combine all bounds algebraically
    have hCpar_le : C_par0 * (spatialC2HolderNorm δ' Ω (fun _ ↦ 0) +
        parabolicHolderNorm δ' Ω T g) ≤ C_par * parabolicHolderNorm δ' Ω T g := by
      rw [hzero_norm, zero_add]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 C_par0)
        (by rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg)
    have hε_cancel : C_par * (K₁ * d⁻¹ * ε) = (1 / 8 : ℝ) := by
      have hne : 8 * C_par * K₁ * d⁻¹ ≠ 0 := by positivity
      dsimp only [ε]; field_simp [hne]
    have hεinv_eq : ε⁻¹ = 8 * C_par * K₁ * d⁻¹ := inv_inv _
    have h1 : parabolicC21HolderNorm δ' Ω (T - r₂) (fun p ↦ u (timeShift r₂ p)) ≤
        C_par * ((2 + K₁ * d⁻¹) * M_f +
          (K₁ * d⁻¹ * (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
            C_interp * ε⁻¹ * B₀) + (L₁ + K₂) * d⁻¹ ^ 2 * B₀)) := by
      have hterm1 : parabolicHolderNorm δ' Ω T (fun p ↦ η p.time * f p) ≤
          (2 + K₁ * d⁻¹) * M_f := by
        simpa only [K₁, M_f, mul_assoc] using hηf.2
      have hterm2 : parabolicHolderNorm δ' Ω T (fun p ↦ deriv η p.time * u p) ≤
          K₁ * d⁻¹ * (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
            C_interp * ε⁻¹ * B₀) + (L₁ + K₂) * d⁻¹ ^ 2 * B₀ := by
        refine hη'u.2.trans ?_
        have hstep_m := hinterp_sh.trans
          (add_le_add_left (mul_le_mul_of_nonneg_left hsh_mono hε_pos.le) _)
        exact add_le_add_left (mul_le_mul_of_nonneg_left hstep_m (by positivity)) _
      exact hnorm_u_le_w.trans (hw_est.trans (hCpar_le.trans
        (mul_le_mul_of_nonneg_left (hg_norm.trans (add_le_add hterm1 hterm2)) (by positivity))))
    have hf_part : C_par * ((2 + K₁ * d⁻¹) * M_f) ≤ C_f * d⁻¹ ^ 2 * M_f := by
      have h2_le : 2 + K₁ * d⁻¹ ≤ (2 + K₁) * d⁻¹ ^ 2 := by
        have h1_le_sq : (1 : ℝ) ≤ d⁻¹ ^ 2 := one_le_pow₀ hdinv_ge1
        have hdinv_le_sq : d⁻¹ ≤ d⁻¹ ^ 2 := by
          calc d⁻¹ = d⁻¹ * 1 := (mul_one _).symm
            _ ≤ d⁻¹ * d⁻¹ := mul_le_mul_of_nonneg_left hdinv_ge1 (by positivity)
            _ = d⁻¹ ^ 2 := (sq d⁻¹).symm
        nlinarith
      calc C_par * ((2 + K₁ * d⁻¹) * M_f)
          ≤ C_par * (((2 + K₁) * d⁻¹ ^ 2) * M_f) := by gcongr
        _ = C_f * d⁻¹ ^ 2 * M_f := by dsimp [C_f]; ring
    have hu_part : C_par * (K₁ * d⁻¹ * (C_interp * ε⁻¹ * B₀) + (L₁ + K₂) * d⁻¹ ^ 2 * B₀) =
        C_u * d⁻¹ ^ 2 * B₀ := by
      rw [hεinv_eq]; dsimp [C_u]; ring
    have hA_part : C_par * (K₁ * d⁻¹ *
        (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)))) =
        (1 / 8 : ℝ) * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) := by
      rw [show C_par * (K₁ * d⁻¹ *
          (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)))) =
          (C_par * (K₁ * d⁻¹ * ε)) *
            parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) by ring, hε_cancel]
    have hsplit : C_par * ((2 + K₁ * d⁻¹) * M_f +
        (K₁ * d⁻¹ * (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)) +
          C_interp * ε⁻¹ * B₀) + (L₁ + K₂) * d⁻¹ ^ 2 * B₀)) =
        C_par * (K₁ * d⁻¹ *
          (ε * parabolicC21HolderNorm δ' Ω (T - r₁) (fun p ↦ u (timeShift r₁ p)))) +
        C_par * ((2 + K₁ * d⁻¹) * M_f) +
        C_par * (K₁ * d⁻¹ * (C_interp * ε⁻¹ * B₀) + (L₁ + K₂) * d⁻¹ ^ 2 * B₀) := by ring
    rw [hsplit, hA_part, hu_part] at h1
    have hCf_le : C_f ≤ C_step := le_max_left _ _
    have hCu_le : C_u ≤ C_step := le_max_right _ _
    have h2 : C_f * d⁻¹ ^ 2 * M_f + C_u * d⁻¹ ^ 2 * B₀ ≤ C_step * d⁻¹ ^ 2 * (B₀ + M_f) := by
      have h_a : C_f * d⁻¹ ^ 2 * M_f ≤ C_step * d⁻¹ ^ 2 * M_f := by gcongr
      have h_b : C_u * d⁻¹ ^ 2 * B₀ ≤ C_step * d⁻¹ ^ 2 * B₀ := by gcongr
      linarith
    linarith
  -- Simon dyadic iteration along `t_k = τ / 2 ^ k`
  let a : ℕ → ℝ := fun k ↦
    parabolicC21HolderNorm δ' Ω (T - τ / (2 : ℝ) ^ k) (fun p ↦ u (timeShift (τ / (2 : ℝ) ^ k) p))
  have ha_step : ∀ k : ℕ, a k ≤ (1 / 8 : ℝ) * a (k + 1) +
      (4 * C_step * (min 1 τ)⁻¹ ^ 2 * (B₀ + M_f)) * (4 : ℝ) ^ k := by
    intro k
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have ht_pos : 0 < τ / (2 : ℝ) ^ (k + 1) := div_pos hτ.1 (by positivity)
    have ht_lt : τ / (2 : ℝ) ^ (k + 1) < τ / (2 : ℝ) ^ k := by
      rw [pow_succ, ← div_div]
      exact half_lt_self (div_pos hτ.1 h2k_pos)
    have ht_lt_T : τ / (2 : ℝ) ^ k < T :=
      (div_le_self hτ.1.le h2k_ge1).trans_lt hτ.2
    have hstep_k := hsingle (τ / (2 : ℝ) ^ (k + 1)) (τ / (2 : ℝ) ^ k) ht_pos ht_lt ht_lt_T
    have hdiff_eq : τ / (2 : ℝ) ^ k - τ / (2 : ℝ) ^ (k + 1) = τ / (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; ring
    have hmin_ge : min 1 τ / (2 : ℝ) ^ (k + 1) ≤ min 1 (τ / (2 : ℝ) ^ (k + 1)) := by
      refine le_min ?_ ?_
      · exact (div_le_self (le_min zero_le_one hτ.1.le) (one_le_pow₀ (by norm_num))).trans
          (min_le_left _ _)
      · exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hmin_pos : 0 < min 1 τ / (2 : ℝ) ^ (k + 1) :=
      div_pos (lt_min zero_lt_one hτ.1) (by positivity)
    have hinv_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ≤ (min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1) := by
      calc (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹
          ≤ (min 1 τ / (2 : ℝ) ^ (k + 1))⁻¹ := inv_anti₀ hmin_pos hmin_ge
        _ = (2 : ℝ) ^ (k + 1) / min 1 τ := inv_div _ _
        _ = (min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1) := by ring
    have hsq_le : (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ^ 2 ≤
        (min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k) := by
      have h1 := pow_le_pow_left₀ (by positivity) hinv_le 2
      have h2 : ((min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1)) ^ 2 = (min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k) := by
        calc ((min 1 τ)⁻¹ * (2 : ℝ) ^ (k + 1)) ^ 2
            = (min 1 τ)⁻¹ ^ 2 * ((2 : ℝ) ^ k * 2) ^ 2 := by rw [pow_succ]; ring
          _ = (min 1 τ)⁻¹ ^ 2 * (4 * ((2 : ℝ) ^ 2) ^ k) := by
              rw [mul_pow, pow_right_comm]; ring
          _ = (min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k) := by norm_num
      exact h1.trans_eq h2
    refine hstep_k.trans ?_
    rw [hdiff_eq]
    have hmul_le : C_step * (min 1 (τ / (2 : ℝ) ^ (k + 1)))⁻¹ ^ 2 * (B₀ + M_f) ≤
        (4 * C_step * (min 1 τ)⁻¹ ^ 2 * (B₀ + M_f)) * (4 : ℝ) ^ k := by
      have h0 : C_step * ((min 1 τ)⁻¹ ^ 2 * (4 * (4 : ℝ) ^ k)) * (B₀ + M_f) =
          (4 * C_step * (min 1 τ)⁻¹ ^ 2 * (B₀ + M_f)) * (4 : ℝ) ^ k := by ring
      rw [← h0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le hCstep_nn) (by positivity)
    linarith
  set B_dyad : ℝ := 4 * C_step * (min 1 τ)⁻¹ ^ 2 * (B₀ + M_f)
  have ha_rec := geom_absorb_recursion ha_step
  set M_u : ℝ := parabolicC21HolderNorm δ' Ω T u
  have hMu_nn : 0 ≤ M_u := by
    rw [show M_u = parabolicC21HolderNorm δ' Ω T u from rfl, parabolicC21HolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have ha_le_Mu : ∀ K : ℕ, a K ≤ M_u := fun K ↦ by
    have h2K_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    exact parabolicC21HolderNorm_timeShift_le hu
      ⟨div_pos hτ.1 (by positivity), (div_le_self hτ.1.le h2K_ge1).trans_lt hτ.2⟩
  have ha0_eq : a 0 = parabolicC21HolderNorm δ' Ω (T - τ) (fun p ↦ u (timeShift τ p)) := by
    dsimp only [a]; rw [pow_zero, div_one]
  rw [← ha0_eq]
  have hgoal_eq : C_boot * (min 1 τ)⁻¹ ^ 2 * (B₀ + M_f) = 2 * B_dyad := by
    dsimp [C_boot, B_dyad]; ring
  rw [hgoal_eq]
  -- Pass `K → ∞` in `a 0 ≤ (1 / 8) ^ K * M_u + 2 * B_dyad`
  have hbound_K : ∀ K : ℕ, a 0 ≤ (1 / 8 : ℝ) ^ K * M_u + 2 * B_dyad := fun K ↦ by
    have h1 := ha_rec K
    have h2 : (1 / 8 : ℝ) ^ K * a K ≤ (1 / 8 : ℝ) ^ K * M_u :=
      mul_le_mul_of_nonneg_left (ha_le_Mu K) (by positivity)
    have h3 : 2 * B_dyad * (1 - (1 / 2 : ℝ) ^ K) ≤ 2 * B_dyad := by
      have : 0 ≤ B_dyad := by positivity
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      nlinarith
    linarith
  have htend : Tendsto (fun K : ℕ ↦ (1 / 8 : ℝ) ^ K * M_u + 2 * B_dyad) atTop
      (𝓝 (0 * M_u + 2 * B_dyad)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const M_u).add
      tendsto_const_nhds
  rw [zero_mul, zero_add] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hbound_K)

end InteriorBootstrap

end TauCeti.PDE

end
