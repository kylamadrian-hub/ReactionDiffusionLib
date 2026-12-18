module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InitialApprox
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorBootstrap
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.MaximumPrinciple
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.TemporalGluing
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping

/-!
# Proof of Parabolic Neumann Interior-in-Time Schauder Smoothing (under standard Lean axioms)

This module completes the pure-proof under standard Lean axioms of
`TauCeti.PDE.parabolic_neumann_interior_smoothing`
(`parabolic_neumann_interior_smoothing_proof`): on any smooth $C^{2,\theta}$ Neumann domain $D$
with $0 < \delta \le \theta$, $T > 0$, and $\delta$-Hölder regular coefficients $(b, c)$, every
forcing $f \in C^{\delta,\delta/2}(\overline{Q_T})$ and continuous initial datum
$u_0 \in C^0(\overline{\Omega})$ (without boundary compatibility) admit a classical parabolic
Neumann solution $u \in C(\overline{Q_T}) \cap C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times
(0, T))$ satisfying the quantitative interior Schauder estimate
$\|u(\cdot, \cdot + \tau)\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_{T - \tau}})} \le
C_{\mathrm{int}}(\tau) (\|u_0\|_{C^0(\overline{\Omega})} +
\|f\|_{C^{\delta,\delta/2}(\overline{Q_T})})$ for every $\tau \in (0, T)$:

1. **Parabolic Hölder exponent lowering and horizon clamping**: extends $(b, c, f)$ across $t = T$
   to $[0, T + 1]$ by clamping time (`timeClamp`) and downgrades to $\delta' = \delta / 2 < 1 / 2$
   (`parabolicHolderNorm_mono_exponent_le`).
2. **Neumann-compatible approximation and uniform $C^0$ Cauchy limit**: approximates $u_0 \in
   C^0(\overline{\Omega})$ uniformly by Neumann-compatible $u_{0,m} \in
   C^{2,\delta'}(\overline{\Omega})$ (`exists_neumann_compatible_c2Holder_approx_of_continuousOn`),
   solves for $u_m$ at exponent $\delta'$ on $[0, T + 1]$, and passes to the uniform
   $C^0(\overline{Q_{T+1}})$ limit $u_{\lim}$ via `abs_le_of_isClassicalParabolicNeumannSolution`.
3. **Interior Lipschitz inheritance, telescoping temporal gluing, and $\delta$-upgrade**:
   passes the interior spatial and temporal Lipschitz bounds of $u_m$
   (`parabolicC21HolderNorm_timeShift_le_of_solution`) to $u_{\lim}$, solves cutoff problems
   $\mathcal{P}_{b,c} W_\sigma = \eta_\sigma f + \eta'_\sigma u_{\lim}$ at the full exponent
   $\delta$ on $[0, T + 1]$, identifies $W_\sigma = \eta_\sigma u_{\lim}$ on $\overline{Q_{T+1}}$,
   glues a dyadic family $W_k$ via a locally finite telescoping smooth temporal partition of unity
   on $(0, \infty)$ into a single global $u$, and obtains the quantitative estimate at every
   $\tau \in (0, T)$ via `parabolicC21HolderNorm_congr_of_eqOn` against $W_\tau$.

## Main declarations

* `TauCeti.PDE.parabolic_neumann_interior_smoothing_proof`: pure-proof under standard Lean axioms
  of
  `parabolic_neumann_interior_smoothing`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal NNReal Gradient InnerProductSpace Laplacian

namespace TauCeti.PDE

section InteriorSmoothingProof

/-- Pure-proof under standard Lean axioms of `TauCeti.PDE.parabolic_neumann_interior_smoothing`.
-/
theorem parabolic_neumann_interior_smoothing_proof {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c) :
    ∃ C_int : ℝ → ℝ, (∀ τ ∈ Ioo (0 : ℝ) T, 0 ≤ C_int τ) ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder δ D.interiorSet T f →
        ContinuousOn u₀ (closure D.interiorSet) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
            IsClassicalParabolicNeumannSolution D T b c f u₀ u ∧
            ∀ τ ∈ Ioo (0 : ℝ) T,
              parabolicC21HolderNorm δ D.interiorSet (T - τ) (fun p ↦ u (timeShift τ p)) ≤
                C_int τ * (spatialC0Norm D.interiorSet u₀ +
                  parabolicHolderNorm δ D.interiorSet T f) := by
  set Ω := D.interiorSet
  set T₁ : ℝ := T + 1
  have hT₁ : 0 < T₁ := by dsimp [T₁]; linarith
  have hTT₁ : T ≤ T₁ := by dsimp [T₁]; linarith
  have hδ1 : δ < 1 := hδθ.trans_lt hD.theta_lt_one
  -- Spatial radius bound on `closure Ω`
  obtain ⟨R, hR_pos, hΩ_R⟩ := hD.isBounded.closure.exists_pos_norm_le
  -- Sub-half exponent `δ' = δ / 2 ∈ (0, 1 / 2)`
  set δ' : ℝ := δ / 2
  have hδ'0 : 0 < δ' := half_pos hδ0
  have hδ'δ : δ' < δ := half_lt_self hδ0
  have hδ'θ : δ' ≤ θ := hδ'δ.le.trans hδθ
  have hδ'1 : δ' < 1 := hδ'δ.trans hδ1
  have hδ'half : δ' < 1 / 2 := by dsimp [δ']; linarith
  -- Extend `(b, c)` to `[0, T₁]` via `timeClamp T`
  set b_ext : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ b (timeClamp T p)
  set c_ext : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ c (timeClamp T p)
  obtain ⟨hb_reg, hc_reg⟩ := isHolderRegularParabolicCoeffs_iff.mp hbc
  have hbc_ext : IsHolderRegularParabolicCoeffs δ Ω T₁ b_ext c_ext :=
    isHolderRegularParabolicCoeffs_iff.mpr
      ⟨fun i ↦ (memParabolicHolder_timeClamp hT hT₁ (hb_reg i)).1,
        (memParabolicHolder_timeClamp hT hT₁ hc_reg).1⟩
  have hbc_ext' : IsHolderRegularParabolicCoeffs δ' Ω T₁ b_ext c_ext :=
    isHolderRegularParabolicCoeffs_iff.mpr
      ⟨fun i ↦ (isHolderRegularParabolicCoeffs_iff.mp hbc_ext).1 i |>.mono_exponent
          hδ'0 hδ'δ.le hT₁ hD.isBounded,
        (isHolderRegularParabolicCoeffs_iff.mp hbc_ext).2.mono_exponent
          hδ'0 hδ'δ.le hT₁ hD.isBounded⟩
  -- Pointwise bounds on `(b_ext, c_ext)` for weak maximum principle on `[0, T₁]`
  set M_b : ℝ := ∑ i : Fin n, parabolicHolderNorm δ Ω T₁ (fun p ↦ b_ext p i)
  set M_c : ℝ := parabolicHolderNorm δ Ω T₁ c_ext
  have hMb_nn : 0 ≤ M_b := Finset.sum_nonneg fun i _ ↦ by
    rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hMc_nn : 0 ≤ M_c := by
    rw [show M_c = parabolicHolderNorm δ Ω T₁ c_ext from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hb_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T₁, ‖b_ext (ofCoords x t)‖ ≤ M_b := by
    intro x hx t ht
    have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T₁) := by
      rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
    have hsum_nn : 0 ≤ ∑ i : Fin n, ‖b_ext (ofCoords x t) i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    calc ‖b_ext (ofCoords x t)‖
        ≤ ∑ i : Fin n, ‖b_ext (ofCoords x t) i‖ := by
          rw [← Real.sqrt_sq hsum_nn, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          calc ∑ i : Fin n, ‖b_ext (ofCoords x t) i‖ ^ 2
              ≤ ∑ i : Fin n, ‖b_ext (ofCoords x t) i‖ *
                  (∑ j : Fin n, ‖b_ext (ofCoords x t) j‖) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                rw [sq]
                exact mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
                  (norm_nonneg _)
            _ = (∑ i : Fin n, ‖b_ext (ofCoords x t) i‖) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ M_b := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact abs_le_parabolicHolderNorm ((isHolderRegularParabolicCoeffs_iff.mp hbc_ext).1 i) hp
  have hc_bd : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T₁, |c_ext (ofCoords x t)| ≤ M_c := fun x hx t ht ↦
    abs_le_parabolicHolderNorm (isHolderRegularParabolicCoeffs_iff.mp hbc_ext).2 (by
      rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩)
  set C_max : ℝ := Real.exp ((M_c + 1) * T₁)
  have hCmax_pos : 0 < C_max := Real.exp_pos _
  -- Parabolic Schauder solvers on `[0, T₁]` at `δ'` and at `δ`
  obtain ⟨_, _, hsolve_δ'⟩ :=
    parabolic_neumann_schauder_same_exponent (α := (⟨δ', hδ'0.le⟩ : NNReal))
      (NNReal.coe_lt_coe.mp hδ'0) (NNReal.coe_lt_coe.mp hδ'1) hT₁
      (hD.mono_exponent hδ'0 hδ'θ) hbc_ext'
  obtain ⟨C_par_δ0, hCpar_δ0_nn, hsolve_δ⟩ :=
    parabolic_neumann_schauder_same_exponent (α := (⟨δ, hδ0.le⟩ : NNReal))
      (NNReal.coe_lt_coe.mp hδ0) (NNReal.coe_lt_coe.mp hδ1) hT₁
      (hD.mono_exponent hδ0 hδθ) hbc_ext
  set C_par_δ : ℝ := max 1 C_par_δ0
  -- Interior bootstrap constant at `δ'` on `[0, T₁]`
  obtain ⟨C_boot, hCboot_nn, hboot⟩ :=
    parabolicC21HolderNorm_timeShift_le_of_solution hD hδ'0 hδ'θ hδ'half hT₁ hbc_ext'
  -- Domain spatial Lipschitz constant and universal cutoff bounds
  obtain ⟨C_lip, hClip_nn, hlip_dom⟩ := exists_spatial_lipschitz_const_of_isSmoothNeumannDomain hD
  obtain ⟨L₁, L₂, hL₁, hL₂, hcut_bds⟩ := exists_timeCutoff_deriv_bounds
  -- Exponent-lowering multiplier on `[0, T₁]`
  set K_mono : ℝ := 1 + max 1 ((2 * R + Real.sqrt T₁) ^ (δ - δ'))
  have hKmono_nn : 0 ≤ K_mono := by
    have : 0 ≤ max 1 ((2 * R + Real.sqrt T₁) ^ (δ - δ')) := le_max_of_le_left zero_le_one
    linarith
  -- Cutoff multiplier constants at exponent `δ` on `[0, T₁]`
  set K₁_δ : ℝ := L₁ * max 1 (T₁ ^ (1 - δ / 2))
  set K₂_δ : ℝ := L₂ * (T₁ ^ (1 - δ / 2) + 2)
  set K_sp_δ : ℝ := max 1 ((2 * R) ^ (1 - δ))
  set K_tm_δ : ℝ := max 1 (T₁ ^ (1 - δ / 2))
  have hK1δ_nn : 0 ≤ K₁_δ := mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)
  have hK2δ_nn : 0 ≤ K₂_δ := mul_nonneg (by linarith) (by positivity)
  have hKspδ_nn : 0 ≤ K_sp_δ := le_max_of_le_left zero_le_one
  have hKtmδ_nn : 0 ≤ K_tm_δ := le_max_of_le_left zero_le_one
  -- Explicit `C_int : ℝ → ℝ` constructed BEFORE introducing `(f, u₀)`!
  let d_fn : ℝ → ℝ := fun τ ↦ min 1 (τ / 2)
  let B_boot_coeff : ℝ → ℝ := fun τ ↦ C_boot * (d_fn τ)⁻¹ ^ 2 * (C_max + K_mono)
  let C_sh_coeff : ℝ → ℝ := fun τ ↦
    C_max + C_lip * (C_max + (n : ℝ) * B_boot_coeff τ) * K_sp_δ + B_boot_coeff τ * K_tm_δ
  let C_rhs_coeff : ℝ → ℝ := fun τ ↦
    (2 + K₁_δ * (d_fn τ)⁻¹) + K₁_δ * (d_fn τ)⁻¹ * C_sh_coeff τ +
      (L₁ + K₂_δ) * (d_fn τ)⁻¹ ^ 2 * C_max
  let C_int : ℝ → ℝ := fun τ ↦ max 0 (C_par_δ * C_rhs_coeff τ)
  refine ⟨C_int, fun τ _ ↦ le_max_left 0 _, fun f u₀ hf hu₀ ↦ ?_⟩
  -- Zero initial datum regularity at exponent `δ`
  have hzero_c2_δ : MemSpatialC2Holder δ Ω (fun _ ↦ 0) :=
    MemSpatialC2Holder.of_contDiff hδ0 hδ1 hD.isBounded contDiff_const
  have hzero_compat : ∀ x ∈ D.boundarySet,
      ⟪gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x _
    have hg0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
      ext i
      rw [PiLp.zero_apply, gradient_apply_eq_fderiv, (hasFDerivAt_const (0 : ℝ) x).fderiv,
        zero_apply]
    rw [hg0, inner_zero_left]
  have hzero_norm_δ : spatialC2HolderNorm δ Ω (fun _ ↦ 0) = 0 := by
    have hsp0 : spatialHolderENorm δ Ω (fun _ ↦ 0) = 0 := by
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
  -- Data norms and clamped forcing `f_ext` on `[0, T₁]`
  set M₀ : ℝ := spatialC0Norm Ω u₀
  set M_f : ℝ := parabolicHolderNorm δ Ω T f
  set D_data : ℝ := M₀ + M_f
  have hM₀_nn : 0 ≤ M₀ := spatialC0Norm_nonneg Ω u₀
  have hMf_nn : 0 ≤ M_f := by
    rw [show M_f = parabolicHolderNorm δ Ω T f from rfl, parabolicHolderNorm_apply]
    exact ENNReal.toReal_nonneg
  have hDdata_nn : 0 ≤ D_data := add_nonneg hM₀_nn hMf_nn
  set f_ext : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ f (timeClamp T p)
  obtain ⟨hf_ext_δ, hf_ext_norm⟩ := memParabolicHolder_timeClamp hT hT₁ hf
  obtain ⟨hf_ext_δ', hf_ext_δ'_norm⟩ :=
    parabolicHolderNorm_mono_exponent_le hδ'0 hδ'δ.le hT₁ hΩ_R hf_ext_δ
  have hf_ext_δ'_le : parabolicHolderNorm δ' Ω T₁ f_ext ≤ K_mono * M_f :=
    hf_ext_δ'_norm.trans (mul_le_mul_of_nonneg_left hf_ext_norm hKmono_nn)
  have hf_ext_sup : ∀ x ∈ Ω, ∀ t ∈ Ioc (0 : ℝ) T₁, |f_ext (ofCoords x t)| ≤ M_f := by
    intro x hx t ht
    have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T₁) := by
      rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
      exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
    exact (abs_le_parabolicHolderNorm hf_ext_δ hp).trans hf_ext_norm
  -- Step 1: Approximate `u₀` by Neumann-compatible `u₀_seq m ∈ C^{2, δ'}(closure Ω)` with rate
  -- `1 / (m + 1)`
  obtain ⟨u₀_raw, hu₀_raw_c2, hu₀_raw_compat, hu₀_raw_ceil, hu₀_raw_conv⟩ :=
    exists_neumann_compatible_c2Holder_approx_of_continuousOn hD hδ'0 (hδ'δ.trans_le hδθ) hu₀
  have hidx_ex : ∀ m : ℕ, ∃ idx : ℕ,
      ∀ x ∈ closure Ω, |u₀_raw idx x - u₀ x| < ((m : ℝ) + 1)⁻¹ := fun m ↦ by
    obtain ⟨N, hN⟩ := hu₀_raw_conv (((m : ℝ) + 1)⁻¹) (by positivity)
    exact ⟨N, hN N le_rfl⟩
  choose idx_m hidx_m using hidx_ex
  let u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m ↦ u₀_raw (idx_m m)
  have hu₀_c2 : ∀ m : ℕ, MemSpatialC2Holder δ' Ω (u₀_seq m) := fun m ↦ hu₀_raw_c2 (idx_m m)
  have hu₀_compat : ∀ m : ℕ, ∀ x ∈ D.boundarySet,
      ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0 := fun m ↦ hu₀_raw_compat (idx_m m)
  have hu₀_ceil : ∀ m : ℕ, ∀ x ∈ closure Ω, |u₀_seq m x| ≤ M₀ := fun m ↦ hu₀_raw_ceil (idx_m m)
  have hu₀_err : ∀ m : ℕ, ∀ x ∈ closure Ω, |u₀_seq m x - u₀ x| < ((m : ℝ) + 1)⁻¹ := hidx_m
  -- Solve regularized problems at exponent `δ'` on `[0, T₁]`
  have hreg_ex : ∀ m : ℕ, ∃ u_m : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      MemParabolicC21Holder δ' Ω T₁ u_m ∧
        IsClassicalParabolicNeumannSolution D T₁ b_ext c_ext f_ext (u₀_seq m) u_m := fun m ↦ by
    obtain ⟨u_m, hc21, hsol, _⟩ :=
      hsolve_δ' f_ext (u₀_seq m) hf_ext_δ' (hu₀_c2 m) (hu₀_compat m)
    exact ⟨u_m, hc21, hsol⟩
  choose u_seq hu_seq_c21 hu_seq_sol using hreg_ex
  -- Step 2: Uniform `C^0` bound and Cauchy estimate on `closure Q_{T₁}`
  set B₀ : ℝ := C_max * D_data
  have hB₀_nn : 0 ≤ B₀ := mul_nonneg hCmax_pos.le hDdata_nn
  have hu_seq_sup : ∀ m : ℕ, ∀ p ∈ closure (parabolicCylinder Ω T₁), |u_seq m p| ≤ B₀ :=
    fun m p hp ↦ by
      have hbd := abs_le_of_isClassicalParabolicNeumannSolution hD (hu_seq_sol m) hMb_nn hMc_nn
        hM₀_nn hMf_nn hb_bd hc_bd (hu₀_ceil m) hf_ext_sup p hp
      simpa only [C_max, B₀, D_data] using hbd
  have hu_seq_cauchy_est : ∀ m k : ℕ, ∀ p ∈ closure (parabolicCylinder Ω T₁),
      |u_seq m p - u_seq k p| ≤ C_max * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) := by
    intro m k p hp
    have hdiff_sol := (hu_seq_sol m).sub (hu_seq_sol k)
    have hbd := abs_le_of_isClassicalParabolicNeumannSolution hD hdiff_sol hMb_nn hMc_nn
      (M₀ := ((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) (M_f := 0)
      (by positivity) le_rfl hb_bd hc_bd
      (fun x hx ↦ by
        have hm := (hu₀_err m x hx).le
        have hk := (hu₀_err k x hx).le
        have htri := abs_sub_le (u₀_seq m x) (u₀ x) (u₀_seq k x)
        rw [abs_sub_comm (u₀ x) (u₀_seq k x)] at htri
        linarith)
      (fun _ _ _ _ ↦ by simp) p hp
    simpa only [C_max, add_zero] using hbd
  -- Pointwise convergence on `closure Q_{T₁}` and uniform limit `u_lim`
  have hu_seq_conv : ∀ p ∈ closure (parabolicCylinder Ω T₁),
      ∃ L : ℝ, Tendsto (fun m ↦ u_seq m p) atTop (𝓝 L) := by
    intro p hp
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C_max / ε)
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have hm1 : ((m : ℝ) + 1)⁻¹ < ε / (2 * C_max) := by
      have hpos : (0 : ℝ) < 2 * C_max / ε := by positivity
      have hlt : 2 * C_max / ε < (m : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hm)
      have hinv := inv_strictAnti₀ hpos hlt
      rwa [inv_div, div_eq_inv_mul, mul_comm] at hinv
    have hk1 : ((k : ℝ) + 1)⁻¹ < ε / (2 * C_max) := by
      have hpos : (0 : ℝ) < 2 * C_max / ε := by positivity
      have hlt : 2 * C_max / ε < (k : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hk)
      have hinv := inv_strictAnti₀ hpos hlt
      rwa [inv_div, div_eq_inv_mul, mul_comm] at hinv
    calc |u_seq m p - u_seq k p|
        ≤ C_max * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹) := hu_seq_cauchy_est m k p hp
      _ < C_max * (ε / (2 * C_max) + ε / (2 * C_max)) :=
          mul_lt_mul_of_pos_left (add_lt_add hm1 hk1) hCmax_pos
      _ = ε := by field_simp [hCmax_pos.ne']; ring
  classical
  let u_lim : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ if hp : p ∈ closure (parabolicCylinder Ω T₁) then
      Classical.choose (hu_seq_conv p hp) else 0
  have hu_lim_tendsto : ∀ p ∈ closure (parabolicCylinder Ω T₁),
      Tendsto (fun m ↦ u_seq m p) atTop (𝓝 (u_lim p)) := by
    intro p hp
    simp only [u_lim, hp, ↓reduceDIte]
    exact Classical.choose_spec (hu_seq_conv p hp)
  have hu_lim_err : ∀ m : ℕ, ∀ p ∈ closure (parabolicCylinder Ω T₁),
      |u_seq m p - u_lim p| ≤ C_max * ((m : ℝ) + 1)⁻¹ := by
    intro m p hp
    have ht_lhs : Tendsto (fun k : ℕ ↦ |u_seq m p - u_seq k p|) atTop
        (𝓝 |u_seq m p - u_lim p|) :=
      ((tendsto_const_nhds.sub (hu_lim_tendsto p hp)).abs)
    have ht_rhs : Tendsto (fun k : ℕ ↦ C_max * (((m : ℝ) + 1)⁻¹ + ((k : ℝ) + 1)⁻¹)) atTop
        (𝓝 (C_max * (((m : ℝ) + 1)⁻¹ + 0))) := by
      refine Tendsto.const_mul C_max (tendsto_const_nhds.add ?_)
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    rw [add_zero] at ht_rhs
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs
      (Eventually.of_forall fun k ↦ hu_seq_cauchy_est m k p hp)
  have hu_lim_sup : ∀ p ∈ closure (parabolicCylinder Ω T₁), |u_lim p| ≤ B₀ := fun p hp ↦
    le_of_tendsto (hu_lim_tendsto p hp).abs (Eventually.of_forall fun m ↦ hu_seq_sup m p hp)
  have hu_lim_cont : ContinuousOn u_lim (closure (parabolicCylinder Ω T₁)) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (3 * C_max / ε)
    have hm_err : C_max * ((m : ℝ) + 1)⁻¹ < ε / 3 := by
      have hpos : (0 : ℝ) < 3 * C_max / ε := by positivity
      have hlt : 3 * C_max / ε < (m : ℝ) + 1 := hm_gt.trans (by linarith)
      have hinv := inv_strictAnti₀ hpos hlt
      rw [inv_div] at hinv
      calc C_max * ((m : ℝ) + 1)⁻¹ < C_max * (ε / (3 * C_max)) :=
            mul_lt_mul_of_pos_left hinv hCmax_pos
        _ = ε / 3 := by field_simp [hCmax_pos.ne']
    have hcont_m := Metric.continuousOn_iff.mp
      (memParabolicC21Holder_iff.mp (hu_seq_c21 m)).2.2.2.2.2.1 p hp (ε / 3) (by positivity)
    obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := hcont_m
    refine ⟨δ_c, hδ_c_pos, fun q hq hdist ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hu_lim_err m q hq
    have h2 : |u_seq m q - u_seq m p| < ε / 3 := by
      simpa only [Real.dist_eq] using hδ_c q hq hdist
    have h3 := hu_lim_err m p hp
    have htri : |u_lim q - u_lim p| ≤
        |u_seq m q - u_lim q| + |u_seq m q - u_seq m p| + |u_seq m p - u_lim p| := by
      have ha := abs_sub_le (u_lim q) (u_seq m q) (u_lim p)
      have hb := abs_sub_le (u_seq m q) (u_seq m p) (u_lim p)
      rw [abs_sub_comm (u_lim q) (u_seq m q)] at ha
      linarith
    linarith
  have hu_lim_ic : ∀ x ∈ closure Ω, u_lim (ofCoords x 0) = u₀ x := by
    intro x hx
    have hp0 : ofCoords x 0 ∈ closure (parabolicCylinder Ω T₁) := by
      rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
      exact ⟨hx, ⟨le_rfl, hT₁.le⟩⟩
    have ht1 : Tendsto (fun m ↦ u_seq m (ofCoords x 0)) atTop (𝓝 (u_lim (ofCoords x 0))) :=
      hu_lim_tendsto _ hp0
    have ht2 : Tendsto (fun m ↦ u_seq m (ofCoords x 0)) atTop (𝓝 (u₀ x)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [Real.dist_eq,
        (isClassicalParabolicNeumannSolution_iff.mp (hu_seq_sol m)).2.2.2.2.2.2 x hx]
      refine (hu₀_err m x hx).trans ?_
      have hm_le : (N : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hm
      simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hε) (hN.trans_le hm_le)
    exact tendsto_nhds_unique ht1 ht2
  -- Step 3: Interior Lipschitz inheritance and `MemParabolicHolder δ` of `u_lim ∘ timeShift r`
  have hu_lim_shift_holder : ∀ r ∈ Ioo (0 : ℝ) T₁,
      let B_r := C_boot * (min 1 r)⁻¹ ^ 2 * (C_max + K_mono) * D_data
      let C_sh_r := C_max + C_lip * (C_max + (n : ℝ) *
          (C_boot * (min 1 r)⁻¹ ^ 2 * (C_max + K_mono))) * K_sp_δ +
        (C_boot * (min 1 r)⁻¹ ^ 2 * (C_max + K_mono)) * K_tm_δ
      MemParabolicHolder δ Ω (T₁ - r) (fun p ↦ u_lim (timeShift r p)) ∧
        parabolicHolderNorm δ Ω (T₁ - r) (fun p ↦ u_lim (timeShift r p)) ≤
          C_sh_r * D_data := by
    intro r hr B_r C_sh_r
    have hT₁r : 0 < T₁ - r := sub_pos.mpr hr.2
    have hBr_nn : 0 ≤ B_r := by positivity
    -- Uniform `C^{2+δ', 1+δ'/2}` bound on `u_seq m ∘ timeShift r`
    have hm_c21_le : ∀ m : ℕ,
        parabolicC21HolderNorm δ' Ω (T₁ - r) (fun p ↦ u_seq m (timeShift r p)) ≤ B_r := fun m ↦ by
      have hb1 := hboot hB₀_nn hr hf_ext_δ' (hu_seq_c21 m) (hu_seq_sol m) (hu_seq_sup m)
      have hb2 : B₀ + parabolicHolderNorm δ' Ω T₁ f_ext ≤ (C_max + K_mono) * D_data := by
        have : K_mono * M_f ≤ K_mono * D_data :=
          mul_le_mul_of_nonneg_left (by dsimp [D_data]; linarith) hKmono_nn
        dsimp [B₀]; linarith [hf_ext_δ'_le]
      calc parabolicC21HolderNorm δ' Ω (T₁ - r) (fun p ↦ u_seq m (timeShift r p))
          ≤ C_boot * (min 1 r)⁻¹ ^ 2 * (B₀ + parabolicHolderNorm δ' Ω T₁ f_ext) := hb1
        _ ≤ C_boot * (min 1 r)⁻¹ ^ 2 * ((C_max + K_mono) * D_data) :=
            mul_le_mul_of_nonneg_left hb2 (by positivity)
        _ = B_r := by dsimp [B_r]; ring
    -- Spatial and temporal Lipschitz bounds for `u_seq m ∘ timeShift r`, then pass `m → ∞`
    set L_sp : ℝ := C_lip * (B₀ + (n : ℝ) * B_r)
    have hLsp_nn : 0 ≤ L_sp := by positivity
    have hsp_lim : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ - r),
        |u_lim (timeShift r (ofCoords x t)) - u_lim (timeShift r (ofCoords y t))| ≤
          L_sp * ‖x - y‖ := by
      intro x hx y hy t ht
      have hxt : timeShift r (ofCoords x t) ∈ closure (parabolicCylinder Ω T₁) := by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
          space_ofCoords, time_ofCoords]
        exact ⟨hx, ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩⟩
      have hyt : timeShift r (ofCoords y t) ∈ closure (parabolicCylinder Ω T₁) := by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
          space_ofCoords, time_ofCoords]
        exact ⟨hy, ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩⟩
      have hm_sp : ∀ m : ℕ,
          |u_seq m (timeShift r (ofCoords x t)) - u_seq m (timeShift r (ofCoords y t))| ≤
            L_sp * ‖x - y‖ := fun m ↦ by
        have hsh_c21 : MemParabolicC21Holder δ' Ω (T₁ - r) (fun p ↦ u_seq m (timeShift r p)) :=
          (memParabolicInteriorC21Holder_iff.mp (hu_seq_c21 m).memParabolicInteriorC21Holder).2.2.2
            r hr
        have hcd1 : ContDiff ℝ 1 (fun z ↦ u_seq m (timeShift r (ofCoords z t))) :=
          ((memParabolicC21Holder_iff.mp hsh_c21).2.2.2.1 t ht).of_le (by norm_num)
        have hval_bd : ∀ z ∈ closure Ω, |u_seq m (timeShift r (ofCoords z t))| ≤ B₀ :=
          fun z hz ↦ hu_seq_sup m _ (by
            rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
              space_ofCoords, time_ofCoords]
            exact ⟨hz, ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩⟩)
        have hgrad_bd : ∀ z ∈ closure Ω,
            ‖gradient (fun w ↦ u_seq m (timeShift r (ofCoords w t))) z‖ ≤ (n : ℝ) * B_r :=
          fun z hz ↦ (gradient_norm_le_of_memParabolicC21Holder hsh_c21 z hz t ht).trans
            (mul_le_mul_of_nonneg_left (hm_c21_le m) (Nat.cast_nonneg n))
        exact hlip_dom hcd1 hB₀_nn (by positivity) hval_bd hgrad_bd x hx y hy
      exact le_of_tendsto
        (((hu_lim_tendsto _ hxt).sub (hu_lim_tendsto _ hyt)).abs)
        (Eventually.of_forall hm_sp)
    have htm_lim : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ - r), ∀ s ∈ Icc (0 : ℝ) (T₁ - r),
        |u_lim (timeShift r (ofCoords x t)) - u_lim (timeShift r (ofCoords x s))| ≤
          B_r * |t - s| := by
      intro x hx t ht s hs
      have hxt : timeShift r (ofCoords x t) ∈ closure (parabolicCylinder Ω T₁) := by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
          space_ofCoords, time_ofCoords]
        exact ⟨hx, ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩⟩
      have hxs : timeShift r (ofCoords x s) ∈ closure (parabolicCylinder Ω T₁) := by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
          space_ofCoords, time_ofCoords]
        exact ⟨hx, ⟨by linarith [hs.1, hr.1], by linarith [hs.2]⟩⟩
      have hm_tm : ∀ m : ℕ,
          |u_seq m (timeShift r (ofCoords x t)) - u_seq m (timeShift r (ofCoords x s))| ≤
            B_r * |t - s| := fun m ↦ by
        have hsh_c21 : MemParabolicC21Holder δ' Ω (T₁ - r) (fun p ↦ u_seq m (timeShift r p)) :=
          (memParabolicInteriorC21Holder_iff.mp (hu_seq_c21 m).memParabolicInteriorC21Holder).2.2.2
            r hr
        exact (time_lipschitz_of_memParabolicC21Holder hsh_c21 x hx t ht s hs).trans
          (mul_le_mul_of_nonneg_right (hm_c21_le m) (abs_nonneg _))
      exact le_of_tendsto
        (((hu_lim_tendsto _ hxt).sub (hu_lim_tendsto _ hxs)).abs)
        (Eventually.of_forall hm_tm)
    have hsup_lim : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) (T₁ - r),
        |u_lim (timeShift r (ofCoords x t))| ≤ B₀ := fun x hx t ht ↦
      hu_lim_sup _ (by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift,
          space_ofCoords, time_ofCoords]
        exact ⟨hx, ⟨by linarith [ht.1, hr.1], by linarith [ht.2]⟩⟩)
    obtain ⟨hmem_r, hnorm_r⟩ :=
      memParabolicHolder_of_lipschitz_slices (W := fun p ↦ u_lim (timeShift r p))
        hδ0 hδ1 hT₁r hΩ_R hB₀_nn hLsp_nn hBr_nn hsup_lim hsp_lim htm_lim
    refine ⟨hmem_r, hnorm_r.trans ?_⟩
    have hmax_mono : max 1 ((T₁ - r) ^ (1 - δ / 2)) ≤ K_tm_δ := by
      refine max_le (le_max_left 1 _) ((Real.rpow_le_rpow hT₁r.le (by linarith [hr.1])
        (by linarith)).trans (le_max_right 1 _))
    have htm_le : B_r * max 1 ((T₁ - r) ^ (1 - δ / 2)) ≤ B_r * K_tm_δ :=
      mul_le_mul_of_nonneg_left hmax_mono hBr_nn
    have h_eq : B₀ + (L_sp * K_sp_δ + B_r * K_tm_δ) = C_sh_r * D_data := by
      dsimp [B₀, L_sp, B_r, C_sh_r]; ring
    linarith
  -- Step 4: Cutoff upgrade solver at FULL exponent `δ` on `[0, T₁]`
  have hcutoff_upgrade : ∀ (r₁ r₂ : ℝ), 0 < r₁ → r₁ < r₂ → r₂ < T₁ → r₂ - r₁ ≤ 1 →
      ∃ W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
        MemParabolicC21Holder δ Ω T₁ W ∧
          IsClassicalParabolicNeumannSolution D T₁ b_ext c_ext
            (fun p ↦ timeCutoff r₁ r₂ p.time * f_ext p +
              deriv (timeCutoff r₁ r₂) p.time * u_lim p) (fun _ ↦ 0) W ∧
          (∀ p ∈ closure (parabolicCylinder Ω T₁), W p = timeCutoff r₁ r₂ p.time * u_lim p) ∧
          parabolicC21HolderNorm δ Ω T₁ W ≤
            C_par_δ * (((2 + K₁_δ * (r₂ - r₁)⁻¹) * M_f) +
              (K₁_δ * (r₂ - r₁)⁻¹ *
                parabolicHolderNorm δ Ω (T₁ - r₁) (fun p ↦ u_lim (timeShift r₁ p)) +
                (L₁ + K₂_δ) * (r₂ - r₁)⁻¹ ^ 2 * B₀)) := by
    intro r₁ r₂ hr₁_pos hr₁₂ hr₂_lt hd_le1
    set η : ℝ → ℝ := timeCutoff r₁ r₂
    obtain ⟨hd1, _, hlip1, hlip2⟩ := hcut_bds hr₁₂
    have hηf := parabolicHolderNorm_mul_timeCutoff_le hδ0 hδ1 hT₁ hL₁ hlip1
      (sub_pos.mpr hr₁₂) hf_ext_δ
    have hu_sh := (hu_lim_shift_holder r₁ ⟨hr₁_pos, hr₁₂.trans hr₂_lt⟩).1
    have hη'u := parabolicHolderNorm_deriv_timeCutoff_mul_le hδ0 hδ1 hr₁_pos hr₁₂ hr₂_lt
      hd_le1 hL₁ hL₂ hd1 hlip2 hB₀_nn hu_lim_cont hu_lim_sup hu_sh
    set g_cut : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ η p.time * f_ext p + deriv η p.time * u_lim p
    obtain ⟨hg_mem, hg_norm⟩ := memParabolicHolder_add hηf.1 hη'u.1
    obtain ⟨W, hW_c21, hW_sol, hW_est⟩ :=
      hsolve_δ g_cut (fun _ ↦ 0) hg_mem hzero_c2_δ hzero_compat
    -- Identify `W = η * u_lim` on `closure Q_{T₁}` via weak maximum principle on `W - η * u_seq m`
    have hW_id : ∀ p ∈ closure (parabolicCylinder Ω T₁), W p = η p.time * u_lim p := by
      intro p hp
      have hm_diff : ∀ m : ℕ, |W p - η p.time * u_seq m p| ≤
          C_max * (L₁ * (r₂ - r₁)⁻¹ * (C_max * ((m : ℝ) + 1)⁻¹)) := fun m ↦ by
        have hv_m := isClassicalParabolicNeumannSolution_mul_timeCutoff hr₁_pos hr₁₂ (hu_seq_sol m)
        have hsub_sol := hW_sol.sub hv_m
        have hbd := abs_le_of_isClassicalParabolicNeumannSolution hD hsub_sol hMb_nn hMc_nn
          (M₀ := 0) (M_f := L₁ * (r₂ - r₁)⁻¹ * (C_max * ((m : ℝ) + 1)⁻¹))
          le_rfl (by positivity) hb_bd hc_bd
          (fun _ _ ↦ by simp)
          (fun x hx t ht ↦ by
            have hxt : ofCoords x t ∈ closure (parabolicCylinder Ω T₁) := by
              rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
              exact ⟨subset_closure hx, ⟨ht.1.le, ht.2⟩⟩
            simp only [time_ofCoords]
            have h1 : g_cut (ofCoords x t) -
                (η t * f_ext (ofCoords x t) + deriv η t * u_seq m (ofCoords x t)) =
                deriv η t * (u_lim (ofCoords x t) - u_seq m (ofCoords x t)) := by
              simp only [g_cut, time_ofCoords]; ring
            rw [h1, abs_mul, abs_sub_comm]
            exact mul_le_mul (hd1 t) (hu_lim_err m _ hxt) (abs_nonneg _)
              (mul_nonneg (by linarith) (inv_nonneg.mpr (sub_pos.mpr hr₁₂).le)))
          p hp
        simpa only [C_max, zero_add] using hbd
      have ht_lhs : Tendsto (fun m : ℕ ↦ |W p - η p.time * u_seq m p|) atTop
          (𝓝 |W p - η p.time * u_lim p|) :=
        (tendsto_const_nhds.sub ((hu_lim_tendsto p hp).const_mul (η p.time))).abs
      have ht_rhs : Tendsto
          (fun m : ℕ ↦ C_max * (L₁ * (r₂ - r₁)⁻¹ * (C_max * ((m : ℝ) + 1)⁻¹))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
          simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa only [mul_zero] using
          Tendsto.const_mul C_max
            (Tendsto.const_mul (L₁ * (r₂ - r₁)⁻¹) (Tendsto.const_mul C_max h0))
      have hle0 := le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hm_diff)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
    -- Norm estimate for `W`
    have hW_norm : parabolicC21HolderNorm δ Ω T₁ W ≤
        C_par_δ * (((2 + K₁_δ * (r₂ - r₁)⁻¹) * M_f) +
          (K₁_δ * (r₂ - r₁)⁻¹ *
            parabolicHolderNorm δ Ω (T₁ - r₁) (fun p ↦ u_lim (timeShift r₁ p)) +
            (L₁ + K₂_δ) * (r₂ - r₁)⁻¹ ^ 2 * B₀)) := by
      have h0 : C_par_δ0 * (spatialC2HolderNorm δ Ω (fun _ ↦ 0) +
          parabolicHolderNorm δ Ω T₁ g_cut) ≤ C_par_δ * parabolicHolderNorm δ Ω T₁ g_cut := by
        rw [hzero_norm_δ, zero_add]
        exact mul_le_mul_of_nonneg_right (le_max_right 1 C_par_δ0)
          (by rw [parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg)
      have ht1 : parabolicHolderNorm δ Ω T₁ (fun p ↦ η p.time * f_ext p) ≤
          (2 + K₁_δ * (r₂ - r₁)⁻¹) * M_f := by
        have h1 : parabolicHolderNorm δ Ω T₁ (fun p ↦ η p.time * f_ext p) ≤
            (2 + K₁_δ * (r₂ - r₁)⁻¹) * parabolicHolderNorm δ Ω T₁ f_ext := by
          simpa only [K₁_δ, mul_assoc] using hηf.2
        exact h1.trans (mul_le_mul_of_nonneg_left hf_ext_norm
          (add_nonneg (by norm_num) (mul_nonneg hK1δ_nn (inv_nonneg.mpr (sub_pos.mpr hr₁₂).le))))
      exact hW_est.trans (h0.trans (mul_le_mul_of_nonneg_left
        (hg_norm.trans (add_le_add ht1 hη'u.2)) (le_max_of_le_left zero_le_one)))
    exact ⟨W, hW_c21, hW_sol, hW_id, hW_norm⟩
  -- Step 5: Glue a dyadic family `W_k` via a locally finite telescoping smooth partition of unity!
  let r_dyad : ℕ → ℝ := fun k ↦ T / (2 : ℝ) ^ (k + 3)
  let d_dyad : ℕ → ℝ := fun k ↦ min 1 (r_dyad k / 2)
  have hr_dyad_pos : ∀ k : ℕ, 0 < r_dyad k := fun k ↦ div_pos hT (by positivity)
  have hr_dyad_lt : ∀ k : ℕ, r_dyad k < T₁ := fun k ↦ by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := one_le_pow₀ (by norm_num)
    exact (div_le_self hT.le hge1).trans_lt (by dsimp [T₁]; linarith)
  have hW_dyad_ex : ∀ k : ℕ, ∃ W_k : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      MemParabolicC21Holder δ Ω T₁ W_k ∧
        IsClassicalParabolicNeumannSolution D T₁ b_ext c_ext
          (fun p ↦ timeCutoff (r_dyad k - d_dyad k) (r_dyad k) p.time * f_ext p +
            deriv (timeCutoff (r_dyad k - d_dyad k) (r_dyad k)) p.time * u_lim p)
          (fun _ ↦ 0) W_k ∧
        (∀ p ∈ closure (parabolicCylinder Ω T₁),
          W_k p = timeCutoff (r_dyad k - d_dyad k) (r_dyad k) p.time * u_lim p) := fun k ↦ by
    have hd_pos : 0 < d_dyad k := lt_min zero_lt_one (half_pos (hr_dyad_pos k))
    have hd_le_half : d_dyad k ≤ r_dyad k / 2 := min_le_right _ _
    have hr1_pos : 0 < r_dyad k - d_dyad k := by linarith [hr_dyad_pos k]
    have hr12 : r_dyad k - d_dyad k < r_dyad k := by linarith
    have hdiff_le1 : r_dyad k - (r_dyad k - d_dyad k) ≤ 1 := by
      rw [sub_sub_cancel]; exact min_le_left 1 _
    obtain ⟨W_k, hc21, hsol, hid, _⟩ :=
      hcutoff_upgrade _ _ hr1_pos hr12 (hr_dyad_lt k) hdiff_le1
    exact ⟨W_k, hc21, hsol, hid⟩
  choose W_dyad hW_dyad_c21 hW_dyad_sol hW_dyad_id using hW_dyad_ex
  -- Telescoping smooth temporal partition of unity `φ_part k` on `(0, ∞)`
  let ψ_part : ℕ → ℝ → ℝ := fun k ↦ timeCutoff (T / (2 : ℝ) ^ (k + 2)) (T / (2 : ℝ) ^ (k + 1))
  let φ_part : ℕ → ℝ → ℝ := fun k t ↦
    if k = 0 then ψ_part 0 t else ψ_part k t - ψ_part (k - 1) t
  have hψ_lt : ∀ k : ℕ, T / (2 : ℝ) ^ (k + 2) < T / (2 : ℝ) ^ (k + 1) := fun k ↦ by
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, ← div_div]
    exact half_lt_self (div_pos hT (by positivity))
  have hφ_smooth : ∀ k : ℕ, ContDiff ℝ ∞ (φ_part k) := fun k ↦ by
    rcases k with _ | m
    · simpa [φ_part, ψ_part] using contDiff_timeCutoff _ _
    · simpa [φ_part, ψ_part] using (contDiff_timeCutoff _ _).sub (contDiff_timeCutoff _ _)
  have hφ_zero_near0 : ∀ k : ℕ, ∀ t ≤ T / (2 : ℝ) ^ (k + 2), φ_part k t = 0 := by
    intro k t ht
    rcases k with _ | m
    · simp only [φ_part, ↓reduceIte, ψ_part]
      exact timeCutoff_of_le (hψ_lt 0) ht
    · simp only [φ_part, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ψ_part]
      have ht_prev : t ≤ T / (2 : ℝ) ^ (m + 2) :=
        ht.trans (le_of_lt (hψ_lt (m + 1)))
      rw [timeCutoff_of_le (hψ_lt (m + 1)) ht, timeCutoff_of_le (hψ_lt m) ht_prev, sub_self]
  have hφ_zero_large_k : ∀ {k : ℕ} {t : ℝ}, k ≠ 0 → T / (2 : ℝ) ^ k ≤ t → φ_part k t = 0 := by
    intro k t hk0 ht
    rcases k with _ | m
    · exact (hk0 rfl).elim
    · simp only [φ_part, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, ψ_part]
      have ht_curr : T / (2 : ℝ) ^ (m + 2) ≤ t := (hψ_lt m).le.trans ht
      rw [timeCutoff_of_ge (hψ_lt (m + 1)) ht_curr, timeCutoff_of_ge (hψ_lt m) ht, sub_self]
  have hφ_sum_range : ∀ (K : ℕ) (t : ℝ),
      ∑ k ∈ Finset.range (K + 1), φ_part k t = ψ_part K t := by
    intro K t
    induction K with
    | zero => simp [φ_part]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp [φ_part]
  -- Global solution candidate `u`
  let u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦
    if p.time ≤ 0 then u₀ p.space else ∑' k : ℕ, φ_part k p.time * W_dyad k p
  -- Local finiteness: for any `K ≥ 1` and `t ≥ T / 2 ^ K`, `u` equals the finite sum `< K`!
  have hu_eq_fin_sum : ∀ (K : ℕ) (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))),
      T / (2 : ℝ) ^ (K + 1) ≤ p.time →
      u p = ∑ k ∈ Finset.range (K + 1), φ_part k p.time * W_dyad k p := by
    intro K p hp_ge
    have hp_pos : 0 < p.time := lt_of_lt_of_le (div_pos hT (by positivity)) hp_ge
    simp only [u, not_le.mpr hp_pos, ↓reduceIte]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    have hk_ne : k ≠ 0 := by omega
    have hpow_le : T / (2 : ℝ) ^ k ≤ p.time :=
      (div_le_div_of_nonneg_left hT.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hk)).trans hp_ge
    rw [hφ_zero_large_k hk_ne hpow_le, zero_mul]
  -- Step 6: `u` agrees with `u_lim` on `closure Q_{T₁}`!
  have hu_eq_ulim : EqOn u u_lim (closure (parabolicCylinder Ω T₁)) := by
    intro p hp
    obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT₁).mp hp
    rcases eq_or_lt_of_le hpt.1 with ht0 | ht_pos
    · have hp_eq : p = ofCoords p.space 0 := by
        ext
        · simp
        · rw [time_ofCoords]; exact ht0.symm
      rw [hp_eq, hu_lim_ic p.space hpx]
      simp [u]
    · obtain ⟨K, hK_pow⟩ := pow_unbounded_of_one_lt (T / p.time) (by norm_num : (1 : ℝ) < 2)
      have h_ge : T / (2 : ℝ) ^ (K + 1) ≤ p.time := by
        have hK1 : T / p.time < (2 : ℝ) ^ (K + 1) :=
          hK_pow.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self K))
        exact le_of_lt ((div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ ht_pos).mp hK1))
      rw [hu_eq_fin_sum K p h_ge]
      have hterm_eq : ∀ k ∈ Finset.range (K + 1),
          φ_part k p.time * W_dyad k p = φ_part k p.time * u_lim p := by
        intro k _
        by_cases hle : p.time ≤ T / (2 : ℝ) ^ (k + 2)
        · rw [hφ_zero_near0 k p.time hle, zero_mul, zero_mul]
        · push Not at hle
          have hr_lt_pt : r_dyad k ≤ p.time := by
            have hhalf : r_dyad k < T / (2 : ℝ) ^ (k + 2) := by
              dsimp only [r_dyad]
              rw [show k + 3 = (k + 2) + 1 from rfl, pow_succ, ← div_div]
              exact half_lt_self (div_pos hT (by positivity))
            exact (hhalf.trans hle).le
          have hr12 : r_dyad k - d_dyad k < r_dyad k :=
            sub_lt_self _ (lt_min zero_lt_one (half_pos (hr_dyad_pos k)))
          rw [hW_dyad_id k p hp, timeCutoff_of_ge hr12 hr_lt_pt, one_mul]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, hφ_sum_range K p.time]
      have hψ1 : ψ_part K p.time = 1 := timeCutoff_of_ge (hψ_lt K) h_ge
      rw [hψ1, one_mul]
  -- Step 7: Interior `MemParabolicInteriorC21Holder δ Ω T u` AND quantitative estimate!
  have hu_shift_c21_and_est : ∀ τ ∈ Ioo (0 : ℝ) T,
      MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ∧
        parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ≤
          C_int τ * D_data := by
    intro τ hτ
    -- (a) Qualitative `MemParabolicC21Holder` via finite sum `U_K` on `(τ / 2, T₁)`
    obtain ⟨K, hK_pow⟩ := pow_unbounded_of_one_lt (T / (τ / 2)) (by norm_num : (1 : ℝ) < 2)
    have hpow_lt_half : T / (2 : ℝ) ^ (K + 1) < τ / 2 := by
      have hK1 : T / (τ / 2) < (2 : ℝ) ^ (K + 1) :=
        hK_pow.trans (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self K))
      exact (div_lt_iff₀' (by positivity)).mpr ((div_lt_iff₀ (half_pos hτ.1)).mp hK1)
    set U_K : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ ∑ k ∈ Finset.range (K + 1), φ_part k p.time * W_dyad k p
    have hUK_c21 : MemParabolicC21Holder δ Ω T₁ U_K :=
      memParabolicC21Holder_finset_sum_smooth_time hδ0 hδ1 hT₁ φ_part hφ_smooth
        (fun k ↦ ⟨T / (2 : ℝ) ^ (k + 2), div_pos hT (by positivity), hφ_zero_near0 k⟩)
        W_dyad hW_dyad_c21 (K + 1)
    have hu_sh_c21 : MemParabolicC21Holder δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) :=
      memParabolicC21Holder_congr_of_eq_on_slab_nhd (half_pos hτ.1) (half_lt_self hτ.1) hτ.2
        hUK_c21 fun p hp_gt _ ↦ hu_eq_fin_sum K p (hpow_lt_half.trans hp_gt).le
    -- (b) Quantitative norm bound via single-cutoff solution `W_τ` at `(τ - d_fn τ, τ)`!
    set d : ℝ := d_fn τ
    have hd_pos : 0 < d := lt_min zero_lt_one (half_pos hτ.1)
    have hd_le1 : d ≤ 1 := min_le_left 1 _
    have hd_le_half : d ≤ τ / 2 := min_le_right 1 _
    set r₁ : ℝ := τ - d
    have hr₁_ge_half : τ / 2 ≤ r₁ := by dsimp [r₁]; linarith
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (half_pos hτ.1) hr₁_ge_half
    have hr₁_lt : r₁ < τ := sub_lt_self τ hd_pos
    have hτ_sub_r₁ : τ - r₁ = d := by dsimp [r₁]; ring
    obtain ⟨W_τ, hWτ_c21, _, hWτ_id, hWτ_norm⟩ :=
      hcutoff_upgrade r₁ τ hr₁_pos hr₁_lt (hτ.2.trans_le hTT₁) (by rw [hτ_sub_r₁]; exact hd_le1)
    have hWτ_sh_long : MemParabolicC21Holder δ Ω (T₁ - τ) (fun p ↦ W_τ (timeShift τ p)) :=
      (memParabolicInteriorC21Holder_iff.mp hWτ_c21.memParabolicInteriorC21Holder).2.2.2 τ
        ⟨hτ.1, hτ.2.trans_le hTT₁⟩
    obtain ⟨hWτ_sh_c21, hWτ_restrict_le⟩ :=
      parabolicC21HolderNorm_restrict_horizon_le (sub_pos.mpr hτ.2) (by dsimp [T₁]; linarith)
        hWτ_sh_long
    have hu_Wτ_eqOn : EqOn (fun p ↦ u (timeShift τ p)) (fun p ↦ W_τ (timeShift τ p))
        (closure (parabolicCylinder Ω (T - τ))) := by
      intro p hp
      obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff (sub_pos.mpr hτ.2)).mp hp
      have hsh_mem : timeShift τ p ∈ closure (parabolicCylinder Ω T₁) := by
        rw [mem_closure_parabolicCylinder_iff hT₁, space_timeShift, time_timeShift]
        exact ⟨hpx, ⟨by linarith [hpt.1, hτ.1], by dsimp [T₁]; linarith [hpt.2]⟩⟩
      dsimp only
      rw [hu_eq_ulim hsh_mem, hWτ_id _ hsh_mem, time_timeShift,
        timeCutoff_of_ge hr₁_lt (by linarith [hpt.1]), one_mul]
    have hnorm_u_le_Wτ : parabolicC21HolderNorm δ Ω (T - τ) (fun p ↦ u (timeShift τ p)) ≤
        parabolicC21HolderNorm δ Ω T₁ W_τ := by
      rw [parabolicC21HolderNorm_congr_of_eqOn hD.isOpen hu_sh_c21 hWτ_sh_c21 hu_Wτ_eqOn]
      exact hWτ_restrict_le.trans
        (parabolicC21HolderNorm_timeShift_le hWτ_c21 ⟨hτ.1, hτ.2.trans_le hTT₁⟩)
    -- Bound `parabolicHolderNorm δ Ω (T₁ - r₁) (u_lim ∘ timeShift r₁)` by `C_sh_coeff τ * D_data`
    have hmin_r₁_ge : d ≤ min 1 r₁ := le_min hd_le1 (hd_le_half.trans hr₁_ge_half)
    have hinv_r₁_le : (min 1 r₁)⁻¹ ^ 2 ≤ d⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hd_pos hmin_r₁_ge) 2
    have hB_r₁_le : C_boot * (min 1 r₁)⁻¹ ^ 2 * (C_max + K_mono) ≤ B_boot_coeff τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_r₁_le hCboot_nn) (by positivity)
    have hsh_r₁_est : parabolicHolderNorm δ Ω (T₁ - r₁) (fun p ↦ u_lim (timeShift r₁ p)) ≤
        C_sh_coeff τ * D_data := by
      refine (hu_lim_shift_holder r₁ ⟨hr₁_pos, hr₁_lt.trans (hτ.2.trans_le hTT₁)⟩).2.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hDdata_nn
      dsimp only [C_sh_coeff]
      have h1 : C_lip * (C_max + (n : ℝ) * (C_boot * (min 1 r₁)⁻¹ ^ 2 * (C_max + K_mono))) *
            K_sp_δ ≤ C_lip * (C_max + (n : ℝ) * B_boot_coeff τ) * K_sp_δ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add_right (mul_le_mul_of_nonneg_left hB_r₁_le (Nat.cast_nonneg n)) C_max)
            hClip_nn) hKspδ_nn
      have h2 : (C_boot * (min 1 r₁)⁻¹ ^ 2 * (C_max + K_mono)) * K_tm_δ ≤
          B_boot_coeff τ * K_tm_δ :=
        mul_le_mul_of_nonneg_right hB_r₁_le hKtmδ_nn
      linarith
    have hWτ_le_Cint : parabolicC21HolderNorm δ Ω T₁ W_τ ≤ C_int τ * D_data := by
      rw [hτ_sub_r₁] at hWτ_norm
      have hMf_le_D : M_f ≤ D_data := by dsimp [D_data]; linarith
      have hrhs_le : ((2 + K₁_δ * d⁻¹) * M_f) +
          (K₁_δ * d⁻¹ * parabolicHolderNorm δ Ω (T₁ - r₁) (fun p ↦ u_lim (timeShift r₁ p)) +
            (L₁ + K₂_δ) * d⁻¹ ^ 2 * B₀) ≤ C_rhs_coeff τ * D_data := by
        have ht1 : (2 + K₁_δ * d⁻¹) * M_f ≤ (2 + K₁_δ * d⁻¹) * D_data :=
          mul_le_mul_of_nonneg_left hMf_le_D (by positivity)
        have ht2 : K₁_δ * d⁻¹ *
            parabolicHolderNorm δ Ω (T₁ - r₁) (fun p ↦ u_lim (timeShift r₁ p)) ≤
            K₁_δ * d⁻¹ * (C_sh_coeff τ * D_data) :=
          mul_le_mul_of_nonneg_left hsh_r₁_est (by positivity)
        have h_eq : (2 + K₁_δ * d⁻¹) * D_data +
            (K₁_δ * d⁻¹ * (C_sh_coeff τ * D_data) + (L₁ + K₂_δ) * d⁻¹ ^ 2 * B₀) =
            C_rhs_coeff τ * D_data := by
          dsimp [C_rhs_coeff, B₀, d]; ring
        linarith
      calc parabolicC21HolderNorm δ Ω T₁ W_τ
          ≤ C_par_δ * (C_rhs_coeff τ * D_data) :=
            hWτ_norm.trans (mul_le_mul_of_nonneg_left hrhs_le (le_max_of_le_left zero_le_one))
        _ = (C_par_δ * C_rhs_coeff τ) * D_data := by ring
        _ ≤ C_int τ * D_data := mul_le_mul_of_nonneg_right (le_max_right 0 _) hDdata_nn
    exact ⟨hu_sh_c21, hnorm_u_le_Wτ.trans hWτ_le_Cint⟩
  -- Step 8: Verify `IsClassicalParabolicNeumannSolution D T b c f u₀ u`!
  have hu_int : MemParabolicInteriorC21Holder δ Ω T u :=
    memParabolicInteriorC21Holder_iff.mpr ⟨hδ0, hδ1, hT, fun τ hτ ↦ (hu_shift_c21_and_est τ hτ).1⟩
  have hu_sol : IsClassicalParabolicNeumannSolution D T b c f u₀ u := by
    have hsub_QT : closure (parabolicCylinder Ω T) ⊆ closure (parabolicCylinder Ω T₁) :=
      fun p hp ↦ by
        obtain ⟨hpx, hpt⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
        exact (mem_closure_parabolicCylinder_iff hT₁).mpr ⟨hpx, ⟨hpt.1, hpt.2.trans hTT₁⟩⟩
    have hu_cont_T : ContinuousOn u (closure (parabolicCylinder Ω T)) :=
      (hu_lim_cont.mono hsub_QT).congr fun p hp ↦ hu_eq_ulim (hsub_QT hp)
    rw [isClassicalParabolicNeumannSolution_iff]
    refine ⟨hT, hu_cont_T, fun t ht ↦ ?_, fun x hx t ht ↦ ?_, fun x hx t ht ↦ ?_,
      fun x hx t ht ↦ ?_, fun x _ ↦ by simp [u]⟩
    · -- Spatial `C^2` on `ℝ^n` at `t ∈ (0, T]`: shift from `τ = t / 2 ∈ (0, T)`!
      have hτ_mem : t / 2 ∈ Ioo (0 : ℝ) T := ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
      have hc2_sh := (memParabolicC21Holder_iff.mp (hu_shift_c21_and_est (t / 2) hτ_mem).1).2.2.2.1
        (t / 2) ⟨(half_pos ht.1).le, by linarith [ht.2]⟩
      have hfun : (fun x ↦ u (ofCoords x t)) =
          fun x ↦ u (timeShift (t / 2) (ofCoords x (t / 2))) := by
        funext x; rw [timeShift_ofCoords, add_halves]
      rwa [hfun]
    · -- Time differentiability at `(x, t) ∈ Ω × (0, T]`: compare with `W_{t / 2}` on `(t / 2, T₁)`!
      set τ₀ : ℝ := t / 2
      set d₀ : ℝ := min 1 (τ₀ / 2)
      have hd₀_pos : 0 < d₀ := lt_min zero_lt_one (half_pos (half_pos ht.1))
      have hr₁_pos : 0 < τ₀ - d₀ := by
        have : d₀ ≤ τ₀ / 2 := min_le_right 1 _
        linarith [half_pos ht.1]
      have hr₁_lt : τ₀ - d₀ < τ₀ := sub_lt_self τ₀ hd₀_pos
      obtain ⟨W_t, _, hWt_sol, hWt_id, _⟩ :=
        hcutoff_upgrade (τ₀ - d₀) τ₀ hr₁_pos hr₁_lt (by dsimp [τ₀, T₁]; linarith [ht.2])
          (by rw [sub_sub_cancel]; exact min_le_left 1 _)
      have hdiff_W := (isClassicalParabolicNeumannSolution_iff.mp hWt_sol).2.2.2.1 x hx t
        ⟨ht.1, ht.2.trans hTT₁⟩
      have hev : (fun s ↦ u (ofCoords x s)) =ᶠ[𝓝 t] fun s ↦ W_t (ofCoords x s) := by
        have hnhd : Ioo τ₀ T₁ ∈ 𝓝 t :=
          Ioo_mem_nhds (by dsimp [τ₀]; linarith [ht.1]) (by dsimp [T₁]; linarith [ht.2])
        filter_upwards [hnhd] with s hs
        have hxs : ofCoords x s ∈ closure (parabolicCylinder Ω T₁) := by
          rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
          exact ⟨subset_closure hx, ⟨by dsimp [τ₀] at hs; linarith [ht.1, hs.1], hs.2.le⟩⟩
        rw [hu_eq_ulim hxs, hWt_id _ hxs, time_ofCoords, timeCutoff_of_ge hr₁_lt hs.1.le, one_mul]
      exact hdiff_W.congr_of_eventuallyEq hev
    · -- Classical PDE at `(x, t) ∈ Ω × (0, T]`: transfer from `W_{t / 2}`!
      set τ₀ : ℝ := t / 2
      set d₀ : ℝ := min 1 (τ₀ / 2)
      have hd₀_pos : 0 < d₀ := lt_min zero_lt_one (half_pos (half_pos ht.1))
      have hr₁_pos : 0 < τ₀ - d₀ := by
        have : d₀ ≤ τ₀ / 2 := min_le_right 1 _
        linarith [half_pos ht.1]
      have hr₁_lt : τ₀ - d₀ < τ₀ := sub_lt_self τ₀ hd₀_pos
      obtain ⟨W_t, _, hWt_sol, hWt_id, _⟩ :=
        hcutoff_upgrade (τ₀ - d₀) τ₀ hr₁_pos hr₁_lt (by dsimp [τ₀, T₁]; linarith [ht.2])
          (by rw [sub_sub_cancel]; exact min_le_left 1 _)
      -- `u` and `W_t` agree on the open set `Ω × (τ₀, T₁)` around `(x, t)`!
      have hev_sp : (fun y ↦ u (ofCoords y t)) =ᶠ[𝓝 x] fun y ↦ W_t (ofCoords y t) := by
        filter_upwards [hD.isOpen.mem_nhds hx] with y hy
        have hyt : ofCoords y t ∈ closure (parabolicCylinder Ω T₁) := by
          rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
          exact ⟨subset_closure hy, ⟨ht.1.le, ht.2.trans hTT₁⟩⟩
        rw [hu_eq_ulim hyt, hWt_id _ hyt, time_ofCoords,
          timeCutoff_of_ge hr₁_lt (by dsimp [τ₀]; linarith [ht.1]), one_mul]
      have hev_tm : (fun s ↦ u (ofCoords x s)) =ᶠ[𝓝 t] fun s ↦ W_t (ofCoords x s) := by
        have hnhd : Ioo τ₀ T₁ ∈ 𝓝 t :=
          Ioo_mem_nhds (by dsimp [τ₀]; linarith [ht.1]) (by dsimp [T₁]; linarith [ht.2])
        filter_upwards [hnhd] with s hs
        have hxs : ofCoords x s ∈ closure (parabolicCylinder Ω T₁) := by
          rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
          exact ⟨subset_closure hx, ⟨by dsimp [τ₀] at hs; linarith [ht.1, hs.1], hs.2.le⟩⟩
        rw [hu_eq_ulim hxs, hWt_id _ hxs, time_ofCoords, timeCutoff_of_ge hr₁_lt hs.1.le, one_mul]
      have hdt_eq : parabolicTimeDeriv u (ofCoords x t) =
          parabolicTimeDeriv W_t (ofCoords x t) := by
        simp only [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
        exact hev_tm.deriv_eq
      have hgrad_eq : parabolicSpatialGrad u (ofCoords x t) =
          parabolicSpatialGrad W_t (ofCoords x t) := by
        ext i
        simp only [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords,
          gradient_apply_eq_fderiv, hev_sp.fderiv_eq]
      have hlap_eq : Δ (fun y ↦ u (ofCoords y t)) x = Δ (fun y ↦ W_t (ofCoords y t)) x :=
        (InnerProductSpace.laplacian_congr_nhds hev_sp).eq_of_nhds
      have hval_eq : u (ofCoords x t) = W_t (ofCoords x t) := hev_sp.eq_of_nhds
      have hclamp_xt : timeClamp T (ofCoords x t) = ofCoords x t :=
        timeClamp_of_mem_Icc (by rw [time_ofCoords]; exact ⟨ht.1.le, ht.2⟩)
      have hpde_W := (isClassicalParabolicNeumannSolution_iff.mp hWt_sol).2.2.2.2.1 x hx t
        ⟨ht.1, ht.2.trans hTT₁⟩
      have hη1 : timeCutoff (τ₀ - d₀) τ₀ t = 1 :=
        timeCutoff_of_ge hr₁_lt (by dsimp [τ₀]; linarith [ht.1])
      have hη'0 : deriv (timeCutoff (τ₀ - d₀) τ₀) t = 0 :=
        deriv_timeCutoff_of_gt hr₁_lt (by dsimp [τ₀]; linarith [ht.1])
      rw [parabolicNeumannOp_apply, space_ofCoords, time_ofCoords] at hpde_W ⊢
      rw [hdt_eq, hlap_eq, hgrad_eq, hval_eq]
      simpa only [b_ext, c_ext, f_ext, hclamp_xt, time_ofCoords, hη1, hη'0, one_mul, zero_mul,
        add_zero] using hpde_W
    · -- Homogeneous Neumann BC at `(x, t) ∈ ∂Ω × (0, T]`: density of `Ω` + `ContDiff ℝ 2`!
      set τ₀ : ℝ := t / 2
      set d₀ : ℝ := min 1 (τ₀ / 2)
      have hd₀_pos : 0 < d₀ := lt_min zero_lt_one (half_pos (half_pos ht.1))
      have hr₁_pos : 0 < τ₀ - d₀ := by
        have : d₀ ≤ τ₀ / 2 := min_le_right 1 _
        linarith [half_pos ht.1]
      have hr₁_lt : τ₀ - d₀ < τ₀ := sub_lt_self τ₀ hd₀_pos
      obtain ⟨W_t, hWt_c21, hWt_sol, hWt_id, _⟩ :=
        hcutoff_upgrade (τ₀ - d₀) τ₀ hr₁_pos hr₁_lt (by dsimp [τ₀, T₁]; linarith [ht.2])
          (by rw [sub_sub_cancel]; exact min_le_left 1 _)
      have hτ₀_mem : τ₀ ∈ Ioo (0 : ℝ) T :=
        ⟨half_pos ht.1, (half_lt_self ht.1).trans_le ht.2⟩
      have hu_c2_t : ContDiff ℝ ((1 : ℕ) + 1) (fun y ↦ u (ofCoords y t)) := by
        have hc2_sh := (memParabolicC21Holder_iff.mp (hu_shift_c21_and_est τ₀ hτ₀_mem).1).2.2.2.1
          τ₀ ⟨(half_pos ht.1).le, by dsimp [τ₀]; linarith [ht.2]⟩
        have hfun : (fun y ↦ u (ofCoords y t)) =
            fun y ↦ u (timeShift τ₀ (ofCoords y τ₀)) := by
          funext y; rw [timeShift_ofCoords]; dsimp [τ₀]; rw [add_halves]
        rw [hfun, show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
        exact hc2_sh
      have hWt_c2_t : ContDiff ℝ ((1 : ℕ) + 1) (fun y ↦ W_t (ofCoords y t)) := by
        rw [show ((1 : ℕ) + 1 : WithTop ℕ∞) = 2 by norm_num]
        exact (memParabolicC21Holder_iff.mp hWt_c21).2.2.2.1 t ⟨ht.1.le, ht.2.trans hTT₁⟩
      have hgrad_eqOn_Ω : EqOn (gradient (fun y ↦ u (ofCoords y t)))
          (gradient (fun y ↦ W_t (ofCoords y t))) Ω := by
        intro z hz
        have hev_z : (fun y ↦ u (ofCoords y t)) =ᶠ[𝓝 z] fun y ↦ W_t (ofCoords y t) := by
          filter_upwards [hD.isOpen.mem_nhds hz] with y hy
          have hyt : ofCoords y t ∈ closure (parabolicCylinder Ω T₁) := by
            rw [mem_closure_parabolicCylinder_iff hT₁, space_ofCoords, time_ofCoords]
            exact ⟨subset_closure hy, ⟨ht.1.le, ht.2.trans hTT₁⟩⟩
          rw [hu_eq_ulim hyt, hWt_id _ hyt, time_ofCoords,
            timeCutoff_of_ge hr₁_lt (by dsimp [τ₀]; linarith [ht.1]), one_mul]
        ext i
        simp only [gradient_apply_eq_fderiv, hev_z.fderiv_eq]
      have hgrad_eqOn_cl : EqOn (gradient (fun y ↦ u (ofCoords y t)))
          (gradient (fun y ↦ W_t (ofCoords y t))) (closure Ω) :=
        hgrad_eqOn_Ω.closure (contDiff_gradient hu_c2_t).continuous
          (contDiff_gradient hWt_c2_t).continuous
      have hx_cl : x ∈ closure Ω := by
        have hx_fr : x ∈ frontier Ω := by rwa [← hD.boundarySet_eq]
        exact hx_fr.1
      rw [hgrad_eqOn_cl hx_cl]
      exact (isClassicalParabolicNeumannSolution_iff.mp hWt_sol).2.2.2.2.2.1 x hx t
        ⟨ht.1, ht.2.trans hTT₁⟩
  exact ⟨u, hu_int, hu_sol, fun τ hτ ↦ (hu_shift_c21_and_est τ hτ).2⟩

end InteriorSmoothingProof

end TauCeti.PDE

end
