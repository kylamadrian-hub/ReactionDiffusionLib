module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSpaces

import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
import PaperLib.Analysis.ParabolicEllipticSchauder.HolderMollifier
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannApprox
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.TietzeExtension

/-!
# Neumann-Compatible $C^{2,\delta'}$ Approximation of Continuous Initial Data

This module upgrades `TauCeti.PDE.neumann_compatible_holder_approximation_proof` from nonnegative
$\theta$-Hölder data to arbitrary signed continuous initial data $u_0 \in C^0(\overline{\Omega})$
on any smooth $C^{2,\theta}$ Neumann domain ($0 < \delta' < \theta < 1$):

1. **Bounded Tietze extension** (`exists_bounded_continuous_extension`): extends
   $u_0 \in C^0(\overline{\Omega})$ to a continuous function $U : \mathbb{R}^n \to \mathbb{R}$
   with $|U(y)| \le \|u_0\|_{C^0(\overline{\Omega})}$ everywhere by clamping a Tietze extension.
2. **Smooth mollification** (`exists_smooth_uniform_approx_of_continuousOn`): convolves $U$ against
   normalized compactly supported smooth bumps, yielding $v_m \in C^\infty(\mathbb{R}^n)$ with
   $|v_m(x)| \le \|u_0\|_{C^0(\overline{\Omega})}$ converging uniformly to $u_0$ on
   $\overline{\Omega}$.
3. **Neumann-compatible diagonal selection**
   (`exists_neumann_compatible_c2Holder_approx_of_continuousOn`): shifts $v_m$ upward by
   $M_0 = \|u_0\|_{C^0(\overline{\Omega})}$ to become nonnegative, applies
   `neumann_compatible_holder_approximation_proof` at exponent $\delta' < \theta$, shifts back down
   by $M_0$, and selects a diagonal index with uniform error $< (m + 1)^{-1}$ while preserving
   $|u_{0,m}(x)| \le \|u_0\|_{C^0(\overline{\Omega})}$ on $\overline{\Omega}$.

## Main declarations

* `TauCeti.PDE.spatialC0ENorm_lt_top_of_continuousOn`,
  `TauCeti.PDE.spatialC0Norm_nonneg`: finiteness and nonnegativity of `spatialC0Norm` on bounded
  domains.
* `TauCeti.PDE.exists_neumann_compatible_c2Holder_approx_of_continuousOn`: uniform approximation of
  any $u_0 \in C^0(\overline{\Omega})$ by Neumann-compatible
  $u_{0,m} \in C^{2,\delta'}(\overline{\Omega})$ bounded in magnitude by
  $\|u_0\|_{C^0(\overline{\Omega})}$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology ContinuousLinearMap
open scoped Convolution ContDiff ENNReal Gradient InnerProductSpace

namespace TauCeti.PDE

section InitialDataApproximation

private abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- On any bounded set $\Omega \subseteq \mathbb{R}^n$, every $u_0$ continuous on
$\overline{\Omega}$ has finite extended supremum norm `spatialC0ENorm Ω u₀ < ⊤`. -/
theorem spatialC0ENorm_lt_top_of_continuousOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : Bornology.IsBounded Ω) {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₀ : ContinuousOn u₀ (closure Ω)) :
    spatialC0ENorm Ω u₀ < ⊤ := by
  obtain ⟨B, hB⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn hu₀
  rw [spatialC0ENorm_apply]
  refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
    (ENNReal.ofReal_lt_top (r := B))
  simpa [Real.norm_eq_abs] using hB x hx

/-- The real supremum norm `spatialC0Norm Ω u₀` is always nonnegative. -/
theorem spatialC0Norm_nonneg {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (u₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ spatialC0Norm Ω u₀ := by
  rw [spatialC0Norm_apply]
  exact ENNReal.toReal_nonneg

private lemma exists_bounded_continuous_extension {n : ℕ} {Ω : Set (Amb n)}
    (hΩ : Bornology.IsBounded Ω) {u₀ : Amb n → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    ∃ U : Amb n → ℝ, Continuous U ∧
      (∀ x ∈ closure Ω, U x = u₀ x) ∧
      ∀ y : Amb n, |U y| ≤ spatialC0Norm Ω u₀ := by
  set M₀ := spatialC0Norm Ω u₀
  have hM₀_nn : 0 ≤ M₀ := spatialC0Norm_nonneg Ω u₀
  have hlt_top := spatialC0ENorm_lt_top_of_continuousOn hΩ hu₀
  have hu₀_bd : ∀ x ∈ closure Ω, |u₀ x| ≤ M₀ := fun x hx ↦
    abs_le_spatialC0Norm_of_lt_top hlt_top hx
  let f_sub : C(closure Ω, ℝ) := ⟨(closure Ω).domRestrict u₀, hu₀.domRestrict⟩
  obtain ⟨g_ext, hg_ext⟩ := ContinuousMap.exists_restrict_eq isClosed_closure f_sub
  let U : Amb n → ℝ := fun y ↦ max (-M₀) (min M₀ (g_ext y))
  have hU_cont : Continuous U :=
    continuous_const.max (continuous_const.min g_ext.continuous)
  refine ⟨U, hU_cont, fun x hx ↦ ?_, fun y ↦ ?_⟩
  · have hg_x : g_ext x = u₀ x := by
      have h1 := congrArg (fun φ : C(closure Ω, ℝ) ↦ φ ⟨x, hx⟩) hg_ext
      exact h1
    have hbd := abs_le.mp (hu₀_bd x hx)
    dsimp only [U]
    rw [hg_x, min_eq_right hbd.2, max_eq_right hbd.1]
  · dsimp only [U]
    refine abs_le.mpr ⟨le_max_left _ _, ?_⟩
    exact max_le (by linarith) (min_le_left _ _)

private lemma exists_smooth_uniform_approx_of_continuousOn {n : ℕ} {Ω : Set (Amb n)}
    (hΩ : Bornology.IsBounded Ω) {u₀ : Amb n → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω)) :
    ∃ v_seq : ℕ → Amb n → ℝ,
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (v_seq m)) ∧
      (∀ m : ℕ, ∀ x : Amb n, |v_seq m x| ≤ spatialC0Norm Ω u₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ x ∈ closure Ω, |v_seq m x - u₀ x| < ε := by
  set M₀ := spatialC0Norm Ω u₀
  have hM₀_nn : 0 ≤ M₀ := spatialC0Norm_nonneg Ω u₀
  obtain ⟨U, hU_cont, hU_eq, hU_bd⟩ := exists_bounded_continuous_extension hΩ hu₀
  obtain ⟨R, _, hR_bd⟩ := hΩ.closure.exists_pos_norm_le
  let b_seq : ℕ → ContDiffBump (0 : Amb n) := fun m ↦
    { rIn := 1 / (2 * ((m : ℝ) + 1))
      rOut := 1 / ((m : ℝ) + 1)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hm : 0 < (m : ℝ) + 1 := by positivity
        exact div_lt_div_of_pos_left one_pos hm (by linarith) }
  let η_seq : ℕ → Amb n → ℝ := fun m ↦ (b_seq m).normed volume
  let v_seq : ℕ → Amb n → ℝ := fun m ↦ (η_seq m) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] U
  have hη_cont : ∀ m : ℕ, Continuous (η_seq m) := fun m ↦
    ((b_seq m).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hv_smooth : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (v_seq m) := fun m ↦
    (b_seq m).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (b_seq m).contDiff_normed hU_cont.locallyIntegrable
  have hη_int : ∀ m : ℕ, Integrable (η_seq m) := fun m ↦
    (hη_cont m).integrable_of_hasCompactSupport (b_seq m).hasCompactSupport_normed
  have hv_int_prod : ∀ m : ℕ, ∀ x : Amb n,
      Integrable (fun y : Amb n ↦ η_seq m y * U (x - y)) := fun m x ↦ by
    have hsub_c : Continuous (fun y : Amb n ↦ x - y) := continuous_const.sub continuous_id
    exact ((hη_cont m).mul (hU_cont.comp hsub_c))
      |>.integrable_of_hasCompactSupport ((b_seq m).hasCompactSupport_normed.mul_right)
  have hv_def : ∀ m : ℕ, ∀ x : Amb n, v_seq m x = ∫ y : Amb n, η_seq m y * U (x - y) :=
    fun m x ↦ by
      dsimp only [v_seq]
      rw [MeasureTheory.convolution_def]
      simp [ContinuousLinearMap.lsmul_apply]
  have hv_bd : ∀ m : ℕ, ∀ x : Amb n, |v_seq m x| ≤ M₀ := fun m x ↦ by
    rw [hv_def m x, ← Real.norm_eq_abs]
    calc ‖∫ y : Amb n, η_seq m y * U (x - y)‖
        ≤ ∫ y : Amb n, ‖η_seq m y * U (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : Amb n, η_seq m y * M₀ := by
          refine integral_mono ((hv_int_prod m x).norm) ((hη_int m).mul_const M₀) fun y ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b_seq m).nonneg_normed y)]
          exact mul_le_mul_of_nonneg_left (hU_bd (x - y)) ((b_seq m).nonneg_normed y)
      _ = (∫ y : Amb n, η_seq m y) * M₀ := integral_mul_const M₀ _
      _ = M₀ := by rw [(b_seq m).integral_normed, one_mul]
  refine ⟨v_seq, hv_smooth, hv_bd, fun ε hε ↦ ?_⟩
  -- Uniform continuity of `U` on `closedBall 0 (R + 2)`
  set K_big := closedBall (0 : Amb n) (R + 2)
  have hK_big_cpt : IsCompact K_big := isCompact_closedBall 0 (R + 2)
  have huc : UniformContinuousOn U K_big :=
    hK_big_cpt.uniformContinuousOn_of_continuous hU_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ_uc, hδ_uc_pos, hδ_uc⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((min δ_uc 1)⁻¹)
  refine ⟨N, fun m hm x hx ↦ ?_⟩
  have hm_pos : 0 < (m : ℝ) + 1 := by positivity
  have hrOut_lt : (b_seq m).rOut < min δ_uc 1 := by
    have hmin_pos : 0 < min δ_uc 1 := lt_min hδ_uc_pos zero_lt_one
    have hm_gt : (min δ_uc 1)⁻¹ < (m : ℝ) + 1 :=
      hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hm)
    dsimp [b_seq]
    rw [one_div]
    exact inv_lt_of_inv_lt₀ hmin_pos hm_gt
  have hrOut_lt_δ : (b_seq m).rOut < δ_uc := hrOut_lt.trans_le (min_le_left _ _)
  have hrOut_lt_1 : (b_seq m).rOut < 1 := hrOut_lt.trans_le (min_le_right _ _)
  have hx_K : x ∈ K_big := by
    rw [mem_closedBall, dist_zero_right]
    linarith [hR_bd x hx]
  have hdiff_eq : v_seq m x - u₀ x = ∫ y : Amb n, η_seq m y * (U (x - y) - U x) := by
    have hUx : u₀ x = ∫ y : Amb n, η_seq m y * U x := by
      rw [← hU_eq x hx, integral_mul_const, (b_seq m).integral_normed, one_mul]
    rw [hv_def m x, hUx, ← integral_sub (hv_int_prod m x) ((hη_int m).mul_const (U x))]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    ring
  rw [hdiff_eq]
  have hp_int : Integrable (fun y : Amb n ↦ η_seq m y * (U (x - y) - U x)) := by
    have heq : (fun y : Amb n ↦ η_seq m y * (U (x - y) - U x)) =
        fun y ↦ η_seq m y * U (x - y) - η_seq m y * U x := funext fun _ ↦ by ring
    rw [heq]
    exact (hv_int_prod m x).sub ((hη_int m).mul_const (U x))
  have hpt_le : ∀ y : Amb n, ‖η_seq m y * (U (x - y) - U x)‖ ≤ η_seq m y * (ε / 2) := fun y ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((b_seq m).nonneg_normed y)]
    by_cases hy_supp : y ∈ tsupport (η_seq m)
    · have hy_ball : y ∈ closedBall (0 : Amb n) (b_seq m).rOut := by
        dsimp only [η_seq] at hy_supp
        rwa [(b_seq m).tsupport_normed_eq (μ := (volume : Measure (Amb n)))] at hy_supp
      rw [mem_closedBall, dist_zero_right] at hy_ball
      have hxy_K : x - y ∈ K_big := by
        rw [mem_closedBall, dist_zero_right]
        have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        linarith [hR_bd x hx, hy_ball, hrOut_lt_1]
      have hdist : dist (x - y) x < δ_uc := by
        rw [dist_eq_norm, show (x - y) - x = -y by abel, norm_neg]
        exact hy_ball.trans_lt hrOut_lt_δ
      have hclose := hδ_uc (x - y) hxy_K x hx_K hdist
      rw [Real.dist_eq] at hclose
      exact mul_le_mul_of_nonneg_left hclose.le ((b_seq m).nonneg_normed y)
    · have hy0 : η_seq m y = 0 := image_eq_zero_of_notMem_tsupport hy_supp
      change η_seq m y * |U (x - y) - U x| ≤ η_seq m y * (ε / 2)
      rw [hy0, zero_mul, zero_mul]
  rw [← Real.norm_eq_abs]
  calc ‖∫ y : Amb n, η_seq m y * (U (x - y) - U x)‖
      ≤ ∫ y : Amb n, ‖η_seq m y * (U (x - y) - U x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y : Amb n, η_seq m y * (ε / 2) :=
        integral_mono hp_int.norm ((hη_int m).mul_const (ε / 2)) hpt_le
    _ = (∫ y : Amb n, η_seq m y) * (ε / 2) := integral_mul_const (ε / 2) _
    _ = ε / 2 := by rw [(b_seq m).integral_normed, one_mul]
    _ < ε := half_lt_self hε

/-- **Neumann-compatible $C^{2,\delta'}$ approximation of arbitrary continuous initial data**:
on any smooth $C^{2,\theta}$ Neumann domain $D$ with $0 < \delta' < \theta$, every continuous
initial datum $u_0 \in C^0(\overline{\Omega})$ admits a sequence
$u_{0,m} \in C^{2,\delta'}(\overline{\Omega})$ satisfying homogeneous Neumann boundary conditions
$\langle \nabla u_{0,m}, \nu \rangle = 0$ on $\partial\Omega$, uniform $C^0$ bound
$|u_{0,m}(x)| \le \|u_0\|_{C^0(\overline{\Omega})}$ on $\overline{\Omega}$, and uniform convergence
$u_{0,m} \to u_0$ on $\overline{\Omega}$. -/
theorem exists_neumann_compatible_c2Holder_approx_of_continuousOn {n : ℕ} {θ δ' : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ'0 : 0 < δ') (hδ'θ : δ' < θ)
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hu₀ : ContinuousOn u₀ (closure D.interiorSet)) :
    ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m : ℕ, MemSpatialC2Holder δ' D.interiorSet (u₀_seq m)) ∧
      (∀ m : ℕ, ∀ x ∈ D.boundarySet, ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
        |u₀_seq m x| ≤ spatialC0Norm D.interiorSet u₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ x ∈ closure D.interiorSet, |u₀_seq m x - u₀ x| < ε := by
  set Ω := D.interiorSet
  set M₀ := spatialC0Norm Ω u₀
  have hM₀_nn : 0 ≤ M₀ := spatialC0Norm_nonneg Ω u₀
  obtain ⟨v_seq, hv_smooth, hv_bd, hv_conv⟩ :=
    exists_smooth_uniform_approx_of_continuousOn hD.isBounded hu₀
  obtain ⟨_, _, happrox_pos⟩ := neumann_compatible_holder_approximation_proof hD hδ'0 hδ'θ
  -- Constant `-M₀` lies in `MemSpatialC2Holder δ' Ω` with zero gradient
  have hconst_c2 : MemSpatialC2Holder δ' Ω (fun _ ↦ -M₀) :=
    MemSpatialC2Holder.of_contDiff hδ'0 (hδ'θ.trans hD.theta_lt_one) hD.isBounded contDiff_const
  -- For each `m`, shift `v_seq m` by `+ M₀`, apply `neumann_compatible_holder_approximation_proof`,
  -- choose an index within `1 / (m + 1)`, and shift back by `- M₀`.
  have hex_each : ∀ m : ℕ, ∃ w : Amb n → ℝ,
      MemSpatialC2Holder δ' Ω w ∧
      (∀ x ∈ D.boundarySet, ⟪gradient w x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ x ∈ closure Ω, |w x| ≤ M₀) ∧
      ∀ x ∈ closure Ω, |w x - v_seq m x| < 1 / ((m : ℝ) + 1) := fun m ↦ by
    let g_m : Amb n → ℝ := fun x ↦ v_seq m x + M₀
    have hg_smooth : ContDiff ℝ 1 g_m :=
      ((hv_smooth m).of_le (by norm_num)).add contDiff_const
    have hg_hol : MemSpatialHolder θ Ω g_m :=
      MemSpatialHolder.of_contDiff hD.theta_pos hD.theta_lt_one hD.isBounded hg_smooth
    have hg_nn : ∀ x ∈ closure Ω, 0 ≤ g_m x := fun x _ ↦ by
      have := (abs_le.mp (hv_bd m x)).1
      dsimp [g_m]; linarith
    have hg_c0_le : spatialC0Norm Ω g_m ≤ 2 * M₀ := by
      have hen_le : spatialC0ENorm Ω g_m ≤ ENNReal.ofReal (2 * M₀) := by
        rw [spatialC0ENorm_apply]
        refine iSup₂_le fun x _ ↦ ENNReal.ofReal_le_ofReal ?_
        have := (abs_le.mp (hv_bd m x)).2
        have hnn := (abs_le.mp (hv_bd m x)).1
        rw [abs_of_nonneg (by dsimp [g_m]; linarith)]
        dsimp [g_m]; linarith
      rw [spatialC0Norm_apply]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    obtain ⟨w_seq, hw_c2, hw_bc, hw_rng, _, hw_conv⟩ := happrox_pos g_m hg_hol hg_nn
    have hεm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨K_m, hK_m⟩ := hw_conv (1 / ((m : ℝ) + 1)) hεm_pos
    let w : Amb n → ℝ := fun x ↦ w_seq K_m x - M₀
    have hw_K_c2 : ContDiff ℝ 2 (w_seq K_m) := (memSpatialC2Holder_iff.mp (hw_c2 K_m)).2.2.1
    -- Show `MemSpatialC2Holder δ' Ω w`
    have hw_mem_c2 : MemSpatialC2Holder δ' Ω w := by
      obtain ⟨_, hδ'1, _, hlt⟩ := memSpatialC2Holder_iff.mp (hw_c2 K_m)
      rw [memSpatialC2Holder_iff]
      refine ⟨hδ'0, hδ'1, hw_K_c2.sub contDiff_const, ?_⟩
      have hgrad_eq : ∀ i : Fin n, (fun x ↦ gradient w x i) =
          fun x ↦ gradient (w_seq K_m) x i := fun i ↦ by
        funext x
        rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
        have hd : HasFDerivAt w (fderiv ℝ (w_seq K_m) x) x := by
          simpa [w] using ((hw_K_c2.differentiable (by norm_num) x).hasFDerivAt).sub_const M₀
        rw [hd.fderiv]
      have hsec_eq : ∀ i j : Fin n, spatialSecondPartial i j w =
          spatialSecondPartial i j (w_seq K_m) := fun i j ↦ by
        funext x
        rw [spatialSecondPartial_apply, spatialSecondPartial_apply, hgrad_eq j]
      have hc0_le : spatialC0ENorm Ω w ≤ spatialC0ENorm Ω (w_seq K_m) + ENNReal.ofReal M₀ := by
        rw [spatialC0ENorm_apply]
        refine iSup₂_le fun x hx ↦ ?_
        have htri : |w_seq K_m x - M₀| ≤ |w_seq K_m x| + M₀ := by
          have := abs_sub (w_seq K_m x) M₀
          rwa [abs_of_nonneg hM₀_nn] at this
        calc ENNReal.ofReal |w x|
            ≤ ENNReal.ofReal (|w_seq K_m x| + M₀) := ENNReal.ofReal_le_ofReal htri
          _ = ENNReal.ofReal |w_seq K_m x| + ENNReal.ofReal M₀ :=
              ENNReal.ofReal_add (abs_nonneg _) hM₀_nn
          _ ≤ spatialC0ENorm Ω (w_seq K_m) + ENNReal.ofReal M₀ := by
              gcongr
              rw [spatialC0ENorm_apply]
              exact le_biSup (fun y ↦ ENNReal.ofReal |w_seq K_m y|) hx
      have hhol_le : spatialHolderENorm δ' Ω w ≤
          spatialHolderENorm δ' Ω (w_seq K_m) + ENNReal.ofReal M₀ := by
        rw [spatialHolderENorm_apply, spatialHolderENorm_apply]
        have hdiff_eq : ∀ x y : Amb n, |w x - w y| = |w_seq K_m x - w_seq K_m y| :=
          fun x y ↦ congrArg abs (by dsimp [w]; ring)
        simp_rw [hdiff_eq]
        calc spatialC0ENorm Ω w + _
            ≤ (spatialC0ENorm Ω (w_seq K_m) + ENNReal.ofReal M₀) + _ :=
              add_le_add hc0_le le_rfl
          _ = spatialC0ENorm Ω (w_seq K_m) + _ + ENNReal.ofReal M₀ := by ac_rfl
      rw [spatialC2HolderENorm_apply] at hlt ⊢
      simp_rw [hgrad_eq, hsec_eq]
      calc spatialHolderENorm δ' Ω w + _ + _
          ≤ (spatialHolderENorm δ' Ω (w_seq K_m) + ENNReal.ofReal M₀) + _ + _ :=
            add_le_add (add_le_add hhol_le le_rfl) le_rfl
        _ = (spatialHolderENorm δ' Ω (w_seq K_m) + _ + _) + ENNReal.ofReal M₀ := by ac_rfl
        _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.ofReal_lt_top⟩
    refine ⟨w, hw_mem_c2, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hgrad_w : gradient w x = gradient (w_seq K_m) x := by
        ext i
        rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv]
        have hd : HasFDerivAt w (fderiv ℝ (w_seq K_m) x) x := by
          simpa [w] using ((hw_K_c2.differentiable (by norm_num) x).hasFDerivAt).sub_const M₀
        rw [hd.fderiv]
      rw [hgrad_w]
      exact hw_bc K_m x hx
    · obtain ⟨hlo, hhi⟩ := hw_rng K_m x hx
      have hhi' : w_seq K_m x ≤ 2 * M₀ := hhi.trans hg_c0_le
      dsimp [w]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have herr := hK_m K_m le_rfl x hx
      have heq_sub : w x - v_seq m x = w_seq K_m x - g_m x := by dsimp [w, g_m]; ring
      rwa [heq_sub]
  choose u₀_seq hu_c2 hu_bc hu_bd hu_step using hex_each
  refine ⟨u₀_seq, hu_c2, hu_bc, hu_bd, fun ε hε ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := hv_conv (ε / 2) (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N₁ N₂, fun m hm x hx ↦ ?_⟩
  have hm₁ : N₁ ≤ m := (le_max_left _ _).trans hm
  have hm₂ : N₂ ≤ m := (le_max_right _ _).trans hm
  have h1 := hu_step m x hx
  have h2 := hN₁ m hm₁ x hx
  have hinv_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
    have hm_gt : 2 / ε < (m : ℝ) + 1 :=
      hN₂.trans_le (by exact_mod_cast Nat.le_add_right_of_le hm₂)
    have hmul := mul_lt_mul_of_pos_right hm_gt (half_pos hε)
    have h2ε : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    rw [h2ε] at hmul
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have htri := abs_sub_le (u₀_seq m x) (v_seq m x) (u₀ x)
  linarith

end InitialDataApproximation

end TauCeti.PDE

end
