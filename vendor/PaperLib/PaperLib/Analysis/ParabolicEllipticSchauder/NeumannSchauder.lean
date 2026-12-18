module

public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannEnergy
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallWitness
public import PaperLib.Meta.Megatheorem
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannApprox
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannRegularity
import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannSchauderProof.InteriorSmoothing
import PaperLib.Analysis.ParabolicEllipticSchauder.ParabolicStepping

/-!
# Classical Elliptic and Parabolic Neumann Schauder Regularity Theorems and Corollaries

This module provides the four main theorems under standard Lean axioms of classical elliptic and
parabolic
oblique-derivative (homogeneous Neumann) Schauder theory on smooth $C^{2,\theta}$ bounded domains in
$\mathbb{R}^n$, together with their standard corollaries:

1. **Gilbarg–Trudinger screened elliptic Neumann Schauder regularity**
   (`TauCeti.PDE.screenedElliptic_neumann_schauder`, Gilbarg–Trudinger 2001, Theorems 6.30–6.31):
   uniform $C^{2,\theta}(\overline{\Omega})$ existence and a priori Schauder estimate for
   $-\Delta V + \lambda V = g$ with $\langle \nabla V, \nu \rangle = 0$ on $\partial\Omega$
   ($\lambda > 0$), together with existence-and-uniqueness
   (`screenedElliptic_neumann_existsUnique`),
   exponent downgrade (`screenedElliptic_neumann_schauder_of_le`), quantitative $C^{2,\theta}$
   Lipschitz stability (`screenedElliptic_neumann_lipschitz_stability`), unit-ball specialization
   (`screenedElliptic_neumann_unitBall_existsUnique`), and the **Space-Time Parametric Elliptic
   Schauder Transfer** (`existsUnique_parametric_screenedNeumann_solution`) lifting space-time
   $C^{\theta,\theta/2}(\overline{Q_T})$ sources to unique parametric
   $C^{2+\eta,\eta/2}(\overline{Q_T})$ solutions with $\eta = \min(\delta, \theta - \delta)$.
2. **Ladyženskaja–Solonnikov–Ural'ceva parabolic Neumann Schauder regularity**
   (`TauCeti.PDE.parabolic_neumann_schauder`, Ladyženskaja–Solonnikov–Ural'ceva 1968, Ch. IV, §5,
   Theorem 5.3): uniform $C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ existence and a priori Schauder
   estimate for $\partial_t u - \Delta_x u + \langle b, \nabla_x u \rangle + c u = f$ with
   homogeneous Neumann trace and Neumann-compatible $C^{2,\delta}(\overline{\Omega})$ initial datum,
   together with existence-and-uniqueness (`parabolic_neumann_existsUnique`), quantitative
   stability (`parabolic_neumann_lipschitz_stability`), unit-ball specialization
   (`parabolic_neumann_unitBall_existsUnique`), and global-to-interior regularity transfer
   (`parabolic_neumann_schauder_implies_interior`).
3. **Interior-in-time parabolic Neumann Schauder smoothing**
   (`TauCeti.PDE.parabolic_neumann_interior_smoothing`, Ladyženskaja–Solonnikov–Ural'ceva 1968,
   Ch. IV, §10; Lunardi 1995, Ch. 3): existence of classical parabolic Neumann solutions for
   arbitrary continuous initial data $u_0 \in C^0(\overline{\Omega})$ without boundary
   compatibility, with quantitative $C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times [\tau, T])$
   bounds for every $\tau \in (0, T)$, and its homogeneous-source specialization
   (`parabolic_neumann_interior_smoothing_zero_source`).
4. **Neumann-compatible $C^{2,\delta}$ approximation of nonnegative $C^\theta$ initial data**
   (`TauCeti.PDE.neumann_compatible_holder_approximation`, Lunardi 1995, Ch. 3;
   Ladyženskaja–Solonnikov–Ural'ceva 1968, Ch. IV, §10): uniform approximation of nonnegative
   $u_0 \in C^\theta(\overline{\Omega})$ by nonnegative Neumann-compatible
   $u_{0m} \in C^{2,\delta}(\overline{\Omega})$ ($\delta < \theta$) preserving the $C^0$ ceiling and
   with uniform $C^\delta$ bound controlled by $\|u_0\|_{C^\theta(\overline{\Omega})}$, together
   with its unit-ball specialization (`neumann_compatible_holder_approximation_unitBall`).

All foundational definitions, Hölder hierarchy, unit-ball geometry, Green's energy identities,
elliptic and parabolic $L^2$ uniqueness, Ascoli–Arzelà compactness, Schauder fixed-point theorems,
base-case witnesses, and hypothesis-sharpness counterexamples reside in `NeumannSpaces`,
`HolderHierarchy`, `UnitBallDomain`, `UnitBallWitness`, and `NeumannEnergy`.

## Main declarations

* `TauCeti.PDE.screenedElliptic_neumann_schauder`: Gilbarg–Trudinger elliptic Neumann Schauder
  theorem.
* `TauCeti.PDE.screenedElliptic_neumann_existsUnique`,
  `TauCeti.PDE.screenedElliptic_neumann_schauder_of_le`,
  `TauCeti.PDE.screenedElliptic_neumann_lipschitz_stability`,
  `TauCeti.PDE.screenedElliptic_neumann_unitBall_existsUnique`,
  `TauCeti.PDE.existsUnique_parametric_screenedNeumann_solution`: elliptic Neumann Schauder
  corollaries including parametric space-time transfer.
* `TauCeti.PDE.parabolic_neumann_schauder`: Ladyženskaja–Solonnikov–Ural'ceva parabolic Neumann
  Schauder theorem.
* `TauCeti.PDE.parabolic_neumann_existsUnique`,
  `TauCeti.PDE.parabolic_neumann_lipschitz_stability`,
  `TauCeti.PDE.parabolic_neumann_unitBall_existsUnique`,
  `TauCeti.PDE.parabolic_neumann_schauder_implies_interior`: parabolic Neumann Schauder corollaries.
* `TauCeti.PDE.parabolic_neumann_interior_smoothing`,
  `TauCeti.PDE.parabolic_neumann_interior_smoothing_zero_source`: interior-in-time parabolic
  Neumann smoothing theorem and homogeneous-source corollary.
* `TauCeti.PDE.neumann_compatible_holder_approximation`,
  `TauCeti.PDE.neumann_compatible_holder_approximation_unitBall`: Neumann-compatible $C^{2,\delta}$
  approximation theorem and unit-ball corollary.
-/

public section

open MeasureTheory Set Filter Topology
open TauCeti.ParabolicSpaceTime
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

/-! ### Private (under standard Lean axioms) spatial-derivative uniqueness and slice-transfer
  helpers
-/

section PrivateHelpers

private lemma gradient_sub_apply {n : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁ : ContDiff ℝ 1 v₁) (hv₂ : ContDiff ℝ 1 v₂)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient (fun y ↦ v₁ y - v₂ y) x i = gradient v₁ x i - gradient v₂ x i := by
  have hd₁ : DifferentiableAt ℝ v₁ x := (hv₁.differentiable one_ne_zero) x
  have hd₂ : DifferentiableAt ℝ v₂ x := (hv₂.differentiable one_ne_zero) x
  rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, gradient_apply_eq_fderiv,
    (hd₁.hasFDerivAt.fun_sub hd₂.hasFDerivAt).fderiv, FunLike.coe_sub, Pi.sub_apply]

private lemma spatialSecondPartial_sub_apply {n : ℕ} {v₁ v₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    spatialSecondPartial i j (fun y ↦ v₁ y - v₂ y) x =
      spatialSecondPartial i j v₁ x - spatialSecondPartial i j v₂ x := by
  have hfn : (fun y ↦ gradient (fun w ↦ v₁ w - v₂ w) y j) =
      (fun y ↦ gradient v₁ y j) - (fun y ↦ gradient v₂ y j) :=
    funext fun y ↦ gradient_sub_apply (hv₁.of_le (by norm_num)) (hv₂.of_le (by norm_num)) y j
  have hg₁ : DifferentiableAt ℝ (fun y ↦ gradient v₁ y j) x :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hv₁)).differentiable one_ne_zero x
  have hg₂ : DifferentiableAt ℝ (fun y ↦ gradient v₂ y j) x :=
    ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hv₂)).differentiable one_ne_zero x
  rw [spatialSecondPartial_apply, hfn, (hg₁.hasFDerivAt.sub hg₂.hasFDerivAt).fderiv,
    FunLike.coe_sub, Pi.sub_apply,
    spatialSecondPartial_apply, spatialSecondPartial_apply]

private lemma eqOn_gradient_of_isOpen_of_eqOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV₁ : ContDiff ℝ 1 V₁) (hV₂ : ContDiff ℝ 1 V₂) (heq : EqOn V₁ V₂ (closure Ω)) :
    EqOn (gradient V₁) (gradient V₂) (closure Ω) := by
  have hc1 : Continuous (gradient V₁) := (contDiff_gradient (k := 0) hV₁).continuous
  have hc2 : Continuous (gradient V₂) := (contDiff_gradient (k := 0) hV₂).continuous
  have hint : EqOn (gradient V₁) (gradient V₂) Ω := fun x hx ↦ by
    have hev : V₁ =ᶠ[𝓝 x] V₂ :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ heq (subset_closure hy)
    ext i
    rw [gradient_apply_eq_fderiv, gradient_apply_eq_fderiv, hev.fderiv_eq]
  exact hint.of_subset_closure hc1.continuousOn hc2.continuousOn subset_closure Subset.rfl

private lemma eqOn_spatialSecondPartial_of_isOpen_of_eqOn {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (i j : Fin n)
    {V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV₁ : ContDiff ℝ 2 V₁) (hV₂ : ContDiff ℝ 2 V₂) (heq : EqOn V₁ V₂ (closure Ω)) :
    EqOn (spatialSecondPartial i j V₁) (spatialSecondPartial i j V₂) (closure Ω) := by
  have hg_eq := eqOn_gradient_of_isOpen_of_eqOn hΩ
    (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num)) heq
  have hg1 : ContDiff ℝ (1 : ℕ) (fun y ↦ gradient V₁ y j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hV₁)
  have hg2 : ContDiff ℝ (1 : ℕ) (fun y ↦ gradient V₂ y j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp
      (contDiff_gradient (k := 1) hV₂)
  have hc1 : Continuous (spatialSecondPartial i j V₁) := by
    have hfun : spatialSecondPartial i j V₁ =
        fun x ↦ fderiv ℝ (fun y ↦ gradient V₁ y j) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ spatialSecondPartial_apply i j V₁ x
    rw [hfun]
    exact (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hc2 : Continuous (spatialSecondPartial i j V₂) := by
    have hfun : spatialSecondPartial i j V₂ =
        fun x ↦ fderiv ℝ (fun y ↦ gradient V₂ y j) x (EuclideanSpace.single i 1) :=
      funext fun x ↦ spatialSecondPartial_apply i j V₂ x
    rw [hfun]
    exact (hg2.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : EqOn (spatialSecondPartial i j V₁) (spatialSecondPartial i j V₂) Ω := fun x hx ↦ by
    have hev : (fun y ↦ gradient V₁ y j) =ᶠ[𝓝 x] (fun y ↦ gradient V₂ y j) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
        congrArg (fun v ↦ v j) (hg_eq (subset_closure hy))
    rw [spatialSecondPartial_apply, spatialSecondPartial_apply, hev.fderiv_eq]
  exact hint.of_subset_closure hc1.continuousOn hc2.continuousOn subset_closure Subset.rfl

private lemma spatialHolderENorm_congr_of_eqOn {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfg : EqOn f g (closure Ω)) :
    spatialHolderENorm θ Ω f = spatialHolderENorm θ Ω g := by
  rw [spatialHolderENorm_apply, spatialHolderENorm_apply]
  have hc0 : spatialC0ENorm Ω f = spatialC0ENorm Ω g := by
    rw [spatialC0ENorm_apply, spatialC0ENorm_apply]
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
    rw [hfg hx]
  have hsemi : (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
      ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ)) =
      (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
      ENNReal.ofReal (|g x - g y| / ‖x - y‖ ^ θ)) := by
    refine iSup_congr fun x ↦ iSup_congr fun hx ↦ iSup_congr fun y ↦ iSup_congr fun hy ↦ ?_
    rw [hfg hx, hfg hy.1]
  rw [hc0, hsemi]

private lemma spatialC2HolderNorm_congr_of_eqOn {n : ℕ} {θ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV₁ : ContDiff ℝ 2 V₁) (hV₂ : ContDiff ℝ 2 V₂) (heq : EqOn V₁ V₂ (closure Ω)) :
    spatialC2HolderNorm θ Ω V₁ = spatialC2HolderNorm θ Ω V₂ := by
  rw [spatialC2HolderNorm_apply, spatialC2HolderNorm_apply,
    spatialC2HolderENorm_apply, spatialC2HolderENorm_apply]
  have h0 : spatialHolderENorm θ Ω V₁ = spatialHolderENorm θ Ω V₂ :=
    spatialHolderENorm_congr_of_eqOn heq
  have hg := eqOn_gradient_of_isOpen_of_eqOn hΩ
    (hV₁.of_le (by norm_num)) (hV₂.of_le (by norm_num)) heq
  have h1 : (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient V₁ x i)) =
      (∑ i : Fin n, spatialHolderENorm θ Ω (fun x ↦ gradient V₂ x i)) :=
    Finset.sum_congr rfl fun i _ ↦ spatialHolderENorm_congr_of_eqOn fun x hx ↦
      congrArg (fun v ↦ v i) (hg hx)
  have h2 : (∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j V₁)) =
      (∑ i : Fin n, ∑ j : Fin n, spatialHolderENorm θ Ω (spatialSecondPartial i j V₂)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      spatialHolderENorm_congr_of_eqOn
        (eqOn_spatialSecondPartial_of_isOpen_of_eqOn hΩ i j hV₁ hV₂ heq)
  rw [h0, h1, h2]

private lemma rpow_time_mono_on_Icc {T α β K₀ : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hK₀ : 0 ≤ K₀)
    {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) T) (hs : s ∈ Icc (0 : ℝ) T) :
    K₀ * |t - s| ^ (β / 2) ≤ (K₀ * max 1 (T ^ ((β - α) / 2))) * |t - s| ^ (α / 2) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  by_cases hts : t = s
  · subst hts
    rw [sub_self, abs_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity),
      mul_zero, mul_zero]
  · have hpos : 0 < |t - s| := abs_sub_pos.mpr hts
    have hle_T : |t - s| ≤ T :=
      abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    rcases le_or_gt |t - s| 1 with hle1 | hgt1
    · have hr : |t - s| ^ (β / 2) ≤ |t - s| ^ (α / 2) :=
        Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith)
      calc K₀ * |t - s| ^ (β / 2)
        _ ≤ K₀ * |t - s| ^ (α / 2) := mul_le_mul_of_nonneg_left hr hK₀
        _ = K₀ * (1 * |t - s| ^ (α / 2)) := by ring
        _ ≤ K₀ * (max 1 (T ^ ((β - α) / 2)) * |t - s| ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hK₀
        _ = (K₀ * max 1 (T ^ ((β - α) / 2))) * |t - s| ^ (α / 2) := by ring
    · have hexp : |t - s| ^ (β / 2) = |t - s| ^ ((β - α) / 2) * |t - s| ^ (α / 2) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      have hr : |t - s| ^ ((β - α) / 2) ≤ max 1 (T ^ ((β - α) / 2)) :=
        (Real.rpow_le_rpow hpos.le hle_T (by linarith)).trans (le_max_right _ _)
      calc K₀ * |t - s| ^ (β / 2)
        _ = K₀ * (|t - s| ^ ((β - α) / 2) * |t - s| ^ (α / 2)) := by rw [hexp]
        _ ≤ K₀ * (max 1 (T ^ ((β - α) / 2)) * |t - s| ^ (α / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (by positivity)) hK₀
        _ = (K₀ * max 1 (T ^ ((β - α) / 2))) * |t - s| ^ (α / 2) := by ring

private lemma memParabolicHolder_of_slice_spatialHolder {n : ℕ} {η θ T R B₀ K_tm : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {F : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hη_le_θ : η ≤ θ) (hT : 0 < T)
    (hΩ_R : ∀ x ∈ closure Ω, ‖x‖ ≤ R) (hB₀_nn : 0 ≤ B₀) (hK_tm_nn : 0 ≤ K_tm)
    (hslice : ∀ t ∈ Icc (0 : ℝ) T,
      MemSpatialHolder θ Ω (fun x ↦ F (ofCoords x t)) ∧
        spatialHolderNorm θ Ω (fun x ↦ F (ofCoords x t)) ≤ B₀)
    (htime : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      |F (ofCoords x t) - F (ofCoords x s)| ≤ K_tm * |t - s| ^ (η / 2)) :
    MemParabolicHolder η Ω T F := by
  have hK_sp_nn : 0 ≤ B₀ * max 1 ((2 * R) ^ (θ - η)) := by positivity
  refine memParabolicHolder_of_spatial_and_time_rpow hη0 hη1 hT hB₀_nn hK_sp_nn hK_tm_nn
    (fun x hx t ht ↦ (abs_le_spatialHolderNorm (hslice t ht).1 hx).trans (hslice t ht).2)
    (fun x hx y hy t ht ↦ ?_) htime
  obtain ⟨hm, hle_m⟩ := hslice t ht
  exact (abs_sub_le_of_memSpatialHolder_mono hη_le_θ hΩ_R hm hx hy).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle_m (by positivity)) (by positivity))

private lemma memParametricEllipticC2Holder_of_slice_c2_diff {n : ℕ}
    {η δ θ T B₀ K_tm : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hη0 : 0 < η) (hη1 : η < 1) (hη_le_θ : η ≤ θ) (hT : 0 < T)
    (hB₀_nn : 0 ≤ B₀) (hK_tm_nn : 0 ≤ K_tm)
    {vSlice : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hv_c2 : ∀ t ∈ Icc (0 : ℝ) T,
      MemSpatialC2Holder θ Ω (vSlice t) ∧ spatialC2HolderNorm θ Ω (vSlice t) ≤ B₀)
    (htime_diff : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      ∃ W : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialC2Holder δ Ω W ∧
          EqOn W (fun x ↦ vSlice t x - vSlice s x) (closure Ω) ∧
          spatialC2HolderNorm δ Ω W ≤ K_tm * |t - s| ^ (η / 2)) :
    MemParametricEllipticC2Holder η Ω T (fun p ↦ vSlice p.time p.space) := by
  let V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ vSlice p.time p.space
  obtain ⟨R, _, hΩ_R⟩ := hΩ_bdd.closure.exists_pos_norm_le
  have hV_hol : MemParabolicHolder η Ω T V :=
    memParabolicHolder_of_slice_spatialHolder hη0 hη1 hη_le_θ hT hΩ_R hB₀_nn hK_tm_nn
      (fun t ht ↦ ⟨by simpa [V] using (hv_c2 t ht).1.memSpatialHolder,
        by simpa [V] using (hv_c2 t ht).1.spatialHolderNorm_le.trans (hv_c2 t ht).2⟩)
      (fun x hx t ht s hs ↦ by
        obtain ⟨W, hW_c2, hW_eq, hW_est⟩ := htime_diff t ht s hs
        have hdiff_eq : V (ofCoords x t) - V (ofCoords x s) = W x := by
          simpa [V] using (hW_eq hx).symm
        rw [hdiff_eq]
        exact (abs_le_spatialC2HolderNorm hW_c2 hx).trans hW_est)
  have hgrad_hol : ∀ i : Fin n,
      MemParabolicHolder η Ω T (fun p ↦ parabolicSpatialGrad V p i) := fun i ↦
    memParabolicHolder_of_slice_spatialHolder hη0 hη1 hη_le_θ hT hΩ_R hB₀_nn hK_tm_nn
      (fun t ht ↦ by
        have hfn : (fun x ↦ parabolicSpatialGrad V (ofCoords x t) i) =
            fun x ↦ gradient (vSlice t) x i := by
          ext x
          rw [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords]
          simp [V]
        rw [hfn]
        exact ⟨(hv_c2 t ht).1.memSpatialHolder_grad i,
          ((hv_c2 t ht).1.spatialHolderNorm_grad_le i).trans (hv_c2 t ht).2⟩)
      (fun x hx t ht s hs ↦ by
        obtain ⟨W, hW_c2, hW_eq, hW_est⟩ := htime_diff t ht s hs
        have hW2 : ContDiff ℝ 2 W := (memSpatialC2Holder_iff.mp hW_c2).2.2.1
        have hvt2 : ContDiff ℝ 2 (vSlice t) := (memSpatialC2Holder_iff.mp (hv_c2 t ht).1).2.2.1
        have hvs2 : ContDiff ℝ 2 (vSlice s) := (memSpatialC2Holder_iff.mp (hv_c2 s hs).1).2.2.1
        have hg_eq := eqOn_gradient_of_isOpen_of_eqOn hΩ_open
          (hW2.of_le (by norm_num)) ((hvt2.sub hvs2).of_le (by norm_num)) hW_eq
        have hval : parabolicSpatialGrad V (ofCoords x t) i -
            parabolicSpatialGrad V (ofCoords x s) i = gradient W x i := by
          rw [parabolicSpatialGrad_apply, parabolicSpatialGrad_apply,
            space_ofCoords, time_ofCoords, space_ofCoords, time_ofCoords]
          have h1 : (fun y ↦ V (ofCoords y t)) = vSlice t := by ext y; simp [V]
          have h2 : (fun y ↦ V (ofCoords y s)) = vSlice s := by ext y; simp [V]
          rw [h1, h2, ← gradient_sub_apply (hvt2.of_le (by norm_num))
            (hvs2.of_le (by norm_num)) x i]
          exact (congrArg (fun v ↦ v i) (hg_eq hx)).symm
        rw [hval]
        exact (abs_gradient_le_spatialC2HolderNorm hW_c2 i hx).trans hW_est)
  have hsec_hol : ∀ i j : Fin n,
      MemParabolicHolder η Ω T (parabolicSpatialSecondPartial i j V) := fun i j ↦
    memParabolicHolder_of_slice_spatialHolder hη0 hη1 hη_le_θ hT hΩ_R hB₀_nn hK_tm_nn
      (fun t ht ↦ by
        have hfn : (fun x ↦ parabolicSpatialSecondPartial i j V (ofCoords x t)) =
            spatialSecondPartial i j (vSlice t) := by
          ext x
          rw [parabolicSpatialSecondPartial_apply, space_ofCoords, time_ofCoords]
          have h1 : (fun y ↦ V (ofCoords y t)) = vSlice t := by ext y; simp [V]
          rw [h1]
        rw [hfn]
        exact ⟨(hv_c2 t ht).1.memSpatialHolder_secondPartial i j,
          ((hv_c2 t ht).1.spatialHolderNorm_secondPartial_le i j).trans (hv_c2 t ht).2⟩)
      (fun x hx t ht s hs ↦ by
        obtain ⟨W, hW_c2, hW_eq, hW_est⟩ := htime_diff t ht s hs
        have hW2 : ContDiff ℝ 2 W := (memSpatialC2Holder_iff.mp hW_c2).2.2.1
        have hvt2 : ContDiff ℝ 2 (vSlice t) := (memSpatialC2Holder_iff.mp (hv_c2 t ht).1).2.2.1
        have hvs2 : ContDiff ℝ 2 (vSlice s) := (memSpatialC2Holder_iff.mp (hv_c2 s hs).1).2.2.1
        have hsp_eq := eqOn_spatialSecondPartial_of_isOpen_of_eqOn hΩ_open i j
          hW2 (hvt2.sub hvs2) hW_eq
        have hval : parabolicSpatialSecondPartial i j V (ofCoords x t) -
            parabolicSpatialSecondPartial i j V (ofCoords x s) =
            spatialSecondPartial i j W x := by
          rw [parabolicSpatialSecondPartial_apply, parabolicSpatialSecondPartial_apply,
            space_ofCoords, time_ofCoords, space_ofCoords, time_ofCoords]
          have h1 : (fun y ↦ V (ofCoords y t)) = vSlice t := by ext y; simp [V]
          have h2 : (fun y ↦ V (ofCoords y s)) = vSlice s := by ext y; simp [V]
          rw [h1, h2, ← spatialSecondPartial_sub_apply hvt2 hvs2 i j x]
          exact (hsp_eq hx).symm
        rw [hval]
        exact (abs_le_spatialHolderNorm (hW_c2.memSpatialHolder_secondPartial i j) hx).trans
          ((hW_c2.spatialHolderNorm_secondPartial_le i j).trans hW_est))
  rw [memParametricEllipticC2Holder_iff]
  exact ⟨hη0, hη1, hT,
    fun t ht ↦ by simpa [V] using (hv_c2 t ht).1.mono_exponent hη0 hη_le_θ hΩ_bdd,
    hV_hol, hgrad_hol, hsec_hol⟩

end PrivateHelpers

/-! ### Section 1: Gilbarg–Trudinger Screened Elliptic Neumann Schauder Regularity -/

section EllipticNeumannSchauder

/-- **Gilbarg–Trudinger screened elliptic Neumann Schauder regularity** (Gilbarg–Trudinger 2001,
Theorems 6.30–6.31; `\label{thm:pes-gt-elliptic-neumann-schauder}`): on every smooth $C^{2,\theta}$
Neumann domain $D$ in $\mathbb{R}^n$ ($\theta \in (0, 1)$) with screening parameter $\lambda > 0$,
there exists a uniform Schauder constant $C_{\mathrm{ell}} \ge 0$ such that every source
$g \in C^\theta(\overline{\Omega})$ admits a classical screened Neumann solution
$V \in C^{2,\theta}(\overline{\Omega})$ of $-\Delta V + \lambda V = g$ in $\Omega$,
$\langle \nabla V, \nu \rangle = 0$ on $\partial\Omega$, satisfying
$\|V\|_{C^{2,\theta}(\overline{\Omega})} \le C_{\mathrm{ell}} \|g\|_{C^\theta(\overline{\Omega})}$.
-/
theorem screenedElliptic_neumann_schauder {n : ℕ} {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemSpatialHolder θ D.interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
          MemSpatialC2Holder θ D.interiorSet V ∧
            IsClassicalScreenedNeumannSolution D lam g V ∧
            spatialC2HolderNorm θ D.interiorSet V ≤
              C_ell * spatialHolderNorm θ D.interiorSet g :=
  screenedElliptic_neumann_schauder_proved hD hlam

/-- **Existence, uniqueness, and Schauder estimate for the screened elliptic Neumann problem**:
combines `screenedElliptic_neumann_schauder` with (under standard Lean axioms) Green's energy
uniqueness
(`IsSmoothNeumannDomain.eqOn_of_isClassicalScreenedNeumannSolution`). -/
theorem screenedElliptic_neumann_existsUnique {n : ℕ} {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemSpatialHolder θ D.interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
          MemSpatialC2Holder θ D.interiorSet V ∧
            IsClassicalScreenedNeumannSolution D lam g V ∧
            spatialC2HolderNorm θ D.interiorSet V ≤
              C_ell * spatialHolderNorm θ D.interiorSet g ∧
            ∀ W : EuclideanSpace ℝ (Fin n) → ℝ,
              IsClassicalScreenedNeumannSolution D lam g W →
              EqOn W V (closure D.interiorSet) := by
  obtain ⟨C_ell, hC_nn, hsol⟩ := screenedElliptic_neumann_schauder hD hlam
  refine ⟨C_ell, hC_nn, fun g hg ↦ ?_⟩
  obtain ⟨V, hV_c2, hV_sol, hV_est⟩ := hsol g hg
  exact ⟨V, hV_c2, hV_sol, hV_est,
    fun W hW ↦ hD.eqOn_of_isClassicalScreenedNeumannSolution hlam hW hV_sol⟩

/-- **Exponent-downgrade elliptic Neumann Schauder regularity**: every smooth $C^{2,\theta}$
Neumann domain also satisfies the Gilbarg–Trudinger screened elliptic Schauder theorem at any lower
Hölder exponent $\delta \in (0, \theta]$. -/
theorem screenedElliptic_neumann_schauder_of_le {n : ℕ} {δ θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, MemSpatialHolder δ D.interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
          MemSpatialC2Holder δ D.interiorSet V ∧
            IsClassicalScreenedNeumannSolution D lam g V ∧
            spatialC2HolderNorm δ D.interiorSet V ≤
              C_ell * spatialHolderNorm δ D.interiorSet g :=
  screenedElliptic_neumann_schauder (hD.mono_exponent hδ0 hδθ) hlam

/-- **Quantitative $C^{2,\theta}$ Lipschitz stability of screened elliptic Neumann solutions**:
there exists a uniform constant $C_{\mathrm{ell}} \ge 0$ depending only on $(D, \theta, \lambda)$
such that any two classical screened Neumann solutions $V_1, V_2$ with sources $g_1, g_2$ whose
difference $g_1 - g_2$ lies in $C^\theta(\overline{\Omega})$ satisfy
$\|V_1 - V_2\|_{C^{2,\theta}(\overline{\Omega})} \le
C_{\mathrm{ell}} \|g_1 - g_2\|_{C^\theta(\overline{\Omega})}$.
-/
theorem screenedElliptic_neumann_lipschitz_stability {n : ℕ} {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ {g₁ g₂ V₁ V₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        MemSpatialHolder θ D.interiorSet (fun x ↦ g₁ x - g₂ x) →
        IsClassicalScreenedNeumannSolution D lam g₁ V₁ →
        IsClassicalScreenedNeumannSolution D lam g₂ V₂ →
        spatialC2HolderNorm θ D.interiorSet (fun x ↦ V₁ x - V₂ x) ≤
          C_ell * spatialHolderNorm θ D.interiorSet (fun x ↦ g₁ x - g₂ x) := by
  obtain ⟨C_ell, hC_nn, hsol⟩ := screenedElliptic_neumann_schauder hD hlam
  refine ⟨C_ell, hC_nn, fun {g₁ g₂ V₁ V₂} hdiff hV₁ hV₂ ↦ ?_⟩
  obtain ⟨W, hW_c2, hW_sol, hW_est⟩ := hsol _ hdiff
  have hsub_sol : IsClassicalScreenedNeumannSolution D lam (fun x ↦ g₁ x - g₂ x)
      (fun x ↦ V₁ x - V₂ x) := hV₁.sub hV₂
  have heq : EqOn (fun x ↦ V₁ x - V₂ x) W (closure D.interiorSet) :=
    hD.eqOn_of_isClassicalScreenedNeumannSolution hlam hsub_sol hW_sol
  have hsub2 : ContDiff ℝ 2 (fun x ↦ V₁ x - V₂ x) :=
    (isClassicalScreenedNeumannSolution_iff.mp hsub_sol).1
  have hW2 : ContDiff ℝ 2 W := (memSpatialC2Holder_iff.mp hW_c2).2.2.1
  rw [spatialC2HolderNorm_congr_of_eqOn hD.isOpen hsub2 hW2 heq]
  exact hW_est

/-- **Unit-ball specialization of screened elliptic Neumann Schauder existence and uniqueness**:
for every $n \ge 2$, $\theta \in (0, 1)$, and $\lambda > 0$, the screened elliptic Neumann problem
is uniquely solvable in $C^{2,\theta}(\overline{B(0, 1)})$ with a uniform Schauder bound. -/
theorem screenedElliptic_neumann_unitBall_existsUnique {n : ℕ} {θ lam : ℝ} (hn : 2 ≤ n)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hlam : 0 < lam) :
    ∃ C_ell : ℝ, 0 ≤ C_ell ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialHolder θ (unitBallNeumannDomain n).interiorSet g →
        ∃ V : EuclideanSpace ℝ (Fin n) → ℝ,
          MemSpatialC2Holder θ (unitBallNeumannDomain n).interiorSet V ∧
            IsClassicalScreenedNeumannSolution (unitBallNeumannDomain n) lam g V ∧
            spatialC2HolderNorm θ (unitBallNeumannDomain n).interiorSet V ≤
              C_ell * spatialHolderNorm θ (unitBallNeumannDomain n).interiorSet g ∧
            ∀ W : EuclideanSpace ℝ (Fin n) → ℝ,
              IsClassicalScreenedNeumannSolution (unitBallNeumannDomain n) lam g W →
              EqOn W V (closure (unitBallNeumannDomain n).interiorSet) :=
  screenedElliptic_neumann_existsUnique
    (isSmoothNeumannDomain_unitBallNeumannDomain hn hθ0 hθ1) hlam

/-- **Space-Time Parametric Elliptic Schauder Transfer**
(`\label{cor:pes-parametric-elliptic-holder-transfer}`): on every smooth $C^{2,\theta}$ Neumann
domain $D$ in $\mathbb{R}^n$, for every $\delta \in (0, \theta)$, $T > 0$, $\lambda > 0$, and
space-time source $G \in C^{\theta,\theta/2}(\overline{Q_T})$, there exists a solution $V$ of
$-\Delta_x V(\cdot, t) + \lambda V(\cdot, t) = G(\cdot, t)$ in $\Omega$
with $\langle \nabla_x V(\cdot, t), \nu \rangle = 0$ on $\partial\Omega$ for all $t \in [0, T]$,
uniquely determined on $\overline{Q_T}$, with $V(\cdot, t) \in C^{2,\theta}(\overline{\Omega})$ on
every slice and $V \in C^{2+\eta, \eta/2}(\overline{Q_T})$ (`MemParametricEllipticC2Holder`) for
$\eta = \min(\delta, \theta - \delta) > 0$. -/
theorem existsUnique_parametric_screenedNeumann_solution {n : ℕ} {δ θ T lam : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ < θ)
    (hT : 0 < T) (hlam : 0 < lam)
    {G : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hG : MemParabolicHolder θ D.interiorSet T G) :
    ∃ V : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      (∀ t ∈ Icc (0 : ℝ) T,
        MemSpatialC2Holder θ D.interiorSet (fun x ↦ V (ofCoords x t)) ∧
          IsClassicalScreenedNeumannSolution D lam
            (fun x ↦ G (ofCoords x t)) (fun x ↦ V (ofCoords x t))) ∧
      MemParametricEllipticC2Holder (min δ (θ - δ)) D.interiorSet T V ∧
      ∀ W : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
        (∀ t ∈ Icc (0 : ℝ) T,
          IsClassicalScreenedNeumannSolution D lam
            (fun x ↦ G (ofCoords x t)) (fun x ↦ W (ofCoords x t))) →
        EqOn W V (closure (parabolicCylinder D.interiorSet T)) := by
  set Ω := D.interiorSet
  obtain ⟨C_θ, hC_θ_nn, hsol_θ⟩ := screenedElliptic_neumann_schauder hD hlam
  obtain ⟨C_δ, hC_δ_nn, hsol_δ⟩ := screenedElliptic_neumann_schauder_of_le hD hδ0 hδθ.le hlam
  have hex_slice : ∀ t : ℝ, ∃ v : EuclideanSpace ℝ (Fin n) → ℝ,
      t ∈ Icc (0 : ℝ) T →
        MemSpatialC2Holder θ Ω v ∧
          IsClassicalScreenedNeumannSolution D lam (fun x ↦ G (ofCoords x t)) v ∧
          spatialC2HolderNorm θ Ω v ≤ C_θ * parabolicHolderNorm θ Ω T G := fun t ↦ by
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · have hmem_t := memSpatialHolder_slice_of_memParabolicHolder hT hG ht
      have hnorm_t := spatialHolderNorm_slice_le_of_memParabolicHolder hT hG ht
      obtain ⟨v, hv_c2, hv_sol, hv_est⟩ := hsol_θ _ hmem_t
      exact ⟨v, fun _ ↦ ⟨hv_c2, hv_sol,
        hv_est.trans (mul_le_mul_of_nonneg_left hnorm_t hC_θ_nn)⟩⟩
    · exact ⟨0, fun h ↦ (ht h).elim⟩
  choose vSlice hvSlice using hex_slice
  set η := min δ (θ - δ)
  have hη0 : 0 < η := lt_min hδ0 (sub_pos.mpr hδθ)
  have hη_le_θδ : η ≤ θ - δ := min_le_right _ _
  have hη_le_θ : η ≤ θ := (min_le_left _ _).trans hδθ.le
  have hη1 : η < 1 := lt_of_le_of_lt hη_le_θ hD.theta_lt_one
  set M_G := parabolicHolderNorm θ Ω T G
  have hM_G_nn : 0 ≤ M_G := by rw [show M_G = parabolicHolderNorm θ Ω T G from rfl,
    parabolicHolderNorm_apply]; exact ENNReal.toReal_nonneg
  have hB₀_nn : 0 ≤ C_θ * M_G := mul_nonneg hC_θ_nn hM_G_nn
  set K_tm0 := C_δ * (M_G * (T ^ (δ / 2) + 2))
  have hK_tm0_nn : 0 ≤ K_tm0 := mul_nonneg hC_δ_nn (mul_nonneg hM_G_nn (by positivity))
  set K_tm := K_tm0 * max 1 (T ^ ((θ - δ - η) / 2))
  have htime_diff_c2 : ∀ t ∈ Icc (0 : ℝ) T, ∀ s ∈ Icc (0 : ℝ) T,
      ∃ W : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialC2Holder δ Ω W ∧
          EqOn W (fun x ↦ vSlice t x - vSlice s x) (closure Ω) ∧
          spatialC2HolderNorm δ Ω W ≤ K_tm * |t - s| ^ (η / 2) := by
    intro t ht s hs
    have hmem_sub := memSpatialHolder_sub_slice_of_memParabolicHolder hδ0 hδθ hT hG ht hs
    have hnorm_sub := spatialHolderNorm_sub_slice_le_of_memParabolicHolder hδ0 hδθ hT hG ht hs
    obtain ⟨W, hW_c2, hW_sol, hW_est⟩ := hsol_δ _ hmem_sub
    have heq : EqOn W (fun x ↦ vSlice t x - vSlice s x) (closure Ω) :=
      hD.eqOn_of_isClassicalScreenedNeumannSolution hlam hW_sol
        ((hvSlice t ht).2.1.sub (hvSlice s hs).2.1)
    refine ⟨W, hW_c2, heq, (hW_est.trans ?_).trans
      (rpow_time_mono_on_Icc hη0 hη_le_θδ hK_tm0_nn ht hs)⟩
    calc C_δ * spatialHolderNorm δ Ω (fun x ↦ G (ofCoords x t) - G (ofCoords x s))
      _ ≤ C_δ * (M_G * (T ^ (δ / 2) + 2) * |t - s| ^ ((θ - δ) / 2)) :=
          mul_le_mul_of_nonneg_left hnorm_sub hC_δ_nn
      _ = K_tm0 * |t - s| ^ ((θ - δ) / 2) := by simp only [K_tm0]; ring
  refine ⟨fun p ↦ vSlice p.time p.space,
    fun t ht ↦ by
      simp only [space_ofCoords, time_ofCoords]
      exact ⟨(hvSlice t ht).1, (hvSlice t ht).2.1⟩,
    memParametricEllipticC2Holder_of_slice_c2_diff hD.isOpen hD.isBounded hη0 hη1 hη_le_θ hT
      hB₀_nn (by positivity) (fun t ht ↦ ⟨(hvSlice t ht).1, (hvSlice t ht).2.2⟩) htime_diff_c2,
    fun W hW p hp ↦ ?_⟩
  obtain ⟨hp1, hp2⟩ := (mem_closure_parabolicCylinder_iff hT).mp hp
  have hp_eq : W p = (fun x ↦ W (ofCoords x p.time)) p.space := by simp
  rw [hp_eq]
  exact hD.eqOn_of_isClassicalScreenedNeumannSolution hlam
    (hW p.time hp2) (hvSlice p.time hp2).2.1 hp1

end EllipticNeumannSchauder

/-! ### Section 2: Ladyženskaja–Solonnikov–Ural'ceva Parabolic Neumann Schauder Regularity -/

section ParabolicNeumannSchauder

/-- **Ladyženskaja–Solonnikov–Ural'ceva parabolic Neumann Schauder regularity**
(Ladyženskaja–Solonnikov–Ural'ceva 1968, Ch. IV, §5, Theorem 5.3;
`\label{thm:pes-lsu-parabolic-neumann-schauder}`): on every smooth $C^{2,\theta}$ Neumann domain $D$
in $\mathbb{R}^n$ with $0 < \delta \le \theta$, $T > 0$, and $\delta$-Hölder regular coefficients
$(b, c)$, there exists a uniform Schauder constant $C_{\mathrm{par}} \ge 0$ such that every
forcing $f \in C^{\delta,\delta/2}(\overline{Q_T})$ and Neumann-compatible initial datum
$u_0 \in C^{2,\delta}(\overline{\Omega})$ ($\langle \nabla u_0, \nu \rangle = 0$ on
$\partial\Omega$) admit a classical parabolic Neumann solution
$u \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ satisfying
$\|u\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_T})} \le
C_{\mathrm{par}} (\|u_0\|_{C^{2,\delta}(\overline{\Omega})} +
\|f\|_{C^{\delta,\delta/2}(\overline{Q_T})})$.
-/
theorem parabolic_neumann_schauder {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder δ D.interiorSet T f →
        MemSpatialC2Holder δ D.interiorSet u₀ →
        (∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder δ D.interiorSet T u ∧
            IsClassicalParabolicNeumannSolution D T b c f u₀ u ∧
            parabolicC21HolderNorm δ D.interiorSet T u ≤
              C_par * (spatialC2HolderNorm δ D.interiorSet u₀ +
                parabolicHolderNorm δ D.interiorSet T f) := by
  have hDδ : IsSmoothNeumannDomain δ D := hD.mono_exponent hδ0 hδθ
  have hδ1 : δ < 1 := hδθ.trans_lt hD.theta_lt_one
  exact parabolic_neumann_schauder_same_exponent (α := (⟨δ, hδ0.le⟩ : NNReal))
    (NNReal.coe_lt_coe.mp hδ0) (NNReal.coe_lt_coe.mp hδ1) hT hDδ hbc

/-- **Existence, uniqueness, and Schauder estimate for the parabolic Neumann problem**: combines
`parabolic_neumann_schauder` with (under standard Lean axioms) $L^2$ Gronwall uniqueness
(`IsSmoothNeumannDomain.eqOn_of_isClassicalParabolicNeumannSolution`). -/
theorem parabolic_neumann_existsUnique {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder δ D.interiorSet T f →
        MemSpatialC2Holder δ D.interiorSet u₀ →
        (∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder δ D.interiorSet T u ∧
            IsClassicalParabolicNeumannSolution D T b c f u₀ u ∧
            parabolicC21HolderNorm δ D.interiorSet T u ≤
              C_par * (spatialC2HolderNorm δ D.interiorSet u₀ +
                parabolicHolderNorm δ D.interiorSet T f) ∧
            ∀ v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
              MemParabolicC21Holder δ D.interiorSet T v →
              IsClassicalParabolicNeumannSolution D T b c f u₀ v →
              EqOn v u (closure (parabolicCylinder D.interiorSet T)) := by
  obtain ⟨C_par, hC_nn, hsol⟩ := parabolic_neumann_schauder hD hδ0 hδθ hT hbc
  refine ⟨C_par, hC_nn, fun f u₀ hf hu₀ hcompat ↦ ?_⟩
  obtain ⟨u, hu_reg, hu_sol, hu_est⟩ := hsol f u₀ hf hu₀ hcompat
  exact ⟨u, hu_reg, hu_sol, hu_est,
    fun v hv_reg hv_sol ↦
      hD.eqOn_of_isClassicalParabolicNeumannSolution hbc hv_reg hu_reg hv_sol hu_sol⟩

/-- **Quantitative Lipschitz stability of parabolic Neumann solutions**: there exists a uniform
constant $C_{\mathrm{par}} \ge 0$ depending only on $(D, \theta, \delta, T, b, c)$ such that any
two $C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ classical parabolic Neumann solutions $u_1, u_2$
with data $(f_1, u_{01})$ and $(f_2, u_{02})$ whose differences satisfy the Hölder regularity and
compatibility hypotheses admit a difference representative
$w \in C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ agreeing with $u_1 - u_2$ on $\overline{Q_T}$ with
$\|w\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_T})} \le
C_{\mathrm{par}} (\|u_{01} - u_{02}\|_{C^{2,\delta}} + \|f_1 - f_2\|_{C^{\delta,\delta/2}})$
and in particular uniform pointwise bound
$|u_1(p) - u_2(p)| \le
C_{\mathrm{par}} (\|u_{01} - u_{02}\|_{C^{2,\delta}} + \|f_1 - f_2\|_{C^{\delta,\delta/2}})$
on $\overline{Q_T}$. -/
theorem parabolic_neumann_lipschitz_stability {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ {f₁ f₂ u₁ u₂ : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
        {u₀₁ u₀₂ : EuclideanSpace ℝ (Fin n) → ℝ},
        MemParabolicHolder δ D.interiorSet T (fun p ↦ f₁ p - f₂ p) →
        MemSpatialC2Holder δ D.interiorSet (fun x ↦ u₀₁ x - u₀₂ x) →
        (∀ x ∈ D.boundarySet,
          ⟪gradient (fun y ↦ u₀₁ y - u₀₂ y) x, D.outwardNormal x⟫_ℝ = 0) →
        MemParabolicC21Holder δ D.interiorSet T u₁ →
        MemParabolicC21Holder δ D.interiorSet T u₂ →
        IsClassicalParabolicNeumannSolution D T b c f₁ u₀₁ u₁ →
        IsClassicalParabolicNeumannSolution D T b c f₂ u₀₂ u₂ →
        ∃ w : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder δ D.interiorSet T w ∧
            EqOn (fun p ↦ u₁ p - u₂ p) w (closure (parabolicCylinder D.interiorSet T)) ∧
            parabolicC21HolderNorm δ D.interiorSet T w ≤
              C_par * (spatialC2HolderNorm δ D.interiorSet (fun x ↦ u₀₁ x - u₀₂ x) +
                parabolicHolderNorm δ D.interiorSet T (fun p ↦ f₁ p - f₂ p)) ∧
            ∀ p ∈ closure (parabolicCylinder D.interiorSet T),
              |u₁ p - u₂ p| ≤
                C_par * (spatialC2HolderNorm δ D.interiorSet (fun x ↦ u₀₁ x - u₀₂ x) +
                  parabolicHolderNorm δ D.interiorSet T (fun p ↦ f₁ p - f₂ p)) := by
  obtain ⟨C_par, hC_nn, hsol⟩ := parabolic_neumann_schauder hD hδ0 hδθ hT hbc
  refine ⟨C_par, hC_nn,
    fun {f₁ f₂ u₁ u₂ u₀₁ u₀₂} hf_diff hu₀_diff hcompat hu₁_reg hu₂_reg hu₁_sol hu₂_sol ↦ ?_⟩
  obtain ⟨w, hw_reg, hw_sol, hw_est⟩ := hsol _ _ hf_diff hu₀_diff hcompat
  set Ω := D.interiorSet
  obtain ⟨_, _, _, hdiff₁, _, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hu₁_sol
  obtain ⟨_, _, _, hdiff₂, _, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hu₂_sol
  obtain ⟨_, _, _, hdiffw, _, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp hw_sol
  let z : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ (u₁ p - u₂ p) - w p
  let z_dt : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
    fun p ↦ (parabolicTimeDeriv u₁ p - parabolicTimeDeriv u₂ p) - parabolicTimeDeriv w p
  have hz_sol : IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 0) (fun _ ↦ 0) z := by
    have hsub := (hu₁_sol.sub hu₂_sol).sub hw_sol
    have hf0 : (fun p ↦ (f₁ p - f₂ p) - (f₁ p - f₂ p)) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    have hu0 : (fun x ↦ (u₀₁ x - u₀₂ x) - (u₀₁ x - u₀₂ x)) = fun _ ↦ 0 := funext fun _ ↦ sub_self _
    rwa [hf0, hu0] at hsub
  have hdt1 := hu₁_reg.memParabolicHolder_timeDeriv
  have hdt2 := hu₂_reg.memParabolicHolder_timeDeriv
  have hdtw := hw_reg.memParabolicHolder_timeDeriv
  have hz_zero : EqOn z 0 (closure (parabolicCylinder Ω T)) :=
    hD.eqOn_zero_of_isClassicalParabolicNeumannSolution hbc hz_sol
      (((memParabolicHolder_iff.mp hdt1).2.2.1.sub (memParabolicHolder_iff.mp hdt2).2.2.1).sub
        (memParabolicHolder_iff.mp hdtw).2.2.1)
      (M_w := parabolicHolderNorm δ Ω T u₁ + parabolicHolderNorm δ Ω T u₂ +
        parabolicHolderNorm δ Ω T w)
      (M_dt := parabolicHolderNorm δ Ω T (parabolicTimeDeriv u₁) +
        parabolicHolderNorm δ Ω T (parabolicTimeDeriv u₂) +
        parabolicHolderNorm δ Ω T (parabolicTimeDeriv w))
      (fun x hx t ht ↦ by
        have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T) :=
          (mem_closure_parabolicCylinder_iff hT).mpr
            (by rw [space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩)
        have h12 : |u₁ (ofCoords x t) - u₂ (ofCoords x t)| ≤
            parabolicHolderNorm δ Ω T u₁ + parabolicHolderNorm δ Ω T u₂ :=
          (abs_sub _ _).trans (add_le_add
            (abs_le_parabolicHolderNorm hu₁_reg.memParabolicHolder hp)
            (abs_le_parabolicHolderNorm hu₂_reg.memParabolicHolder hp))
        exact (abs_sub _ _).trans
          (add_le_add h12 (abs_le_parabolicHolderNorm hw_reg.memParabolicHolder hp)))
      (fun x hx t ht ↦ by
        have hp : ofCoords x t ∈ closure (parabolicCylinder Ω T) :=
          (mem_closure_parabolicCylinder_iff hT).mpr
            (by rw [space_ofCoords, time_ofCoords]; exact ⟨hx, ht⟩)
        have h12 : |parabolicTimeDeriv u₁ (ofCoords x t) - parabolicTimeDeriv u₂ (ofCoords x t)| ≤
            parabolicHolderNorm δ Ω T (parabolicTimeDeriv u₁) +
              parabolicHolderNorm δ Ω T (parabolicTimeDeriv u₂) :=
          (abs_sub _ _).trans (add_le_add
            (abs_le_parabolicHolderNorm hdt1 hp) (abs_le_parabolicHolderNorm hdt2 hp))
        exact (abs_sub _ _).trans (add_le_add h12 (abs_le_parabolicHolderNorm hdtw hp)))
      (fun x hx t ht ↦ by
        have h1 := (hdiff₁ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        have h2 := (hdiff₂ x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        have hw' := (hdiffw x hx t ⟨ht.1, ht.2.le⟩).hasDerivAt
        simpa [z, z_dt, parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords] using
          (h1.fun_sub h2).fun_sub hw')
  have heq : EqOn (fun p ↦ u₁ p - u₂ p) w (closure (parabolicCylinder Ω T)) :=
    fun p hp ↦ sub_eq_zero.mp (hz_zero hp)
  have hw_le_c21 : parabolicHolderNorm δ Ω T w ≤ parabolicC21HolderNorm δ Ω T w := by
    rw [parabolicHolderNorm_apply, parabolicC21HolderNorm_apply]
    have hfin := (memParabolicC21Holder_iff.mp hw_reg).2.2.2.2.2.2.2.2.2
    rw [parabolicC21HolderENorm_apply] at hfin ⊢
    exact ENNReal.toReal_mono hfin.ne ((le_self_add.trans le_self_add).trans le_self_add)
  refine ⟨w, hw_reg, heq, hw_est, fun p hp ↦ ?_⟩
  have hp_eq : u₁ p - u₂ p = w p := heq hp
  rw [hp_eq]
  exact ((abs_le_parabolicHolderNorm hw_reg.memParabolicHolder hp).trans hw_le_c21).trans hw_est

/-- **Unit-ball specialization of parabolic Neumann Schauder existence and uniqueness**: for every
$n \ge 2$, $0 < \delta \le \theta < 1$, $T > 0$, and $\delta$-Hölder regular coefficients $(b, c)$
on $\overline{B(0, 1) \times (0, T)}$, the parabolic Neumann problem is uniquely solvable in
$C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times [0, T])$ with a uniform Schauder bound. -/
theorem parabolic_neumann_unitBall_existsUnique {n : ℕ} {θ δ T : ℝ} (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hθ1 : θ < 1) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ (unitBallNeumannDomain n).interiorSet T b c) :
    ∃ C_par : ℝ, 0 ≤ C_par ∧
      ∀ (f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ)
        (u₀ : EuclideanSpace ℝ (Fin n) → ℝ),
        MemParabolicHolder δ (unitBallNeumannDomain n).interiorSet T f →
        MemSpatialC2Holder δ (unitBallNeumannDomain n).interiorSet u₀ →
        (∀ x ∈ (unitBallNeumannDomain n).boundarySet,
          ⟪gradient u₀ x, (unitBallNeumannDomain n).outwardNormal x⟫_ℝ = 0) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder δ (unitBallNeumannDomain n).interiorSet T u ∧
            IsClassicalParabolicNeumannSolution (unitBallNeumannDomain n) T b c f u₀ u ∧
            parabolicC21HolderNorm δ (unitBallNeumannDomain n).interiorSet T u ≤
              C_par * (spatialC2HolderNorm δ (unitBallNeumannDomain n).interiorSet u₀ +
                parabolicHolderNorm δ (unitBallNeumannDomain n).interiorSet T f) ∧
            ∀ v : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
              MemParabolicC21Holder δ (unitBallNeumannDomain n).interiorSet T v →
              IsClassicalParabolicNeumannSolution (unitBallNeumannDomain n) T b c f u₀ v →
              EqOn v u (closure (parabolicCylinder (unitBallNeumannDomain n).interiorSet T)) :=
  parabolic_neumann_existsUnique
    (isSmoothNeumannDomain_unitBallNeumannDomain hn (hδ0.trans_le hδθ) hθ1) hδ0 hδθ hT hbc

/-- **Global-to-interior regularity transfer**: every compatible parabolic Neumann solution produced
by `parabolic_neumann_schauder` automatically belongs to the interior-in-time parabolic Schauder
space `MemParabolicInteriorC21Holder δ D.interiorSet T u`. -/
theorem parabolic_neumann_schauder_implies_interior {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ) (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c)
    (hf : MemParabolicHolder δ D.interiorSet T f)
    (hu₀ : MemSpatialC2Holder δ D.interiorSet u₀)
    (hcompat : ∀ x ∈ D.boundarySet, ⟪gradient u₀ x, D.outwardNormal x⟫_ℝ = 0) :
    ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
      MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
        IsClassicalParabolicNeumannSolution D T b c f u₀ u := by
  obtain ⟨_, _, hsol⟩ := parabolic_neumann_schauder hD hδ0 hδθ hT hbc
  obtain ⟨u, hu_reg, hu_sol, _⟩ := hsol f u₀ hf hu₀ hcompat
  exact ⟨u, hu_reg.memParabolicInteriorC21Holder, hu_sol⟩

end ParabolicNeumannSchauder

/-! ### Section 3: Interior-in-Time Parabolic Neumann Smoothing -/

section ParabolicInteriorSmoothing

/-- **Interior-in-time parabolic Neumann Schauder smoothing** (Ladyženskaja–Solonnikov–Ural'ceva
1968, Ch. IV, §10; Lunardi 1995, Ch. 3; `\label{thm:pes-lsu-parabolic-interior-smoothing}`(a)): on
every smooth $C^{2,\theta}$ Neumann domain $D$ in $\mathbb{R}^n$ with $0 < \delta \le \theta$,
$T > 0$, and $\delta$-Hölder regular coefficients $(b, c)$, there exists a nonnegative function
$C_{\mathrm{int}} : (0, T) \to [0, \infty)$ such that every forcing
$f \in C^{\delta,\delta/2}(\overline{Q_T})$ and every continuous initial datum
$u_0 \in C^0(\overline{\Omega})$ (without boundary compatibility) admit a classical parabolic
Neumann solution $u \in C(\overline{Q_T}) \cap C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times
(0, T))$ satisfying for every $\tau \in (0, T)$ the quantitative interior Schauder estimate
$\|u(\cdot, \cdot + \tau)\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_{T - \tau}})} \le
C_{\mathrm{int}}(\tau) (\|u_0\|_{C^0(\overline{\Omega})} +
\|f\|_{C^{\delta,\delta/2}(\overline{Q_T})})$.
-/
theorem parabolic_neumann_interior_smoothing {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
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
                  parabolicHolderNorm δ D.interiorSet T f) :=
  parabolic_neumann_interior_smoothing_proof hD hδ0 hδθ hT hbc

/-- **Homogeneous-source interior-in-time parabolic Neumann smoothing**: specializes
`parabolic_neumann_interior_smoothing` to $f \equiv 0$, yielding the quantitative semigroup
smoothing estimate $\|u(\cdot, \cdot + \tau)\|_{C^{2+\delta, 1+\delta/2}(\overline{Q_{T - \tau}})}
\le C_{\mathrm{int}}(\tau) \|u_0\|_{C^0(\overline{\Omega})}$ for every continuous initial datum
$u_0 \in C^0(\overline{\Omega})$. -/
theorem parabolic_neumann_interior_smoothing_zero_source {n : ℕ} {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ ≤ θ)
    (hT : 0 < T)
    {b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n)}
    {c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hbc : IsHolderRegularParabolicCoeffs δ D.interiorSet T b c) :
    ∃ C_int : ℝ → ℝ, (∀ τ ∈ Ioo (0 : ℝ) T, 0 ≤ C_int τ) ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        ContinuousOn u₀ (closure D.interiorSet) →
        ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
            IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 0) u₀ u ∧
            ∀ τ ∈ Ioo (0 : ℝ) T,
              parabolicC21HolderNorm δ D.interiorSet (T - τ) (fun p ↦ u (timeShift τ p)) ≤
                C_int τ * spatialC0Norm D.interiorSet u₀ := by
  obtain ⟨C_int, hC_nn, hsol⟩ := parabolic_neumann_interior_smoothing hD hδ0 hδθ hT hbc
  have hf0 : MemParabolicHolder δ D.interiorSet T (fun _ ↦ 0) :=
    MemParabolicHolder.of_contDiff hδ0 (hδθ.trans_lt hD.theta_lt_one) hT hD.isBounded contDiff_const
  have hnorm0 : parabolicHolderNorm δ D.interiorSet T (fun _ ↦ 0) = 0 :=
    parabolicHolderNorm_zero δ D.interiorSet T
  refine ⟨C_int, hC_nn, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨u, hu_int, hu_sol, hu_est⟩ := hsol (fun _ ↦ 0) u₀ hf0 hu₀
  refine ⟨u, hu_int, hu_sol, fun τ hτ ↦ ?_⟩
  simpa only [hnorm0, add_zero] using hu_est τ hτ

end ParabolicInteriorSmoothing

/-! ### Section 4: Neumann-Compatible $C^{2,\delta}$ Initial Approximation -/

section NeumannCompatibleApproximation

/-- **Neumann-compatible $C^{2,\delta}$ approximation of nonnegative $C^\theta$ initial data**
(Lunardi 1995, Ch. 3; Ladyženskaja–Solonnikov–Ural'ceva 1968, Ch. IV, §10;
`\label{thm:pes-lsu-parabolic-interior-smoothing}`(b)): on every smooth $C^{2,\theta}$ Neumann
domain $D$ in $\mathbb{R}^n$ with $0 < \delta < \theta < 1$, there exists a constant
$C_{\mathrm{app}} \ge 1$ such that every nonnegative $u_0 \in C^\theta(\overline{\Omega})$ admits a
sequence $u_{0m} \in C^{2,\delta}(\overline{\Omega})$ satisfying
$\langle \nabla u_{0m}, \nu \rangle = 0$ on $\partial\Omega$,
$0 \le u_{0m}(x) \le \|u_0\|_{C^0(\overline{\Omega})}$ on $\overline{\Omega}$,
$\|u_{0m}\|_{C^\delta(\overline{\Omega})} \le
C_{\mathrm{app}} \|u_0\|_{C^\theta(\overline{\Omega})}$,
and uniform convergence $u_{0m} \to u_0$ on $\overline{\Omega}$. -/
theorem neumann_compatible_holder_approximation {n : ℕ} {θ δ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ < θ) :
    ∃ C_app : ℝ, 1 ≤ C_app ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialHolder θ D.interiorSet u₀ →
        (∀ x ∈ closure D.interiorSet, 0 ≤ u₀ x) →
        ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ m : ℕ, MemSpatialC2Holder δ D.interiorSet (u₀_seq m)) ∧
          (∀ m : ℕ, ∀ x ∈ D.boundarySet,
            ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0) ∧
          (∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
            0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ spatialC0Norm D.interiorSet u₀) ∧
          (∀ m : ℕ, spatialHolderNorm δ D.interiorSet (u₀_seq m) ≤
            C_app * spatialHolderNorm θ D.interiorSet u₀) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ x ∈ closure D.interiorSet, |u₀_seq m x - u₀ x| < ε :=
  neumann_compatible_holder_approximation_proof hD hδ0 hδθ

/-- **Unit-ball specialization of Neumann-compatible $C^{2,\delta}$ approximation**: for every
$n \ge 2$ and $0 < \delta < \theta < 1$, every nonnegative $u_0 \in C^\theta(\overline{B(0, 1)})$
admits a uniformly convergent sequence of nonnegative Neumann-compatible
$u_{0m} \in C^{2,\delta}(\overline{B(0, 1)})$ preserving the $C^0$ ceiling and uniformly bounded in
$C^\delta(\overline{B(0, 1)})$. -/
theorem neumann_compatible_holder_approximation_unitBall {n : ℕ} {θ δ : ℝ} (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδθ : δ < θ) (hθ1 : θ < 1) :
    ∃ C_app : ℝ, 1 ≤ C_app ∧
      ∀ u₀ : EuclideanSpace ℝ (Fin n) → ℝ,
        MemSpatialHolder θ (unitBallNeumannDomain n).interiorSet u₀ →
        (∀ x ∈ closure (unitBallNeumannDomain n).interiorSet, 0 ≤ u₀ x) →
        ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
          (∀ m : ℕ, MemSpatialC2Holder δ (unitBallNeumannDomain n).interiorSet (u₀_seq m)) ∧
          (∀ m : ℕ, ∀ x ∈ (unitBallNeumannDomain n).boundarySet,
            ⟪gradient (u₀_seq m) x, (unitBallNeumannDomain n).outwardNormal x⟫_ℝ = 0) ∧
          (∀ m : ℕ, ∀ x ∈ closure (unitBallNeumannDomain n).interiorSet,
            0 ≤ u₀_seq m x ∧
              u₀_seq m x ≤ spatialC0Norm (unitBallNeumannDomain n).interiorSet u₀) ∧
          (∀ m : ℕ, spatialHolderNorm δ (unitBallNeumannDomain n).interiorSet (u₀_seq m) ≤
            C_app * spatialHolderNorm θ (unitBallNeumannDomain n).interiorSet u₀) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
            ∀ x ∈ closure (unitBallNeumannDomain n).interiorSet, |u₀_seq m x - u₀ x| < ε :=
  neumann_compatible_holder_approximation
    (isSmoothNeumannDomain_unitBallNeumannDomain hn (hδ0.trans hδθ) hθ1) hδ0 hδθ

end NeumannCompatibleApproximation

end TauCeti.PDE
