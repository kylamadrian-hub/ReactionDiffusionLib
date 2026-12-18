module

public import PaperLib.Analysis.Holder.BoundaryC1Holder
public import PaperLib.Analysis.Holder.HarmonicC1Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Boundary Traces, Normal Derivatives, and Mean-Zero Subspaces for `C^{1,α}`

This module connects interior `C^{1,α}(\overline{U}; F)` spaces (`HolderPotential.ClosureC1Holder`)
to boundary `C^{1,α}(\partial\Omega)` spaces (`HolderPotential.BoundaryC1Holder`) on bounded `C¹`
and `C^{1,α}` domains, defines the trace and normal-derivative continuous linear operators,
constructs the continuous boundary integral functional with respect to
`TauCeti.PDE.euclideanSurfaceMeasure`, and defines the closed Banach subspace
`HolderPotential.BoundaryC1HolderZero α Ω` of mean-zero boundary `C^{1,α}` functions.

## Main declarations

* `HolderPotential.hasFDerivWithinAt_closure_of_closureC1Holder`: Fréchet differentiability of
  `u.extZero` within `closure U` at every point of `closure U` for `C¹` domains `U`.
* `HolderPotential.BoundaryC1Holder.ofClosureC1HolderCLM`: continuous linear trace map
  `ClosureC1Holder α Ω ℝ →L[ℝ] BoundaryC1Holder α Ω`.
* `HolderPotential.ClosureC1Holder.normalDerivCLM`: continuous linear outward normal derivative
  `ClosureC1Holder α Ω ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ`.
* `HolderPotential.HarmonicClosureC1Holder.boundaryTraceCLM`,
  `HolderPotential.HarmonicClosureC1Holder.normalDerivCLM`: boundary trace and normal derivative
  operators on `HarmonicClosureC1Holder α Ω`.
* `HolderPotential.holderBoundaryIntegralCLM`, `HolderPotential.boundaryIntegralCLM`: continuous
  linear boundary integral functionals against `TauCeti.PDE.euclideanSurfaceMeasure Ω`.
* `HolderPotential.boundaryC1HolderZeroSubmodule`,
  `HolderPotential.isClosed_boundaryC1HolderZeroSubmodule`,
  `HolderPotential.BoundaryC1HolderZero`: Banach subspace `C^{1,α}_0(\partial\Omega)` of
  mean-zero `C^{1,α}` boundary functions.
* `HolderPotential.exists_nontrivial_boundaryC1Holder_ball`,
  `HolderPotential.exists_nontrivial_boundaryC1HolderZero_ball`: non-degenerate and strictness
  witnesses on the unit ball.

## Source correspondence

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 4 and 6.
-/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

section BoundaryDifferentiability

private lemma norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → F} {C : ℝ}
    (hc : ContinuousOn g (Icc 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : F, HasDerivAt g d t ∧ ‖d‖ ≤ C) :
    ‖g 1 - g 0‖ ≤ C := by
  have hseg : ∀ δ ∈ Ioo (0 : ℝ) (1 / 2), ‖g (1 - δ) - g δ‖ ≤ C * (1 - 2 * δ) := by
    intro δ ⟨hδ0, hδhalf⟩
    have hle : δ ≤ 1 - δ := by linarith
    have hsub : Icc δ (1 - δ) ⊆ Icc 0 1 := Icc_subset_Icc hδ0.le (by linarith)
    have hIoo : Ico δ (1 - δ) ⊆ Ioo 0 1 := fun t ⟨ht1, ht2⟩ ↦
      ⟨lt_of_lt_of_le hδ0 ht1, lt_of_lt_of_le ht2 (by linarith)⟩
    classical
    let g' : ℝ → F := fun t ↦ if ht : t ∈ Ioo (0 : ℝ) 1 then (hd t ht).choose else 0
    have hg'_deriv : ∀ t ∈ Ico δ (1 - δ), HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦ by
      have hti : t ∈ Ioo (0 : ℝ) 1 := hIoo ht
      simp only [g', hti, ↓reduceDIte]
      exact (hd t hti).choose_spec.1.hasDerivWithinAt
    have hg'_norm : ∀ t ∈ Ico δ (1 - δ), ‖g' t‖ ≤ C := fun t ht ↦ by
      have hti : t ∈ Ioo (0 : ℝ) 1 := hIoo ht
      simp only [g', hti, ↓reduceDIte]
      exact (hd t hti).choose_spec.2
    have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment
      (hc.mono hsub) hg'_deriv hg'_norm (1 - δ) (right_mem_Icc.mpr hle)
    refine hmv.trans_eq ?_
    ring
  have hlim_sub : Tendsto (fun δ : ℝ ↦ g (1 - δ) - g δ) (𝓝[>] 0) (𝓝 (g 1 - g 0)) := by
    have ht1 : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝[Icc 0 1] 1) := by
      rw [tendsto_nhdsWithin_iff]
      have ht1' : Tendsto (fun δ : ℝ ↦ 1 - δ) (𝓝[>] 0) (𝓝 ((1 : ℝ) - 0)) :=
        (continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
      rw [sub_zero] at ht1'
      refine ⟨ht1', ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with
        δ hδ1 hδ0
      exact ⟨by linarith [mem_Iio.mp hδ1], by linarith [mem_Ioi.mp hδ0]⟩
    have ht0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with
        δ hδ1 hδ0
      exact ⟨(mem_Ioi.mp hδ0).le, (mem_Iio.mp hδ1).le⟩
    exact ((hc 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht1).sub
      ((hc 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp ht0)
  have hlim_rhs : Tendsto (fun δ : ℝ ↦ C * (1 - 2 * δ)) (𝓝[>] 0) (𝓝 C) := by
    have hcont : ContinuousAt (fun δ : ℝ ↦ C * (1 - 2 * δ)) 0 :=
      continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
    simpa only [mul_zero, sub_zero, mul_one] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ‖g (1 - δ) - g δ‖ ≤ C * (1 - 2 * δ) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      self_mem_nhdsWithin] with δ hδ1 hδ0
    exact hseg δ ⟨hδ0, hδ1⟩
  exact le_of_tendsto_of_tendsto hlim_sub.norm hlim_rhs hev

private lemma norm_sub_mem_closure_le_of_segment_grad_bound {n : ℕ} {α : ℝ≥0} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U V₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 0 < n) (hU : TauCeti.PDE.IsC1Domain hn U) (u : ClosureC1Holder α U F)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (hV₀ : IsOpen V₀)
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U₀ : Set (EuclideanSpace ℝ (Fin n))}
    (hΨVU : MapsTo Ψ V₀ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hR : RightInvOn Ψ Φ V₀) (hchart : ∀ x ∈ U₀, x ∈ U ↔ 0 < Φ x ⟨0, hn⟩)
    {KΨ η : ℝ} (hη : 0 ≤ η)
    (hΨ_norm : ∀ q ∈ V₀, ‖fderiv ℝ Ψ q‖ ≤ KΨ)
    {a b : EuclideanSpace ℝ (Fin n)} (hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ∈ V₀)
    (hseg_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((1 - t) • a + t • b) ⟨0, hn⟩)
    (ha_coord : 0 ≤ a ⟨0, hn⟩) (hb_coord : 0 ≤ b ⟨0, hn⟩)
    (hgrad_close : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∀ hmem : Ψ ((1 - t) • a + t • b) ∈ closure U,
        ‖u.gradHolder ⟨Ψ ((1 - t) • a + t • b), hmem⟩ - L‖ ≤ η) :
    ‖(u.extZero (Ψ b) - L (Ψ b)) - (u.extZero (Ψ a) - L (Ψ a))‖ ≤ η * KΨ * ‖b - a‖ := by
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he0_0 : e0 ⟨0, hn⟩ = 1 := by simp [e0]
  let q : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • a + t • b
  have hq_cont : Continuous q :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hΨ_cont : ContinuousOn Ψ V₀ := hΨcd.continuousOn
  have hΨq_cont : ContinuousOn (fun t ↦ Ψ (q t)) (Icc 0 1) :=
    hΨ_cont.comp hq_cont.continuousOn hseg_mem
  have hΨ_cl : ∀ p ∈ V₀, 0 ≤ p ⟨0, hn⟩ → Ψ p ∈ closure U := by
    intro p hp hp0
    rw [Metric.mem_closure_iff]
    intro r hr
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV₀ p hp
    have hcontAt : ContinuousAt Ψ p := hΨ_cont.continuousAt (hV₀.mem_nhds hp)
    obtain ⟨ρ, hρ, hΨball⟩ := Metric.continuousAt_iff.mp hcontAt r hr
    let s : ℝ := min (δ / 2) (ρ / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos hρ)
    let p' := p + s • e0
    have hp'_dist : dist p' p = s := by
      rw [dist_eq_norm, show p' - p = s • e0 by simp [p'], norm_smul,
        Real.norm_of_nonneg hs_pos.le, show ‖e0‖ = 1 by simp [e0], mul_one]
    have hp'V : p' ∈ V₀ :=
      hball (by rw [mem_ball, hp'_dist]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hp'_coord : 0 < p' ⟨0, hn⟩ := by
      simp only [p', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
      linarith
    have hp'_U : Ψ p' ∈ U := (hchart (Ψ p') (hΨVU hp'V)).mpr (by rwa [hR hp'V])
    refine ⟨Ψ p', hp'_U, ?_⟩
    rw [dist_comm]
    exact hΨball (by rw [hp'_dist]; exact (min_le_right _ _).trans_lt (half_lt_self hρ))
  have hΨq_cl : ∀ t ∈ Icc (0 : ℝ) 1, Ψ (q t) ∈ closure U := by
    intro t ht
    have hcoord : 0 ≤ q t ⟨0, hn⟩ := by
      simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha_coord) (mul_nonneg ht.1 hb_coord)
    exact hΨ_cl (q t) (hseg_mem t ht) hcoord
  have hu_cont : ContinuousOn u.extZero (closure U) := by
    have hcoe : Continuous fun z : closure U ↦ u z := u.valHolder.continuous
    exact continuousOn_iff_continuous_domRestrict.mpr (by
      refine hcoe.congr fun z ↦ ?_
      change u z = u.extZero z.1
      rw [u.extZero_of_mem z.2])
  let g : ℝ → F := fun t ↦ u.extZero (Ψ (q t)) - L (Ψ (q t))
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hu_cont.comp hΨq_cont hΨq_cl).sub (L.continuous.comp_continuousOn hΨq_cont)
  have hq0 : q 0 = a := by simp [q]
  have hq1 : q 1 = b := by simp [q]
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ d : F, HasDerivAt g d t ∧ ‖d‖ ≤ η * KΨ * ‖b - a‖ := by
    intro t ht
    have hqtV : q t ∈ V₀ := hseg_mem t (Ioo_subset_Icc_self ht)
    have hΨqtU : Ψ (q t) ∈ U := (hchart (Ψ (q t)) (hΨVU hqtV)).mpr (by
      rw [hR hqtV]; exact hseg_pos t ht)
    have hΨqt_int : Ψ (q t) ∈ interior U := hU.isOpen.interior_eq.symm ▸ hΨqtU
    have hΨqt_cl : Ψ (q t) ∈ closure U := hΨq_cl t (Ioo_subset_Icc_self ht)
    have hq_d : HasDerivAt q (b - a) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • a) (-a) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
      have h2 : HasDerivAt (fun s : ℝ ↦ s • b) b t := by
        simpa using (hasDerivAt_id t).smul_const b
      exact (h1.add h2).congr_deriv (by rw [add_comm, ← sub_eq_add_neg])
    have hΨ_d : HasFDerivAt Ψ (fderiv ℝ Ψ (q t)) (q t) :=
      ((hΨcd.contDiffAt (hV₀.mem_nhds hqtV)).differentiableAt one_ne_zero).hasFDerivAt
    have hΨq_d : HasDerivAt (fun s ↦ Ψ (q s)) (fderiv ℝ Ψ (q t) (b - a)) t :=
      hΨ_d.comp_hasDerivAt t hq_d
    have hu_d : HasFDerivAt u.extZero (u.gradHolder ⟨Ψ (q t), hΨqt_cl⟩) (Ψ (q t)) :=
      u.hasFDerivAt_extZero hΨqt_int
    have hdiff : HasDerivAt g
        ((u.gradHolder ⟨Ψ (q t), hΨqt_cl⟩ - L) (fderiv ℝ Ψ (q t) (b - a))) t := by
      have hg1 := hu_d.comp_hasDerivAt t hΨq_d
      have hg2 := L.hasFDerivAt.comp_hasDerivAt t hΨq_d
      exact (hg1.sub hg2).congr_deriv (by simp)
    refine ⟨_, hdiff, ?_⟩
    calc
      ‖(u.gradHolder ⟨Ψ (q t), hΨqt_cl⟩ - L) (fderiv ℝ Ψ (q t) (b - a))‖
        ≤ ‖u.gradHolder ⟨Ψ (q t), hΨqt_cl⟩ - L‖ * ‖fderiv ℝ Ψ (q t) (b - a)‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖u.gradHolder ⟨Ψ (q t), hΨqt_cl⟩ - L‖ * (‖fderiv ℝ Ψ (q t)‖ * ‖b - a‖) := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ η * (KΨ * ‖b - a‖) := by
            gcongr
            · exact hgrad_close t ht hΨqt_cl
            · exact hΨ_norm (q t) hqtV
      _ = η * KΨ * ‖b - a‖ := by ring
  have hmv := norm_sub_le_of_continuousOn_Icc_of_hasDerivAt_Ioo hg_cont hg_deriv
  simpa [g, hq0, hq1] using hmv

/-- For any `C¹` domain `U ⊆ ℝⁿ` and any `u ∈ ClosureC1Holder α U F`, the extension `u.extZero`
is Fréchet differentiable within `closure U` at every `x₀ ∈ closure U` with derivative
`u.gradHolder ⟨x₀, hx₀⟩`. -/
theorem hasFDerivWithinAt_closure_of_closureC1Holder
    {n : ℕ} {α : ℝ≥0} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hn : 0 < n)
    (hU : TauCeti.PDE.IsC1Domain hn U) (u : ClosureC1Holder α U F)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure U) :
    HasFDerivWithinAt u.extZero (u.gradHolder ⟨x₀, hx₀⟩) (closure U) x₀ := by
  by_cases hx₀_in : x₀ ∈ U
  · exact (u.hasFDerivAt_extZero (hU.isOpen.interior_eq.symm ▸ hx₀_in)).hasFDerivWithinAt
  · have hx₀_fr : x₀ ∈ frontier U := ⟨hx₀, by rwa [hU.isOpen.interior_eq]⟩
    obtain ⟨U₀, V₀, Φ, Ψ, hU₀, hV₀, hx₀U₀, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hchart⟩ :=
      (TauCeti.PDE.isC1Domain_iff hn U).mp hU |>.2.2.2 x₀ hx₀_fr
    let y₀ := Φ x₀
    let L := u.gradHolder ⟨x₀, hx₀⟩
    have hΨ_dcont : ContinuousOn (fderiv ℝ Ψ) V₀ :=
      hΨcd.continuousOn_fderiv_of_isOpen hV₀ le_rfl
    obtain ⟨δ₁, hδ₁, hballU₀⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀U₀
    obtain ⟨δ₂, hδ₂, hballV₀⟩ := Metric.isOpen_iff.mp hV₀ y₀ (hΦUV hx₀U₀)
    obtain ⟨KΦ₀, sΦ, hsΦ, hΦ_lip₀⟩ :=
      (hΦcd.contDiffAt (hU₀.mem_nhds hx₀U₀)).exists_lipschitzOnWith
    obtain ⟨KΨ₀, sΨ, hsΨ, hΨ_lip₀⟩ :=
      (hΨcd.contDiffAt (hV₀.mem_nhds (hΦUV hx₀U₀))).exists_lipschitzOnWith
    obtain ⟨ρ₁, hρ₁, hball_sΦ⟩ := Metric.mem_nhds_iff.mp hsΦ
    obtain ⟨ρ₂, hρ₂, hball_sΨ⟩ := Metric.mem_nhds_iff.mp hsΨ
    obtain ⟨MΨ, hMΨ_nonneg, hMΨ_ball⟩ :
        ∃ MΨ : ℝ, 0 ≤ MΨ ∧ ∃ ρ₃ > 0, ∀ q ∈ ball y₀ ρ₃, q ∈ V₀ ∧ ‖fderiv ℝ Ψ q‖ ≤ MΨ := by
      have hcont_at : ContinuousAt (fderiv ℝ Ψ) y₀ :=
        hΨ_dcont.continuousAt (hV₀.mem_nhds (hΦUV hx₀U₀))
      obtain ⟨ρ₃, hρ₃, hball₃⟩ := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
      refine ⟨‖fderiv ℝ Ψ y₀‖ + 1, by positivity, min ρ₃ δ₂, lt_min hρ₃ hδ₂, fun q hq ↦ ?_⟩
      refine ⟨hballV₀ (mem_ball.mpr ((mem_ball.mp hq).trans_le (min_le_right _ _))), ?_⟩
      have hdist := hball₃ ((mem_ball.mp hq).trans_le (min_le_left _ _))
      have hle : ‖fderiv ℝ Ψ q‖ - ‖fderiv ℝ Ψ y₀‖ ≤ 1 :=
        (norm_sub_norm_le _ _).trans (by rw [← dist_eq_norm]; exact hdist.le)
      linarith
    obtain ⟨ρ₃, hρ₃, hΨ_bound_ball⟩ := hMΨ_ball
    let KΦ : ℝ := (KΦ₀ : ℝ) + 1
    let KΨ : ℝ := MΨ + 1
    have hKΦ_pos : 0 < KΦ := by positivity
    have hKΨ_pos : 0 < KΨ := by positivity
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    let η : ℝ := ε / (3 * KΨ * KΦ + 1)
    have hη_pos : 0 < η := div_pos hε (by positivity)
    have hgrad_cont : ContinuousAt (fun z : closure U ↦ u.gradHolder z) ⟨x₀, hx₀⟩ :=
      u.gradHolder.continuous.continuousAt
    obtain ⟨δg, hδg, hball_g⟩ := Metric.continuousAt_iff.mp hgrad_cont η hη_pos
    let r₁ : ℝ := min (min (ρ₂ / 4) (ρ₃ / 4)) (min (δ₂ / 4) (δg / (4 * KΨ₀ + 4)))
    have hr₁_pos : 0 < r₁ := by positivity
    let r₀ : ℝ := min (min δ₁ ρ₁) (r₁ / (2 * KΦ))
    have hr₀_pos : 0 < r₀ := by positivity
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r₀, hr₀_pos, fun z hzx₀ hz_cl ↦ ?_⟩
    by_cases hzx : z = x₀
    · subst hzx; simp
    · have hz_ball_δ₁ : z ∈ ball x₀ δ₁ :=
        mem_ball.mpr ((mem_ball.mp hzx₀).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hzU₀ : z ∈ U₀ := hballU₀ hz_ball_δ₁
      have hz_sΦ : z ∈ sΦ :=
        hball_sΦ ((mem_ball.mp hzx₀).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hx₀_sΦ : x₀ ∈ sΦ := hball_sΦ (mem_ball_self hρ₁)
      have hz_dist_r : dist z x₀ < r₁ / (2 * KΦ) :=
        (mem_ball.mp hzx₀).trans_le (min_le_right _ _)
      have hs_le : dist (Φ z) y₀ ≤ KΦ₀ * dist z x₀ := hΦ_lip₀.dist_le_mul z hz_sΦ x₀ hx₀_sΦ
      let s : ℝ := ‖Φ z - y₀‖
      have hs_nonneg : 0 ≤ s := norm_nonneg _
      have hs_lt_r1 : s < r₁ := by
        change dist (Φ z) y₀ < r₁
        calc
          dist (Φ z) y₀ ≤ (KΦ₀ : ℝ) * dist z x₀ := hs_le
          _ ≤ KΦ * dist z x₀ := by gcongr; dsimp [KΦ]; linarith
          _ < KΦ * (r₁ / (2 * KΦ)) := mul_lt_mul_of_pos_left hz_dist_r hKΦ_pos
          _ = r₁ / 2 := by field_simp
          _ < r₁ := half_lt_self hr₁_pos
      have hs_le_KΦ : s ≤ KΦ * ‖z - x₀‖ := by
        calc
          s = dist (Φ z) y₀ := rfl
          _ ≤ (KΦ₀ : ℝ) * dist z x₀ := hs_le
          _ ≤ KΦ * dist z x₀ := by gcongr; dsimp [KΦ]; linarith
          _ = KΦ * ‖z - x₀‖ := by rw [dist_eq_norm]
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have he0_0 : e0 ⟨0, hn⟩ = 1 := by simp [e0]
      let p₀ : EuclideanSpace ℝ (Fin n) := y₀
      let p₁ : EuclideanSpace ℝ (Fin n) := y₀ + s • e0
      let p₂ : EuclideanSpace ℝ (Fin n) := Φ z + s • e0
      let p₃ : EuclideanSpace ℝ (Fin n) := Φ z
      have hcoord_nonneg : ∀ w ∈ U₀, w ∈ closure U → 0 ≤ Φ w ⟨0, hn⟩ := by
        intro w hwU₀ hw_cl
        by_contra hlt
        push Not at hlt
        let W := U₀ ∩ (fun v ↦ Φ v ⟨0, hn⟩) ⁻¹' Iio 0
        have hW : IsOpen W :=
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp_continuousOn
            hΦcd.continuousOn).isOpen_inter_preimage hU₀ isOpen_Iio
        obtain ⟨v, hvW, hvU⟩ := _root_.mem_closure_iff.mp hw_cl W hW ⟨hwU₀, hlt⟩
        have hpos : 0 < Φ v ⟨0, hn⟩ := (hchart v hvW.1).mp hvU
        have hneg : Φ v ⟨0, hn⟩ < 0 := hvW.2
        linarith
      have hp0_coord : 0 ≤ p₀ ⟨0, hn⟩ := hcoord_nonneg x₀ hx₀U₀ hx₀
      have hp3_coord : 0 ≤ p₃ ⟨0, hn⟩ := hcoord_nonneg z hzU₀ hz_cl
      have hp1_coord : 0 ≤ p₁ ⟨0, hn⟩ := by
        simp only [p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
        linarith
      have hp2_coord : 0 ≤ p₂ ⟨0, hn⟩ := by
        simp only [p₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
        linarith
      have hs_pos : 0 < s := by
        refine lt_of_le_of_ne hs_nonneg (Ne.symm fun hs0 ↦ hzx ?_)
        have hΦeq : Φ z = Φ x₀ := sub_eq_zero.mp (norm_eq_zero.mp hs0)
        calc
          z = Ψ (Φ z) := (hL hzU₀).symm
          _ = Ψ (Φ x₀) := congrArg Ψ hΦeq
          _ = x₀ := hL hx₀U₀
      have hp_dist : ∀ q ∈ closedBall y₀ (2 * r₁),
          dist q y₀ < ρ₂ ∧ dist q y₀ < ρ₃ ∧ dist q y₀ < δ₂ ∧ dist q y₀ ≤ δg / (2 * KΨ₀ + 2) := by
        intro q hq
        rw [mem_closedBall] at hq
        have hr1_ρ2 : r₁ ≤ ρ₂ / 4 := (min_le_left _ _).trans (min_le_left _ _)
        have hr1_ρ3 : r₁ ≤ ρ₃ / 4 := (min_le_left _ _).trans (min_le_right _ _)
        have hr1_δ2 : r₁ ≤ δ₂ / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hr1_δg : r₁ ≤ δg / (4 * KΨ₀ + 4) := (min_le_right _ _).trans (min_le_right _ _)
        refine ⟨hq.trans_lt (by linarith), hq.trans_lt (by linarith),
          hq.trans_lt (by linarith), hq.trans ?_⟩
        calc
          2 * r₁ ≤ 2 * (δg / (4 * KΨ₀ + 4)) := by linarith
          _ = δg / (2 * KΨ₀ + 2) := by field_simp; ring
      have hp0_cb : p₀ ∈ closedBall y₀ (2 * r₁) := mem_closedBall_self (by positivity)
      have hp1_cb : p₁ ∈ closedBall y₀ (2 * r₁) := by
        rw [mem_closedBall, dist_eq_norm, show p₁ - y₀ = s • e0 by simp [p₁], norm_smul,
          Real.norm_of_nonneg hs_nonneg, he0_norm, mul_one]
        linarith [hs_lt_r1]
      have hp3_cb : p₃ ∈ closedBall y₀ (2 * r₁) := by
        rw [mem_closedBall]; change s ≤ 2 * r₁; linarith [hs_lt_r1]
      have hp2_cb : p₂ ∈ closedBall y₀ (2 * r₁) := by
        rw [mem_closedBall, dist_eq_norm, show p₂ - y₀ = (Φ z - y₀) + s • e0 by
          simp only [p₂]; abel]
        calc
          ‖(Φ z - y₀) + s • e0‖ ≤ ‖Φ z - y₀‖ + ‖s • e0‖ := norm_add_le _ _
          _ = s + s := by simp [s, norm_smul, he0_norm]
          _ ≤ 2 * r₁ := by linarith
      have hcb_sub_V₀ : closedBall y₀ (2 * r₁) ⊆ V₀ := fun q hq ↦
        hballV₀ (mem_ball.mpr (hp_dist q hq).2.2.1)
      have hcb_grad : ∀ q ∈ closedBall y₀ (2 * r₁), ∀ hmem : Ψ q ∈ closure U,
          ‖u.gradHolder ⟨Ψ q, hmem⟩ - L‖ ≤ η := by
        intro q hq hmem
        have hq_sΨ : q ∈ sΨ := hball_sΨ (hp_dist q hq).1
        have hy₀_sΨ : y₀ ∈ sΨ := hball_sΨ (mem_ball_self hρ₂)
        have hdist_Ψ : dist (Ψ q) x₀ < δg := by
          calc
            dist (Ψ q) x₀ = dist (Ψ q) (Ψ y₀) := by rw [hL hx₀U₀]
            _ ≤ (KΨ₀ : ℝ) * dist q y₀ := hΨ_lip₀.dist_le_mul q hq_sΨ y₀ hy₀_sΨ
            _ ≤ (KΨ₀ : ℝ) * (δg / (2 * KΨ₀ + 2)) :=
              mul_le_mul_of_nonneg_left (hp_dist q hq).2.2.2 KΨ₀.coe_nonneg
            _ < δg := by
              have hdiv : (KΨ₀ : ℝ) / (2 * (KΨ₀ : ℝ) + 2) < 1 := by
                rw [div_lt_one (by positivity)]; linarith [KΨ₀.coe_nonneg]
              calc
                (KΨ₀ : ℝ) * (δg / (2 * (KΨ₀ : ℝ) + 2)) =
                    ((KΨ₀ : ℝ) / (2 * (KΨ₀ : ℝ) + 2)) * δg := by ring
                _ < 1 * δg := mul_lt_mul_of_pos_right hdiv hδg
                _ = δg := one_mul δg
        have hlt := hball_g (x := ⟨Ψ q, hmem⟩) hdist_Ψ
        rw [dist_eq_norm] at hlt
        exact hlt.le
      have hΨ_norm_cb : ∀ q ∈ V₀ ∩ closedBall y₀ (2 * r₁), ‖fderiv ℝ Ψ q‖ ≤ KΨ := by
        intro q ⟨_, hq⟩
        exact (hΨ_bound_ball q (hp_dist q hq).2.1).2.trans (by dsimp [KΨ]; linarith)
      let W₀ := V₀ ∩ ball y₀ (3 * r₁)
      have hW₀_open : IsOpen W₀ := hV₀.inter isOpen_ball
      have hW₀_norm : ∀ q ∈ W₀, ‖fderiv ℝ Ψ q‖ ≤ KΨ := by
        intro q ⟨_, hq⟩
        have hqb : dist q y₀ < 3 * r₁ := mem_ball.mp hq
        have hr1_ρ₃ : r₁ ≤ ρ₃ / 4 := (min_le_left _ _).trans (min_le_right _ _)
        have hq' : dist q y₀ < ρ₃ := by linarith [hr₁_pos]
        exact (hΨ_bound_ball q hq').2.trans (by dsimp [KΨ]; linarith)
      have hcb_sub_W₀ : closedBall y₀ (2 * r₁) ⊆ W₀ := fun q hq ↦
        ⟨hcb_sub_V₀ hq, mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp hq) (by linarith))⟩
      have hΨ_lip_W₀ : MapsTo Ψ W₀ U₀ := fun q hq ↦ hΨVU hq.1
      have hΨ_cd_W₀ : ContDiffOn ℝ 1 Ψ W₀ := hΨcd.mono (inter_subset_left)
      have hR_W₀ : RightInvOn Ψ Φ W₀ := hR.mono (inter_subset_left)
      have hconv := convex_closedBall y₀ (2 * r₁)
      have hseg01 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p₀ + t • p₁ ∈ W₀ := fun t ht ↦
        hcb_sub_W₀ (hconv hp0_cb hp1_cb (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have hseg12 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p₁ + t • p₂ ∈ W₀ := fun t ht ↦
        hcb_sub_W₀ (hconv hp1_cb hp2_cb (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have hseg23 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • p₂ + t • p₃ ∈ W₀ := fun t ht ↦
        hcb_sub_W₀ (hconv hp2_cb hp3_cb (sub_nonneg.mpr ht.2) ht.1 (by ring))
      have hpos01 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((1 - t) • p₀ + t • p₁) ⟨0, hn⟩ := fun t ht ↦ by
        simp only [p₀, p₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
        nlinarith [ht.1, ht.2, hp0_coord, hs_pos]
      have hpos12 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((1 - t) • p₁ + t • p₂) ⟨0, hn⟩ := fun t ht ↦ by
        simp only [p₁, p₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
        nlinarith [ht.1, ht.2, hp0_coord, hp3_coord, hs_pos]
      have hpos23 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < ((1 - t) • p₂ + t • p₃) ⟨0, hn⟩ := fun t ht ↦ by
        simp only [p₂, p₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, mul_one]
        nlinarith [ht.1, ht.2, hp3_coord, hs_pos]
      have hg01 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ hmem : Ψ ((1 - t) • p₀ + t • p₁) ∈ closure U,
          ‖u.gradHolder ⟨Ψ ((1 - t) • p₀ + t • p₁), hmem⟩ - L‖ ≤ η := fun t ht hmem ↦
        hcb_grad _ (hconv hp0_cb hp1_cb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)) hmem
      have hg12 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ hmem : Ψ ((1 - t) • p₁ + t • p₂) ∈ closure U,
          ‖u.gradHolder ⟨Ψ ((1 - t) • p₁ + t • p₂), hmem⟩ - L‖ ≤ η := fun t ht hmem ↦
        hcb_grad _ (hconv hp1_cb hp2_cb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)) hmem
      have hg23 : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ hmem : Ψ ((1 - t) • p₂ + t • p₃) ∈ closure U,
          ‖u.gradHolder ⟨Ψ ((1 - t) • p₂ + t • p₃), hmem⟩ - L‖ ≤ η := fun t ht hmem ↦
        hcb_grad _ (hconv hp2_cb hp3_cb (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)) hmem
      have hMVT01 := norm_sub_mem_closure_le_of_segment_grad_bound hn hU u L hW₀_open
        hΨ_lip_W₀ hΨ_cd_W₀ hR_W₀ hchart hη_pos.le hW₀_norm hseg01 hpos01
        hp0_coord hp1_coord hg01
      have hMVT12 := norm_sub_mem_closure_le_of_segment_grad_bound hn hU u L hW₀_open
        hΨ_lip_W₀ hΨ_cd_W₀ hR_W₀ hchart hη_pos.le hW₀_norm hseg12 hpos12
        hp1_coord hp2_coord hg12
      have hMVT23 := norm_sub_mem_closure_le_of_segment_grad_bound hn hU u L hW₀_open
        hΨ_lip_W₀ hΨ_cd_W₀ hR_W₀ hchart hη_pos.le hW₀_norm hseg23 hpos23
        hp2_coord hp3_coord hg23
      have hn01 : ‖p₁ - p₀‖ = s := by
        rw [show p₁ - p₀ = s • e0 by simp [p₁, p₀], norm_smul, Real.norm_of_nonneg hs_nonneg,
          he0_norm, mul_one]
      have hn12 : ‖p₂ - p₁‖ = s := by
        rw [show p₂ - p₁ = Φ z - y₀ by simp only [p₂, p₁]; abel]
      have hn23 : ‖p₃ - p₂‖ = s := by
        rw [show p₃ - p₂ = -(s • e0) by simp only [p₃, p₂]; abel, norm_neg, norm_smul,
          Real.norm_of_nonneg hs_nonneg, he0_norm, mul_one]
      rw [hn01] at hMVT01
      rw [hn12] at hMVT12
      rw [hn23] at hMVT23
      have hΨp0 : Ψ p₀ = x₀ := hL hx₀U₀
      have hΨp3 : Ψ p₃ = z := hL hzU₀
      have hsub_eq : u.extZero z - u.extZero x₀ - L (z - x₀) =
          ((u.extZero (Ψ p₃) - L (Ψ p₃)) - (u.extZero (Ψ p₂) - L (Ψ p₂))) +
          ((u.extZero (Ψ p₂) - L (Ψ p₂)) - (u.extZero (Ψ p₁) - L (Ψ p₁))) +
          ((u.extZero (Ψ p₁) - L (Ψ p₁)) - (u.extZero (Ψ p₀) - L (Ψ p₀))) := by
        rw [hΨp0, hΨp3, map_sub L z x₀]; abel
      have htri : ‖u.extZero z - u.extZero x₀ - L (z - x₀)‖ ≤ 3 * η * KΨ * KΦ * ‖z - x₀‖ := by
        rw [hsub_eq]
        calc
          ‖((u.extZero (Ψ p₃) - L (Ψ p₃)) - (u.extZero (Ψ p₂) - L (Ψ p₂))) +
              ((u.extZero (Ψ p₂) - L (Ψ p₂)) - (u.extZero (Ψ p₁) - L (Ψ p₁))) +
              ((u.extZero (Ψ p₁) - L (Ψ p₁)) - (u.extZero (Ψ p₀) - L (Ψ p₀)))‖
            ≤ ‖(u.extZero (Ψ p₃) - L (Ψ p₃)) - (u.extZero (Ψ p₂) - L (Ψ p₂))‖ +
              ‖(u.extZero (Ψ p₂) - L (Ψ p₂)) - (u.extZero (Ψ p₁) - L (Ψ p₁))‖ +
              ‖(u.extZero (Ψ p₁) - L (Ψ p₁)) - (u.extZero (Ψ p₀) - L (Ψ p₀))‖ :=
            (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
          _ ≤ η * KΨ * s + η * KΨ * s + η * KΨ * s :=
            add_le_add (add_le_add hMVT23 hMVT12) hMVT01
          _ = 3 * η * KΨ * s := by ring
          _ ≤ 3 * η * KΨ * (KΦ * ‖z - x₀‖) := by gcongr
          _ = 3 * η * KΨ * KΦ * ‖z - x₀‖ := by ring
      refine htri.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have hden : 0 < 3 * KΨ * KΦ + 1 := by positivity
      calc
        3 * η * KΨ * KΦ = ε * (3 * KΨ * KΦ / (3 * KΨ * KΦ + 1)) := by dsimp [η]; ring
        _ ≤ ε * 1 := by
          gcongr
          rw [div_le_one hden]
          linarith
        _ = ε := mul_one ε

end BoundaryDifferentiability

section BoundaryTraceAndNormalDeriv

private lemma lipschitzWith_frontier_inclusion {n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    LipschitzWith 1 (Set.inclusion (frontier_subset_closure (s := Ω))) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist a.1 b.1 ≤ 1 * dist a.1 b.1
    rw [one_mul]

private def restrictToFrontierCLM {n : ℕ} {α : ℝ≥0} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    TauCeti.HolderSpace α (closure Ω) Y →L[ℝ] TauCeti.HolderSpace α (frontier Ω) Y :=
  TauCeti.HolderSpace.compLipschitzL (Set.inclusion frontier_subset_closure)
    (lipschitzWith_frontier_inclusion Ω)

private theorem restrictToFrontierCLM_apply {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : TauCeti.HolderSpace α (closure Ω) Y) (z : frontier Ω) :
    restrictToFrontierCLM Ω f z = f ⟨z.1, frontier_subset_closure z.2⟩ :=
  TauCeti.HolderSpace.compLipschitzL_apply (lipschitzWith_frontier_inclusion Ω) f z

private theorem norm_restrictToFrontierCLM_le_one {n : ℕ} {α : ℝ≥0} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    ‖(restrictToFrontierCLM (α := α) (Y := Y) Ω :
      TauCeti.HolderSpace α (closure Ω) Y →L[ℝ] TauCeti.HolderSpace α (frontier Ω) Y)‖ ≤ 1 := by
  unfold restrictToFrontierCLM
  exact TauCeti.HolderSpace.norm_compLipschitzL_le_one _

private lemma coe_le_one_of_isBoundedCkHolderDomain {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (α : ℝ) ≤ 1 := by
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  exact (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1

private def tangGradFromClosureCLM {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ClosureC1Holder α Ω ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_isBoundedCkHolderDomain hΩ
  let νH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    c1OutwardNormalHolder hα hΩ
  let dualCLM : TauCeti.HolderSpace α (closure Ω) (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    (TauCeti.HolderSpace.compLeftL (InnerProductSpace.toDualSymmL :
      StrongDual ℝ (EuclideanSpace ℝ (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin n))).comp
      (restrictToFrontierCLM Ω)
  let G0 : ClosureC1Holder α Ω ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    dualCLM.comp ClosureC1Holder.gradHolderCLM
  let innerCLM : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ
  let norPart : ClosureC1Holder α Ω ℝ →L[ℝ]
      TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanSpace ℝ (Fin n))).compHolder₂.flip νH).comp
      ((innerCLM.compHolder₂.flip νH).comp G0)
  G0 - norPart

private theorem tangGradFromClosureCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) (z : frontier Ω) :
    tangGradFromClosureCLM hΩ u z =
      InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩) -
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩),
          TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1⟫_ℝ •
          TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1 := by
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_isBoundedCkHolderDomain hΩ
  dsimp only [tangGradFromClosureCLM]
  simp only [sub_apply, TauCeti.HolderSpace.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
    TauCeti.HolderSpace.compLeftL_apply, restrictToFrontierCLM_apply,
    ClosureC1Holder.gradHolderCLM_apply, c1OutwardNormalHolder_apply hα hΩ z]
  rfl

namespace BoundaryC1Holder

private def ofClosureC1HolderFun {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) : BoundaryC1Holder α Ω :=
  let hn : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim
  let hC1 := isC1Domain_of_isBoundedCkHolderDomain hΩ
  let valH : TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (restrictToFrontierCLM Ω) (ClosureC1Holder.valHolderCLM u)
  let gradH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    tangGradFromClosureCLM hΩ u
  BoundaryC1Holder.mkOfDomain hΩ valH gradH
    (fun x ↦ by
      rw [tangGradFromClosureCLM_apply hΩ u x]
      have hnorm := TauCeti.PDE.norm_c1OutwardNormal hC1 x.2
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm, one_pow,
        mul_one, sub_self])
    (g := u.extZero)
    (fun x ↦ by
      dsimp only [valH]
      rw [ClosureC1Holder.valHolderCLM_apply, restrictToFrontierCLM_apply,
        ClosureC1Holder.valHolder_apply, u.extZero_of_mem (frontier_subset_closure x.2)])
    (fun x ↦ by
      have hgrad : innerSL ℝ (gradH x) =
          u.gradHolder ⟨x.1, frontier_subset_closure x.2⟩ -
            ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x.1, frontier_subset_closure x.2⟩),
              TauCeti.PDE.c1OutwardNormal hn Ω x.1⟫_ℝ •
              innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x.1) := by
        dsimp only [gradH]
        rw [tangGradFromClosureCLM_apply hΩ u x, map_sub, map_smul,
          InnerProductSpace.toDualSymmL_apply, InnerProductSpace.innerSL_toDual_symm]
      have h1 : HasFDerivWithinAt u.extZero
          (u.gradHolder ⟨x.1, frontier_subset_closure x.2⟩) (frontier Ω) x.1 :=
        (hasFDerivWithinAt_closure_of_closureC1Holder hn hC1 u
          (frontier_subset_closure x.2)).mono frontier_subset_closure
      let sc : ℝ :=
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x.1, frontier_subset_closure x.2⟩),
          TauCeti.PDE.c1OutwardNormal hn Ω x.1⟫_ℝ
      have h0 : HasFDerivWithinAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ))
          (sc • innerSL ℝ (TauCeti.PDE.c1OutwardNormal hn Ω x.1)) (frontier Ω) x.1 :=
        ((hasFDerivWithinAt_const_inner_c1OutwardNormal hΩ x.2).const_smul
          sc).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp) (by simp)
      rw [hgrad]
      exact (h1.sub h0).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (sub_zero _).symm)
        (sub_zero _).symm)

private theorem valHolder_ofClosureC1HolderFun {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) :
    (ofClosureC1HolderFun hΩ u).valHolder =
      (restrictToFrontierCLM Ω) (ClosureC1Holder.valHolderCLM u) := by
  dsimp only [ofClosureC1HolderFun]
  exact BoundaryC1Holder.valHolder_mkOfDomain hΩ _ _ _ _ _

private theorem tangGradHolder_ofClosureC1HolderFun {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) :
    (ofClosureC1HolderFun hΩ u).tangGradHolder = tangGradFromClosureCLM hΩ u := by
  dsimp only [ofClosureC1HolderFun]
  exact BoundaryC1Holder.tangGradHolder_mkOfDomain hΩ _ _ _ _ _

/-- Continuous linear boundary trace operator `C^{1,α}(\overline{\Omega}) →L[ℝ]
C^{1,α}(\partial\Omega)` on a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ`. -/
def ofClosureC1HolderCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ClosureC1Holder α Ω ℝ →L[ℝ] BoundaryC1Holder α Ω :=
  let valCLM : ClosureC1Holder α Ω ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
    (restrictToFrontierCLM Ω).comp ClosureC1Holder.valHolderCLM
  let gradCLM := tangGradFromClosureCLM hΩ
  let C : ℝ := ‖valCLM‖ + ‖gradCLM‖
  LinearMap.mkContinuous
    { toFun := ofClosureC1HolderFun hΩ
      map_add' := fun u v ↦ by
        apply BoundaryC1Holder.ext; intro z
        rw [BoundaryC1Holder.add_apply, ← BoundaryC1Holder.valHolder_apply,
          ← BoundaryC1Holder.valHolder_apply, ← BoundaryC1Holder.valHolder_apply,
          valHolder_ofClosureC1HolderFun, valHolder_ofClosureC1HolderFun,
          valHolder_ofClosureC1HolderFun, map_add, map_add, TauCeti.HolderSpace.add_apply]
      map_smul' := fun c u ↦ by
        apply BoundaryC1Holder.ext; intro z
        rw [RingHom.id_apply, BoundaryC1Holder.smul_apply, ← BoundaryC1Holder.valHolder_apply,
          ← BoundaryC1Holder.valHolder_apply, valHolder_ofClosureC1HolderFun,
          valHolder_ofClosureC1HolderFun, map_smul, map_smul, TauCeti.HolderSpace.smul_apply] }
    C fun u ↦ by
      rw [BoundaryC1Holder.norm_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [valHolder_ofClosureC1HolderFun, tangGradHolder_ofClosureC1HolderFun]
      exact max_le
        ((valCLM.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (norm_nonneg gradCLM)) (norm_nonneg u)))
        ((gradCLM.le_opNorm u).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (norm_nonneg valCLM)) (norm_nonneg u)))

@[simp]
theorem ofClosureC1HolderCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) (z : frontier Ω) :
    ofClosureC1HolderCLM hΩ u z = u ⟨z.1, frontier_subset_closure z.2⟩ := by
  change (ofClosureC1HolderFun hΩ u) z = _
  rw [← BoundaryC1Holder.valHolder_apply, valHolder_ofClosureC1HolderFun,
    ClosureC1Holder.valHolderCLM_apply, restrictToFrontierCLM_apply,
    ClosureC1Holder.valHolder_apply]

@[simp]
theorem tangGradHolder_ofClosureC1HolderCLM_apply {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) (z : frontier Ω) :
    (ofClosureC1HolderCLM hΩ u).tangGradHolder z =
      InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩) -
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩),
          TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1⟫_ℝ •
          TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1 := by
  change (ofClosureC1HolderFun hΩ u).tangGradHolder z = _
  rw [tangGradHolder_ofClosureC1HolderFun]
  exact tangGradFromClosureCLM_apply hΩ u z

@[simp]
theorem ofClosureC1HolderCLM_constCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ) :
    ofClosureC1HolderCLM hΩ (ClosureC1Holder.constCLM c) = BoundaryC1Holder.constCLM c := by
  ext z; simp

end BoundaryC1Holder

namespace ClosureC1Holder

/-- Continuous linear outward normal derivative `ν_Ω · ∇u : C^{1,α}(\overline{\Omega}) →L[ℝ]
C^{0,α}(\partial\Omega)` on a bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ`. -/
def normalDerivCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ClosureC1Holder α Ω ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_isBoundedCkHolderDomain hΩ
  let νH : TauCeti.HolderSpace α (frontier Ω) (EuclideanSpace ℝ (Fin n)) :=
    c1OutwardNormalHolder hα hΩ
  ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)).compHolder₂.flip νH).comp
    ((restrictToFrontierCLM Ω).comp gradHolderCLM)

@[simp]
theorem normalDerivCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) (z : frontier Ω) :
    normalDerivCLM hΩ u z =
      u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩
        (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1) := by
  let hα : (α : ℝ) ≤ 1 := coe_le_one_of_isBoundedCkHolderDomain hΩ
  dsimp only [normalDerivCLM]
  simp [ContinuousLinearMap.compHolder₂_apply, restrictToFrontierCLM_apply,
    c1OutwardNormalHolder_apply hα hΩ z]

theorem normalDerivCLM_apply_inner {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : ClosureC1Holder α Ω ℝ) (z : frontier Ω) :
    normalDerivCLM hΩ u z =
      ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩),
        TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1⟫_ℝ := by
  rw [normalDerivCLM_apply, InnerProductSpace.toDualSymmL_apply,
    ← InnerProductSpace.toDual_symm_apply]

end ClosureC1Holder

namespace HarmonicClosureC1Holder

/-- Continuous linear boundary trace `C^{1,α}_{harm}(\overline{\Omega}) →L[ℝ]
C^{1,α}(\partial\Omega)`. -/
def boundaryTraceCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    HarmonicClosureC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω :=
  (BoundaryC1Holder.ofClosureC1HolderCLM hΩ).comp toClosureC1HolderCLM

@[simp]
theorem boundaryTraceCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) (z : frontier Ω) :
    boundaryTraceCLM hΩ u z = u ⟨z.1, frontier_subset_closure z.2⟩ := by
  dsimp only [boundaryTraceCLM]
  rw [ContinuousLinearMap.comp_apply, toClosureC1HolderCLM_apply,
    BoundaryC1Holder.ofClosureC1HolderCLM_apply, toClosureC1Holder_apply]

/-- Continuous linear outward normal derivative on `HarmonicClosureC1Holder α Ω`. -/
def normalDerivCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    HarmonicClosureC1Holder α Ω →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  (ClosureC1Holder.normalDerivCLM hΩ).comp toClosureC1HolderCLM

@[simp]
theorem normalDerivCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) (z : frontier Ω) :
    normalDerivCLM hΩ u z =
      u.gradHolder ⟨z.1, frontier_subset_closure z.2⟩
        (TauCeti.PDE.c1OutwardNormal (lt_of_lt_of_le Nat.zero_lt_two hΩ.two_le_dim) Ω z.1) := by
  dsimp only [normalDerivCLM]
  rw [ContinuousLinearMap.comp_apply, toClosureC1HolderCLM_apply,
    ClosureC1Holder.normalDerivCLM_apply, gradHolder_eq]

end HarmonicClosureC1Holder

end BoundaryTraceAndNormalDeriv

section BoundaryIntegralAndZeroSubspace

private theorem isFiniteMeasure_euclideanSurfaceMeasure {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤) :
    IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  refine ⟨?_⟩
  rw [TauCeti.PDE.euclideanSurfaceMeasure_univ]
  have h := hfin
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_apply Ω isClosed_frontier.measurableSet, inter_self] at h

private def extSurfaceFun {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (f : frontier Ω → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  by classical exact if hx : x ∈ frontier Ω then f ⟨x, hx⟩ else 0

private theorem extSurfaceFun_of_mem {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f : frontier Ω → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    extSurfaceFun Ω f x = f ⟨x, hx⟩ := by
  classical exact dite_eq_iff'.mpr ⟨fun _ ↦ rfl, fun hnx ↦ (hnx hx).elim⟩

private theorem extSurfaceFun_add {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f g : frontier Ω → ℝ) :
    extSurfaceFun Ω (fun z ↦ f z + g z) = extSurfaceFun Ω f + extSurfaceFun Ω g := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extSurfaceFun, hx]

private theorem extSurfaceFun_smul {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ)
    (f : frontier Ω → ℝ) :
    extSurfaceFun Ω (fun z ↦ c * f z) = c • extSurfaceFun Ω f := by
  ext x; classical by_cases hx : x ∈ frontier Ω <;> simp [extSurfaceFun, hx]

private theorem integrable_extSurfaceFun {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (f : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    Integrable (extSurfaceFun Ω (fun z ↦ f z)) (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
    isFiniteMeasure_euclideanSurfaceMeasure hfin
  have hcont : ContinuousOn (extSurfaceFun Ω (fun z ↦ f z)) (frontier Ω) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine f.continuous.congr fun z ↦ ?_
    exact (extSurfaceFun_of_mem _ z.2).symm
  have hmeas : AEStronglyMeasurable (extSurfaceFun Ω (fun z ↦ f z))
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
    exact hcont.aestronglyMeasurable isClosed_frontier.measurableSet
  refine Integrable.of_bound hmeas ‖f‖ ?_
  filter_upwards with x
  classical
  by_cases hx : x ∈ frontier Ω
  · rw [extSurfaceFun_of_mem _ hx]
    exact f.norm_apply_le ⟨x, hx⟩
  · simp [extSurfaceFun, hx, norm_nonneg]

/-- Continuous linear boundary integral functional on `TauCeti.HolderSpace α (frontier Ω) ℝ`
with respect to `TauCeti.PDE.euclideanSurfaceMeasure Ω`, whenever `∂Ω` has finite surface
measure. -/
def holderBoundaryIntegralCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ∫ x, extSurfaceFun Ω (fun z ↦ f z) x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)
      map_add' := fun f g ↦ by
        have hadd : extSurfaceFun Ω (fun z ↦ (f + g) z) =
            extSurfaceFun Ω (fun z ↦ f z) + extSurfaceFun Ω (fun z ↦ g z) := by
          simpa only [TauCeti.HolderSpace.add_apply] using extSurfaceFun_add Ω f g
        rw [hadd]
        exact integral_add (integrable_extSurfaceFun hfin f) (integrable_extSurfaceFun hfin g)
      map_smul' := fun c f ↦ by
        have hsm : extSurfaceFun Ω (fun z ↦ (c • f) z) = c • extSurfaceFun Ω (fun z ↦ f z) := by
          simpa only [TauCeti.HolderSpace.smul_apply, smul_eq_mul] using
            extSurfaceFun_smul Ω c f
        rw [hsm, RingHom.id_apply]
        exact integral_smul c (extSurfaceFun Ω (fun z ↦ f z)) }
    (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal fun f ↦ by
      have : IsFiniteMeasure (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
        isFiniteMeasure_euclideanSurfaceMeasure hfin
      change ‖∫ x, extSurfaceFun Ω (fun z ↦ f z) x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)‖ ≤ _
      have hbd : ∀ x, ‖extSurfaceFun Ω (fun z ↦ f z) x‖ ≤ ‖f‖ := fun x ↦ by
        classical
        by_cases hx : x ∈ frontier Ω
        · rw [extSurfaceFun_of_mem _ hx]; exact f.norm_apply_le ⟨x, hx⟩
        · simp [extSurfaceFun, hx, norm_nonneg]
      have hint_bd : ‖∫ x, extSurfaceFun Ω (fun z ↦ f z) x
          ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω)‖ ≤
          ‖f‖ * (TauCeti.PDE.euclideanSurfaceMeasure Ω).real univ :=
        MeasureTheory.norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbd)
      have hum : (TauCeti.PDE.euclideanSurfaceMeasure Ω).real univ =
          (TauCeti.PDE.euclideanSurfaceMeasure Ω univ).toReal := rfl
      refine hint_bd.trans_eq ?_
      rw [hum, mul_comm]

@[simp]
theorem holderBoundaryIntegralCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (f : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    holderBoundaryIntegralCLM hfin f =
      ∫ x, (by classical exact if hx : x ∈ frontier Ω then f ⟨x, hx⟩ else 0)
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rfl

theorem holderBoundaryIntegralCLM_eq_integral_of_eqOn {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (f : TauCeti.HolderSpace α (frontier Ω) ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ z : frontier Ω, g z.1 = f z) :
    holderBoundaryIntegralCLM hfin f =
      ∫ x, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  rw [holderBoundaryIntegralCLM_apply]
  refine integral_congr_ae ?_
  change ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω),
    (by classical exact if hx : x ∈ frontier Ω then f ⟨x, hx⟩ else 0) = g x
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
  exact Filter.Eventually.of_forall fun x hx ↦ by
    classical
    split_ifs
    exact (hg ⟨x, hx⟩).symm

/-- Continuous linear boundary integral functional on `BoundaryC1Holder α Ω`. -/
def boundaryIntegralCLM {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤) :
    BoundaryC1Holder α Ω →L[ℝ] ℝ :=
  (holderBoundaryIntegralCLM hfin).comp BoundaryC1Holder.valHolderCLM

@[simp]
theorem boundaryIntegralCLM_apply {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) :
    boundaryIntegralCLM hfin u =
      ∫ x, (by classical exact if hx : x ∈ frontier Ω then u ⟨x, hx⟩ else 0)
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  dsimp only [boundaryIntegralCLM]
  rw [ContinuousLinearMap.comp_apply, BoundaryC1Holder.valHolderCLM_apply,
    holderBoundaryIntegralCLM_apply]
  rfl

theorem boundaryIntegralCLM_eq_integral_of_eqOn {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ∀ z : frontier Ω, g z.1 = u z) :
    boundaryIntegralCLM hfin u =
      ∫ x, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) := by
  dsimp only [boundaryIntegralCLM]
  rw [ContinuousLinearMap.comp_apply, BoundaryC1Holder.valHolderCLM_apply]
  exact holderBoundaryIntegralCLM_eq_integral_of_eqOn hfin u.valHolder hg

/-- The closed `ℝ`-submodule of `BoundaryC1Holder α Ω` consisting of mean-zero functions with
respect to `TauCeti.PDE.euclideanSurfaceMeasure Ω` (trivial when `∂Ω` does not have finite
surface measure). -/
def boundaryC1HolderZeroSubmodule {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    Submodule ℝ (BoundaryC1Holder α Ω) := by
  classical
  exact if hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ then
    LinearMap.ker ((boundaryIntegralCLM (α := α) hfin : BoundaryC1Holder α Ω →L[ℝ] ℝ).toLinearMap)
  else ⊥

private theorem mem_boundaryC1HolderZeroSubmodule_iff_pos {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) :
    u ∈ boundaryC1HolderZeroSubmodule α Ω ↔ boundaryIntegralCLM hfin u = 0 := by
  classical
  change u ∈ (if h : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ then
    LinearMap.ker ((boundaryIntegralCLM (α := α) h : BoundaryC1Holder α Ω →L[ℝ] ℝ).toLinearMap)
    else ⊥) ↔ _
  rw [dite_eq_left hfin, LinearMap.mem_ker]
  rfl

private theorem mem_boundaryC1HolderZeroSubmodule_iff_neg {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hfin : ¬ TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) :
    u ∈ boundaryC1HolderZeroSubmodule α Ω ↔ u = 0 := by
  classical
  change u ∈ (if h : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤ then
    LinearMap.ker ((boundaryIntegralCLM (α := α) h : BoundaryC1Holder α Ω →L[ℝ] ℝ).toLinearMap)
    else ⊥) ↔ _
  rw [dite_eq_right hfin, Submodule.mem_bot]

/-- `boundaryC1HolderZeroSubmodule α Ω` is closed in `BoundaryC1Holder α Ω`. -/
theorem isClosed_boundaryC1HolderZeroSubmodule {n : ℕ} (α : ℝ≥0)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    IsClosed (boundaryC1HolderZeroSubmodule α Ω : Set (BoundaryC1Holder α Ω)) := by
  classical
  by_cases hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤
  · have hset : (boundaryC1HolderZeroSubmodule α Ω : Set (BoundaryC1Holder α Ω)) =
        (boundaryIntegralCLM hfin) ⁻¹' {0} := by
      ext u
      exact mem_boundaryC1HolderZeroSubmodule_iff_pos hfin u
    rw [hset]
    exact isClosed_singleton.preimage (ContinuousLinearMap.continuous _)
  · have hset : (boundaryC1HolderZeroSubmodule α Ω : Set (BoundaryC1Holder α Ω)) = {0} := by
      ext u
      exact mem_boundaryC1HolderZeroSubmodule_iff_neg hfin u
    rw [hset]
    exact isClosed_singleton

/-- The Banach subspace `C^{1,α}_0(\partial\Omega)` of functions in `C^{1,α}(\partial\Omega)`
with zero boundary integral against `TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
structure BoundaryC1HolderZero {n : ℕ} (α : ℝ≥0) (Ω : Set (EuclideanSpace ℝ (Fin n))) where
  /-- The underlying element of `boundaryC1HolderZeroSubmodule α Ω`. -/
  toSubmodule : boundaryC1HolderZeroSubmodule α Ω

namespace BoundaryC1HolderZero

section API

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- `toSubmodule` is injective. -/
theorem toSubmodule_injective :
    Function.Injective
      (toSubmodule : BoundaryC1HolderZero α Ω → boundaryC1HolderZeroSubmodule α Ω) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

/-- The underlying element in `BoundaryC1Holder α Ω`. -/
def toBoundaryC1Holder (u : BoundaryC1HolderZero α Ω) : BoundaryC1Holder α Ω :=
  u.toSubmodule.1

/-- `toBoundaryC1Holder` is injective. -/
theorem toBoundaryC1Holder_injective :
    Function.Injective (toBoundaryC1Holder : BoundaryC1HolderZero α Ω → BoundaryC1Holder α Ω) :=
  fun _ _ h ↦ toSubmodule_injective (Subtype.ext h)

instance : FunLike (BoundaryC1HolderZero α Ω) (frontier Ω) ℝ where
  coe u := u.toBoundaryC1Holder
  coe_injective _ _ h := toBoundaryC1Holder_injective (BoundaryC1Holder.ext (congrFun h))

/-- Pointwise extensionality for `BoundaryC1HolderZero α Ω`. -/
@[ext]
theorem ext {u v : BoundaryC1HolderZero α Ω} (h : ∀ z : frontier Ω, u z = v z) : u = v :=
  DFunLike.ext u v h

@[simp]
theorem toBoundaryC1Holder_apply (u : BoundaryC1HolderZero α Ω) (z : frontier Ω) :
    u.toBoundaryC1Holder z = u z := rfl

instance : Zero (BoundaryC1HolderZero α Ω) := ⟨⟨0⟩⟩
instance : Add (BoundaryC1HolderZero α Ω) := ⟨fun u v ↦ ⟨u.toSubmodule + v.toSubmodule⟩⟩
instance : Neg (BoundaryC1HolderZero α Ω) := ⟨fun u ↦ ⟨-u.toSubmodule⟩⟩
instance : Sub (BoundaryC1HolderZero α Ω) := ⟨fun u v ↦ ⟨u.toSubmodule - v.toSubmodule⟩⟩
instance : SMul ℝ (BoundaryC1HolderZero α Ω) := ⟨fun c u ↦ ⟨c • u.toSubmodule⟩⟩
instance : SMul ℕ (BoundaryC1HolderZero α Ω) := ⟨fun m u ↦ ⟨m • u.toSubmodule⟩⟩
instance : SMul ℤ (BoundaryC1HolderZero α Ω) := ⟨fun m u ↦ ⟨m • u.toSubmodule⟩⟩

@[simp] theorem toBoundaryC1Holder_zero :
    (0 : BoundaryC1HolderZero α Ω).toBoundaryC1Holder = 0 := by rfl
@[simp] theorem toBoundaryC1Holder_add (u v : BoundaryC1HolderZero α Ω) :
    (u + v).toBoundaryC1Holder = u.toBoundaryC1Holder + v.toBoundaryC1Holder := by rfl
@[simp] theorem toBoundaryC1Holder_sub (u v : BoundaryC1HolderZero α Ω) :
    (u - v).toBoundaryC1Holder = u.toBoundaryC1Holder - v.toBoundaryC1Holder := by rfl
@[simp] theorem toBoundaryC1Holder_neg (u : BoundaryC1HolderZero α Ω) :
    (-u).toBoundaryC1Holder = -u.toBoundaryC1Holder := by rfl
@[simp] theorem toBoundaryC1Holder_smul (c : ℝ) (u : BoundaryC1HolderZero α Ω) :
    (c • u).toBoundaryC1Holder = c • u.toBoundaryC1Holder := by rfl

@[simp] theorem zero_apply (z : frontier Ω) : (0 : BoundaryC1HolderZero α Ω) z = 0 :=
  BoundaryC1Holder.zero_apply z
@[simp] theorem add_apply (u v : BoundaryC1HolderZero α Ω) (z : frontier Ω) :
    (u + v) z = u z + v z := BoundaryC1Holder.add_apply u.toBoundaryC1Holder v.toBoundaryC1Holder z
@[simp] theorem sub_apply (u v : BoundaryC1HolderZero α Ω) (z : frontier Ω) :
    (u - v) z = u z - v z := BoundaryC1Holder.sub_apply u.toBoundaryC1Holder v.toBoundaryC1Holder z
@[simp] theorem neg_apply (u : BoundaryC1HolderZero α Ω) (z : frontier Ω) :
    (-u) z = -u z := BoundaryC1Holder.neg_apply u.toBoundaryC1Holder z
@[simp] theorem smul_apply (c : ℝ) (u : BoundaryC1HolderZero α Ω) (z : frontier Ω) :
    (c • u) z = c • u z := BoundaryC1Holder.smul_apply c u.toBoundaryC1Holder z

instance : AddCommGroup (BoundaryC1HolderZero α Ω) :=
  Function.Injective.addCommGroup toSubmodule toSubmodule_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (BoundaryC1HolderZero α Ω) :=
  Function.Injective.module ℝ
    { toFun := toSubmodule, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    toSubmodule_injective (fun _ _ ↦ rfl)

instance instNorm : Norm (BoundaryC1HolderZero α Ω) := ⟨fun u ↦ ‖u.toBoundaryC1Holder‖⟩

theorem norm_def (u : BoundaryC1HolderZero α Ω) : ‖u‖ = ‖u.toBoundaryC1Holder‖ := rfl

instance instNormedAddCommGroup : NormedAddCommGroup (BoundaryC1HolderZero α Ω) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ norm_nonneg u.toBoundaryC1Holder
      norm_smul := fun (c : ℝ) u ↦ by
        change ‖(c • u).toBoundaryC1Holder‖ = ‖c‖ * ‖u.toBoundaryC1Holder‖
        rw [toBoundaryC1Holder_smul, norm_smul]
      norm_triangle := fun u v ↦ by
        change ‖(u + v).toBoundaryC1Holder‖ ≤ ‖u.toBoundaryC1Holder‖ + ‖v.toBoundaryC1Holder‖
        rw [toBoundaryC1Holder_add]
        exact norm_add_le _ _
      norm_eq_zero_iff := fun u ↦ by
        change ‖u.toBoundaryC1Holder‖ = 0 ↔ u = 0
        rw [norm_eq_zero]
        exact ⟨fun h ↦ toBoundaryC1Holder_injective h, fun h ↦ by rw [h, toBoundaryC1Holder_zero]⟩ }

instance instNormedSpace : NormedSpace ℝ (BoundaryC1HolderZero α Ω) where
  norm_smul_le c u := by
    change ‖(c • u).toBoundaryC1Holder‖ ≤ ‖c‖ * ‖u.toBoundaryC1Holder‖
    rw [toBoundaryC1Holder_smul]
    exact norm_smul_le c u.toBoundaryC1Holder

private theorem isometry_toSubmodule :
    Isometry (toSubmodule : BoundaryC1HolderZero α Ω → boundaryC1HolderZeroSubmodule α Ω) :=
  Isometry.of_dist_eq fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖(u - v).toBoundaryC1Holder‖ = ‖u.toSubmodule - v.toSubmodule‖
    rw [toBoundaryC1Holder_sub]
    rfl

instance instCompleteSpace : CompleteSpace (BoundaryC1HolderZero α Ω) := by
  have : CompleteSpace (boundaryC1HolderZeroSubmodule α Ω) :=
    (isClosed_boundaryC1HolderZeroSubmodule α Ω).completeSpace_coe
  exact (isometry_toSubmodule.isUniformInducing.completeSpace_congr
    fun s ↦ ⟨⟨s⟩, rfl⟩).2 inferInstance

/-- Continuous linear inclusion `BoundaryC1HolderZero α Ω →L[ℝ] BoundaryC1Holder α Ω`. -/
def toBoundaryC1HolderCLM : BoundaryC1HolderZero α Ω →L[ℝ] BoundaryC1Holder α Ω :=
  LinearMap.mkContinuous
    { toFun := toBoundaryC1Holder
      map_add' := toBoundaryC1Holder_add
      map_smul' := toBoundaryC1Holder_smul }
    1 (fun u ↦ by rw [one_mul]; rfl)

@[simp]
theorem toBoundaryC1HolderCLM_apply (u : BoundaryC1HolderZero α Ω) :
    toBoundaryC1HolderCLM u = u.toBoundaryC1Holder := by rfl

theorem norm_toBoundaryC1HolderCLM_apply (u : BoundaryC1HolderZero α Ω) :
    ‖toBoundaryC1HolderCLM u‖ = ‖u‖ := by rfl

/-- Construct an element of `BoundaryC1HolderZero α Ω` from a function in `BoundaryC1Holder α Ω`
with vanishing boundary integral. -/
def mkOfIntegralZero (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) (hu : boundaryIntegralCLM hfin u = 0) :
    BoundaryC1HolderZero α Ω :=
  ⟨⟨u, (mem_boundaryC1HolderZeroSubmodule_iff_pos hfin u).mpr hu⟩⟩

@[simp]
theorem toBoundaryC1Holder_mkOfIntegralZero
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) (hu : boundaryIntegralCLM hfin u = 0) :
    (mkOfIntegralZero hfin u hu).toBoundaryC1Holder = u := by rfl

theorem mkOfIntegralZero_apply
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) (hu : boundaryIntegralCLM hfin u = 0) (z : frontier Ω) :
    mkOfIntegralZero hfin u hu z = u z := by rfl

/-- Every element of `BoundaryC1HolderZero α Ω` has vanishing boundary integral with respect to
`TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
theorem boundaryIntegralCLM_toBoundaryC1Holder
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1HolderZero α Ω) :
    boundaryIntegralCLM hfin u.toBoundaryC1Holder = 0 :=
  (mem_boundaryC1HolderZeroSubmodule_iff_pos hfin u.toBoundaryC1Holder).mp u.toSubmodule.2

/-- Any ambient function agreeing on `frontier Ω` with `u : BoundaryC1HolderZero α Ω` integrates
to `0` with respect to `TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
theorem integral_eq_zero_of_eqOn (u : BoundaryC1HolderZero α Ω)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ∀ z : frontier Ω, g z.1 = u z) :
    ∫ x, g x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
  by_cases hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤
  · rw [← boundaryIntegralCLM_eq_integral_of_eqOn hfin u.toBoundaryC1Holder hg]
    exact boundaryIntegralCLM_toBoundaryC1Holder hfin u
  · have hu0 : u.toBoundaryC1Holder = 0 :=
      (mem_boundaryC1HolderZeroSubmodule_iff_neg hfin u.toBoundaryC1Holder).mp u.toSubmodule.2
    refine integral_eq_zero_of_ae ?_
    change ∀ᵐ x ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω), g x = 0
    rw [TauCeti.PDE.euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Filter.Eventually.of_forall fun x hx ↦ by
      rw [hg ⟨x, hx⟩, ← toBoundaryC1Holder_apply, hu0, BoundaryC1Holder.zero_apply]

theorem mem_range_toBoundaryC1HolderCLM_iff
    (hfin : TauCeti.PDE.euclideanSurfaceMeasure Ω (frontier Ω) < ⊤)
    (u : BoundaryC1Holder α Ω) :
    u ∈ LinearMap.range
      (toBoundaryC1HolderCLM : BoundaryC1HolderZero α Ω →L[ℝ] _).toLinearMap ↔
      boundaryIntegralCLM hfin u = 0 :=
  ⟨fun ⟨v, hv⟩ ↦ hv ▸ boundaryIntegralCLM_toBoundaryC1Holder hfin v,
    fun hu ↦ ⟨mkOfIntegralZero hfin u hu, rfl⟩⟩

end API

end BoundaryC1HolderZero

end BoundaryIntegralAndZeroSubspace

section Witnesses

/-- Non-degenerate witness on the unit ball `B(0, 1) ⊆ ℝⁿ` (`n ≥ 2`): the constant function `1`
lies in `BoundaryC1Holder α (ball 0 1)` with strictly positive boundary integral. -/
theorem exists_nontrivial_boundaryC1Holder_ball {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα₀ : 0 ≤ (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) :
    let B : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    let hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
      TauCeti.PDE.isBoundedCkHolderDomain_ball hn le_rfl hα₀ hα₁ one_pos 0
    let hfin : TauCeti.PDE.euclideanSurfaceMeasure B (frontier B) < ⊤ :=
      TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
        hB.isBoundedLipschitzDomain
    ∃ u : BoundaryC1Holder α B, (∀ z : frontier B, u z = 1) ∧ 0 < boundaryIntegralCLM hfin u := by
  intro B hB hfin
  refine ⟨BoundaryC1Holder.constCLM 1, fun z ↦ BoundaryC1Holder.constCLM_apply 1 z, ?_⟩
  rw [boundaryIntegralCLM_eq_integral_of_eqOn hfin _ (g := fun _ ↦ (1 : ℝ))
    (fun z ↦ (BoundaryC1Holder.constCLM_apply 1 z).symm)]
  rw [integral_const, smul_eq_mul, mul_one, Measure.real_def, ENNReal.toReal_pos_iff]
  have hpos := TauCeti.PDE.euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain
    hB.isBoundedLipschitzDomain hB.nonempty
  rw [TauCeti.PDE.euclideanSurfaceMeasure_apply B isClosed_frontier.measurableSet, inter_self]
    at hpos
  have hlt : TauCeti.PDE.euclideanSurfaceMeasure B univ < ⊤ :=
    (isFiniteMeasure_euclideanSurfaceMeasure hfin).measure_univ_lt_top
  exact ⟨by rwa [TauCeti.PDE.euclideanSurfaceMeasure_univ], hlt⟩

/-- Non-degenerate mean-zero witness on the unit ball `B(0, 1) ⊆ ℝⁿ` (`n ≥ 2`): the odd
coordinate trace `x ↦ x₀` defines a nonzero element of `BoundaryC1HolderZero α (ball 0 1)`. -/
theorem exists_nontrivial_boundaryC1HolderZero_ball {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0}
    (hα₀ : 0 ≤ (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) :
    let B : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
    ∃ u : BoundaryC1HolderZero α B, u ≠ 0 ∧
      ∀ z : frontier B, u z = z.1 ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩ := by
  intro B
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hn
  have hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) B :=
    TauCeti.PDE.isBoundedCkHolderDomain_ball hn le_rfl hα₀ hα₁ one_pos 0
  have hfin : TauCeti.PDE.euclideanSurfaceMeasure B (frontier B) < ⊤ :=
    TauCeti.PDE.euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain
      hB.isBoundedLipschitzDomain
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn0⟩).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap
  obtain ⟨v, hv, _⟩ := ClosureC1Holder.exists_nontrivial_closureC1Holder_ball (α := α) hα₁ proj
  let u₀ : BoundaryC1Holder α B := BoundaryC1Holder.ofClosureC1HolderCLM hB v
  have hu₀ : ∀ z : frontier B, u₀ z = z.1 ⟨0, hn0⟩ := fun z ↦ by
    dsimp only [u₀]
    rw [BoundaryC1Holder.ofClosureC1HolderCLM_apply, hv]
    rfl
  have hint_zero : boundaryIntegralCLM hfin u₀ = 0 := by
    rw [boundaryIntegralCLM_eq_integral_of_eqOn hfin u₀
      (g := fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn0⟩) (fun z ↦ (hu₀ z).symm)]
    let e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) := IsometryEquiv.neg _
    have hmp0 : MeasurePreserving e μHE[n - 1] μHE[n - 1] :=
      e.measurePreserving_euclideanHausdorffMeasure (n - 1)
    have hpre : e ⁻¹' frontier B = frontier B := by
      ext x
      simp [e, B, frontier_ball]
    have hmp : MeasurePreserving e (TauCeti.PDE.euclideanSurfaceMeasure B)
        (TauCeti.PDE.euclideanSurfaceMeasure B) := by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      refine ⟨e.continuous.measurable, ?_⟩
      ext s hs
      rw [Measure.map_apply e.continuous.measurable hs, Measure.restrict_apply (hs.preimage
        e.continuous.measurable), Measure.restrict_apply hs]
      nth_rw 1 [← hpre]
      rw [← Set.preimage_inter,
        hmp0.measure_preimage (hs.inter isClosed_frontier.measurableSet).nullMeasurableSet]
    have hg_cont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn0⟩ :=
      PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨0, hn0⟩
    have hsymm : ∫ x, (-x) ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) =
        ∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
      conv_rhs => rw [← hmp.map_eq]
      exact (integral_map e.continuous.measurable.aemeasurable hg_cont.aestronglyMeasurable).symm
    have hneg : ∫ x, (-x) ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) =
        -∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
      simpa using (integral_neg (fun x : EuclideanSpace ℝ (Fin n) ↦ x ⟨0, hn0⟩)
        (μ := TauCeti.PDE.euclideanSurfaceMeasure B))
    have heq : (∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B)) =
        -∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := by
      calc
        ∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B)
          = ∫ x, (-x) ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := hsymm.symm
        _ = -∫ x, x ⟨0, hn0⟩ ∂(TauCeti.PDE.euclideanSurfaceMeasure B) := hneg
    linarith
  refine ⟨BoundaryC1HolderZero.mkOfIntegralZero hfin u₀ hint_zero, fun h0 ↦ ?_, fun z ↦ ?_⟩
  · let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn0⟩ 1
    have he0 : e0 ∈ frontier B := by simp [B, frontier_ball, e0]
    have hval := congrArg (fun w : BoundaryC1HolderZero α B ↦ w ⟨e0, he0⟩) h0
    rw [BoundaryC1HolderZero.mkOfIntegralZero_apply, hu₀, BoundaryC1HolderZero.zero_apply] at hval
    simp [e0] at hval
  · rw [BoundaryC1HolderZero.mkOfIntegralZero_apply, hu₀]

end Witnesses

end HolderPotential

end
