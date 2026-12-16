/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Uniform defining functions of a `C^{2,α}` domain

Let `Ω ⊆ ℝⁿ` be a `C^{2,α}` domain (`TauCeti.PDE.IsC2AlphaDomain`, local boundary-flattening
charts `(Φ, Ψ)` with `Ω = {Φ(·)₀ > 0}` near each boundary point). We show that `Ω` has a uniform
`C^{2,α}` defining-function boundary in the sense of PaperLib
(`TauCeti.PDE.HasCkHolderDefiningBoundary 2 α r₀ M Ω`): there are `r₀, M > 0` such that every
boundary point `z` has a global `C²` function `φ` with `φ(z) = 0`, `‖∇φ(z)‖ ≥ 1`, derivatives of
order `≤ 2` bounded by `M` and `α`-Hölder second derivative (constant `M`) on `B(z, r₀)`, and
`Ω ∩ B(z, r₀) = {φ > 0}`, `∂Ω ∩ B(z, r₀) = {φ = 0}`.

Near a boundary point `x₀` the function is a multiple of the cut-off first chart component
`c χ Φ(·)₀`; uniformity of `r₀` and `M` follows from the compactness of `∂Ω`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped NNReal ContDiff

variable {n : ℕ}

/-- In a boundary-flattening chart `(U, Φ)`, a point of `U` lies on `∂Ω` iff `Φ(x)₀ = 0`
(the private lemma of the same name in `MaximumPrinciple.InteriorBall`). -/
private lemma mem_frontier_iff_of_chart' {hn : 0 < n} {Ω U V : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hU : IsOpen U) (hV : IsOpen V) (hΦUV : MapsTo Φ U V) (hΨVU : MapsTo Ψ V U)
    (hL : LeftInvOn Ψ Φ U) (hR : RightInvOn Ψ Φ V) (hΦc : ContinuousOn Φ U)
    (hΨc : ContinuousOn Ψ V) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩)
    {x : EuclideanSpace ℝ (Fin n)} (hxU : x ∈ U) :
    x ∈ frontier Ω ↔ Φ x ⟨0, hn⟩ = 0 := by
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hP : ∀ y : EuclideanSpace ℝ (Fin n), P y = y i0 := fun _ ↦ rfl
  have hφc : ContinuousOn (fun y ↦ P (Φ y)) U := P.continuous.comp_continuousOn hΦc
  rw [hΩ.frontier_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hle : Φ x i0 ≤ 0 := not_lt.1 fun h ↦ hnot ((hmem x hxU).2 h)
    refine le_antisymm hle (not_lt.1 fun hneg ↦ ?_)
    have hS : IsOpen (U ∩ (fun y ↦ P (Φ y)) ⁻¹' Iio 0) := hφc.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨y, ⟨hyU, hyneg⟩, hyΩ⟩ :=
      mem_closure_iff.1 hcl _ hS ⟨hxU, by simpa [hP] using hneg⟩
    have := (hmem y hyU).1 hyΩ
    simp only [mem_preimage, mem_Iio, hP] at hyneg
    linarith
  · intro h0
    refine ⟨?_, fun hx ↦ by simpa [h0] using (hmem x hxU).1 hx⟩
    set e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
    have hxV : Φ x ∈ V := hΦUV hxU
    have hline : Continuous fun s : ℝ ↦ Φ x + s • e0 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hV' : ∀ᶠ s in 𝓝 (0 : ℝ), Φ x + s • e0 ∈ V :=
      hline.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hxV)
    have htend : Tendsto (fun s : ℝ ↦ Ψ (Φ x + s • e0)) (𝓝[>] 0) (𝓝 x) := by
      have h1 : Tendsto (fun s : ℝ ↦ Φ x + s • e0) (𝓝 0) (𝓝 (Φ x)) := by
        simpa using hline.tendsto 0
      have h2 := ((hΨc.continuousAt (hV.mem_nhds hxV)).tendsto.comp h1).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      rw [hL hxU] at h2
      exact h2
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [nhdsWithin_le_nhds hV', self_mem_nhdsWithin] with s hsV hs
    have hΨU : Ψ (Φ x + s • e0) ∈ U := hΨVU hsV
    refine (hmem _ hΨU).2 ?_
    have hcoord : (Φ x + s • e0) i0 = s := by simp [e0, h0]
    rw [hR hsV, hcoord]
    exact hs

/-- Restricting a set identity `A ∩ B = {y ∈ B | P y}` to a subset `B' ⊆ B`. -/
private lemma inter_eq_sep_of_subset {X : Type*} {A B B' : Set X} {P : X → Prop}
    (hsub : B' ⊆ B) (h : A ∩ B = {y | y ∈ B ∧ P y}) : A ∩ B' = {y | y ∈ B' ∧ P y} := by
  ext y
  constructor
  · rintro ⟨hA, hB'⟩
    exact ⟨hB', ((Set.ext_iff.1 h y).1 ⟨hA, hsub hB'⟩).2⟩
  · rintro ⟨hB', hP⟩
    exact ⟨((Set.ext_iff.1 h y).2 ⟨hsub hB', hP⟩).1, hB'⟩

/-- **Local defining function.** At a boundary point `x₀` of a `C^{2,α}` domain there are
`ρ, M > 0` and a global `C²` function `φ` with `‖Dφ‖ ≥ 1` on `B(x₀, ρ)`, derivatives of order
`≤ 2` bounded by `M` and `α`-Hölder second derivative on `B(x₀, 2ρ)`, and
`Ω ∩ B(x₀, 2ρ) = {φ > 0}`, `∂Ω ∩ B(x₀, 2ρ) = {φ = 0}`. -/
theorem exists_local_definingFunction {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ ρ M : ℝ, 0 < ρ ∧ 0 < M ∧ ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 φ ∧
      (∀ z ∈ ball x₀ ρ, 1 ≤ ‖fderiv ℝ φ z‖) ∧
      (∀ m : ℕ, m ≤ 2 → ∀ x ∈ ball x₀ (2 * ρ), ‖iteratedFDeriv ℝ m φ x‖ ≤ M) ∧
      (∀ x ∈ ball x₀ (2 * ρ), ∀ y ∈ ball x₀ (2 * ρ),
        ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ ≤ M * ‖x - y‖ ^ (α : ℝ)) ∧
      Ω ∩ ball x₀ (2 * ρ) = {x | x ∈ ball x₀ (2 * ρ) ∧ 0 < φ x} ∧
      frontier Ω ∩ ball x₀ (2 * ρ) = {x | x ∈ ball x₀ (2 * ρ) ∧ φ x = 0} := by
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hx₀U, hΦUV, hΨVU, hL, hR, hΦ, hΨ, hΦh, -, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 x₀ hx₀
  set i0 : Fin n := ⟨0, hn⟩
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  let φ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y i0
  have hφ₀ : ContDiffOn ℝ 2 φ₀ U := P.contDiff.comp_contDiffOn hΦ
  have hP1 : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le y i0
  -- The gradient of `φ₀` does not vanish at `x₀`.
  have hg : 0 < ‖fderiv ℝ φ₀ x₀‖ := by
    have h := (inwardUnitNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ hΨ hmem hx₀U
      hx₀).2.1
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_pos_iff.2 h
  set g := ‖fderiv ℝ φ₀ x₀‖
  set c : ℝ := 2 / g with hc_def
  have hc : 0 < c := div_pos two_pos hg
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀U
  let χ : ContDiffBump x₀ := ⟨ε / 2, 3 * ε / 4, by positivity, by linarith⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ c * (χ x * φ₀ x)
  have htsupp : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by change 3 * ε / 4 < ε; linarith)).trans hεU
  have hφcd : ContDiff ℝ 2 φ := by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hxU : x ∈ U
    · exact contDiffAt_const.mul (χ.contDiff.contDiffAt.mul (hφ₀.contDiffAt (hU.mem_nhds hxU)))
    · have hχ0 : (χ : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq).1 fun h ↦ hxU (htsupp h)
      refine contDiffAt_const.congr_of_eventuallyEq (f := fun _ ↦ (0 : ℝ)) ?_
      filter_upwards [hχ0] with y hy
      simp [φ, hy]
  -- On `B(x₀, ε/2)`, `φ = L ∘ Φ` with `L = c P`.
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := c • P
  have hLn : ‖L‖ ≤ c := by
    calc ‖L‖ = c * ‖P‖ := by rw [norm_smul, Real.norm_of_nonneg hc.le]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hP1 hc.le
      _ = c := mul_one c
  have hεU' : ball x₀ (ε / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hεU
  have hloc : ∀ x ∈ ball x₀ (ε / 2), φ =ᶠ[𝓝 x] (L ∘ Φ) := fun x hx ↦ by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp [φ, L, P, φ₀, hχ1]
  have hiter : ∀ x ∈ ball x₀ (ε / 2), iteratedFDeriv ℝ 2 φ x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Φ x) := fun x hx ↦ by
    rw [((hloc x hx).iteratedFDeriv ℝ 2).eq_of_nhds]
    exact L.iteratedFDeriv_comp_left (hΦ.contDiffAt (hU.mem_nhds (hεU' hx))) le_rfl
  have hhol : ∀ x ∈ ball x₀ (ε / 2), ∀ y ∈ ball x₀ (ε / 2),
      ‖iteratedFDeriv ℝ 2 φ x - iteratedFDeriv ℝ 2 φ y‖ ≤ c * K * ‖x - y‖ ^ (α : ℝ) := by
    intro x hx y hy
    rw [hiter x hx, hiter y hy]
    have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Φ x) -
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Φ y) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ 2 Φ x - iteratedFDeriv ℝ 2 Φ y) := by
      ext v; simp
    rw [hsub]
    have hK := hΦh.dist_le (hεU' hx) (hεU' hy)
    rw [dist_eq_norm, dist_eq_norm] at hK
    calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ 2 Φ x - iteratedFDeriv ℝ 2 Φ y‖ :=
          L.norm_compContinuousMultilinearMap_le _
      _ ≤ c * (K * ‖x - y‖ ^ (α : ℝ)) := mul_le_mul hLn hK (norm_nonneg _) hc.le
      _ = c * K * ‖x - y‖ ^ (α : ℝ) := by ring
  -- The first derivative of `φ` has norm `2` at `x₀`, hence `> 1` near `x₀`.
  have hfd : ∀ x ∈ ball x₀ (ε / 2), ‖fderiv ℝ φ x‖ = c * ‖fderiv ℝ φ₀ x‖ := fun x hx ↦ by
    have hdiff : DifferentiableAt ℝ φ₀ x :=
      (hφ₀.contDiffAt (hU.mem_nhds (hεU' hx))).differentiableAt two_ne_zero
    have heq : φ =ᶠ[𝓝 x] fun y ↦ c * φ₀ y := by
      filter_upwards [hloc x hx] with y hy
      rw [hy]; simp [L, P, φ₀]
    rw [heq.fderiv_eq, fderiv_const_mul hdiff, norm_smul, Real.norm_of_nonneg hc.le]
  have hfd0 : ‖fderiv ℝ φ x₀‖ = 2 := by
    rw [hfd x₀ (mem_ball_self (by positivity)), hc_def, div_mul_cancel₀ _ hg.ne']
  have hopen : IsOpen {x | 1 < ‖fderiv ℝ φ x‖} :=
    isOpen_lt continuous_const (hφcd.continuous_fderiv (by norm_num)).norm
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen x₀ (by
    change 1 < ‖fderiv ℝ φ x₀‖; rw [hfd0]; norm_num)
  set ρ : ℝ := min δ (ε / 4)
  have hρ : 0 < ρ := lt_min hδ (by positivity)
  have h2ρ : ball x₀ (2 * ρ) ⊆ ball x₀ (ε / 2) :=
    ball_subset_ball (by have := min_le_right δ (ε / 4); linarith)
  -- Bounds on the closed ball `B̄(x₀, ε/2)` by compactness.
  have hbd : ∀ m : ℕ, m ≤ 2 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closedBall x₀ (ε / 2), ‖iteratedFDeriv ℝ m φ x‖ ≤ C := fun m hm ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ (ε / 2)).exists_bound_of_continuousOn
      (hφcd.continuous_iteratedFDeriv (by exact_mod_cast hm)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x hx ↦ (hC x hx).trans (le_max_left _ _)⟩
  obtain ⟨C₀, hC₀, hb₀⟩ := hbd 0 (by norm_num)
  obtain ⟨C₁, hC₁, hb₁⟩ := hbd 1 (by norm_num)
  obtain ⟨C₂, hC₂, hb₂⟩ := hbd 2 le_rfl
  have hK0 : (0 : ℝ) ≤ c * K := mul_nonneg hc.le K.coe_nonneg
  set M : ℝ := C₀ + C₁ + C₂ + c * K + 1
  refine ⟨ρ, M, hρ, by positivity, φ, hφcd, fun z hz ↦ ?_, fun m hm x hx ↦ ?_,
    fun x hx y hy ↦ ?_, ?_, ?_⟩
  · exact (hδsub (ball_subset_ball (min_le_left _ _) hz)).le
  · have hx' : x ∈ closedBall x₀ (ε / 2) := ball_subset_closedBall (h2ρ hx)
    interval_cases m
    · exact (hb₀ x hx').trans (by linarith)
    · exact (hb₁ x hx').trans (by linarith)
    · exact (hb₂ x hx').trans (by linarith)
  · refine (hhol x (h2ρ hx) y (h2ρ hy)).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · ext x
    constructor
    · rintro ⟨hxΩ, hxb⟩
      refine ⟨hxb, ?_⟩
      have := (hloc x (h2ρ hxb)).eq_of_nhds
      rw [this]
      exact mul_pos hc ((hmem x (hεU' (h2ρ hxb))).1 hxΩ)
    · rintro ⟨hxb, hpos⟩
      refine ⟨(hmem x (hεU' (h2ρ hxb))).2 ?_, hxb⟩
      rw [(hloc x (h2ρ hxb)).eq_of_nhds] at hpos
      exact pos_of_mul_pos_right hpos hc.le
  · have hfr : ∀ x ∈ ball x₀ (2 * ρ), x ∈ frontier Ω ↔ Φ x i0 = 0 := fun x hx ↦
      mem_frontier_iff_of_chart' hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ.continuousOn
        hΨ.continuousOn hmem (hεU' (h2ρ hx))
    ext x
    constructor
    · rintro ⟨hxf, hxb⟩
      refine ⟨hxb, ?_⟩
      rw [(hloc x (h2ρ hxb)).eq_of_nhds]
      simp [L, P, (hfr x hxb).1 hxf]
    · rintro ⟨hxb, h0⟩
      refine ⟨(hfr x hxb).2 ?_, hxb⟩
      rw [(hloc x (h2ρ hxb)).eq_of_nhds] at h0
      simpa [L, P, hc.ne'] using h0

/-- **Uniform defining functions.** A `C^{2,α}` domain (`α ≤ 1`) has a uniform `C^{2,α}`
defining-function boundary. -/
theorem exists_hasCkHolderDefiningBoundary_of_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) (hα : α ≤ 1) :
    ∃ r₀ M : ℝ, HasCkHolderDefiningBoundary 2 (α : ℝ) r₀ M Ω := by
  choose! ρ M hρ hM φ hφ hgrad hbd hhol hΩeq hfreq using
    fun x₀ (hx₀ : x₀ ∈ frontier Ω) ↦ exists_local_definingFunction hΩ hx₀
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht, hcover⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (ρ x))
    fun x hx ↦ ball_mem_nhds x (hρ x hx)
  set r₀ : ℝ := (∑ x ∈ t, (ρ x)⁻¹ + 1)⁻¹
  set M' : ℝ := ∑ x ∈ t, M x + 1
  have hsum_inv : 0 ≤ ∑ x ∈ t, (ρ x)⁻¹ :=
    Finset.sum_nonneg fun x hx ↦ inv_nonneg.2 (hρ x (ht x hx)).le
  have hr₀ : 0 < r₀ := inv_pos.2 (by linarith)
  have hr₀le : ∀ x ∈ t, r₀ ≤ ρ x := fun x hx ↦ by
    have hρx := hρ x (ht x hx)
    have h1 : (ρ x)⁻¹ ≤ ∑ y ∈ t, (ρ y)⁻¹ + 1 := by
      have := Finset.single_le_sum (f := fun y ↦ (ρ y)⁻¹)
        (fun y hy ↦ inv_nonneg.2 (hρ y (ht y hy)).le) hx
      linarith
    calc r₀ ≤ ((ρ x)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hρx) h1
      _ = ρ x := inv_inv _
  have hMle : ∀ x ∈ t, M x ≤ M' := fun x hx ↦ by
    have := Finset.single_le_sum (f := M) (fun y hy ↦ (hM y (ht y hy)).le) hx
    linarith
  have hM' : 0 < M' := by
    have : 0 ≤ ∑ x ∈ t, M x := Finset.sum_nonneg fun y hy ↦ (hM y (ht y hy)).le
    linarith
  refine ⟨r₀, M', hasCkHolderDefiningBoundary_iff.2 ⟨hn, by norm_num,
    ⟨α.coe_nonneg, by exact_mod_cast hα⟩, hr₀, hM', hΩ.isOpen, fun z hz ↦ ?_⟩⟩
  obtain ⟨x, hxt, hzx⟩ : ∃ x ∈ t, z ∈ ball x (ρ x) := by simpa using hcover hz
  have hx := ht x hxt
  have hsub : ball z r₀ ⊆ ball x (2 * ρ x) := fun y hy ↦ by
    rw [mem_ball] at hy hzx ⊢
    have := hr₀le x hxt
    calc dist y x ≤ dist y z + dist z x := dist_triangle _ _ _
      _ < r₀ + ρ x := add_lt_add hy hzx
      _ ≤ 2 * ρ x := by linarith
  have hz2 : z ∈ ball x (2 * ρ x) := hsub (mem_ball_self hr₀)
  have hφz : φ x z = 0 := ((Set.ext_iff.1 (hfreq x hx) z).1 ⟨hz, hz2⟩).2
  refine ⟨φ x, hφ x hx, hφz, ?_, fun m hm y hy ↦ ?_, fun _ y hy w hw ↦ ?_,
    inter_eq_sep_of_subset hsub (hΩeq x hx), inter_eq_sep_of_subset hsub (hfreq x hx)⟩
  · rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact hgrad x hx z hzx
  · exact (hbd x hx m hm y (hsub hy)).trans (hMle x hxt)
  · exact (hhol x hx y (hsub hy) w (hsub hw)).trans
      (mul_le_mul_of_nonneg_right (hMle x hxt) (Real.rpow_nonneg (norm_nonneg _) _))

end ReactionDiffusionLib.ObliqueProblem
