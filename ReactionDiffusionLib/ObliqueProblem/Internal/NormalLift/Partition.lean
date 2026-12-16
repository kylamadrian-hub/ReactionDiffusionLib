/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/ParabolicEllipticSchauder/NeumannApprox.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NormalLift.Geometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# A boundary partition of unity subordinate to graph charts

For a bounded open set `Ω` with a uniform `C^{2,θ}` graph-chart boundary
(`MeasureTheory.HasCkHolderBoundary 2 θ r₀ M Ω`), finitely many boundary graph charts `C i`
centred on `∂Ω` and smooth compactly supported cutoffs `χ i`, `tsupport (χ i)` inside
`B(C i).center (r₀ / 2)`, satisfy `∑ i, χ i = 1` on `∂Ω` (`exists_boundary_partition`). The proof
is that of the private lemma of the same name in PaperLib's `NeumannApprox.lean`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti.PDE

namespace ReactionDiffusionLib.ObliqueProblem.NormalLift

/-- Every continuous compactly supported map into a normed space is globally bounded. -/
lemma exists_global_bound_of_compactSupport {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} (hcont : Continuous f) (hcs : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖f x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hcs.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max B₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hB₀ x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- Smooth 1D bump used to regularize the partition-of-unity denominator away from $0$. -/
def denomBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth reciprocal surrogate $\gamma(s) = (1 - b(s)) s / (s^2 + b(s))$, equal to $s^{-1}$ for
all $s \ge 1$. -/
def smoothRecip (s : ℝ) : ℝ :=
  (1 - denomBump s) * s / (s ^ 2 + denomBump s)

lemma denom_pos (s : ℝ) : 0 < s ^ 2 + denomBump s := by
  by_cases hs : |s| ≤ 1 / 4
  · have hmem : s ∈ closedBall (0 : ℝ) denomBump.rIn := by
      simpa [denomBump, mem_closedBall, Real.dist_eq] using hs
    rw [denomBump.one_of_mem_closedBall hmem]
    nlinarith [sq_nonneg s]
  · push Not at hs
    have hsq : 0 < s ^ 2 := sq_pos_of_ne_zero (by intro h0; rw [h0, abs_zero] at hs; linarith)
    linarith [denomBump.nonneg' s]

lemma smoothRecip_contDiff : ContDiff ℝ (⊤ : ℕ∞) smoothRecip := by
  have hb : ContDiff ℝ (⊤ : ℕ∞) (denomBump : ℝ → ℝ) := denomBump.contDiff
  have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ (1 - denomBump s) * s) :=
    (contDiff_const.sub hb).mul contDiff_id
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ s ^ 2 + denomBump s) :=
    (contDiff_id.pow 2).add hb
  exact hnum.div hden fun s ↦ (denom_pos s).ne'

lemma smoothRecip_eq_inv {s : ℝ} (hs : 1 ≤ s) : smoothRecip s = s⁻¹ := by
  have hb0 : denomBump s = 0 := denomBump.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le zero_lt_one hs)]
    dsimp [denomBump]; linarith)
  simp only [smoothRecip, hb0, sub_zero, add_zero, one_mul]
  have hs0 : s ≠ 0 := by linarith
  field_simp [hs0]


/-- Finite smooth boundary cover and partition of unity subordinated to $C^{2,\theta}$ boundary
graph charts on a smooth Neumann domain. -/
theorem exists_boundary_partition {n : ℕ} {θ r₀ M : ℝ} {Ω : Set (Amb n)}
    (hbdd : Bornology.IsBounded Ω) (hθ0 : 0 < θ) (hck : HasCkHolderBoundary 2 θ r₀ M Ω) :
    0 < r₀ ∧ 0 ≤ M ∧
    ∃ (k : ℕ) (C : Fin k → BoundaryGraphChart n) (χ : Fin k → Amb n → ℝ) (Kχ : ℝ),
      0 ≤ Kχ ∧ (∀ i : Fin k, (C i).profile 0 = 0) ∧
      (∀ i : Fin k, ContDiff ℝ 2 (C i).profile) ∧
      (∀ i : Fin k, ∀ m ≤ 2, ∀ y' : Tang n,
        ‖iteratedFDeriv ℝ m (C i).profile y'‖ ≤ M) ∧
      (∀ i : Fin k, ∀ a b : Tang n,
        ‖iteratedFDeriv ℝ 2 (C i).profile a - iteratedFDeriv ℝ 2 (C i).profile b‖ ≤
          M * ‖a - b‖ ^ θ) ∧
      (∀ i : Fin k, (C i).MatchesCylinder r₀ M Ω) ∧
      (∀ i : Fin k, ContDiff ℝ (⊤ : ℕ∞) (χ i)) ∧
      (∀ i : Fin k, tsupport (χ i) ⊆ ball (C i).center (r₀ / 2)) ∧
      (∀ i : Fin k, ∀ x : Amb n, |χ i x| ≤ Kχ ∧ ‖fderiv ℝ (χ i) x‖ ≤ Kχ) ∧
      (∀ x ∈ frontier Ω, ∑ i : Fin k, χ i x = 1) := by
  obtain ⟨_, _, _, _, hr₀, hM, _, hcharts⟩ := hasCkHolderBoundary_iff.mp hck
  have hbd_cpt : IsCompact (frontier Ω) :=
    hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨S, hS_sub, hS_fin, hS_cov⟩ := hbd_cpt.elim_finite_subcover_image
    (c := fun z : Amb n ↦ ball z (r₀ / 4))
    (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ mem_biUnion hx (mem_ball_self (by positivity)))
  let Sfin : Finset (Amb n) := hS_fin.toFinset
  let k : ℕ := Sfin.card
  let e : {z : Amb n // z ∈ Sfin} ≃ Fin k := Sfin.equivFin
  have hmem_fr : ∀ i : Fin k, (e.symm i).1 ∈ frontier Ω := fun i ↦
    hS_sub (hS_fin.mem_toFinset.mp (e.symm i).2)
  have hchoose_chart : ∀ i : Fin k, ∃ C : BoundaryGraphChart n,
      C.center = (e.symm i).1 ∧ C.profile 0 = 0 ∧ ContDiff ℝ 2 C.profile ∧
      (∀ m ≤ 2, ∀ y' : Tang n, ‖iteratedFDeriv ℝ m C.profile y'‖ ≤ M) ∧
      (∀ a b : Tang n,
        ‖iteratedFDeriv ℝ 2 C.profile a - iteratedFDeriv ℝ 2 C.profile b‖ ≤
          M * ‖a - b‖ ^ θ) ∧
      C.MatchesCylinder r₀ M Ω := fun i ↦ by
    obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts (e.symm i).1 (hmem_fr i)
    exact ⟨C, hcent, h0, hcd, hbd, hhold hθ0, hmatch⟩
  choose C hC_cent hC_0 hC_c2 hC_bd hC_hold hC_match using hchoose_chart
  obtain ⟨_, _, hcut⟩ :=
    TauCeti.exists_forall_contDiff_cutoff_closedBall (E := Amb n)
  have hchoose_beta : ∀ i : Fin k, ∃ β : Amb n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧
      (∀ x ∈ closedBall (C i).center (r₀ / 4), β x = 1) ∧
      tsupport β ⊆ closedBall (C i).center (3 * r₀ / 8) := fun i ↦ by
    obtain ⟨β, hβ_cd, hβ_rng, hβ_eq, hβ_supp, _, _⟩ :=
      hcut (C i).center (r := r₀ / 4) (R := 3 * r₀ / 8) (by linarith) (by linarith)
    refine ⟨β, hβ_cd, fun x ↦ hβ_rng (mem_range_self x), fun x hx ↦ hβ_eq hx, hβ_supp⟩
  choose β hβ_cd hβ_rng hβ_eq hβ_supp using hchoose_beta
  let χ : Fin k → Amb n → ℝ := fun i x ↦ smoothRecip (∑ j : Fin k, β j x) * β i x
  have hχ_cd : ∀ i : Fin k, ContDiff ℝ (⊤ : ℕ∞) (χ i) := fun i ↦
    (smoothRecip_contDiff.comp (ContDiff.sum fun j _ ↦ hβ_cd j)).mul (hβ_cd i)
  have hχ_supp : ∀ i : Fin k, tsupport (χ i) ⊆ ball (C i).center (r₀ / 2) := fun i ↦ by
    have hsub1 : tsupport (χ i) ⊆ tsupport (β i) :=
      closure_minimal (fun x hx ↦ subset_closure fun h0 ↦ hx (by simp [χ, h0]))
        (isClosed_tsupport _)
    refine hsub1.trans ((hβ_supp i).trans ?_)
    exact closedBall_subset_ball (by linarith)
  have hχ_cs : ∀ i : Fin k, HasCompactSupport (χ i) := fun i ↦
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (C i).center (3 * r₀ / 8))
      (fun x hx ↦ (hβ_supp i) (subset_closure fun h0 ↦ hx (by simp [χ, h0])))
  have hχ_bd_each : ∀ i : Fin k, ∃ Bi : ℝ, 0 ≤ Bi ∧
      ∀ x : Amb n, |χ i x| ≤ Bi ∧ ‖fderiv ℝ (χ i) x‖ ≤ Bi := fun i ↦ by
    obtain ⟨B0, hB0_nn, hB0⟩ :=
      exists_global_bound_of_compactSupport (hχ_cd i).continuous (hχ_cs i)
    have hc1 : ContDiff ℝ 1 (χ i) := (hχ_cd i).of_le (by norm_num)
    obtain ⟨B1, hB1_nn, hB1⟩ :=
      exists_global_bound_of_compactSupport (hc1.continuous_fderiv one_ne_zero)
        ((hχ_cs i).fderiv (𝕜 := ℝ))
    refine ⟨max B0 B1, le_trans hB0_nn (le_max_left _ _), fun x ↦ ⟨?_, ?_⟩⟩
    · simpa [Real.norm_eq_abs] using (hB0 x).trans (le_max_left _ _)
    · exact (hB1 x).trans (le_max_right _ _)
  choose Bχ hBχ_nn hBχ using hχ_bd_each
  let Kχ : ℝ := ∑ i : Fin k, Bχ i
  have hKχ_nn : 0 ≤ Kχ := Finset.sum_nonneg fun i _ ↦ hBχ_nn i
  have hKχ : ∀ i : Fin k, ∀ x : Amb n,
      |χ i x| ≤ Kχ ∧ ‖fderiv ℝ (χ i) x‖ ≤ Kχ := fun i x ↦ by
    have hle : Bχ i ≤ Kχ :=
      Finset.single_le_sum (fun j _ ↦ hBχ_nn j) (Finset.mem_univ i)
    exact ⟨(hBχ i x).1.trans hle, (hBχ i x).2.trans hle⟩
  have hχ_sum : ∀ x ∈ frontier Ω, ∑ i : Fin k, χ i x = 1 := by
    intro x hx
    obtain ⟨z, hzS, hxz⟩ := mem_iUnion₂.mp (hS_cov hx)
    let i₀ : Fin k := e ⟨z, hS_fin.mem_toFinset.mpr hzS⟩
    have hcent_eq : (C i₀).center = z := by
      rw [hC_cent i₀]
      simp [i₀]
    have hβ_one : β i₀ x = 1 :=
      hβ_eq i₀ x (by rw [hcent_eq]; exact ball_subset_closedBall hxz)
    have hsum_ge : 1 ≤ ∑ j : Fin k, β j x := by
      rw [← hβ_one]
      exact Finset.single_le_sum (fun j _ ↦ (hβ_rng j x).1) (Finset.mem_univ i₀)
    have hsum_pos : (∑ j : Fin k, β j x) ≠ 0 := by linarith
    simp only [χ, ← Finset.mul_sum, smoothRecip_eq_inv hsum_ge, inv_mul_cancel₀ hsum_pos]
  exact ⟨hr₀, hM.le, k, C, χ, Kχ, hKχ_nn, hC_0, hC_c2, hC_bd, hC_hold, hC_match,
    hχ_cd, hχ_supp, hKχ, hχ_sum⟩

end ReactionDiffusionLib.ObliqueProblem.NormalLift

end
