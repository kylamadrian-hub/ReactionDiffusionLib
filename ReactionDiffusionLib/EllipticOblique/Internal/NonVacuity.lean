/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Non-vacuity of the elliptic oblique/Robin `W^{2,p}` statements

Lean evidence that the hypotheses of the elliptic oblique/Robin `W^{2,p}` theorem
(`ObliqueRobinW2p.lean`) and of its corollary with boundary coefficients given on `∂Ω` only
(`ObliqueRobinW2pOfFrontier.lean`) can be satisfied jointly, and that the classes in their
conclusions are inhabited. The theorems themselves are not used.

* `IsC2BarWitnessOn`: constants (`isC2BarWitnessOn_const`) and the first coordinate on a bounded
  set, with a nonzero first derivative (`isC2BarWitnessOn_coord`).
* `IsW2pSobolevOn`: the constant `1` on a set of finite measure (`isW2pSobolevOn_one`).
* `IsW1pSobolevOn`, `IsW1pZeroOn`: the zero function (`isW1pSobolevOn_zero`, `isW1pZeroOn_zero`).
* McShane extension of Lipschitz boundary coefficients (`exists_lipschitz_extension_of_frontier`):
  the extensions quantified over in the corollary exist.
* Joint satisfiability (`obliqueRobinW2p_hypotheses_satisfiable`,
  `obliqueRobinW2pOfFrontier_hypotheses_satisfiable`): for every `d ≥ 1`, the unit ball, `p = 2`,
  `a = I`, `b = c = 0`, `β(x) = x`, `γ = 0`, `κ = 1/2`, `K = 0`, `δ = 1` satisfy every hypothesis,
  the boundary `∂Ω` being nonempty (so that the obliqueness condition is not vacuous).

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Preface, p. xvi, §1.3, Definition 8.1.1, Section 9.3.
* E. J. McShane, *Extension of range of functions*, Bull. Amer. Math. Soc. 40 (1934), 837–842.
-/

public section

namespace ReactionDiffusionLib.EllipticOblique

open MeasureTheory Filter Topology TauCeti.PDE Metric
open scoped NNReal ENNReal

variable {d : ℕ}

/-- Constants are `C^2(Ω̄)` witnesses with zero derivatives. -/
theorem isC2BarWitnessOn_const (Ω : Set (EuclideanSpace ℝ (Fin d))) (z : ℂ) :
    IsC2BarWitnessOn Ω (fun _ => z) 0 0 := by
  have hb : ∀ w : ℂ, IsBddContExtendsToClosureOn Ω (fun _ => w) := fun w =>
    ⟨⟨‖w‖, fun _ _ => le_rfl⟩, continuousOn_const, ⟨fun _ => w, continuousOn_const,
      fun _ _ => rfl⟩⟩
  refine ⟨fun i x _ => hasDerivAt_const _ _, fun i j x _ => ?_, hb z, fun i => hb 0,
    fun i j => hb 0⟩
  exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℂ))

/-- The constant `1` is a nonzero member of `W^2_p(Ω)` when `Ω` has finite measure. -/
theorem isW2pSobolevOn_one (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : volume Ω < ∞) :
    IsW2pSobolevOn p Ω (fun _ => (1 : ℂ)) 0 0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ⟩
  refine ⟨memLp_const _, fun i => MemLp.zero, fun i j => MemLp.zero,
    fun _ => fun _ => 1, fun _ => 0, fun _ => 0, fun n => isC2BarWitnessOn_const Ω 1,
    fun n => ⟨memLp_const _, fun i => MemLp.zero, fun i j => MemLp.zero⟩, ?_, ?_, ?_⟩
  · simp
  · intro i; simp
  · intro i j; simp

/-- A `C^2(Ω̄)` witness with nonzero first derivative: the first coordinate on a bounded set. -/
theorem isC2BarWitnessOn_coord (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded Ω) :
    IsC2BarWitnessOn Ω (fun x => ((x ⟨0, hd⟩ : ℝ) : ℂ))
      (fun i _ => (((EuclideanSpace.single i (1 : ℝ)) ⟨0, hd⟩ : ℝ) : ℂ)) 0 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ((x ⟨0, hd⟩ : ℝ) : ℂ)) := by
    fun_prop
  obtain ⟨R, hR⟩ := hΩ.subset_closedBall 0
  have hb : ∀ w : ℂ, IsBddContExtendsToClosureOn Ω (fun _ => w) := fun w =>
    ⟨⟨‖w‖, fun _ _ => le_rfl⟩, continuousOn_const, ⟨fun _ => w, continuousOn_const,
      fun _ _ => rfl⟩⟩
  refine ⟨fun i x _ => ?_, fun i j x _ => ?_, ⟨⟨R, fun x hx => ?_⟩, hcont.continuousOn,
    ⟨_, hcont.continuousOn, fun _ _ => rfl⟩⟩, fun i => hb _, fun i j => hb 0⟩
  · set c : ℝ := (EuclideanSpace.single i (1 : ℝ)) ⟨0, hd⟩
    have h1 : HasDerivAt (fun s : ℝ => x ⟨0, hd⟩ + c * s) c 0 :=
      (hasDerivAt_const_add_iff (x ⟨0, hd⟩)).2 (hasDerivAt_const_mul c)
    convert HasDerivAt.ofReal_comp h1 using 1
    funext s
    simp [c, mul_comm]
  · exact hasDerivAt_const (x := (0 : ℝ))
      (c := (((EuclideanSpace.single i (1 : ℝ)) ⟨0, hd⟩ : ℝ) : ℂ))
  · have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    rw [Complex.norm_real]
    exact (PiLp.norm_apply_le x _).trans h1

/-- The zero function is in `W^1_p(Ω)` with zero derivatives. -/
theorem isW1pSobolevOn_zero (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsW1pSobolevOn p Ω 0 0 := by
  refine ⟨MemLp.zero, fun i => MemLp.zero, fun _ => 0, fun n => contDiff_const, ?_, ?_⟩
  · simp
  · intro i; simp

/-- The zero function is in `W̊^1_p(Ω)`. -/
theorem isW1pZeroOn_zero (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsW1pZeroOn p Ω 0 := by
  refine ⟨MemLp.zero, 0, fun _ => 0, fun i => MemLp.zero,
    fun n => ⟨contDiff_const, HasCompactSupport.zero, ?_⟩, ?_, ?_⟩
  · simp
  · simp
  · intro i; simp

/-- McShane: a function Lipschitz on `∂Ω` has an extension Lipschitz on `Ω̄` (indeed on `ℝ^d`)
equal to it on `∂Ω`. -/
theorem exists_lipschitz_extension_of_frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (hβ : ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |β x - β y| ≤ L * dist x y) :
    ∃ β' : EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |β' x - β' y| ≤ L * dist x y) ∧
      ∀ x ∈ frontier Ω, β' x = β x := by
  obtain ⟨L, hL⟩ := hβ
  have h : LipschitzOnWith L β (frontier Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      simpa [Real.dist_eq] using hL x hx y hy
  obtain ⟨g, hg, hgeq⟩ := h.extend_real
  refine ⟨g, ⟨L, fun x _ y _ => ?_⟩, fun x hx => (hgeq hx).symm⟩
  simpa [Real.dist_eq] using hg.dist_le_mul x y

/-- The coordinate functions are `1`-Lipschitz on any set. -/
theorem abs_coord_sub_le (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x i - y i| ≤ ((1 : ℝ≥0) : ℝ) * dist x y := by
  rw [NNReal.coe_one, one_mul, ← Real.dist_eq]
  exact PiLp.dist_apply_le x y i

/-- On the unit sphere, `β(x) = x` is uniformly oblique: `β · ν = |x|² = 1`. -/
theorem sum_coord_mul_c1OutwardNormal_ball (hd : 0 < d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∑ i, x i * c1OutwardNormal hd (ball (0 : EuclideanSpace ℝ (Fin d)) 1) x i = 1 := by
  rw [c1OutwardNormal_ball hd 0 one_pos hx, inv_one, one_smul, sub_zero]
  have hn : ‖x‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, mem_sphere_zero_iff_norm] at hx
  have h := real_inner_self_eq_norm_sq x
  rw [hn, one_pow, PiLp.inner_apply] at h
  simpa [sq] using h

/-- The unit sphere of `ℝ^d`, `d ≥ 1`, is nonempty. -/
theorem frontier_ball_nonempty (hd : 0 < d) :
    (frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1)).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin d)) one_ne_zero, mem_sphere_zero_iff_norm]
  simp

/-- The identity matrix is symmetric and `1/2`-elliptic. -/
theorem one_matrix_elliptic (ξ : Fin d → ℝ) :
    (1 / 2 : ℝ) * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j ∧
      ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j ≤
        (1 / 2 : ℝ)⁻¹ * ∑ i, ξ i ^ 2 := by
  have hsum : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j = ∑ i, ξ i ^ 2 := by
    simp [Matrix.one_apply, sq]
  have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (ξ i)
  rw [hsum]
  constructor <;> linarith

/-- **Joint satisfiability of the hypotheses of the elliptic oblique/Robin `W^{2,p}` theorem**
(`ObliqueRobinW2p.lean`), with every binder of that statement, for every `d ≥ 1`; the boundary
is nonempty, so that the obliqueness condition is not vacuous. -/
theorem obliqueRobinW2p_hypotheses_satisfiable (d : ℕ) (hd : 0 < d) :
    ∃ (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ K δ : ℝ)
      (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
      (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ),
      1 < p ∧ p < ∞ ∧ IsC11Domain hd Ω ∧ (0 < κ ∧ κ < 1) ∧ 0 ≤ K ∧ 0 < δ ∧
      (∀ x ∈ Ω, ∀ i j, a x i j = a x j i) ∧
      (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
        κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2) ∧
      ContinuousOn a (closure Ω) ∧
      (∀ i, AEMeasurable (b i) (volume.restrict Ω)) ∧
      (∀ i, ∀ x ∈ Ω, |b i x| ≤ K) ∧
      AEMeasurable c (volume.restrict Ω) ∧
      (∀ x ∈ Ω, |c x| ≤ K) ∧
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |β i x - β i y| ≤ L * dist x y) ∧
      (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        |γ x - γ y| ≤ L * dist x y) ∧
      (∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) ∧
      (frontier Ω).Nonempty := by
  refine ⟨2, ball 0 1, 1 / 2, 0, 1, fun _ => 1, fun _ _ => 0, fun _ => 0, fun i x => x i,
    fun _ => 0, by norm_num, by simp, isC11Domain_ball hd 0 one_pos, by norm_num, le_rfl,
    one_pos, fun _ _ i j => ?_, fun _ _ ξ => one_matrix_elliptic ξ, continuousOn_const,
    fun _ => aemeasurable_const, fun _ _ _ => by simp, aemeasurable_const,
    fun _ _ => by simp, fun i => ⟨1, fun x _ y _ => abs_coord_sub_le x y i⟩,
    ⟨1, fun x _ y _ => by simp⟩, fun x hx => ?_, frontier_ball_nonempty hd⟩
  · simp [Matrix.one_apply, eq_comm]
  · rw [sum_coord_mul_c1OutwardNormal_ball hd hx, abs_one]

/-- **Joint satisfiability of the hypotheses of the corollary with boundary coefficients given on
`∂Ω` only** (`ObliqueRobinW2pOfFrontier.lean`), with every binder of that statement, for every
`d ≥ 1`; the boundary is nonempty, and an admissible Lipschitz extension of `(β, γ)` exists. -/
theorem obliqueRobinW2pOfFrontier_hypotheses_satisfiable (d : ℕ) (hd : 0 < d) :
    ∃ (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) (κ K δ : ℝ)
      (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
      (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ),
      1 < p ∧ p < ∞ ∧ IsC11Domain hd Ω ∧ (0 < κ ∧ κ < 1) ∧ 0 ≤ K ∧ 0 < δ ∧
      (∀ x ∈ Ω, ∀ i j, a x i j = a x j i) ∧
      (∀ x ∈ Ω, ∀ ξ : Fin d → ℝ,
        κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j ∧
          ∑ i, ∑ j, a x i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2) ∧
      ContinuousOn a (closure Ω) ∧
      (∀ i, AEMeasurable (b i) (volume.restrict Ω)) ∧
      (∀ i, ∀ x ∈ Ω, |b i x| ≤ K) ∧
      AEMeasurable c (volume.restrict Ω) ∧
      (∀ x ∈ Ω, |c x| ≤ K) ∧
      (∀ i, ∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
        |β i x - β i y| ≤ L * dist x y) ∧
      (∃ L : ℝ≥0, ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω,
        |γ x - γ y| ≤ L * dist x y) ∧
      (∀ x ∈ frontier Ω, δ ≤ |∑ i, β i x * c1OutwardNormal hd Ω x i|) ∧
      (frontier Ω).Nonempty ∧
      ∃ (β' : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ' : EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ i, ∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
          |β' i x - β' i y| ≤ L * dist x y) ∧
        (∃ L : ℝ≥0, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |γ' x - γ' y| ≤ L * dist x y) ∧
        (∀ x ∈ frontier Ω, (∀ i, β' i x = β i x) ∧ γ' x = γ x) := by
  obtain ⟨p, Ω, κ, K, δ, a, b, c, β, γ, hp, hp', hΩ, hκ, hK, hδ, hsymm, hell, hcont, hbm, hbb,
    hcm, hcb, hβ, hγ, hobl, hne⟩ := obliqueRobinW2p_hypotheses_satisfiable d hd
  have hfr : frontier Ω ⊆ closure Ω := frontier_subset_closure
  refine ⟨p, Ω, κ, K, δ, a, b, c, β, γ, hp, hp', hΩ, hκ, hK, hδ, hsymm, hell, hcont, hbm, hbb,
    hcm, hcb, fun i => ?_, ?_, hobl, hne, β, γ, hβ, hγ, fun x _ => ⟨fun _ => rfl, rfl⟩⟩
  · obtain ⟨L, hL⟩ := hβ i
    exact ⟨L, fun x hx y hy => hL x (hfr hx) y (hfr hy)⟩
  · obtain ⟨L, hL⟩ := hγ
    exact ⟨L, fun x hx y hy => hL x (hfr hx) y (hfr hy)⟩

end ReactionDiffusionLib.EllipticOblique

end
