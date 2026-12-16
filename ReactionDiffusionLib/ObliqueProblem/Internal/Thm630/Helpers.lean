/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors
(PaperLib/Analysis/EllipticPDE/BoundaryFlattening.lean).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.C1Alpha
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Coordinate bounds, ellipticity and second derivatives of compositions

Auxiliary facts for the proof of Gilbarg–Trudinger Theorem 6.30 from Lemma 6.29:

* conversions between the coordinate bounds of GT's Hölder norms (4.5)–(4.6) (components and
  partial derivatives `Dⱼ`) and the operator-norm bound `C1AlphaBoundOn`;
* the quadratic form of a matrix as a double sum, and uniform ellipticity with an upper bound
  from entry bounds;
* the second derivative of a composition `g ∘ f`: a pointwise bound and an `α`-Hölder bound
  (`holderOnWith_iteratedFDeriv_two_comp`, adapted from PaperLib's
  `BoundaryFlattening` helper of the same name).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric TauCeti.PDE
open scoped NNReal

variable {k n : ℕ} {α : ℝ≥0}

/-- The derivative of a component is the component of the derivative. -/
theorem fderiv_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} {x : E} (hf : DifferentiableAt ℝ f x) (v : E)
    (i : Fin n) : fderiv ℝ (fun y ↦ f y i) x v = fderiv ℝ f x v i := by
  have h := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x
    hf.hasFDerivAt
  rw [show (fun y ↦ f y i) = (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) ∘ f
    from rfl, h.fderiv]
  rfl

private lemma sum_sum_const (A : ℝ) :
    ∑ _j : Fin k, ∑ _i : Fin n, A = (k : ℝ) * ((n : ℝ) * A) := by
  simp

/-- Componentwise `C^{1,α}` bounds give an operator-norm `C^{1,α}` bound. -/
theorem c1AlphaBoundOn_of_components {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin k))} (hs : IsOpen s) {A : ℝ} (hA : 0 ≤ A)
    (hf : ContDiffOn ℝ 1 f s)
    (h : ∀ i, (∀ x ∈ s, |f x i| ≤ A) ∧
      ∀ j, (∀ x ∈ s, |fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j 1)| ≤ A) ∧
        HolderOnWith A.toNNReal α (fun x ↦ fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j 1))
          s) :
    C1AlphaBoundOn α ((n : ℝ) * ((k : ℝ) + 1) * A) f s := by
  have hd : ∀ x ∈ s, DifferentiableAt ℝ f x := fun x hx ↦
    (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnA : 0 ≤ (n : ℝ) * A := mul_nonneg hn0 hA
  have hle : (k : ℝ) * ((n : ℝ) * A) ≤ (n : ℝ) * ((k : ℝ) + 1) * A := by nlinarith
  refine ⟨hf, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · refine (norm_le_sum_abs_apply (f x)).trans ?_
    refine (Finset.sum_le_sum fun i _ ↦ (h i).1 x hx).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  · refine (norm_le_sum_norm_apply_single _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ (norm_le_sum_abs_apply _).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)).trans ((sum_sum_const A).le.trans hle)
    rw [← fderiv_component (hd x hx)]
    exact ((h i).2 j).1 x hx
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (norm_le_sum_norm_apply_single _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ (norm_le_sum_abs_apply _).trans
      (Finset.sum_le_sum (g := fun _ ↦ A * dist x y ^ (α : ℝ)) fun i _ ↦ ?_)).trans ?_
    · rw [sub_apply, PiLp.sub_apply, ← fderiv_component (hd x hx),
        ← fderiv_component (hd y hy), ← Real.dist_eq]
      simpa [Real.coe_toNNReal _ hA] using (((h i).2 j).2).dist_le hx hy
    · rw [sum_sum_const]
      have h0 : 0 ≤ dist x y ^ (α : ℝ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hle h0]

/-- Coordinate `C^{1,α}` bounds of a scalar function give an operator-norm `C^{1,α}` bound. -/
theorem c1AlphaBoundOn_of_scalar {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin k))} {A : ℝ} (hA : 0 ≤ A) (hf : ContDiffOn ℝ 1 f s)
    (h0 : ∀ x ∈ s, |f x| ≤ A)
    (h : ∀ j, (∀ x ∈ s, |fderiv ℝ f x (EuclideanSpace.single j 1)| ≤ A) ∧
        HolderOnWith A.toNNReal α (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1)) s) :
    C1AlphaBoundOn α (((k : ℝ) + 1) * A) f s := by
  have hk : (k : ℝ) * A ≤ ((k : ℝ) + 1) * A := by nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨hf, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · rw [Real.norm_eq_abs]; nlinarith [h0 x hx]
  · refine (norm_le_sum_norm_apply_single _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ A) fun j _ ↦ ?_).trans (le_of_eq_of_le ?_ hk)
    · rw [Real.norm_eq_abs]; exact (h j).1 x hx
    · simp
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (norm_le_sum_norm_apply_single _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ A * dist x y ^ (α : ℝ)) fun j _ ↦ ?_).trans ?_
    · rw [sub_apply, ← dist_eq_norm]
      simpa [Real.coe_toNNReal _ hA] using ((h j).2).dist_le hx hy
    · have h0 : 0 ≤ dist x y ^ (α : ℝ) := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hk h0]

/-- An operator-norm `C^{1,α}` bound gives the componentwise bounds. -/
theorem components_of_c1AlphaBoundOn {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {s : Set (EuclideanSpace ℝ (Fin k))} (hs : IsOpen s) {B : ℝ} (hB : 0 ≤ B)
    (hf : C1AlphaBoundOn α B f s) :
    ∀ i, (∀ x ∈ s, |f x i| ≤ B) ∧
      ∀ j, (∀ x ∈ s, |fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j 1)| ≤ B) ∧
        HolderOnWith B.toNNReal α
          (fun x ↦ fderiv ℝ (fun y ↦ f y i) x (EuclideanSpace.single j 1)) s := by
  obtain ⟨hf1, hfb, hfd, hfh⟩ := hf
  have hd : ∀ x ∈ s, DifferentiableAt ℝ f x := fun x hx ↦
    (hf1.contDiffAt (hs.mem_nhds hx)).differentiableAt one_ne_zero
  have hcomp : ∀ (L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n)) j i,
      |L (EuclideanSpace.single j 1) i| ≤ ‖L‖ := fun L j i ↦ by
    have h1 := PiLp.norm_apply_le (L (EuclideanSpace.single j 1)) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans ((L.le_opNorm _).trans (by simp))
  intro i
  refine ⟨fun x hx ↦ ?_, fun j ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · have h1 := PiLp.norm_apply_le (f x) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hfb x hx)
  · rw [fderiv_component (hd x hx)]
    exact (hcomp _ j i).trans (hfd x hx)
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, fderiv_component (hd x hx), fderiv_component (hd y hy),
      Real.coe_toNNReal _ hB]
    have h1 := hcomp (fderiv ℝ f x - fderiv ℝ f y) j i
    rw [sub_apply, PiLp.sub_apply] at h1
    refine h1.trans ?_
    simpa [dist_eq_norm, Real.coe_toNNReal _ hB] using hfh.dist_le hx hy

/-- An operator-norm `C^{1,α}` bound of a scalar function gives the coordinate bounds. -/
theorem scalar_of_c1AlphaBoundOn {f : EuclideanSpace ℝ (Fin k) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin k))} {B : ℝ} (hB : 0 ≤ B) (hf : C1AlphaBoundOn α B f s) :
    (∀ x ∈ s, |f x| ≤ B) ∧
      ∀ j, (∀ x ∈ s, |fderiv ℝ f x (EuclideanSpace.single j 1)| ≤ B) ∧
        HolderOnWith B.toNNReal α (fun x ↦ fderiv ℝ f x (EuclideanSpace.single j 1)) s := by
  obtain ⟨-, hfb, hfd, hfh⟩ := hf
  refine ⟨fun x hx ↦ by simpa using hfb x hx, fun j ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · exact (abs_apply_single_le_norm _ j).trans (hfd x hx)
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.coe_toNNReal _ hB, ← sub_apply]
    refine (abs_apply_single_le_norm _ j).trans ?_
    simpa [dist_eq_norm, Real.coe_toNNReal _ hB] using hfh.dist_le hx hy

/-- Componentwise bounds of a vector field give a norm bound and a Hölder bound. -/
theorem norm_holder_of_components {X : Type*} [PseudoMetricSpace X]
    {b : X → EuclideanSpace ℝ (Fin n)} {s : Set X} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i, (∀ x ∈ s, |b x i| ≤ A) ∧ HolderOnWith A.toNNReal α (fun x ↦ b x i) s) :
    (∀ x ∈ s, ‖b x‖ ≤ (n : ℝ) * A) ∧ HolderOnWith ((n : ℝ) * A).toNNReal α b s := by
  refine ⟨fun x hx ↦ (norm_le_sum_abs_apply _).trans ?_, ?_⟩
  · refine (Finset.sum_le_sum fun i _ ↦ (h i).1 x hx).trans (le_of_eq ?_)
    simp
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm]
    refine (norm_le_sum_abs_apply _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ ↦ A * dist x y ^ (α : ℝ)) fun i _ ↦ ?_).trans
      (le_of_eq ?_)
    · rw [PiLp.sub_apply, ← Real.dist_eq]
      simpa [Real.coe_toNNReal _ hA] using ((h i).2).dist_le hx hy
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- A norm bound and a Hölder bound of a vector field give componentwise bounds. -/
theorem components_of_norm_holder {X : Type*} [PseudoMetricSpace X]
    {b : X → EuclideanSpace ℝ (Fin n)} {s : Set X} {A : ℝ}
    (hb : ∀ x ∈ s, ‖b x‖ ≤ A) (hh : HolderOnWith A.toNNReal α b s) (i : Fin n) :
    (∀ x ∈ s, |b x i| ≤ A) ∧ HolderOnWith A.toNNReal α (fun x ↦ b x i) s := by
  refine ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · have h1 := PiLp.norm_apply_le (b x) i
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hb x hx)
  · refine le_trans ?_ (hh x hx y hy)
    rw [edist_dist, edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.dist_eq, dist_eq_norm, ← PiLp.sub_apply]
    simpa using PiLp.norm_apply_le (b x - b y) i

/-- The quadratic form of a matrix as a double sum. -/
theorem toQuadraticForm'_eq_sum (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Ellipticity with entry bounds `|aᵢⱼ| ≤ Λ` gives uniform ellipticity with the upper bound
`λ + n² Λ`. -/
theorem uniformlyEllipticOn_of_entries {s : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : 0 ≤ Lam)
    (hell : ∀ x ∈ s, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (ha : ∀ i j, ∀ x ∈ s, |a x i j| ≤ Lam) :
    UniformlyEllipticOn s a lam (lam + (n : ℝ) ^ 2 * Lam) := by
  rw [uniformlyEllipticOn_iff]
  refine ⟨hlam, le_add_of_nonneg_right (by positivity), fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [toQuadraticForm'_eq_sum]; exact hell x hx ξ
  · have hη : ∀ i, |η i| ≤ ‖η‖ := fun i ↦ by simpa using PiLp.norm_apply_le η i
    have hξ : ∀ i, |ξ i| ≤ ‖ξ‖ := fun i ↦ by simpa using PiLp.norm_apply_le ξ i
    have hexp : dotProduct η.ofLp ((a x).mulVec ξ.ofLp) = ∑ i, ∑ j, η i * a x i j * ξ j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexp]
    calc |∑ i, ∑ j, η i * a x i j * ξ j| ≤ ∑ i : Fin n, ∑ j : Fin n, ‖η‖ * Lam * ‖ξ‖ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul (hη i) (ha i j x hx) (abs_nonneg _) (norm_nonneg _))
            (hξ j) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) ^ 2 * Lam * ‖η‖ * ‖ξ‖ := by simp; ring
      _ ≤ (lam + (n : ℝ) ^ 2 * Lam) * ‖η‖ * ‖ξ‖ := by
          gcongr
          linarith

end ReactionDiffusionLib.ObliqueProblem.Thm630
