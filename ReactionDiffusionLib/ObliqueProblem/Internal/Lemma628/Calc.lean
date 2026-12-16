/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Scaling
import TauCeti.Topology.MetricSpace.Holder

/-!
# Calculus under a linear change of variables `y ↦ G y`

For a linear map `G : ℝ^q → ℝ^p` and `u ∈ C²(Ω)`, `Ω ⊆ ℝ^p` open, we record:

* `D(u ∘ G)(y) = Du(G y) ∘ G` and `D²(u ∘ G)(y)[v, w] = D²u(G y)[G v, G w]` for `G y ∈ Ω`;
* the expansion of `D²u(x)[v, w]` in the unit vectors, and its symmetry;
* `Σₖ D²(u ∘ G)(y)[eₖ, eₖ] = κ Σᵢⱼ Aᵢⱼ D²u(G y)[eᵢ, eⱼ]` when
  `Σₖ (G eₖ)ᵢ (G eₖ)ⱼ = κ (Aᵢⱼ + Aⱼᵢ)/2`;
* the bounds of GT (4.5)–(4.6) for `φ ∘ Γ` and `κ f ∘ G`, with `Γ`, `G` linear.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma628

open Set Metric
open scoped NNReal

/-- `γ^α ≤ 1 + γ` for `γ ≥ 0` and `0 ≤ α ≤ 1`. -/
theorem rpow_le_one_add {γ : ℝ} (hγ : 0 ≤ γ) {α : ℝ≥0} (hα1 : α ≤ 1) :
    γ ^ (α : ℝ) ≤ 1 + γ := by
  rcases le_total γ 1 with h | h
  · exact (Real.rpow_le_one hγ h α.coe_nonneg).trans (by linarith)
  · calc γ ^ (α : ℝ) ≤ γ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h (by exact_mod_cast hα1)
      _ = γ := Real.rpow_one γ
      _ ≤ 1 + γ := by linarith

section General

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {u : E → ℝ} {Ω : Set E}

/-- `D(u ∘ G)(y) = Du(G y) ∘ G`. -/
theorem fderiv_comp_clm (G : E' →L[ℝ] E) (hu : ContDiffOn ℝ 2 u Ω) (hΩ : IsOpen Ω) {y : E'}
    (hy : G y ∈ Ω) : fderiv ℝ (u ∘ G) y = (fderiv ℝ u (G y)).comp G := by
  have hd : DifferentiableAt ℝ u (G y) :=
    (hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by norm_num)
  rw [fderiv_comp y hd G.differentiableAt, G.fderiv]

/-- `D²(u ∘ G)(y)[v, w] = D²u(G y)[G v, G w]`. -/
theorem iteratedFDeriv_two_comp_clm (G : E' →L[ℝ] E) (hu : ContDiffOn ℝ 2 u Ω)
    (hΩ : IsOpen Ω) {y : E'} (hy : G y ∈ Ω) (v w : E') :
    iteratedFDeriv ℝ 2 (u ∘ G) y ![v, w] = iteratedFDeriv ℝ 2 u (G y) ![G v, G w] := by
  have hΩ' : IsOpen (G ⁻¹' Ω) := hΩ.preimage G.continuous
  have h := G.iteratedFDerivWithin_comp_right hu hΩ.uniqueDiffOn hΩ'.uniqueDiffOn hy
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hΩ' hy, iteratedFDerivWithin_of_isOpen 2 hΩ hy] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext i; fin_cases i <;> rfl

/-- Symmetry of `D²u(x)` for `u ∈ C²(Ω)`. -/
theorem iteratedFDeriv_two_symm (hu : ContDiffOn ℝ 2 u Ω) (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω)
    (v w : E) : iteratedFDeriv ℝ 2 u x ![v, w] = iteratedFDeriv ℝ 2 u x ![w, v] := by
  have hs := (hu.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact hs v w

end General

/-- Expansion of `D²u(x)[v, w]` in the unit vectors. -/
theorem iteratedFDeriv_two_expand {p : ℕ} (u : EuclideanSpace ℝ (Fin p) → ℝ)
    (x v w : EuclideanSpace ℝ (Fin p)) :
    iteratedFDeriv ℝ 2 u x ![v, w] = ∑ i, ∑ j, v i * w j *
      iteratedFDeriv ℝ 2 u x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  have hv : ∀ v : EuclideanSpace ℝ (Fin p), v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) :=
    fun v ↦ by ext i; simp [Pi.single_apply]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  conv_lhs => rw [hv v, hv w]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The Laplacian of `u ∘ G`.** -/
theorem laplacian_comp_clm {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (G : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) (κ : ℝ)
    (hG : ∀ i j, ∑ k, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j =
      κ * ((A i j + A j i) / 2))
    {u : EuclideanSpace ℝ (Fin p) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin p))}
    (hu : ContDiffOn ℝ 2 u Ω) (hΩ : IsOpen Ω) {y : EuclideanSpace ℝ (Fin q)} (hy : G y ∈ Ω) :
    ∑ k, iteratedFDeriv ℝ 2 (u ∘ G) y ![EuclideanSpace.single k 1, EuclideanSpace.single k 1] =
      κ * ∑ i, ∑ j, A i j *
        iteratedFDeriv ℝ 2 u (G y) ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] := by
  set H : Fin p → Fin p → ℝ := fun i j ↦
    iteratedFDeriv ℝ 2 u (G y) ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] with hH
  have hsymm : ∀ i j, H i j = H j i := fun i j ↦ iteratedFDeriv_two_symm hu hΩ hy _ _
  have hk : ∀ k, iteratedFDeriv ℝ 2 (u ∘ G) y
      ![EuclideanSpace.single k 1, EuclideanSpace.single k 1] =
      ∑ i, ∑ j, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j * H i j :=
    fun k ↦ by rw [iteratedFDeriv_two_comp_clm G hu hΩ hy, iteratedFDeriv_two_expand u (G y)]
  simp_rw [hk]
  have h1 : ∑ i, ∑ j, A j i * H i j = ∑ i, ∑ j, A i j * H i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsymm]
  calc ∑ k, ∑ i, ∑ j, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j * H i j
      = ∑ i, ∑ j, (∑ k, G (EuclideanSpace.single k 1) i * G (EuclideanSpace.single k 1) j) *
          H i j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
    _ = ∑ i, ∑ j, κ / 2 * (A i j * H i j + A j i * H i j) := by
        simp_rw [hG]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = κ * ∑ i, ∑ j, A i j * H i j := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, h1]
        ring

/-- **Bounds for `φ ∘ Γ`.** The derivative bounds of GT (4.5)–(4.6) for `φ` on `T` give those
for `φ ∘ Γ` on `T'`, `Γ` linear with `‖Γ‖ ≤ γ`, `Γ(T') ⊆ T`. -/
theorem fderiv_comp_bounds {p q : ℕ} {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ : EuclideanSpace ℝ (Fin p) → ℝ} {T : Set (EuclideanSpace ℝ (Fin p))}
    {T' : Set (EuclideanSpace ℝ (Fin q))}
    (Γ : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin p)) {γ Mφ : ℝ} (hγ : 0 ≤ γ)
    (hM : 0 ≤ Mφ) (hΓ : ∀ z, ‖Γ z‖ ≤ γ * ‖z‖) (hT : IsOpen T) (hφ : ContDiffOn ℝ 1 φ T)
    (hmaps : MapsTo Γ T' T)
    (hφ' : ∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
      HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) :
    ∀ j, (∀ z ∈ T', |fderiv ℝ (φ ∘ Γ) z (EuclideanSpace.single j 1)| ≤
        Mφ * ((p + 1) * (1 + γ) ^ 2)) ∧
      HolderOnWith (Mφ * ((p + 1) * (1 + γ) ^ 2)).toNNReal α
        (fun z ↦ fderiv ℝ (φ ∘ Γ) z (EuclideanSpace.single j 1)) T' := by
  have hD : ∀ z ∈ T', fderiv ℝ (φ ∘ Γ) z = (fderiv ℝ φ (Γ z)).comp Γ := fun z hz ↦ by
    have hd : DifferentiableAt ℝ φ (Γ z) :=
      (hφ.contDiffAt (hT.mem_nhds (hmaps hz))).differentiableAt one_ne_zero
    rw [fderiv_comp z hd Γ.differentiableAt, Γ.fderiv]
  have hnorm : ∀ x' ∈ T, ‖fderiv ℝ φ x'‖ ≤ p * Mφ := fun x' hx' ↦ by
    refine (Thm626.norm_le_sum_abs_apply_single _).trans ?_
    calc ∑ j, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ ∑ _j : Fin p, Mφ :=
          Finset.sum_le_sum fun j _ ↦ (hφ' j).1 x' hx'
      _ = p * Mφ := by simp
  have hhold : ∀ x' ∈ T, ∀ x'' ∈ T,
      ‖fderiv ℝ φ x' - fderiv ℝ φ x''‖ ≤ p * Mφ * dist x' x'' ^ (α : ℝ) := fun x' hx' x'' hx'' ↦ by
    refine (Thm626.norm_le_sum_abs_apply_single _).trans ?_
    calc ∑ j, |(fderiv ℝ φ x' - fderiv ℝ φ x'') (EuclideanSpace.single j 1)|
        ≤ ∑ _j : Fin p, Mφ * dist x' x'' ^ (α : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have := (hφ' j).2.dist_le hx' hx''
          rw [Real.coe_toNNReal _ hM, Real.dist_eq] at this
          simpa using this
      _ = p * Mφ * dist x' x'' ^ (α : ℝ) := by simp; ring
  have hΓe : ∀ j, ‖Γ (EuclideanSpace.single j 1)‖ ≤ γ := fun j ↦ by
    simpa using hΓ (EuclideanSpace.single j 1)
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  intro j
  refine ⟨fun z hz ↦ ?_, HolderOnWith.of_dist_le fun z hz z' hz' ↦ ?_⟩
  · rw [hD z hz, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ φ (Γ z) (Γ (EuclideanSpace.single j 1))‖
        ≤ ‖fderiv ℝ φ (Γ z)‖ * ‖Γ (EuclideanSpace.single j 1)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (p * Mφ) * γ := mul_le_mul (hnorm _ (hmaps hz)) (hΓe j) (norm_nonneg _) (by positivity)
      _ ≤ Mφ * ((p + 1) * (1 + γ) ^ 2) := by
          have : γ ≤ (1 + γ) ^ 2 := by nlinarith
          have : (p : ℝ) ≤ p + 1 := by linarith
          calc p * Mφ * γ = Mφ * (p * γ) := by ring
            _ ≤ Mφ * ((p + 1) * (1 + γ) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (by assumption) hγ
                  (by positivity)) hM
  · rw [Real.coe_toNNReal _ (by positivity), hD z hz, hD z' hz', Real.dist_eq,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs,
      ← sub_apply]
    have hdΓ : dist (Γ z) (Γ z') ^ (α : ℝ) ≤ γ ^ (α : ℝ) * dist z z' ^ (α : ℝ) := by
      rw [← Real.mul_rpow hγ dist_nonneg]
      refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hΓ _
    have hγα := rpow_le_one_add hγ hα1
    calc ‖(fderiv ℝ φ (Γ z) - fderiv ℝ φ (Γ z')) (Γ (EuclideanSpace.single j 1))‖
        ≤ ‖fderiv ℝ φ (Γ z) - fderiv ℝ φ (Γ z')‖ * ‖Γ (EuclideanSpace.single j 1)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (p * Mφ * dist (Γ z) (Γ z') ^ (α : ℝ)) * γ :=
          mul_le_mul (hhold _ (hmaps hz) _ (hmaps hz')) (hΓe j) (norm_nonneg _) (by positivity)
      _ ≤ (p * Mφ * ((1 + γ) * dist z z' ^ (α : ℝ))) * (1 + γ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hdΓ.trans ?_) (by positivity))
            (by linarith) hγ (by positivity)
          exact mul_le_mul_of_nonneg_right hγα (by positivity)
      _ ≤ Mφ * ((p + 1) * (1 + γ) ^ 2) * dist z z' ^ (α : ℝ) := by
          have h0 : 0 ≤ Mφ * (1 + γ) ^ 2 * dist z z' ^ (α : ℝ) := by positivity
          nlinarith

/-- **Bounds for `κ f ∘ G`.** -/
theorem comp_clm_bounds {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {α : ℝ≥0} (hα1 : α ≤ 1) (G : E' →L[ℝ] E)
    {g κ Mf : ℝ} (hg : 0 ≤ g) (hκ : 0 ≤ κ) (hM : 0 ≤ Mf) (hG : ∀ y, ‖G y‖ ≤ g * ‖y‖)
    {f : E → ℝ} {Ω : Set E} {Ω' : Set E'} (hmaps : MapsTo G Ω' Ω) (hf : ∀ x ∈ Ω, |f x| ≤ Mf)
    (hfh : HolderOnWith Mf.toNNReal α f Ω) :
    (∀ y ∈ Ω', |κ * f (G y)| ≤ κ * Mf * (1 + g)) ∧
      HolderOnWith (κ * Mf * (1 + g)).toNNReal α (fun y ↦ κ * f (G y)) Ω' := by
  refine ⟨fun y hy ↦ ?_, HolderOnWith.of_dist_le fun y hy y' hy' ↦ ?_⟩
  · rw [abs_mul, abs_of_nonneg hκ, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hf _ (hmaps hy)).trans (le_mul_of_one_le_right hM
      (by linarith))) hκ
  · rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg hκ]
    have h1 := hfh.dist_le (hmaps hy) (hmaps hy')
    rw [Real.coe_toNNReal _ hM, Real.dist_eq] at h1
    have h2 : dist (G y) (G y') ^ (α : ℝ) ≤ (1 + g) * dist y y' ^ (α : ℝ) := by
      calc dist (G y) (G y') ^ (α : ℝ) ≤ (g * dist y y') ^ (α : ℝ) := by
            refine Real.rpow_le_rpow dist_nonneg ?_ α.coe_nonneg
            rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact hG _
        _ = g ^ (α : ℝ) * dist y y' ^ (α : ℝ) := Real.mul_rpow hg dist_nonneg
        _ ≤ (1 + g) * dist y y' ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (rpow_le_one_add hg hα1) (by positivity)
    calc κ * |f (G y) - f (G y')| ≤ κ * (Mf * ((1 + g) * dist y y' ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hM)) hκ
      _ = κ * Mf * (1 + g) * dist y y' ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.Lemma628

end
