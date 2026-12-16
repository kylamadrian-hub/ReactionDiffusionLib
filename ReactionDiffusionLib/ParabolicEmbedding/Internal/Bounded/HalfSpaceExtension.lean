/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeReflect

/-!
# Second-order reflection of `W^{2,1}_p` across a spatial hyperplane (internal)

On `ℝⁿ × ℝ`, let `Q = {x_k > 0}` (`spaceHalf k`). A function `u ∈ W^{2,1}_p(Q)` (Chen's weak class
`IsW21pSobolev`) whose derivatives are integrable on `Q` (for instance, `u` vanishes outside
a bounded set of `ℝⁿ × ℝ`) extends to `ℝ^{n+1}` by the second-order reflection of Hestenes and
Lions,
`ũ(x', x_k, t) = −3 u(x', −x_k, t) + 4 u(x', −x_k/2, t)` for `x_k < 0`
(`hrefl` with weights `(−3, 4)` and nodes `(−1, −1/2)`, `HyperplaneReflection.lean`). Its
derivatives are the reflections of the derivatives of `u`, where each normal derivative `D_k`
multiplies the weights by the nodes; the weights and their once-multiplied versions sum to one,
which is what makes the first and second derivatives glue
(`IsW21pSobolev.reflectSpace`). Each `L^p` norm is bounded by a fixed multiple of the norm on `Q`
(`eLpNorm_reflS_le`).

## References

* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1 and Theorem 1.1.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ

/-- The spatial coordinate `x_k` on `ℝⁿ × ℝ`. -/
def sL (k : Fin n) : 𝕏 →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)

/-- The spatial unit vector `(e_k, 0)`. -/
def sN (k : Fin n) : 𝕏 := (EuclideanSpace.single k 1, 0)

theorem sL_apply (k : Fin n) (y : 𝕏) : sL k y = y.1 k := by simp [sL]

theorem sL_sN (k : Fin n) : sL k (sN k) = 1 := by simp [sL, sN]

theorem sL_single {k i : Fin n} (hik : i ≠ k) :
    sL k ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) : 𝕏) = 0 := by
  rw [sL_apply]
  simp [Ne.symm hik]

theorem sL_time (k : Fin n) : sL k (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) : 𝕏) = 0 := by
  simp [sL]

/-- The half-space `{x_k > 0}`. -/
def spaceHalf (k : Fin n) : Set 𝕏 := {y | 0 < sL k y}

theorem isOpen_spaceHalf (k : Fin n) : IsOpen (spaceHalf (n := n) k) :=
  isOpen_lt continuous_const (sL k).continuous

/-- The Hestenes–Lions weights `(−3, 4)`. -/
def hlW : Fin 2 → ℝ := ![-3, 4]

/-- The Hestenes–Lions nodes `(−1, −1/2)`. -/
def hlS : Fin 2 → ℝ := ![-1, -1 / 2]

theorem hlS_neg : ∀ j, hlS j < 0 := by
  intro j; fin_cases j <;> norm_num [hlS]

theorem sum_hlW : ∑ j, hlW j = 1 := by simp [hlW, Fin.sum_univ_two]; norm_num

theorem sum_hlW_mul : ∑ j, hlW j * hlS j = 1 := by
  simp [hlW, hlS, Fin.sum_univ_two]; norm_num

/-- The weights of a function with `a` normal derivatives: `hlW j * hlS j ^ a`. -/
def hlWt (a : ℕ) : Fin 2 → ℝ := fun j => hlW j * hlS j ^ a

/-- The number of normal derivatives among `i`. -/
def nrm (k i : Fin n) : ℕ := if i = k then 1 else 0

/-- The second-order reflection with `a` normal derivatives. -/
def reflS (k : Fin n) (a : ℕ) (f : 𝕏 → ℂ) : 𝕏 → ℂ :=
  hrefl (sL k) (sN k) (hlWt a) hlS ((spaceHalf k).indicator f)

theorem hlWt_succ (a : ℕ) : (fun j => hlWt a j * hlS j) = hlWt (a + 1) := by
  funext j; simp [hlWt, pow_succ, mul_assoc]

theorem sum_hlWt_zero : ∑ j, hlWt 0 j = 1 := by simpa [hlWt] using sum_hlW

theorem sum_hlWt_one : ∑ j, hlWt 1 j = 1 := by simpa [hlWt] using sum_hlW_mul

theorem upperOpens_sL_univ (k : Fin n) :
    upperOpens (sL k) (⊤ : Opens 𝕏) = ⟨interior (spaceHalf k), isOpen_interior⟩ := by
  apply Opens.ext
  rw [coe_upperOpens, Opens.coe_top, univ_inter, Opens.coe_mk, (isOpen_spaceHalf k).interior_eq]
  rfl

theorem opens_interior_univ :
    (⟨interior (univ : Set 𝕏), isOpen_interior⟩ : Opens 𝕏) = ⊤ := by
  ext y; simp

/-- **`L^p` bound for the second-order reflection.** -/
theorem eLpNorm_reflS_le (k : Fin n) (a : ℕ) {q : ℝ≥0∞} (hq1 : 1 ≤ q) (hq : q ≠ ⊤)
    {f : 𝕏 → ℂ} (hf : AEStronglyMeasurable f (volume.restrict (spaceHalf k))) :
    eLpNorm (reflS k a f) q volume ≤
      (1 + ∑ j, ‖hlWt a j‖ₑ * ENNReal.ofReal |(hlS j)⁻¹| ^ (1 / q).toReal) *
        eLpNorm f q (volume.restrict (spaceHalf k)) := by
  have hm := (isOpen_spaceHalf (n := n) k).measurableSet
  have hg : AEStronglyMeasurable ((spaceHalf k).indicator f)
      (volume.restrict {y : 𝕏 | 0 < sL k y}) :=
    ((aestronglyMeasurable_indicator_iff hm).2 hf).restrict
  refine (eLpNorm_hrefl_le volume (sL_sN k) hlS_neg (d := hlWt a) hq1 hq hg).trans ?_
  gcongr
  exact eLpNorm_indicator_restrict_le hm f

/-- **Second-order reflection across `{x_k = 0}`.** If `u ∈ W^{2,1}_p({x_k > 0})` and `u` and its
derivatives are integrable on `{x_k > 0}`, the reflections form a function of
`W^{2,1}_p(ℝ^{n+1})`. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.reflectSpace
    {p : ℝ} (hp : 1 ≤ p) (k : Fin n) {u ut : 𝕏 → ℂ}
    {ux : Fin n → 𝕏 → ℂ} {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21pSobolev p (spaceHalf k) u ut ux uxx)
    (iu : IntegrableOn u (spaceHalf k)) (iut : IntegrableOn ut (spaceHalf k))
    (iux : ∀ i, IntegrableOn (ux i) (spaceHalf k))
    (iuxx : ∀ i j, IntegrableOn (uxx i j) (spaceHalf k)) :
    IsW21pSobolev p univ (reflS k 0 u) (reflS k 0 ut) (fun i => reflS k (nrm k i) (ux i))
      (fun i j => reflS k (nrm k i + nrm k j) (uxx i j)) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  have hm := (isOpen_spaceHalf (n := n) k).measurableSet
  have hq1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hp
  have hO : ∀ y ∈ (⊤ : Opens 𝕏), sL k y < 0 → ∀ j, hdil (sL k) (sN k) (hlS j) y ∈ (⊤ : Opens 𝕏) :=
    fun _ _ _ _ => trivial
  have hI {f : 𝕏 → ℂ} (hf : IntegrableOn f (spaceHalf k)) :
      IntegrableOn ((spaceHalf k).indicator f) {y : 𝕏 | 0 < sL k y} :=
    ((integrable_indicator_iff hm).2 hf).integrableOn
  have hind {f f' : 𝕏 → ℂ} {v : 𝕏}
      (hf : HasWeakLineDerivOn volume ⟨interior (spaceHalf k), isOpen_interior⟩ f f' v) :
      HasWeakLineDerivOn volume (upperOpens (sL k) ⊤) ((spaceHalf k).indicator f)
        ((spaceHalf k).indicator f') v := by
    have h := hf.indicator
    rw [upperOpens_sL_univ]
    simp only [Opens.coe_mk, (isOpen_spaceHalf k).interior_eq] at h ⊢
    exact h
  have hMem {f : 𝕏 → ℂ} (a : ℕ) (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (spaceHalf k))) :
      MemLp (reflS k a f) (ENNReal.ofReal p) (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact lt_of_le_of_lt (eLpNorm_reflS_le k a hq1 ENNReal.ofReal_ne_top hf.aestronglyMeasurable)
      (ENNReal.mul_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top, ENNReal.sum_lt_top.2
        fun j _ => ENNReal.mul_lt_top ENNReal.coe_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)⟩)
        hf.eLpNorm_lt_top)
  -- one weak derivative of a reflected function
  have hstep {f f' : 𝕏 → ℂ} (a : ℕ) (ha : a ≤ 1) (i : Fin n)
      (hf : IntegrableOn f (spaceHalf k)) (hf' : IntegrableOn f' (spaceHalf k))
      (hd : HasWeakLineDerivOn volume ⟨interior (spaceHalf k), isOpen_interior⟩ f f'
        (EuclideanSpace.single i 1, 0)) :
      HasWeakLineDerivOn volume ⟨interior (univ : Set 𝕏), isOpen_interior⟩ (reflS k a f)
        (reflS k (a + nrm k i) f') (EuclideanSpace.single i 1, 0) := by
    rw [opens_interior_univ]
    by_cases hik : i = k
    · subst hik
      have hs : ∑ j, hlWt a j = 1 := by
        interval_cases a
        · exact sum_hlWt_zero
        · exact sum_hlWt_one
      have := hasWeakLineDerivOn_hrefl_normal volume (sL_sN i) hlS_neg hO (hind hd) (hI hf)
        (hI hf') hs
      rw [hlWt_succ] at this
      simpa [reflS, nrm, sN] using this
    · have := hasWeakLineDerivOn_hrefl_tangent volume (sL_sN k) hlS_neg hO (sL_single hik)
        (hind hd) (hI hf) (hI hf') (hlWt a)
      simpa [reflS, nrm, hik] using this
  refine ⟨hMem 0 hu, fun i => hMem _ (hux i), fun i j => hMem _ (huxx i j), hMem 0 hut,
    fun i => ?_, fun i j => ?_, ?_⟩
  · simpa using hstep 0 (Nat.zero_le 1) i iu (iux i) (hdu i)
  · exact hstep (nrm k i) (by unfold nrm; split_ifs <;> norm_num) j (iux i) (iuxx i j)
      (hdux i j)
  · rw [opens_interior_univ]
    exact hasWeakLineDerivOn_hrefl_tangent volume (sL_sN k) hlS_neg hO (sL_time k)
      (hind hdt) (hI iu) (hI iut) (hlWt 0)

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
