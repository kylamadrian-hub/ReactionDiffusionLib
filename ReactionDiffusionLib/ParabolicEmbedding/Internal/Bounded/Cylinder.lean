/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry

/-!
# The cylinder `Q_T = Ω × (0, T]` and the weak Hessian (internal)

Basic facts about `W^{2,1}_p(Q_T)` in the sense of Chen, Definition 1.1
(`ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev`), on `Q_T = Ω × (0, T]`, `Ω` open:

* `interior_prod_Ioc`: the interior of `Q_T` is `Ω × (0, T)`;
* `restrict_interior_prod_Ioc`: `Q_T` and its interior carry the same restricted Lebesgue
  measure (the top `Ω × {T}` is a null set);
* `IsW21pSobolev.uxx_symm_interior`, `IsW21pSobolev.uxx_symm`: the weak Hessian is symmetric
  almost everywhere (`D_j D_i u = D_i D_j u`), the mixed weak derivatives commuting
  (`TauCeti.HasWeakLineDerivOn.comm`);
* `IsW21pSobolev.eLpNorm_uxx_le_w21Norm`: every second derivative, not only the pairs `i ≤ j` of
  the norm (1.3), is bounded in `L_p(Q_T)` by `‖u‖_{W^{2,1}_p(Q_T)}`.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1 and (1.3).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set TauCeti
open scoped ENNReal

variable {n : ℕ}

/-- The interior of the cylinder `Ω × (0, T]` is `Ω × (0, T)`. -/
theorem interior_prod_Ioc {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (T : ℝ) :
    interior (Ω ×ˢ Ioc 0 T) = Ω ×ˢ Ioo 0 T := by
  rw [interior_prod_eq, hΩ.interior_eq, interior_Ioc]

/-- The cylinder `Ω × (0, T]` and its interior carry the same restricted Lebesgue measure. -/
theorem restrict_interior_prod_Ioc {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (T : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (interior (Ω ×ˢ Ioc 0 T)) =
      volume.restrict (Ω ×ˢ Ioc 0 T) := by
  refine Measure.restrict_congr_set ?_
  rw [interior_prod_Ioc hΩ]
  refine ae_eq_set.2 ⟨?_, ?_⟩
  · rw [show Ω ×ˢ Ioo 0 T \ Ω ×ˢ Ioc 0 T = ∅ from
      sdiff_eq_empty.2 (prod_mono le_rfl Ioo_subset_Ioc_self), measure_empty]
  · refine measure_mono_null (t := univ ×ˢ {T}) ?_ ?_
    · rintro ⟨x, t⟩ ⟨⟨hx, ht0, htT⟩, hno⟩
      refine ⟨mem_univ x, ?_⟩
      by_contra hne
      exact hno ⟨hx, ht0, lt_of_le_of_ne htT hne⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **Symmetry of the weak Hessian** on the interior: `D_j D_i u = D_i D_j u` a.e. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.uxx_symm_interior
    {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p Q u ut ux uxx) (i j : Fin n) :
    uxx i j =ᵐ[volume.restrict (interior Q)] uxx j i := by
  obtain ⟨-, -, -, -, hu, hux, -⟩ := h
  have h' := (hu i).comm (hux i j) (hu j)
  exact h'.ae_eq (hux j i)

/-- **Symmetry of the weak Hessian** on `Q_T = Ω × (0, T]`: `D_j D_i u = D_i D_j u` a.e. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.uxx_symm
    {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {T : ℝ} {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx) (i j : Fin n) :
    uxx i j =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] uxx j i := by
  rw [← restrict_interior_prod_Ioc hΩ T]
  exact h.uxx_symm_interior i j

/-- Every weak second derivative is bounded in `L_p(Q_T)` by the norm (1.3). -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.eLpNorm_uxx_le_w21Norm
    {p : ℝ} (hp : 0 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {T : ℝ}
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx) (i j : Fin n) :
    eLpNorm (uxx i j) (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
      w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx :=
  ParabolicEmbedding.eLpNorm_uxx_le_w21Norm hp (h.uxx_symm hΩ) i j

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
