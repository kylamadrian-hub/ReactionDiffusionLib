/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeCutoff
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# The exponential transform of strong sub- and supersolutions (internal)

For `w = e^{−λ t} u`: `w_t − a^{ij} D_{ij} w − b^i D_i w − (c − λ) w` equals
`e^{−λ t} (u_t − a^{ij} D_{ij} u − b^i D_i u − c u)`. This is the substitution of Chen, Ch. 7,
Remark after (3.4) ("(3.4) may be relaxed to `−C_0 ≤ c ≤ Λ` by substituting
`v = e^{−C_0 t} u`"), used to remove the zeroth-order coefficient: with `λ ≥ sup c`, a strong
subsolution `w` of the shifted equation satisfies
`w_t − a^{ij} D_{ij} w − b^i D_i w ≤ e^{−λ t} f` wherever `w ≥ 0`; with `λ ≤ inf c`, a nonnegative
strong supersolution satisfies the reverse inequality with no zeroth-order term.

* `isW21pSobolev_exp_mul`: `e^{−λ t} u ∈ W^{2,1}_p(Q)` with the Leibniz derivatives, for `Q` of
  bounded time extent.
* `IsParabolicStrongSubsolution.exp_mul`, `IsParabolicStrongSolution.exp_mul`: the transformed
  equation (Lam–Lou, §1.2, strong sense, as in Theorems 1.2.5 and 1.2.7).

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Remark after (3.4), p. 164.
* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.2,
  pp. 11–13.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti ReactionDiffusionLib.ParabolicEmbedding
open scoped ContDiff

variable {n : ℕ}

private theorem hasDerivAt_exp_neg_mul (lam t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-lam * t)) (-lam * Real.exp (-lam * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-lam)).exp
  simpa [mul_comm] using h

private theorem contDiff_exp_neg_mul (lam : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-lam * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

/-- **Leibniz rule for `e^{−λ t} u`.** If `u ∈ W^{2,1}_p(Q)` (complex coercions of real fields)
and `Q ⊆ ℝ^n × [t₁, t₂]`, then `e^{−λ t} u ∈ W^{2,1}_p(Q)` with `D_t = e^{−λ t}(u_t − λ u)`,
`D_i = e^{−λ t} D_i u`, `D_j D_i = e^{−λ t} D_j D_i u`. -/
theorem isW21pSobolev_exp_mul {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {t₁ t₂ : ℝ}
    (hQ : Q ⊆ univ ×ˢ Icc t₁ t₂) (lam : ℝ)
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((Real.exp (-lam * X.2) * u X : ℝ) : ℂ))
      (fun X => ((Real.exp (-lam * X.2) * (ut X - lam * u X) : ℝ) : ℂ))
      (fun i X => ((Real.exp (-lam * X.2) * ux i X : ℝ) : ℂ))
      (fun i j X => ((Real.exp (-lam * X.2) * uxx i j X : ℝ) : ℂ)) := by
  obtain ⟨hu, hux, huxx, hut, hdx, hdxx, hdt⟩ := h
  have hψc : ContDiff ℝ ∞ (fun X : EuclideanSpace ℝ (Fin n) × ℝ => Real.exp (-lam * X.2)) :=
    (contDiff_exp_neg_mul lam).comp contDiff_snd
  have hη : Differentiable ℝ (fun t : ℝ => Real.exp (-lam * t)) := fun t =>
    (hasDerivAt_exp_neg_mul lam t).differentiableAt
  have hderiv : ∀ t, deriv (fun t : ℝ => Real.exp (-lam * t)) t = -lam * Real.exp (-lam * t) :=
    fun t => (hasDerivAt_exp_neg_mul lam t).deriv
  have hsp (i : Fin n) (X : EuclideanSpace ℝ (Fin n) × ℝ) :
      fderiv ℝ (fun X : EuclideanSpace ℝ (Fin n) × ℝ => Real.exp (-lam * X.2)) X
        ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ))) = 0 := by
    rw [Bounded.fderiv_comp_snd_apply hη]; simp
  have htm (X : EuclideanSpace ℝ (Fin n) × ℝ) :
      fderiv ℝ (fun X : EuclideanSpace ℝ (Fin n) × ℝ => Real.exp (-lam * X.2)) X
        (((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) = -lam * Real.exp (-lam * X.2) := by
    rw [Bounded.fderiv_comp_snd_apply hη, hderiv]; simp
  -- `L^p` bounds: `|e^{−λ t}| ≤ M` on `Q`
  set M : ℝ := Real.exp (|lam| * (|t₁| + |t₂|)) with hMdef
  have hbound : ∀ᵐ X ∂(volume.restrict Q), ‖Real.exp (-lam * X.2)‖ ≤ M := by
    refine ae_restrict_of_ae_restrict_of_subset hQ ?_
    refine (ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)).mono fun X hX => ?_
    have ht : X.2 ∈ Icc t₁ t₂ := hX.2
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : |X.2| ≤ |t₁| + |t₂| := by
      rcases le_total 0 X.2 with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [le_abs_self t₂, abs_nonneg t₁, ht.2]
      · rw [abs_of_nonpos h0]; linarith [neg_abs_le t₁, abs_nonneg t₂, ht.1]
    calc -lam * X.2 ≤ |-lam * X.2| := le_abs_self _
      _ = |lam| * |X.2| := by rw [abs_mul, abs_neg]
      _ ≤ |lam| * (|t₁| + |t₂|) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have hL {g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
      (hg : MemLp (fun X => (g X : ℂ)) (ENNReal.ofReal p) (volume.restrict Q)) :
      MemLp (fun X => ((Real.exp (-lam * X.2) * g X : ℝ) : ℂ)) (ENNReal.ofReal p)
        (volume.restrict Q) := by
    refine hg.of_le_mul (c := M) ?_ ?_
    · have hψm : AEStronglyMeasurable (fun X : EuclideanSpace ℝ (Fin n) × ℝ =>
          ((Real.exp (-lam * X.2) : ℝ) : ℂ)) (volume.restrict Q) :=
        (Complex.continuous_ofReal.comp hψc.continuous).aestronglyMeasurable
      have := hψm.mul hg.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun X => ?_)
      simp
    · filter_upwards [hbound] with X hX
      rw [Complex.ofReal_mul, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  have hcongr (g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
      (fun X => ((Real.exp (-lam * X.2) * g X : ℝ) : ℂ)) =
        fun X => Real.exp (-lam * X.2) • (g X : ℂ) := by
    funext X; rw [Complex.real_smul, Complex.ofReal_mul]
  have htime : (fun X : EuclideanSpace ℝ (Fin n) × ℝ =>
      ((Real.exp (-lam * X.2) * (ut X - lam * u X) : ℝ) : ℂ)) =
      (fun X => ((Real.exp (-lam * X.2) * ut X : ℝ) : ℂ)) -
        fun X => (lam : ℂ) * ((Real.exp (-lam * X.2) * u X : ℝ) : ℂ) := by
    funext X; simp only [Pi.sub_apply]; push_cast; ring
  refine ⟨hL hu, fun i => hL (hux i), fun i j => hL (huxx i j), ?_, fun i => ?_,
    fun i j => ?_, ?_⟩
  · rw [htime]
    exact (hL hut).sub ((hL hu).const_mul (lam : ℂ))
  · beta_reduce
    rw [hcongr u, hcongr (ux i)]
    refine ((hdx i).contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [hsp i X, zero_smul, add_zero]
  · beta_reduce
    rw [hcongr (ux i), hcongr (uxx i j)]
    refine ((hdxx i j).contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [hsp j X, zero_smul, add_zero]
  · rw [hcongr u]
    refine (hdt.contDiff_smul hψc).congr_ae_deriv (Eventually.of_forall fun X => ?_)
    beta_reduce
    rw [htm X, Complex.real_smul, Complex.real_smul]
    push_cast
    ring

/-- **Exponential transform of a strong subsolution.** If `u_t − a^{ij} D_{ij} u − b^i D_i u − c u
≤ f` a.e. in `Q ⊆ ℝ^n × [t₁, t₂]` in the strong sense, then `w = e^{−λ t} u` satisfies
`w_t − a^{ij} D_{ij} w − b^i D_i w − (c − λ) w ≤ e^{−λ t} f`. -/
theorem IsParabolicStrongSubsolution.exp_mul {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {t₁ t₂ : ℝ} (hQ : Q ⊆ univ ×ˢ Icc t₁ t₂) (lam : ℝ)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c f u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSubsolution q Q a b c f u) :
    LamLou.IsParabolicStrongSubsolution q Q a b (fun X => c X - lam)
      (fun X => Real.exp (-lam * X.2) * f X) (fun X => Real.exp (-lam * X.2) * u X) := by
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := h
  refine ⟨fun X => Real.exp (-lam * X.2) * (ut X - lam * u X),
    fun i X => Real.exp (-lam * X.2) * ux i X, fun i j X => Real.exp (-lam * X.2) * uxx i j X,
    isW21pSobolev_exp_mul hQ lam hW, ?_⟩
  filter_upwards [hineq] with X hX
  have he := Real.exp_pos (-lam * X.2)
  have h1 : ∑ i, ∑ j, a X i j * (Real.exp (-lam * X.2) * uxx i j X) =
      Real.exp (-lam * X.2) * ∑ i, ∑ j, a X i j * uxx i j X := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, b X i * (Real.exp (-lam * X.2) * ux i X) =
      Real.exp (-lam * X.2) * ∑ i, b X i * ux i X := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : Real.exp (-lam * X.2) * (ut X - lam * u X) -
      ∑ i, ∑ j, a X i j * (Real.exp (-lam * X.2) * uxx i j X) -
      ∑ i, b X i * (Real.exp (-lam * X.2) * ux i X) -
      (c X - lam) * (Real.exp (-lam * X.2) * u X) =
      Real.exp (-lam * X.2) *
        (ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X) := by
    rw [h1, h2]; ring
  rw [key]
  exact mul_le_mul_of_nonneg_left hX he.le

/-- **Exponential transform of a strong solution**, as in
`IsParabolicStrongSubsolution.exp_mul`, with equality. -/
theorem IsParabolicStrongSolution.exp_mul {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {t₁ t₂ : ℝ} (hQ : Q ⊆ univ ×ˢ Icc t₁ t₂) (lam : ℝ)
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c f u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b (fun X => c X - lam)
      (fun X => Real.exp (-lam * X.2) * f X) (fun X => Real.exp (-lam * X.2) * u X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨fun X => Real.exp (-lam * X.2) * (ut X - lam * u X),
    fun i X => Real.exp (-lam * X.2) * ux i X, fun i j X => Real.exp (-lam * X.2) * uxx i j X,
    isW21pSobolev_exp_mul hQ lam hW, ?_⟩
  filter_upwards [heq] with X hX
  have h1 : ∑ i, ∑ j, a X i j * (Real.exp (-lam * X.2) * uxx i j X) =
      Real.exp (-lam * X.2) * ∑ i, ∑ j, a X i j * uxx i j X := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, b X i * (Real.exp (-lam * X.2) * ux i X) =
      Real.exp (-lam * X.2) * ∑ i, b X i * ux i X := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, ← hX]
  ring

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
