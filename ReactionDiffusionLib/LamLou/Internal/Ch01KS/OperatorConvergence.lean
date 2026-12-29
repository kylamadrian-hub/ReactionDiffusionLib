/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify

/-!
# Convergence of the operator applied to the mollifications (internal)

For `u ∈ W^{2,1}_p(Q)`, `1 ≤ p < ∞`, and coefficients that are a.e. strongly measurable and
bounded by `Λ` on `S ⊆ interior Q`, the operator
`L w = w_t − aⁱˡ w_{x_i x_l} − bⁱ w_{x_i} − c w` applied to the mollified fields converges in
`L^p(S)` to `L u` (Lam–Lou, §1.2, strong sense). Together with `mollify_classical` this gives
`L ū_k → L u` in `L^p` on compact subsets of `Q`, the approximation step behind Lam–Lou,
Theorems 1.2.5 and 1.2.7 (Chen, Ch. 7, proof of Theorem 1.3, p. 156).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.tendsto_eLpNorm_operator_mollify`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, proof of Theorem 1.3, p. 156.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `‖a g‖_{L^p(S)} ≤ Λ ‖g‖_{L^p}` for `|a| ≤ Λ` on `S`, `a` and `g` a.e. strongly measurable. -/
theorem eLpNorm_mul_le_of_bound {S : Set (𝔼 × ℝ)} (hSm : MeasurableSet S) {Λ : ℝ}
    {a g : 𝔼 × ℝ → ℝ} (ha : AEStronglyMeasurable a (volume.restrict S))
    (hg : AEStronglyMeasurable g volume) (hbd : ∀ X ∈ S, |a X| ≤ Λ) (p : ℝ≥0∞) :
    eLpNorm (fun X => a X * g X) p (volume.restrict S) ≤ ENNReal.ofReal Λ * eLpNorm g p volume := by
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun X => a X * g X) (g := g) (c := Λ)
    (ha.mul hg.restrict) ?_ p).trans ?_
  · filter_upwards [ae_restrict_mem hSm] with X hX
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbd X hX) (abs_nonneg _)
  · exact mul_le_mul_right (eLpNorm_mono_measure (ε := ℝ) g Measure.restrict_le_self) _

/-- **`L ū_k → L u` in `L^p(S)`.** For `u ∈ W^{2,1}_p(Q)`, `1 ≤ p < ∞`, `S ⊆ interior Q`
measurable, and coefficients a.e. strongly measurable on `S` with `|aᵢₗ|, |bᵢ|, |c| ≤ Λ` there,
with `m g k = mollify k ((interior Q).indicator g)`:
`‖(m u_t − aⁱˡ m u_{x_i x_l} − bⁱ m u_{x_i} − c m u) −
(u_t − aⁱˡ u_{x_i x_l} − bⁱ u_{x_i} − c u)‖_{L^p(S)} → 0`. -/
theorem tendsto_eLpNorm_operator_mollify {p : ℝ} (hp : 1 ≤ p) {Q S : Set (𝔼 × ℝ)}
    (hS : S ⊆ interior Q) (hSm : MeasurableSet S) {Λ : ℝ}
    {u ut : 𝔼 × ℝ → ℝ} {ux : Fin n → 𝔼 × ℝ → ℝ} {uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ)))
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c : 𝔼 × ℝ → ℝ}
    (ha : ∀ i l, AEStronglyMeasurable (fun X => a X i l) (volume.restrict S))
    (hb : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict S))
    (hc : AEStronglyMeasurable c (volume.restrict S))
    (hbd : ∀ X ∈ S, (∀ i l, |a X i l| ≤ Λ) ∧ (∀ i, |b X i| ≤ Λ) ∧ |c X| ≤ Λ) :
    Tendsto (fun k => eLpNorm (fun X =>
      (mollify volume k ((interior Q).indicator ut) X -
        ∑ i, ∑ l, a X i l * mollify volume k ((interior Q).indicator (uxx i l)) X -
        ∑ i, b X i * mollify volume k ((interior Q).indicator (ux i)) X -
        c X * mollify volume k ((interior Q).indicator u) X) -
      (ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X - c X * u X))
      (ENNReal.ofReal p) (volume.restrict S)) atTop (𝓝 0) := by
  obtain ⟨hu, hux, huxx, hut, -, -, -⟩ := isW21pSobolev_re h
  obtain ⟨-, htu, htt, htx, htxx⟩ := strong_mollify hp h
  set P := ENNReal.ofReal p with hP
  have hP1 : (1 : ℝ≥0∞) ≤ P := by
    rw [hP, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set m : (𝔼 × ℝ → ℝ) → ℕ → 𝔼 × ℝ → ℝ := fun g k => mollify volume k ((interior Q).indicator g)
    with hm
  set d : (𝔼 × ℝ → ℝ) → ℕ → 𝔼 × ℝ → ℝ := fun g k => m g k - (interior Q).indicator g with hd
  have hres : volume.restrict (interior Q) ≤ volume.restrict Q :=
    Measure.restrict_mono interior_subset le_rfl
  have hmeas {g : 𝔼 × ℝ → ℝ} (hg : MemLp g P (volume.restrict Q)) (k : ℕ) :
      AEStronglyMeasurable (d g k) volume := by
    have hgi : MemLp ((interior Q).indicator g) P volume :=
      (memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
        (hg.mono_measure hres)
    exact ((continuous_mollify volume k (hgi.locallyIntegrable hP1)).aestronglyMeasurable).sub
      hgi.aestronglyMeasurable
  -- the pointwise identity on `S`
  have hid : ∀ k, (fun X =>
      (m ut k X - ∑ i, ∑ l, a X i l * m (uxx i l) k X - ∑ i, b X i * m (ux i) k X -
        c X * m u k X) -
      (ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X - c X * u X))
      =ᵐ[volume.restrict S] fun X => d ut k X - ∑ i, ∑ l, a X i l * d (uxx i l) k X -
        ∑ i, b X i * d (ux i) k X - c X * d u k X := by
    intro k
    filter_upwards [ae_restrict_mem hSm] with X hX
    have hXi : X ∈ interior Q := hS hX
    simp only [hd, Pi.sub_apply, indicator_of_mem hXi, mul_sub, Finset.sum_sub_distrib]
    ring
  -- the bound
  set B : ℕ → ℝ≥0∞ := fun k => eLpNorm (d ut k) P volume +
      ∑ i, ∑ l, ENNReal.ofReal Λ * eLpNorm (d (uxx i l) k) P volume +
      ∑ i, ENNReal.ofReal Λ * eLpNorm (d (ux i) k) P volume +
      ENNReal.ofReal Λ * eLpNorm (d u k) P volume with hB
  have hle : ∀ k, eLpNorm (fun X =>
      (m ut k X - ∑ i, ∑ l, a X i l * m (uxx i l) k X - ∑ i, b X i * m (ux i) k X -
        c X * m u k X) -
      (ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X - c X * u X))
      P (volume.restrict S) ≤ B k := by
    intro k
    rw [eLpNorm_congr_ae (hid k)]
    have e1 : (fun X => d ut k X - ∑ i, ∑ l, a X i l * d (uxx i l) k X -
        ∑ i, b X i * d (ux i) k X - c X * d u k X) =
        d ut k - (∑ i, ∑ l, fun X => a X i l * d (uxx i l) k X) -
          (∑ i, fun X => b X i * d (ux i) k X) - fun X => c X * d u k X := by
      funext X; simp [Finset.sum_apply]
    rw [e1]
    refine (eLpNorm_sub_le hP1).trans (add_le_add ((eLpNorm_sub_le hP1).trans (add_le_add
      ((eLpNorm_sub_le hP1).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · refine (eLpNorm_sum_le hP1).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (eLpNorm_sum_le hP1).trans (Finset.sum_le_sum fun l _ => ?_)
      exact eLpNorm_mul_le_of_bound hSm (ha i l) (hmeas (huxx i l) k)
        (fun X hX => (hbd X hX).1 i l) P
    · refine (eLpNorm_sum_le hP1).trans (Finset.sum_le_sum fun i _ => ?_)
      exact eLpNorm_mul_le_of_bound hSm (hb i) (hmeas (hux i) k)
        (fun X hX => (hbd X hX).2.1 i) P
    · exact eLpNorm_mul_le_of_bound hSm hc (hmeas hu k) (fun X hX => (hbd X hX).2.2) P
  have hB0 : Tendsto B atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = 0 + ∑ i : Fin n, ∑ l : Fin n, ENNReal.ofReal Λ * 0 +
        ∑ i : Fin n, ENNReal.ofReal Λ * 0 + ENNReal.ofReal Λ * 0 := by simp
    rw [h0]
    have hc' : ENNReal.ofReal Λ ≠ ⊤ := ENNReal.ofReal_ne_top
    refine ((htt.add (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ =>
      ENNReal.Tendsto.const_mul (htxx i l) (Or.inr hc'))).add
      (tendsto_finsetSum _ fun i _ => ENNReal.Tendsto.const_mul (htx i) (Or.inr hc'))).add
      (ENNReal.Tendsto.const_mul htu (Or.inr hc'))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB0
    (fun k => zero_le) hle

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
