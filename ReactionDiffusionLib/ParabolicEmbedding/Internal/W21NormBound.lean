/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm

/-!
# Each `L_p` norm is bounded by the `W^{2,1}_p` norm (internal)

For the norm (1.3) of Chen's book,
`‖u‖_{W^{2,1}_p} = (‖u‖_p^p + Σ_i ‖D_i u‖_p^p + Σ_{i ≤ j} ‖D_i D_j u‖_p^p + ‖D_t u‖_p^p)^{1/p}`,
each summand norm is at most `‖u‖_{W^{2,1}_p}` (`p > 0`). For the second derivatives only pairs
`i ≤ j` appear; `eLpNorm_uxx_le_w21Norm` covers `i > j` given the symmetry
`D_j D_i u = D_i D_j u` a.e.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1, (1.3).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory
open scoped ENNReal

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {n : ℕ} {μ : Measure X}
  {p : ℝ} {u ut : X → F} {ux : Fin n → X → F} {uxx : Fin n → Fin n → X → F}

theorem le_rpow_one_div_of_rpow_le {a S : ℝ≥0∞} (hp : 0 < p) (h : a ^ p ≤ S) :
    a ≤ S ^ (1 / p) := by
  calc a = (a ^ p) ^ (1 / p) := by rw [one_div, ENNReal.rpow_rpow_inv hp.ne']
    _ ≤ S ^ (1 / p) := ENNReal.rpow_le_rpow h (by positivity)

theorem eLpNorm_le_w21Norm (hp : 0 < p) :
    eLpNorm u (ENNReal.ofReal p) μ ≤ w21Norm μ p u ut ux uxx :=
  le_rpow_one_div_of_rpow_le hp (le_add_right (le_add_right (le_add_right le_rfl)))

theorem eLpNorm_ut_le_w21Norm (hp : 0 < p) :
    eLpNorm ut (ENNReal.ofReal p) μ ≤ w21Norm μ p u ut ux uxx :=
  le_rpow_one_div_of_rpow_le hp le_add_self

theorem eLpNorm_ux_le_w21Norm (hp : 0 < p) (i : Fin n) :
    eLpNorm (ux i) (ENNReal.ofReal p) μ ≤ w21Norm μ p u ut ux uxx :=
  le_rpow_one_div_of_rpow_le hp (le_add_right (le_add_right (le_add_left
    (Finset.single_le_sum (f := fun i => eLpNorm (ux i) (ENNReal.ofReal p) μ ^ p)
      (fun _ _ => zero_le) (Finset.mem_univ i)))))

theorem eLpNorm_uxx_le_w21Norm_of_le (hp : 0 < p) {i j : Fin n} (hij : i ≤ j) :
    eLpNorm (uxx i j) (ENNReal.ofReal p) μ ≤ w21Norm μ p u ut ux uxx := by
  refine le_rpow_one_div_of_rpow_le hp (le_add_right (le_add_left ?_))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => eLpNorm (uxx i j) (ENNReal.ofReal p) μ ^ p)
    (fun _ _ => zero_le) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩)

/-- All second derivatives, given the a.e. symmetry of the Hessian. -/
theorem eLpNorm_uxx_le_w21Norm (hp : 0 < p) (hsymm : ∀ i j, uxx i j =ᵐ[μ] uxx j i)
    (i j : Fin n) : eLpNorm (uxx i j) (ENNReal.ofReal p) μ ≤ w21Norm μ p u ut ux uxx := by
  rcases le_total i j with h | h
  · exact eLpNorm_uxx_le_w21Norm_of_le hp h
  · rw [eLpNorm_congr_ae (hsymm i j)]
    exact eLpNorm_uxx_le_w21Norm_of_le hp h

end ReactionDiffusionLib.ParabolicEmbedding

end
