/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Weak

/-!
# Comparison for generalized sub- and supersolutions with a gradient bound

`le_of_genSub_genSuper_of_bdd`: the conclusion of Lam–Lou, Corollary 1.2.1, under its
hypotheses, plus a local bound on the gradients of touching functions of the supersolution `v`
from above at the points with `t ≥ t₁ > 0` (for instance, `v` of class `C^{1,0}` on
`Ω̄ × (0, T]`). The comparison core needs such a bound because the boundary weight perturbs the
gradients at an interior maximum point, and `f` is only locally uniformly continuous in the
gradient variable.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

open Filter Set Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- One-sided Lipschitz bound in `s` from a bound of `∂_s f` on `[−M, M]`. -/
theorem sub_le_of_deriv_le {S : Set (E × ℝ)} {f : E × ℝ → ℝ → E → ℝ}
    (hf_diff : ∀ X ∈ S, Differentiable ℝ (fun q : ℝ × E => f X q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ S, ∀ s ∈ Icc (-M) M, ∀ ξ : E,
      deriv (fun σ => f X σ ξ) s ≤ K) :
    ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ S, ∀ q : E, ∀ s₁ ∈ Icc (-M) M,
      ∀ s₂ ∈ Icc (-M) M, s₂ ≤ s₁ → f X s₁ q - f X s₂ q ≤ K * (s₁ - s₂) := by
  intro M
  obtain ⟨K, hK⟩ := hf_s M
  refine ⟨K, fun X hX q s₁ hs₁ s₂ hs₂ hle => ?_⟩
  have hd : Differentiable ℝ (fun σ => f X σ q) :=
    (hf_diff X hX).comp (differentiable_id.prodMk (differentiable_const q))
  exact (convex_Icc (-M) M).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
    hd.differentiableOn (fun s hs => hK X hX s (interior_subset hs) q) s₂ hs₂ s₁ hs₁ hle

/-- **Comparison (Lam–Lou, Corollary 1.2.1) with a gradient bound for `v`.** The hypotheses of
Corollary 1.2.1 (without the `C¹` continuity of `D_{(s,p)} f`, which is not used), plus:
for every `t₁ > 0` there is `R` such that at every `X₀ ∈ Ω_T` with `t₀ ≥ t₁` some touching
function of `v` from above satisfies the supersolution inequality and `‖Dθ(X₀)‖ ≤ R`. -/
theorem le_of_genSub_genSuper_of_bdd {Ω : Set E} {T : ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ} {p : E × ℝ → E}
    {p0 : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    {f : E × ℝ → ℝ → E → ℝ}
    (hf_cont : ContinuousOn (fun z : (E × ℝ) × ℝ × E => f z.1 z.2.1 z.2.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_diff : ∀ X ∈ (closure Ω ×ˢ Icc 0 T),
      Differentiable ℝ (fun q : ℝ × E => f X q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ X ∈ (closure Ω ×ˢ Icc 0 T), ∀ s ∈ Icc (-M) M,
      ∀ ξ : E, deriv (fun σ => f X σ ξ) s ≤ K)
    {u v : E × ℝ → ℝ} (hu_cont : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ContinuousOn v (closure Ω ×ˢ Icc 0 T))
    (hu : IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) a b c f u)
    (hvbdd : ∀ t₁ > (0 : ℝ), ∃ R : ℝ, ∀ X₀ ∈ Ω ×ˢ Ioc 0 T, t₁ ≤ X₀.2 →
      IsIntSuper (Ω ×ˢ Ioc 0 T) a b c f v X₀ True R)
    (hB : IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) (closure Ω ×ˢ Icc 0 T) p p0
      (fun _ => 0) (fun X => u X - v X))
    (h0 : ∀ x ∈ Ω, u (x, 0) ≤ v (x, 0)) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X ≤ v X := by
  obtain ⟨⟨hΩ, hT, ha, hb, hc, hell⟩, hp, hp0⟩ := hset
  refine le_of_data hΩ hT.le ha hb hc (ell_nonneg hell) hf_cont
    (sub_le_of_deriv_le hf_diff hf_s) hu_cont hv_cont h0
    (fun t₁ ht₁ => ?_) (fun X₀ hX₀ => ?_)
  · obtain ⟨R, hR⟩ := hvbdd t₁ ht₁
    exact ⟨R, fun X₀ hX₀ ht => ⟨False, True, Or.inr trivial, isIntSub_of_genSub hu hX₀ R,
      hR X₀ hX₀ ht⟩⟩
  · have hX₀' : X₀ ∈ frontier Ω ×ˢ Icc 0 T := ⟨hX₀.1, Ioc_subset_Icc_self hX₀.2⟩
    obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hB X₀ hX₀
    exact Or.inr ⟨p X₀, p0 X₀, hp X₀ hX₀', hp0 X₀ hX₀',
      isBdrySub_of_touch (u := fun X => u X - v X) (Ioc_subset_Icc_self hX₀.2) hθ hX₀V hle heq
        hineq⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Cmp

end
