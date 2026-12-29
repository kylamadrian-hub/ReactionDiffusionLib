/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.LocalMax
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Weighted maxima and touching functions

The comparison arguments behind the boundary point lemma, the growth lemma and the strong
maximum principle (Lam–Lou, Theorem 1.1.7, Lemma 1.1.8, Theorem 1.1.9) all compare a barrier with
a generalized sub- or supersolution through the maximum of `e^{−μt} w`. This file contains the two
steps shared by all of them.

* `sub_mul_le_parabolicOp_of_isMaxOn_exp`: if `e^{−μt} w` is maximal on a parabolic
  neighbourhood `R` of `X₀` and `φ ∈ C^{2,1}` touches `w` from below at `X₀`, then
  `(μ − c(X₀)) φ(X₀) ≤ φ_t + L φ` at `X₀`.
* `nonpos_of_forall_not_isMaxOn_exp`: a continuous function on a compact set which is `≤ 0` off a
  set `G` and whose weighted maximum cannot be positive at a point of `G` is `≤ 0`.
* `parabolicOp_const`, `parabolicOp_add_const`: the operator applied to constants.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

open Filter Set Topology ReactionDiffusionLib.LamLou ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}

/-- The operator applied to a constant function: `L k = −c k`. -/
theorem parabolicOp_const (k : ℝ) (X : E × ℝ) :
    parabolicOp a b c (fun _ => k) X = -(c X * k) := by
  simp [parabolicOp_apply']

/-- Adding a constant: `(θ + k)_t + L(θ + k) = θ_t + L θ − c k`. -/
theorem parabolicOp_add_const {V : Set (E × ℝ)} {θ : E × ℝ → ℝ} (hθ : IsC21On V θ)
    {X : E × ℝ} (hX : X ∈ V) (k : ℝ) :
    parabolicOp a b c (fun Y => θ Y + k) X = parabolicOp a b c θ X - c X * k := by
  have hk : IsC21On V (fun _ : E × ℝ => k) :=
    IsC21On.congr (isC21On_comp_snd (IsC21On.isOpen hθ) contDiff_const) (fun _ _ => rfl)
  rw [parabolicOp_add hθ hk hX, parabolicOp_const]
  ring

/-- **Touching at a weighted maximum.** Let `R` be a parabolic neighbourhood of `X₀`
(`R ∈ 𝓝[{t ≤ t₀}] X₀`), let `X₀` maximize `e^{−μt} w(x, t)` over `R`, and let `φ ∈ C^{2,1}(V)`
satisfy `φ ≤ w` on `V ∩ R` and `φ(X₀) = w(X₀)`. If `a(X₀)` is positive semidefinite, then
`(μ − c(X₀)) φ(X₀) ≤ φ_t + L φ` at `X₀`. -/
theorem sub_mul_le_parabolicOp_of_isMaxOn_exp {V R : Set (E × ℝ)} {φ w : E × ℝ → ℝ}
    {X₀ : E × ℝ} (μ : ℝ) (hφ : IsC21On V φ) (hX₀V : X₀ ∈ V)
    (hR : R ∈ 𝓝[{Y | Y.2 ≤ X₀.2}] X₀) (hle : ∀ X ∈ V ∩ R, φ X ≤ w X) (heq : φ X₀ = w X₀)
    (hmax : ∀ X ∈ R, Real.exp (-μ * X.2) * w X ≤ Real.exp (-μ * X₀.2) * w X₀)
    (hA : ∀ ξ : E, 0 ≤ ∑ i, ∑ j, a X₀ i j * ξ i * ξ j) :
    (μ - c X₀) * φ X₀ ≤ parabolicOp a b c φ X₀ := by
  set g : ℝ → ℝ := fun t => Real.exp (-μ * t) with hg
  have hgd : ContDiff ℝ 1 g := Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hΨ : IsC21On V (fun X => g X.2 * φ X) := IsC21On.time_mul hφ hgd
  have hloc : IsLocalMaxOn (fun X => g X.2 * φ X) {Y | Y.2 ≤ X₀.2} X₀ := by
    refine isLocalMaxOn_past_of_touch (u := fun X => g X.2 * w X) (R := R)
      (IsC21On.isOpen hφ) hX₀V (fun X hX => ?_) (by simp [heq])
      (Filter.eventually_of_mem self_mem_nhdsWithin fun X hX => hmax X hX) hR
    exact mul_le_mul_of_nonneg_left (hle X hX) (Real.exp_pos _).le
  have h1 := neg_mul_le_parabolicOp_of_isLocalMaxOn_past (a := a) (b := b) (c := c) hΨ hX₀V hA
    hloc
  have hgdiff : DifferentiableAt ℝ g X₀.2 := (hgd.differentiable one_ne_zero) _
  rw [parabolicOp_time_mul hφ hX₀V hgdiff] at h1
  have hder : deriv g X₀.2 = -μ * g X₀.2 := by
    have := ((hasDerivAt_id X₀.2).const_mul (-μ)).exp
    simp only [mul_one, id] at this
    rw [this.deriv]
    ring
  rw [hder] at h1
  have hgpos : 0 < g X₀.2 := Real.exp_pos _
  nlinarith

/-- **Compactness wrapper.** Let `w` be continuous on a compact set `K`, `w ≤ 0` on `K \ G`, and
suppose that at no point `X ∈ G ∩ K` with `w(X) > 0` the weighted function `e^{−μt} w` attains its
maximum over `K`. Then `w ≤ 0` on `K`. -/
theorem nonpos_of_forall_not_isMaxOn_exp {K G : Set (E × ℝ)} {w : E × ℝ → ℝ} (μ : ℝ)
    (hK : IsCompact K) (hw : ContinuousOn w K) (hbd : ∀ X ∈ K, X ∉ G → w X ≤ 0)
    (hint : ∀ X ∈ K, X ∈ G → 0 < w X →
      (∀ Y ∈ K, Real.exp (-μ * Y.2) * w Y ≤ Real.exp (-μ * X.2) * w X) → False) :
    ∀ X ∈ K, w X ≤ 0 := by
  intro X hX
  have hcont : ContinuousOn (fun Y : E × ℝ => Real.exp (-μ * Y.2) * w Y) K :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul hw
  obtain ⟨X₁, hX₁K, hX₁⟩ := hK.exists_isMaxOn ⟨X, hX⟩ hcont
  by_contra hpos
  push Not at hpos
  have hm : 0 < Real.exp (-μ * X₁.2) * w X₁ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (hX₁ hX)
  have hw₁ : 0 < w X₁ := pos_of_mul_pos_right hm (Real.exp_pos _).le
  by_cases hG : X₁ ∈ G
  · exact hint X₁ hX₁K hG hw₁ fun Y hY => hX₁ hY
  · exact absurd (hbd X₁ hX₁K hG) (not_le.2 hw₁)

end ReactionDiffusionLib.LamLou.Internal.Ch01Hopf

end
