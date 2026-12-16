/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.InteriorBall
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.LargeShift

/-!
# A `C²` function increasing along every outward direction, and the large-shift bound

On a `C^{2,α}` domain `Ω` we construct `ρ ∈ C²(ℝⁿ)` and `c > 0` such that at every `z ∈ ∂Ω` the
differential of `ρ` is a multiple `s ≥ c` of the outward unit normal:
`Dρ(z) v = s ⟪v, ν(z)⟫`. Hence `Dρ · β ≥ c κ` for every `β` with `β · ν ≥ κ`, uniformly in `β`.
The function is `ρ = -∑ᵢ χᵢ φᵢ`, where the `φᵢ = Φᵢ(·)₀` are the defining functions of finitely many
boundary-flattening charts covering `∂Ω` and the `χᵢ` are smooth bumps equal to one near the
chart centres.

With this `ρ`, `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift_of_isC2AlphaDomain`
gives the large-shift bound on `Ω` with constants depending only on `Ω` and on the bounds for the
coefficients.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.exists_contDiff_fderiv_eq_mul_inner`.
* `ReactionDiffusionLib.ObliqueProblem.exists_abs_le_of_large_shift_on_isC2AlphaDomain`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem

open Set Filter Topology Metric TauCeti.PDE
open scoped InnerProductSpace NNReal ContDiff

variable {n : ℕ}

/-- Local data at a boundary point: a chart defining function `φ` and a bump `χ`. -/
private lemma exists_local_defining_bump {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frontier Ω) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (φ χ : EuclideanSpace ℝ (Fin n) → ℝ) (r g : ℝ),
      IsOpen U ∧ 0 < r ∧ 0 < g ∧ ContDiffOn ℝ 2 φ U ∧ ContDiff ℝ 2 χ ∧ (∀ x, 0 ≤ χ x) ∧
      (∀ x ∈ ball z r, χ x = 1) ∧ tsupport χ ⊆ U ∧
      ∀ x ∈ U, x ∈ frontier Ω → φ x = 0 ∧ g ≤ ‖gradient φ x‖ ∧
        inwardUnitNormal Ω x = ‖gradient φ x‖⁻¹ • gradient φ x := by
  obtain ⟨U, V, Φ, Ψ, _, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦ, hΨ, _, _, hmem⟩ :=
    ((isC2AlphaDomain_iff hn Ω α).1 hΩ).2.2.2 z hz
  set i0 : Fin n := ⟨0, hn⟩
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Φ y i0 with hφdef
  let P : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := EuclideanSpace.proj i0
  have hφ2 : ContDiffOn ℝ 2 φ U := P.contDiff.comp_contDiffOn hΦ
  have hfacts := fun x (hxU : x ∈ U) (hx : x ∈ frontier Ω) ↦
    inwardUnitNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦ hΨ hmem hxU hx
  obtain ⟨_, hgz, _⟩ := hfacts z hzU hz
  set g : ℝ := ‖gradient φ z‖ / 2 with hgdef
  have hgpos : 0 < g := by positivity
  -- the set where the gradient stays above `g`
  have hcont : ContinuousOn (fun x ↦ ‖gradient φ x‖) U := by
    have h1 := hφ2.continuousOn_fderiv_of_isOpen hU (by norm_num)
    have h2 : ContinuousOn (fun x ↦ ‖fderiv ℝ φ x‖) U := h1.norm
    refine h2.congr fun x _ ↦ ?_
    simp only [gradient, LinearIsometryEquiv.norm_map]
  set U' : Set (EuclideanSpace ℝ (Fin n)) := U ∩ (fun x ↦ ‖gradient φ x‖) ⁻¹' Ioi g
  have hU' : IsOpen U' := hcont.isOpen_inter_preimage hU isOpen_Ioi
  have hzU' : z ∈ U' := ⟨hzU, by
    simp only [mem_preimage, mem_Ioi, hgdef]; linarith [norm_pos_iff.2 hgz]⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU' z hzU'
  set r : ℝ := ε / 4 with hr
  have hrpos : 0 < r := by positivity
  let f : ContDiffBump z := ⟨r, 2 * r, hrpos, by linarith⟩
  have hfsupp : tsupport f ⊆ U' := by
    rw [f.tsupport_eq]
    exact (closedBall_subset_ball (by simp only [f, hr]; linarith)).trans hεU
  refine ⟨U', φ, f, r, g, hU', hrpos, hgpos, hφ2.mono inter_subset_left,
    f.contDiff, fun x ↦ f.nonneg, fun x hx ↦ f.one_of_mem_closedBall (ball_subset_closedBall hx),
    hfsupp, fun x hx hxf ↦ ?_⟩
  obtain ⟨h0, -, hν⟩ := hfacts x hx.1 hxf
  exact ⟨h0, hx.2.le, hν⟩

/-- **A `C²` function with outward normal differential on `∂Ω`.** On a `C^{2,α}` domain there are
`ρ ∈ C²(ℝⁿ)` and `c > 0` such that at every `z ∈ ∂Ω`, `Dρ(z) v = s ⟪v, ν(z)⟫` for some `s ≥ c`,
`ν = -inwardUnitNormal Ω` the outward unit normal. -/
theorem exists_contDiff_fderiv_eq_mul_inner {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 2 ρ ∧ ∃ c > (0 : ℝ), ∀ z ∈ frontier Ω,
      ∃ s, c ≤ s ∧ ∀ v, fderiv ℝ ρ z v = s * ⟪v, -inwardUnitNormal Ω z⟫_ℝ := by
  choose! U φ χ r g hU hr hg hφ hχ hχ0 hχ1 hχU hprop using
    fun z (hz : z ∈ frontier Ω) ↦ exists_local_defining_bump hΩ hz
  have hfc : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht, hcover⟩ := hfc.elim_nhds_subcover (fun z ↦ ball z (r z))
    fun z hz ↦ ball_mem_nhds z (hr z hz)
  set T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z x ↦ χ z x * -φ z x with hT
  -- each term vanishes near points outside the chart
  have hTev : ∀ z ∈ t, ∀ x, x ∉ U z → T z =ᶠ[𝓝 x] fun _ ↦ 0 := fun z hz x hx ↦ by
    have : x ∉ tsupport (χ z) := fun h ↦ hx (hχU z (ht z hz) h)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y hy
    simp [hT, hy]
  have hTcd : ∀ z ∈ t, ContDiff ℝ 2 (T z) := fun z hz ↦ by
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    by_cases hx : x ∈ U z
    · exact (hχ z (ht z hz)).contDiffAt.mul
        ((hφ z (ht z hz)).contDiffAt ((hU z (ht z hz)).mem_nhds hx)).neg
    · exact contDiffAt_const.congr_of_eventuallyEq (hTev z hz x hx)
  set ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ z ∈ t, T z x with hρ
  have hρcd : ContDiff ℝ 2 ρ := ContDiff.sum fun z hz ↦ hTcd z hz
  refine ⟨ρ, hρcd, ?_⟩
  -- the constant `c`
  obtain ⟨c, hc, hcle⟩ : ∃ c > (0 : ℝ), ∀ z ∈ t, c ≤ g z := by
    rcases t.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨z₁, hz₁, hmin⟩ := t.exists_min_image g h
      exact ⟨g z₁, hg z₁ (ht z₁ hz₁), hmin⟩
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  -- the derivative of each term at a boundary point
  have hTd : ∀ z ∈ t, ∀ v, fderiv ℝ (T z) x v =
      χ z x * ‖gradient (φ z) x‖ * ⟪v, -inwardUnitNormal Ω x⟫_ℝ := by
    intro z hz v
    by_cases hxU : x ∈ U z
    · obtain ⟨h0, hgx, hν⟩ := hprop z (ht z hz) x hxU hx
      have hgne : ‖gradient (φ z) x‖ ≠ 0 := (lt_of_lt_of_le (hg z (ht z hz)) hgx).ne'
      have hφd : DifferentiableAt ℝ (φ z) x :=
        ((hφ z (ht z hz)).contDiffAt ((hU z (ht z hz)).mem_nhds hxU)).differentiableAt
          (by norm_num)
      have hχd : DifferentiableAt ℝ (χ z) x := (hχ z (ht z hz)).differentiable (by norm_num) x
      have hderiv : fderiv ℝ (T z) x = χ z x • fderiv ℝ (fun y ↦ -φ z y) x +
          (-φ z x) • fderiv ℝ (χ z) x := fderiv_mul hχd hφd.neg
      have hfd : fderiv ℝ (φ z) x v = ⟪gradient (φ z) x, v⟫_ℝ := by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [hderiv, h0, neg_zero, zero_smul, add_zero, smul_apply, fderiv_fun_neg, neg_apply,
        smul_eq_mul, hfd, hν, inner_neg_right, real_inner_smul_right, real_inner_comm]
      field_simp
    · have hχx : χ z x = 0 := by
        by_contra h
        exact hxU (hχU z (ht z hz) (subset_tsupport _ h))
      rw [(hTev z hz x hxU).fderiv_eq, hχx]
      simp
  refine ⟨∑ z ∈ t, χ z x * ‖gradient (φ z) x‖, ?_, fun v ↦ ?_⟩
  · obtain ⟨z₀, hz₀, hxz₀⟩ := mem_iUnion₂.1 (hcover hx)
    have hχ1x : χ z₀ x = 1 := hχ1 z₀ (ht z₀ hz₀) x hxz₀
    have hxU : x ∈ U z₀ := hχU z₀ (ht z₀ hz₀) (subset_tsupport _ (by simp [hχ1x]))
    have hgx := (hprop z₀ (ht z₀ hz₀) x hxU hx).2.1
    calc c ≤ g z₀ := hcle z₀ hz₀
      _ ≤ χ z₀ x * ‖gradient (φ z₀) x‖ := by rw [hχ1x, one_mul]; exact hgx
      _ ≤ ∑ z ∈ t, χ z x * ‖gradient (φ z) x‖ :=
        Finset.single_le_sum (f := fun z ↦ χ z x * ‖gradient (φ z) x‖)
          (fun z hz ↦ mul_nonneg (hχ0 z (ht z hz) x) (norm_nonneg _)) hz₀
  · have hsum : fderiv ℝ ρ x = ∑ z ∈ t, fderiv ℝ (T z) x :=
      fderiv_fun_sum fun z hz ↦ (hTcd z hz).differentiable (by norm_num) x
    rw [hsum, sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz ↦ hTd z hz v

/-- **The `sup |u|` bound for a large shift on a `C^{2,α}` domain.** Let `Ω` be a `C^{2,α}` domain.
Given bounds `Λ, B, C₀, G ≥ 0` and `κ > 0`, there are `μ₀` and `C > 0` (depending on `Ω` and these
bounds) such that for every `μ ≥ μ₀`: if `a` is positive semidefinite with `|aⁱʲ| ≤ Λ`, `‖b‖ ≤ B`
and `c ≤ C₀` in `Ω`, `γ ≥ -G` and `β · ν ≥ κ` on `∂Ω` (`ν` the outward unit normal), and
`u ∈ C(Ω̄) ∩ C²(Ω)` has gradient extension `Du ∈ C(Ω̄)` with `|(L - μ) u| ≤ F` in `Ω` and
`|γ u + Du · β| ≤ Φ` on `∂Ω`, then `|u| ≤ C (F + Φ)` on `Ω̄`. No sign condition is imposed on
`c` or `γ`. -/
theorem exists_abs_le_of_large_shift_on_isC2AlphaDomain {hn : 0 < n}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α)
    {Λ B C₀ G κ : ℝ} (hG : 0 ≤ G) (hκ : 0 < κ) :
    ∃ μ₀ C : ℝ, 0 < C ∧ ∀ {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      {b β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
      {c γ u : EuclideanSpace ℝ (Fin n) → ℝ}
      {Du : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {F Φ μ : ℝ},
      μ₀ ≤ μ →
      (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
      (∀ x ∈ Ω, ∀ i j, |a x i j| ≤ Λ) → (∀ x ∈ Ω, ‖b x‖ ≤ B) → (∀ x ∈ Ω, c x ≤ C₀) →
      (∀ z ∈ frontier Ω, -G ≤ γ z) →
      (∀ z ∈ frontier Ω, κ ≤ ⟪β z, -inwardUnitNormal Ω z⟫_ℝ) →
      ContinuousOn u (closure Ω) → ContDiffOn ℝ 2 u Ω →
      ContinuousOn Du (closure Ω) → EqOn Du (fderiv ℝ u) Ω →
      0 ≤ F → 0 ≤ Φ →
      (∀ x ∈ Ω, |nonDivergenceOp a b (fun y ↦ c y - μ) u x| ≤ F) →
      (∀ z ∈ frontier Ω, |γ z * u z + Du z (β z)| ≤ Φ) →
      ∀ x ∈ closure Ω, |u x| ≤ C * (F + Φ) := by
  obtain ⟨ρ, hρ, cρ, hcρ, hρν⟩ := exists_contDiff_fderiv_eq_mul_inner hΩ
  have hK := hΩ.isCompact_closure
  obtain ⟨K₀, hK₀⟩ := hK.exists_bound_of_continuousOn hρ.continuous.continuousOn
  obtain ⟨K₁, hK₁⟩ := hK.exists_bound_of_continuousOn
    (hρ.continuous_fderiv (by norm_num)).norm.continuousOn
  obtain ⟨K₂, hK₂⟩ := hK.exists_bound_of_continuousOn
    ((hρ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm.continuousOn
  obtain ⟨μ₀, C, hC, hmain⟩ := exists_abs_le_of_large_shift_of_isC2AlphaDomain (n := n) hn
    (α := α) (Λ := Λ) (B := B) (C₀ := C₀) (K₀ := K₀) (K₁ := K₁) (K₂ := K₂) hG
    (mul_pos hcρ hκ)
  refine ⟨μ₀, C, hC, ?_⟩
  intro a b β c γ u Du F Φ μ hμ hell ha hb hc hγ hβ hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  refine hmain hμ hΩ hell ha hb hc hγ (fun z hz ↦ hκ.trans_le (hβ z hz)) hρ
    (fun x hx ↦ by simpa using hK₀ x hx)
    (fun x hx ↦ ⟨by simpa using hK₁ x (subset_closure hx),
      by simpa using hK₂ x (subset_closure hx)⟩)
    (fun z hz ↦ ?_) hu hu2 hDu hDuEq hF0 hΦ0 hF hΦ
  obtain ⟨s, hs, hsv⟩ := hρν z hz
  rw [hsv]
  exact mul_le_mul hs (hβ z hz) hκ.le (hcρ.le.trans hs)

end ReactionDiffusionLib.ObliqueProblem
