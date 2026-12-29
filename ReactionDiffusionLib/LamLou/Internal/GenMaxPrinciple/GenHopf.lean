/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Geometry.Euclidean.Triangle
import ReactionDiffusionLib.ObliqueProblem.Internal.MaximumPrinciple.BoundaryDerivative
import TauCeti.Analysis.Normed.Module.Ball.Touching
import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Hopf's lemma and the strong maximum principle for generalized subsolutions

Lam–Lou, Definition 1.2.2, calls `v` a subsolution of `L v ≤ 0` *in the generalized sense* if at
every point `x` some `C²` function `θ ≤ v` near `x` with `θ(x) = v(x)` satisfies `L θ(x) ≤ 0`,
where `L θ = -aⁱʲDᵢⱼθ - bⁱDᵢθ - cθ` (book sign). We record this pointwise property as
`IsSubTouchedAt a b c v x` (with `nonDivergenceOp a b c θ x = aⁱʲDᵢⱼθ + bⁱDᵢθ + cθ ≥ 0`).

For such `v` we prove, with no sign condition on `c`:

* **Hopf's lemma** (`exists_pos_mul_le_neg_of_isSubTouchedAt`): if `v < 0` in a ball `B_R(y)`,
  `v` is continuous on its closure and `v(x₀) = 0` at `x₀ ∈ ∂B_R(y)`, then `v` decreases at a
  positive linear rate along the inward normal at `x₀`;
* **the derivative forms** (`fderiv_apply_inward_neg_of_isSubTouchedAt`,
  `fderiv_apply_pos_of_isSubTouchedAt`): a `C¹` function `θ ≤ v` touching `v` at `x₀` has
  negative derivative along `y - x₀`, and positive derivative along every `p` with
  `⟪p, x₀ - y⟫ > 0`;
* **the strong maximum principle** (`eqOn_zero_of_isSubTouchedAt`): on a connected open set, a
  nonpositive such `v` vanishing at one point vanishes identically.

The proofs follow Gilbarg–Trudinger, Lemma 3.4 and Theorem 3.5, and the classical (`C²`)
versions in `TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma`; the comparison with the Gaussian
barrier is carried out at an interior maximum point through the touching function `θ`, and the
zeroth-order term is handled with `v < 0` as in Gilbarg–Trudinger's reduction to `c ≤ 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.IsSubTouchedAt`
* `ReactionDiffusionLib.LamLou.Internal.exists_pos_mul_le_neg_of_isSubTouchedAt`
* `ReactionDiffusionLib.LamLou.Internal.fderiv_apply_inward_neg_of_isSubTouchedAt`
* `ReactionDiffusionLib.LamLou.Internal.fderiv_apply_pos_of_isSubTouchedAt`
* `ReactionDiffusionLib.LamLou.Internal.eqOn_zero_of_isSubTouchedAt`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Definition 1.2.2 and the proofs of Lemma 1.3.9 and Corollary 1.3.10.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, Lemma 3.4 and Theorem 3.5.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal

open Filter Function Matrix Metric Set Topology TauCeti.PDE
open scoped RealInnerProductSpace

variable {n : ℕ}

/-- `v` is **touched from below at `x` by a `C²` subsolution**: some `θ`, `C²` at `x`, satisfies
`θ ≤ v` near `x`, `θ(x) = v(x)` and `aⁱʲDᵢⱼθ(x) + bⁱDᵢθ(x) + c(x)θ(x) ≥ 0`, i.e. `L θ(x) ≤ 0`
for the book's `L = -aⁱʲDᵢⱼ - bⁱDᵢ - c` (Lam–Lou, Definition 1.2.2, interior points). -/
@[expose] def IsSubTouchedAt (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c v : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffAt ℝ 2 θ x ∧ (∀ᶠ z in 𝓝 x, θ z ≤ v z) ∧
    θ x = v x ∧ 0 ≤ nonDivergenceOp a b c θ x

/-- A one-sided difference-quotient bound along a direction bounds the derivative. -/
theorem fderiv_apply_le_of_sub_le {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {ε k : ℝ} (hθ : DifferentiableAt ℝ θ x) (hε : 0 < ε)
    (h : ∀ t ∈ Ioo 0 ε, θ (x + t • d) - θ x ≤ k * t) : fderiv ℝ θ x d ≤ k := by
  have hl : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hd : HasDerivAt (fun t : ℝ ↦ θ (x + t • d)) (fderiv ℝ θ x d) 0 :=
    hθ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
  rw [inv_mul_le_iff₀ ht.1]
  linarith [h t ht]

/-- On the annulus `ρ ≤ ‖x - y‖ ≤ R`, the shifted Gaussian `exp (-α ‖· - y‖²) - exp (-α R²)` is a
subsolution `c w ≤ ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼw + ∂_v w` once `α ≥ 1` is large (as in
`TauCeti.PDE.exists_pos_mul_le_sub_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv`). -/
theorem mul_le_sum_mul_fderiv_fderiv_add_fderiv_gaussian
    {A : Matrix (Fin n) (Fin n) ℝ} {y x v : EuclideanSpace ℝ (Fin n)} {lam Λ β γ ρ R α c : ℝ}
    (hlam : 0 ≤ lam)
    (hA : ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (htr : A.trace ≤ Λ) (hv : ‖v‖ ≤ β) (hc : 0 ≤ c) (hcγ : c ≤ γ) (hρ : 0 ≤ ρ)
    (hρx : ρ ≤ ‖x - y‖) (hxR : ‖x - y‖ ≤ R) (hα : 1 ≤ α)
    (hαbig : 2 * |Λ| + 2 * R * |β| + |γ| ≤ 4 * lam * ρ ^ 2 * α) :
    c * (Real.exp (-α * ‖x - y‖ ^ 2) - Real.exp (-α * R ^ 2)) ≤
      ∑ i, ∑ j, A i j * fderiv ℝ (fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) -
        Real.exp (-α * R ^ 2)) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ (fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) - Real.exp (-α * R ^ 2)) x v := by
  have hD : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-α * ‖z - y‖ ^ 2) -
      Real.exp (-α * R ^ 2)) = fderiv ℝ fun z ↦ Real.exp (-α * ‖z - y‖ ^ 2) :=
    funext fun _ ↦ fderiv_sub_const _
  rw [hD, sum_mul_fderiv_fderiv_add_fderiv_exp_neg_mul_norm_sub_sq]
  set g := Real.exp (-α * ‖x - y‖ ^ 2)
  have hg : 0 < g := Real.exp_pos _
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hxR
  have hlhs : c * (g - Real.exp (-α * R ^ 2)) ≤ |γ| * g := by
    have := Real.exp_pos (-α * R ^ 2)
    nlinarith [le_abs_self γ]
  have hQ : lam * ρ ^ 2 ≤ A.toQuadraticForm' (x - y) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hρx 2) hlam).trans (hA (x - y))
  have hinner : ⟪x - y, v⟫ ≤ R * |β| :=
    (real_inner_le_norm _ _).trans (mul_le_mul hxR (hv.trans (le_abs_self β)) (norm_nonneg _) hR0)
  refine hlhs.trans (mul_le_mul_of_nonneg_right ?_ hg.le)
  have hα0 : 0 ≤ α := zero_le_one.trans hα
  nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ 4 * α ^ 2),
    mul_le_mul_of_nonneg_left hαbig hα0, mul_le_mul_of_nonneg_left (le_abs_self Λ) hα0,
    mul_le_mul_of_nonneg_left hinner hα0, mul_le_mul_of_nonneg_right hα (abs_nonneg γ)]

variable {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {c v : EuclideanSpace ℝ (Fin n) → ℝ} {y x₀ : EuclideanSpace ℝ (Fin n)} {R lam Λ β γ : ℝ}

/-- **Hopf's boundary-point lemma for generalized subsolutions.** Let `x₀` lie on the sphere
`∂B_R(y)`; on `B_R(y)` let `a` be elliptic with constant `λ > 0` and trace at most `Λ`, `‖b‖ ≤ β`
and `|c| ≤ γ`. Let `v` be continuous on `B̄_R(y)`, negative in `B_R(y)`, `v(x₀) = 0`, and touched
from below by a `C²` subsolution at every point of `B_R(y)`. Then
`ε t ≤ -v(x₀ - t ν)` for small `t > 0`, `ν = (x₀ - y) / R`, with some `ε > 0`. -/
theorem exists_pos_mul_le_neg_of_isSubTouchedAt (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, |c x| ≤ γ) (hcont : ContinuousOn v (closedBall y R))
    (hlt : ∀ x ∈ ball y R, v x < 0) (hv₀ : v x₀ = 0)
    (htouch : ∀ x ∈ ball y R, IsSubTouchedAt a b c v x) :
    ∃ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ε * t ≤ -v (x₀ - t • (R⁻¹ • (x₀ - y))) := by
  rw [mem_sphere] at hx₀
  have hne : x₀ ≠ y := fun h ↦ by rw [h, dist_self] at hx₀; exact hR.ne hx₀
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨x₀, y, hne⟩⟩
  set y' := midpoint ℝ y x₀ with hy'
  set r := R / 2 with hr
  set ρ := R / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ < r := by linarith
  have hx₀y' : dist x₀ y' = r := by
    rw [hy', dist_comm, dist_midpoint_right, Real.norm_two, dist_comm, hx₀]
    ring
  have hball : ∀ x, dist x y' ≤ r → x ≠ x₀ → x ∈ ball y R := fun x hx hxx₀ ↦ by
    have h := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq
      x y x₀
    rw [← hy', dist_comm y x₀, hx₀] at h
    have hpos : 0 < dist x x₀ := dist_pos.mpr hxx₀
    rw [mem_ball]
    nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := y')]
  have hcB : closedBall y' r ⊆ closedBall y R := fun x hx ↦ by
    by_cases hxx₀ : x = x₀
    · rw [hxx₀, mem_closedBall, hx₀]
    · exact ball_subset_closedBall (hball x hx hxx₀)
  set K := closedBall y' r \ ball y' ρ with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  have hKB : K ⊆ closedBall y R := fun x hx ↦ hcB hx.1
  have hint : ∀ ⦃x⦄, x ∈ interior K →
      x ∈ ball y R ∧ ρ ≤ dist x y' ∧ dist x y' ≤ r ∧ dist x y' < r := by
    intro x hx
    have hxB : x ∈ ball y' r := by
      rw [← interior_closedBall y' (by positivity : r ≠ 0)]
      exact interior_mono sdiff_subset hx
    have hxK := interior_subset hx
    refine ⟨hball x hxK.1 fun h ↦ ?_, not_lt.mp hxK.2, hxK.1, hxB⟩
    rw [h, mem_ball, hx₀y'] at hxB
    exact lt_irrefl _ hxB
  -- `v` stays a margin `m₀ > 0` below `0` on the inner sphere of the annulus.
  have hSball : ∀ x ∈ sphere y' ρ, x ∈ ball y R := fun x hx ↦
    hball x (by rw [mem_sphere.mp hx]; exact hρr.le) fun h ↦ by
      rw [h, mem_sphere, hx₀y'] at hx
      exact hρr.ne' hx
  obtain ⟨z, hzS, hzmax⟩ := (isCompact_sphere y' ρ).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr hρ0.le)
    (hcont.mono fun x hx ↦ ball_subset_closedBall (hSball x hx))
  set m₀ := -v z with hm₀
  have hm₀pos : 0 < m₀ := neg_pos.mpr (hlt z (hSball z hzS))
  -- The Gaussian barrier `w`, vanishing on `∂B'`, and a strict subsolution on the annulus.
  set α := 1 + (2 * |Λ| + 2 * r * |β| + |γ + 1|) / (4 * lam * ρ ^ 2) with hα
  have hα1 : 1 ≤ α := by
    have : 0 ≤ (2 * |Λ| + 2 * r * |β| + |γ + 1|) / (4 * lam * ρ ^ 2) := by positivity
    linarith
  have hαbig : 2 * |Λ| + 2 * r * |β| + |γ + 1| ≤ 4 * lam * ρ ^ 2 * α := by
    have hpos : 0 < 4 * lam * ρ ^ 2 := by positivity
    rw [hα, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne']
    linarith
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    Real.exp (-α * ‖x - y'‖ ^ 2) - Real.exp (-α * r ^ 2) with hw
  have hwcd : ContDiff ℝ 2 w :=
    ((contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)).exp).sub contDiff_const
  have hwle : ∀ x, w x ≤ 1 := fun x ↦ by
    have h1 : Real.exp (-α * ‖x - y'‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - y'‖])
    linarith [Real.exp_pos (-α * r ^ 2)]
  have hwpos : ∀ x, dist x y' < r → 0 < w x := fun x hx ↦ by
    rw [dist_eq_norm] at hx
    have h1 : ‖x - y'‖ ^ 2 < r ^ 2 := pow_lt_pow_left₀ hx (norm_nonneg _) two_ne_zero
    have h2 : -α * r ^ 2 < -α * ‖x - y'‖ ^ 2 := by nlinarith
    simp only [hw, sub_pos]
    exact Real.exp_lt_exp.mpr h2
  -- The comparison `v + m₀ w ≤ 0` on the annulus, at an interior maximum via `θ`.
  have hmax : ∀ ⦃x⦄, x ∈ K → v x + m₀ * w x ≤ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x, hxK, hxpos⟩ := hcon
    set W : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ v x + m₀ * w x with hW
    have hWc : ContinuousOn W K :=
      (hcont.mono hKB).add (continuousOn_const.mul hwcd.continuous.continuousOn)
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hKc.exists_isMaxOn ⟨x, hxK⟩ hWc
    have hWz₁ : 0 < W z₁ := lt_of_lt_of_le hxpos (hz₁max hxK)
    have hz₁int : z₁ ∈ interior K := by
      by_contra hni
      have hfr : z₁ ∈ frontier K := ⟨subset_closure hz₁K, hni⟩
      rcases TauCeti.frontier_closedBall_sdiff_ball_subset y' ρ r hfr with hz₁r | hz₁ρ
      · rw [mem_sphere] at hz₁r
        have hw0 : w z₁ = 0 := by simp only [hw, ← dist_eq_norm, hz₁r, sub_self]
        have hv0 : v z₁ ≤ 0 := by
          by_cases hzx₀ : z₁ = x₀
          · rw [hzx₀, hv₀]
          · exact (hlt z₁ (hball z₁ hz₁r.le hzx₀)).le
        simp only [hW, hw0, mul_zero, add_zero] at hWz₁
        linarith
      · have huz : v z₁ ≤ v z := hzmax hz₁ρ
        have := mul_le_mul_of_nonneg_left (hwle z₁) hm₀pos.le
        simp only [hW] at hWz₁
        linarith
    obtain ⟨hz₁B, hρz₁, hz₁r, hz₁r'⟩ := hint hz₁int
    obtain ⟨θ, hθcd, hθle, hθeq, hθL⟩ := htouch z₁ hz₁B
    set F : EuclideanSpace ℝ (Fin n) → ℝ := θ + m₀ • w with hF
    have hFmax : IsLocalMax F z₁ := by
      filter_upwards [hθle, mem_interior_iff_mem_nhds.1 hz₁int] with x hθx hxK
      have h1 := hz₁max hxK
      simp only [mem_ofPred_eq, hW] at h1
      simp only [hF, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hθeq]
      linarith
    refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (A := a z₁) (v := b z₁)
      (f := θ + m₀ • w) (fun ξ ↦ by
        have := ha z₁ hz₁B ξ
        have : 0 ≤ lam * ‖ξ‖ ^ 2 := by positivity
        linarith) (hθcd.add (hwcd.contDiffAt.const_smul m₀)) ?_ hFmax
    rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul hθcd hwcd.contDiffAt]
    set m := max (-c z₁) 0 with hmdef
    have hm0 : 0 ≤ m := le_max_right _ _
    have hbar := mul_le_sum_mul_fderiv_fderiv_add_fderiv_gaussian (A := a z₁) (v := b z₁)
      (y := y') (x := z₁) (c := m + 1) (γ := γ + 1) hlam.le (ha z₁ hz₁B) (htr z₁ hz₁B)
      (hb z₁ hz₁B) (by positivity)
      (by have := hc z₁ hz₁B; have := neg_abs_le (c z₁); have := le_abs_self (c z₁)
          simp only [hmdef]; rcases le_total (-c z₁) 0 with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith)
      hρ0.le (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm]) hα1 hαbig
    have hθL' := hθL
    rw [nonDivergenceOp_apply] at hθL'
    have hθneg : θ z₁ < 0 := hθeq ▸ hlt z₁ hz₁B
    have hcθ : m * θ z₁ ≤ -c z₁ * θ z₁ := by
      rcases le_total (-c z₁) 0 with h | h
      · rw [hmdef, max_eq_right h, zero_mul]; nlinarith
      · rw [hmdef, max_eq_left h]
    have hwz₁ : 0 < w z₁ := hwpos z₁ hz₁r'
    have hWz₁' : 0 < θ z₁ + m₀ * w z₁ := by simpa [hW, hθeq] using hWz₁
    have key : m * (θ z₁ + m₀ * w z₁) + m₀ * w z₁ ≤
        (∑ i, ∑ j, a z₁ i j * fderiv ℝ (fderiv ℝ θ) z₁ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ θ z₁ (b z₁)) +
        m₀ * (∑ i, ∑ j, a z₁ i j * fderiv ℝ (fderiv ℝ w) z₁ (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) + fderiv ℝ w z₁ (b z₁)) := by
      have h2 := mul_le_mul_of_nonneg_left hbar hm₀pos.le
      simp only [hw] at h2 ⊢
      nlinarith
    have : 0 < m * (θ z₁ + m₀ * w z₁) + m₀ * w z₁ := by positivity
    linarith
  -- Along the inward normal, the barrier grows at least linearly.
  refine ⟨m₀ * (α * r * Real.exp (-α * r ^ 2)), by positivity, r - ρ, by linarith,
    fun t ht ↦ ?_⟩
  set x := x₀ - t • (R⁻¹ • (x₀ - y)) with hxdef
  have hxy' : dist x y' = r - t := by
    have h : x - y' = (2⁻¹ - t * R⁻¹) • (x₀ - y) := by
      rw [hxdef, hy', midpoint_eq_smul_add, invOf_eq_inv]
      module
    rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, ← dist_eq_norm x₀ y, hx₀,
      abs_of_nonneg (by rw [sub_nonneg, ← div_eq_mul_inv, div_le_iff₀ hR]; linarith [ht.2])]
    field_simp
    ring
  have hxK : x ∈ K := ⟨mem_closedBall.mpr (by linarith [ht.1]),
    fun h ↦ by rw [mem_ball] at h; linarith [ht.2]⟩
  have hwx := hmax hxK
  have hvx : α * r * Real.exp (-α * r ^ 2) * t ≤ w x := by
    have hexp : Real.exp (-α * ‖x - y'‖ ^ 2) =
        Real.exp (-α * r ^ 2) * Real.exp (α * (r ^ 2 - (r - t) ^ 2)) := by
      rw [← Real.exp_add, ← dist_eq_norm, hxy']
      ring_nf
    have h1 := Real.add_one_le_exp (α * (r ^ 2 - (r - t) ^ 2))
    have h2 : α * r * t ≤ α * (r ^ 2 - (r - t) ^ 2) := by
      have : r * t ≤ r ^ 2 - (r - t) ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith
    simp only [hw, hexp]
    have hE := Real.exp_pos (-α * r ^ 2)
    have h3 := mul_le_mul_of_nonneg_left h1 hE.le
    have h4 := mul_le_mul_of_nonneg_left h2 hE.le
    linarith
  have h3 := mul_le_mul_of_nonneg_left hvx hm₀pos.le
  have h4 : m₀ * (α * r * Real.exp (-α * r ^ 2) * t) =
      m₀ * (α * r * Real.exp (-α * r ^ 2)) * t := by ring
  linarith

/-- **The inward derivative at a touching point.** Under the hypotheses of
`exists_pos_mul_le_neg_of_isSubTouchedAt`, every `θ` differentiable at `x₀` with `θ(x₀) = 0` and
`θ ≤ v` on `B_R(y)` near `x₀` has `Dθ(x₀)(y - x₀) < 0`. -/
theorem fderiv_apply_inward_neg_of_isSubTouchedAt (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, |c x| ≤ γ) (hcont : ContinuousOn v (closedBall y R))
    (hlt : ∀ x ∈ ball y R, v x < 0) (hv₀ : v x₀ = 0)
    (htouch : ∀ x ∈ ball y R, IsSubTouchedAt a b c v x) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθd : DifferentiableAt ℝ θ x₀) (hθ0 : θ x₀ = 0)
    (hθle : ∀ᶠ z in 𝓝 x₀, z ∈ ball y R → θ z ≤ v z) : fderiv ℝ θ x₀ (y - x₀) < 0 := by
  obtain ⟨ε, hε, δ, hδ, hbd⟩ := exists_pos_mul_le_neg_of_isSubTouchedAt hR hx₀ hlam ha htr hb hc
    hcont hlt hv₀ htouch
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1 hθle
  rw [mem_sphere, dist_eq_norm] at hx₀
  set d : EuclideanSpace ℝ (Fin n) := R⁻¹ • (y - x₀) with hd
  have hdn : ‖d‖ = 1 := by
    rw [hd, norm_smul, norm_inv, Real.norm_of_nonneg hR.le, norm_sub_rev, hx₀,
      inv_mul_cancel₀ hR.ne']
  set ε' := min δ (min ρ R) with hε'
  have hε'pos : 0 < ε' := lt_min hδ (lt_min hρ hR)
  have hle : fderiv ℝ θ x₀ d ≤ -ε := by
    refine fderiv_apply_le_of_sub_le hθd hε'pos fun t ht ↦ ?_
    have htδ : t < δ := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htρ : t < ρ := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_left _ _))
    have htR : t < R := lt_of_lt_of_le ht.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hpt : x₀ + t • d = x₀ - t • (R⁻¹ • (x₀ - y)) := by
      rw [hd]; module
    have hmemρ : x₀ + t • d ∈ ball x₀ ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hdn, mul_one,
        Real.norm_of_nonneg ht.1.le]
      exact htρ
    have hmemB : x₀ + t • d ∈ ball y R := by
      have h : x₀ + t • d - y = (1 - t * R⁻¹) • (x₀ - y) := by
        rw [hd]; module
      rw [mem_ball, dist_eq_norm, h, norm_smul, hx₀, Real.norm_of_nonneg]
      · have : 0 < t * R⁻¹ * R := mul_pos (mul_pos ht.1 (inv_pos.2 hR)) hR
        nlinarith [mul_inv_cancel₀ hR.ne']
      · rw [sub_nonneg, ← div_eq_mul_inv, div_le_one hR]; exact htR.le
    have h1 := hρsub _ hmemρ hmemB
    have h2 := hbd t ⟨ht.1, htδ⟩
    rw [← hpt] at h2
    rw [hθ0]
    linarith
  have heq : fderiv ℝ θ x₀ (y - x₀) = R * fderiv ℝ θ x₀ d := by
    rw [hd, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  rw [heq]
  nlinarith

/-- **The oblique derivative at a touching point.** Under the hypotheses of
`fderiv_apply_inward_neg_of_isSubTouchedAt`, every vector `p` pointing out of the ball at `x₀`
(`⟪p, x₀ - y⟫ > 0`) satisfies `Dθ(x₀) p > 0`. -/
theorem fderiv_apply_pos_of_isSubTouchedAt (hR : 0 < R) (hx₀ : x₀ ∈ sphere y R)
    (hlam : 0 < lam)
    (ha : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ ball y R, (a x).trace ≤ Λ) (hb : ∀ x ∈ ball y R, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ ball y R, |c x| ≤ γ) (hcont : ContinuousOn v (closedBall y R))
    (hlt : ∀ x ∈ ball y R, v x < 0) (hv₀ : v x₀ = 0)
    (htouch : ∀ x ∈ ball y R, IsSubTouchedAt a b c v x) {θ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hθd : DifferentiableAt ℝ θ x₀) (hθ0 : θ x₀ = 0)
    (hθle : ∀ᶠ z in 𝓝 x₀, z ∈ ball y R → θ z ≤ v z) {p : EuclideanSpace ℝ (Fin n)}
    (hp : 0 < ⟪p, x₀ - y⟫) : 0 < fderiv ℝ θ x₀ p := by
  have hν := fderiv_apply_inward_neg_of_isSubTouchedAt hR hx₀ hlam ha htr hb hc hcont hlt hv₀
    htouch hθd hθ0 hθle
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1 hθle
  have hx₀' : ‖x₀ - y‖ = R := by rwa [mem_sphere, dist_eq_norm] at hx₀
  have hin : ∀ u : EuclideanSpace ℝ (Fin n), 0 < ⟪u, y - x₀⟫ → fderiv ℝ θ x₀ u ≤ 0 := by
    intro u hu
    obtain ⟨ε, hε, hseg⟩ := ObliqueProblem.exists_add_smul_mem_ball hx₀' hu
    set ε' := min ε (ρ / (‖u‖ + 1)) with hε'
    have hε'pos : 0 < ε' := lt_min hε (by positivity)
    refine fderiv_apply_le_of_sub_le hθd hε'pos fun t ht ↦ ?_
    have htε : t < ε := lt_of_lt_of_le ht.2 (min_le_left _ _)
    have htρ : t * (‖u‖ + 1) < ρ :=
      (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le ht.2 (min_le_right _ _))
    have hmemB := hseg t ⟨ht.1, htε⟩
    have hmemρ : x₀ + t • u ∈ ball x₀ ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [norm_nonneg u]
    have h1 := hρsub _ hmemρ hmemB
    have h2 := hlt _ hmemB
    rw [hθ0]
    linarith
  set ν := y - x₀
  have hνν : ⟪ν, ν⟫ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev, hx₀']
  have hpν : ⟪p, ν⟫ = -⟪p, x₀ - y⟫ := by
    rw [← inner_neg_right, neg_sub]
  set δ := ⟪p, x₀ - y⟫ / (2 * R ^ 2)
  have hδ : 0 < δ := by positivity
  have hδR : δ * R ^ 2 = ⟪p, x₀ - y⟫ / 2 := by
    simp only [δ]
    field_simp
  have hu : 0 < ⟪-p - δ • ν, ν⟫ := by
    rw [inner_sub_left, inner_neg_left, real_inner_smul_left, hνν, hpν, hδR]
    linarith
  have h := hin _ hu
  rw [map_sub, map_neg, map_smul, smul_eq_mul] at h
  nlinarith

/-- **Strong maximum principle for generalized subsolutions.** Let `D` be a preconnected open set
on which `a` is elliptic with constant `λ > 0` and trace at most `Λ`, `‖b‖ ≤ β` and `|c| ≤ γ`.
If `v ≤ 0` is continuous on `D`, touched from below by a `C²` subsolution at every point of `D`,
and `v` vanishes at some point of `D`, then `v ≡ 0` on `D`. -/
theorem eqOn_zero_of_isSubTouchedAt {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    (hDc : IsPreconnected D) (hlam : 0 < lam)
    (ha : ∀ x ∈ D, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ)
    (htr : ∀ x ∈ D, (a x).trace ≤ Λ) (hb : ∀ x ∈ D, ‖b x‖ ≤ β)
    (hc : ∀ x ∈ D, |c x| ≤ γ) (hcont : ContinuousOn v D) (hle : ∀ x ∈ D, v x ≤ 0)
    (htouch : ∀ x ∈ D, IsSubTouchedAt a b c v x) {x₁ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ D) (h0 : v x₁ = 0) : ∀ x ∈ D, v x = 0 := by
  have hconst := hDc.eqOn_const_of_eventually_eq hx₁
    (fun x hx ↦ hcont.continuousAt (hD.mem_nhds hx)) ?_
  · intro x hx
    simpa [h0] using hconst hx
  intro x hx hvx
  rw [h0] at hvx ⊢
  have hmax : IsLocalMax v x := by
    filter_upwards [hD.mem_nhds hx] with z hz
    rw [hvx]
    exact hle z hz
  have hev := TauCeti.eventually_eq_of_isLocalMax_of_forall_not_lt_ball (hD.mem_nhds hx)
    (by
      filter_upwards [hD.mem_nhds hx] with z hz
      exact hcont.continuousAt (hD.mem_nhds hz)) hmax ?_
  · simpa [hvx] using hev
  intro y e R hR he hcl _ hx₀val hlt
  set x₀ := y + R • e with hx₀def
  have hx₀s : x₀ ∈ sphere y R := by
    rw [mem_sphere, dist_eq_norm, hx₀def, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg hR.le]
  have hv₀ : v x₀ = 0 := hx₀val.trans hvx
  have hBD : ball y R ⊆ D := ball_subset_closedBall.trans hcl
  have hx₀D : x₀ ∈ D := hcl (sphere_subset_closedBall hx₀s)
  obtain ⟨θ, hθcd, hθle, hθeq, -⟩ := htouch x₀ hx₀D
  have hθ0 : θ x₀ = 0 := hθeq.trans hv₀
  have hθmax : IsLocalMax θ x₀ := by
    filter_upwards [hθle, hD.mem_nhds hx₀D] with z h1 h2
    rw [hθ0]
    exact h1.trans (hle z h2)
  have hneg := fderiv_apply_inward_neg_of_isSubTouchedAt hR hx₀s hlam
    (fun z hz ↦ ha z (hBD hz)) (fun z hz ↦ htr z (hBD hz)) (fun z hz ↦ hb z (hBD hz))
    (fun z hz ↦ hc z (hBD hz)) (hcont.mono hcl) (fun z hz ↦ hv₀ ▸ hlt z hz) hv₀
    (fun z hz ↦ htouch z (hBD hz)) (hθcd.differentiableAt (by norm_num)) hθ0
    (hθle.mono fun z hz _ ↦ hz)
  rw [hθmax.fderiv_eq_zero] at hneg
  exact lt_irrefl _ hneg

end ReactionDiffusionLib.LamLou.Internal

end
