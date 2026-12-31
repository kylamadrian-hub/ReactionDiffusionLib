/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# Comparison of a strong eigenfunction with touched super- and subsolutions

The core of Lam–Lou, Lemmas 1.3.12–1.3.14 (pp. 19–20): if `φ > 0` is a strong solution of
`L φ = μ_1 φ`, `B φ = 0`, and `w > 0` is a supersolution of `L w ≥ μ w`, `B w ≥ 0` in a local
touching sense (`IsSuperDatumAt`, which covers the generalized sense of Definition 1.2.2, the
classical sense and the strong sense), then `μ ≤ μ_1` (`le_of_isSuperDatumAt`); symmetrically for
nonnegative nontrivial subsolutions, `μ_1 ≤ μ` (`le_of_isSubDatumAt`).

The book's proof (p. 20) takes the least `k` with `φ - k w ≤ 0` and applies Corollary 1.3.10.
Here `φ` is only a strong solution, so the argument is carried out directly at a touching point
`x₀` of `ψ - k w`, where `ψ = φ ± δ h` is the eigenfunction perturbed by the boundary weight `h`
of `exists_boundary_weight` (this makes the boundary inequality strict while keeping a strict
interior inequality when `μ ≠ μ_1`):

* at an interior `x₀`, `k θ - ψ` (with `θ` touching `w`) is a nonnegative strong function with a
  zero and a strict differential inequality, impossible by the weak Harnack inequality
  (`false_of_strongOp_neg`);
* at a boundary `x₀`, the oblique derivative of `ψ - k θ` is negative, while a maximum at `x₀`
  forces it to be nonnegative (`sum_mul_nonneg_of_isMaxOn`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Comparison.IsSuperDatumAt`,
  `ReactionDiffusionLib.LamLou.Internal.Comparison.IsSubDatumAt`
* `ReactionDiffusionLib.LamLou.Internal.Comparison.le_of_isSuperDatumAt`
* `ReactionDiffusionLib.LamLou.Internal.Comparison.le_of_isSubDatumAt`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Definition 1.2.2, Corollary 1.3.10 and Lemmas 1.3.12–1.3.14.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- **Local supersolution data at `x₀`** for `L w ≥ μ w` in `Ω`, `B w ≥ 0` on `∂Ω`
(`L = -aⁱʲDᵢⱼ - bⁱDᵢ - c`, `B = pⁱDᵢ + p₀`):
* if `x₀ ∈ Ω`, for every `η > 0` some `θ ∈ W^{2,n+2}` on a ball `B_r(x₀) ⊆ Ω`, continuous, with
  `w ≤ θ`, `θ(x₀) = w(x₀)` and `L θ ≥ μ θ(x₀) - η` a.e. in the ball;
* if `x₀ ∈ ∂Ω`, some `θ` of class `C¹` on `Ω̄ ∩ B_r(x₀)` (derivative `∑ᵢ Dθᵢ eᵢ*`), with
  `w ≤ θ`, `θ(x₀) = w(x₀)` and `B θ(x₀) ≥ 0`. -/
@[expose] def IsSuperDatumAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p0 : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (x₀ ∈ Ω → ∀ η > 0, ∃ r > 0, ball x₀ r ⊆ Ω ∧ ∃ (θ : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dθ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (D2θ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      HasW2pWeakDerivs (ball x₀ r) ((n + 2 : ℕ) : ℝ≥0∞) θ Dθ D2θ ∧
      ContinuousOn θ (ball x₀ r) ∧ (∀ x ∈ ball x₀ r, w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ r)), μ * θ x₀ - η ≤ -strongOp a b c θ Dθ D2θ x) ∧
  (x₀ ∈ frontier Ω → ∃ r > 0, ∃ (θ : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dθ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn θ (closure Ω ∩ ball x₀ r) ∧
      (∀ i, ContinuousOn (Dθ i) (closure Ω ∩ ball x₀ r)) ∧
      (∀ x ∈ Ω ∩ ball x₀ r, HasFDerivAt θ (∑ i, Dθ i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) ∧
      (∀ x ∈ closure Ω ∩ ball x₀ r, w x ≤ θ x) ∧ θ x₀ = w x₀ ∧
      0 ≤ ∑ i, p x₀ i * Dθ i x₀ + p0 x₀ * θ x₀)

/-- **Local subsolution data at `x₀`** for `L w ≤ μ w` in `Ω`, `B w ≤ 0` on `∂Ω`: as
`IsSuperDatumAt` with `θ ≤ w`, `L θ ≤ μ θ(x₀) + η` and `B θ(x₀) ≤ 0`. -/
@[expose] def IsSubDatumAt (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p0 : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) : Prop :=
  (x₀ ∈ Ω → ∀ η > 0, ∃ r > 0, ball x₀ r ⊆ Ω ∧ ∃ (θ : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dθ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (D2θ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      HasW2pWeakDerivs (ball x₀ r) ((n + 2 : ℕ) : ℝ≥0∞) θ Dθ D2θ ∧
      ContinuousOn θ (ball x₀ r) ∧ (∀ x ∈ ball x₀ r, θ x ≤ w x) ∧ θ x₀ = w x₀ ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ r)), -strongOp a b c θ Dθ D2θ x ≤ μ * θ x₀ + η) ∧
  (x₀ ∈ frontier Ω → ∃ r > 0, ∃ (θ : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dθ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn θ (closure Ω ∩ ball x₀ r) ∧
      (∀ i, ContinuousOn (Dθ i) (closure Ω ∩ ball x₀ r)) ∧
      (∀ x ∈ Ω ∩ ball x₀ r, HasFDerivAt θ (∑ i, Dθ i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) ∧
      (∀ x ∈ closure Ω ∩ ball x₀ r, θ x ≤ w x) ∧ θ x₀ = w x₀ ∧
      ∑ i, p x₀ i * Dθ i x₀ + p0 x₀ * θ x₀ ≤ 0)

/-- The derivative of a `C¹` function in coordinates. -/
theorem hasFDerivAt_classD {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt g (∑ i, classD g i x • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  ((hg.differentiable (by norm_num)) x).hasFDerivAt.congr_fderiv (eq_sum_smul_proj _)

/-- The classical first derivatives of a `C²` function are continuous. -/
theorem continuous_classD {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 2 g) (i : Fin n) :
    Continuous (classD g i) :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- **Perturbation of the eigenfunction.** For a positive strong solution `φ` of `L φ = μ₁ φ`
and `ε > 0` there are a boundary weight `h` (`B h < 0` on `∂Ω`) and `δ > 0` such that for
`|t| ≤ 1`, `φ + tδh > 0` on `Ω̄` and `|L(φ + tδh) - μ₁(φ + tδh)| ≤ (ε/2)(φ + tδh)` a.e. -/
theorem exists_perturbation {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ}
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hp : ∀ x ∈ frontier Ω, 0 < ⟪p x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ1 : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dφ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2φ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hφc : ContinuousOn φ (closure Ω))
    (hφL : ∀ᵐ x ∂(volume.restrict Ω), -strongOp a b c φ Dφ D2φ x = μ1 * φ x)
    (hφpos : ∀ x ∈ closure Ω, 0 < φ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : EuclideanSpace ℝ (Fin n) → ℝ, ∃ δ > 0, ContDiff ℝ 2 h ∧
      (∀ z ∈ frontier Ω, ∑ i, p z i * classD h i z + p0 z * h z < 0) ∧
      ∀ t : ℝ, |t| ≤ 1 → (∀ x ∈ closure Ω, 0 < φ x + t * δ * h x) ∧
        ∀ᵐ x ∂(volume.restrict Ω), |-strongOp a b c (fun x => 1 * φ x + t * δ * h x)
          (fun i x => 1 * Dφ i x + t * δ * classD h i x)
          (fun i j x => 1 * D2φ i j x + t * δ * classD2 h i j x) x -
            μ1 * (φ x + t * δ * h x)| ≤ ε / 2 * (φ x + t * δ * h x) := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨h, hh2, -, hhB⟩ := exists_boundary_weight hΩ hp hp0
  obtain ⟨M, hM⟩ := exists_abs_nonDivergenceOp_le hΩb.isBounded hK hh2
  obtain ⟨H, hH⟩ := hcpt.exists_bound_of_continuousOn hh2.continuous.continuousOn
  obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn ⟨x₁, subset_closure hx₁⟩ hφc
  set m := φ z with hmdef
  have hm : 0 < m := hφpos z hz
  have hmφ : ∀ x ∈ closure Ω, m ≤ φ x := fun x hx => hmin hx
  set δ := min (m / (2 * (|H| + 1))) (ε * m / (4 * (|M| + |μ1| * |H| + 1))) with hδdef
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ * |H| ≤ m / 2 := by
    have h1 : δ ≤ m / (2 * (|H| + 1)) := min_le_left _ _
    have h2 : δ * (|H| + 1) ≤ m / 2 := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|H| + 1))] at h1
      linarith
    nlinarith [abs_nonneg H]
  have hδ2 : δ * (|M| + |μ1| * |H|) ≤ ε * m / 4 := by
    have h1 : δ ≤ ε * m / (4 * (|M| + |μ1| * |H| + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (|M| + |μ1| * |H| + 1))] at h1
    nlinarith [abs_nonneg M, abs_nonneg μ1, abs_nonneg H, mul_nonneg (abs_nonneg μ1) (abs_nonneg H)]
  have hHx : ∀ x ∈ closure Ω, |h x| ≤ |H| := fun x hx => by
    have := hH x hx
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self H)
  have hpert : ∀ t : ℝ, |t| ≤ 1 → ∀ x ∈ closure Ω, |t * δ * h x| ≤ m / 2 := fun t ht x hx => by
    rw [abs_mul, abs_mul, abs_of_pos hδ]
    calc |t| * δ * |h x| ≤ 1 * δ * |H| :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht hδ.le) (hHx x hx) (abs_nonneg _)
            (by positivity)
      _ ≤ m / 2 := by linarith
  refine ⟨h, δ, hδ, hh2, hhB, fun t ht => ⟨fun x hx => ?_, ?_⟩⟩
  · have h1 := hpert t ht x hx
    have h2 := hmφ x hx
    linarith [neg_abs_le (t * δ * h x)]
  · filter_upwards [hφL, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    rw [strongOp_lin, strongOp_classD]
    have hxc := subset_closure hxΩ
    set N := nonDivergenceOp a b c h x
    have e : -(1 * strongOp a b c φ Dφ D2φ x + t * δ * N) - μ1 * (φ x + t * δ * h x) =
        -(t * δ) * (N + μ1 * h x) := by
      rw [show strongOp a b c φ Dφ D2φ x = -(μ1 * φ x) by linarith]
      ring
    rw [e, abs_mul, abs_neg, abs_mul, abs_of_pos hδ]
    have hN : |N + μ1 * h x| ≤ |M| + |μ1| * |H| := by
      refine (abs_add_le _ _).trans (add_le_add ((hM x hxΩ).trans (le_abs_self M)) ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hHx x hxc) (abs_nonneg _)
    have h1 := hpert t ht x hxc
    have h2 := hmφ x hxc
    calc |t| * δ * |N + μ1 * h x| ≤ 1 * δ * (|M| + |μ1| * |H|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ht hδ.le) hN (abs_nonneg _) (by positivity)
      _ ≤ ε * m / 4 := by linarith
      _ ≤ ε / 2 * (φ x + t * δ * h x) := by
          have : m / 2 ≤ φ x + t * δ * h x := by linarith [neg_abs_le (t * δ * h x)]
          nlinarith

/-- **Comparison with a supersolution** (Lam–Lou, Lemma 1.3.12, first assertion, in local
form). Let `φ > 0` on `Ω̄` be a strong solution of `L φ = μ₁ φ`, `B φ = 0`, and let `w > 0` be
continuous on `Ω̄` with local supersolution data for `L w ≥ μ w`, `B w ≥ 0` at every point of
`Ω̄`. Then `μ ≤ μ₁`. -/
theorem le_of_isSuperDatumAt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hp : ∀ x ∈ frontier Ω, 0 < ⟪p x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ1 : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ1 * φ x))
    (hφpos : ∀ x ∈ closure Ω, 0 < φ x) {μ : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn w (closure Ω)) (hwpos : ∀ x ∈ closure Ω, 0 < w x)
    (hw : ∀ x₀ ∈ closure Ω, IsSuperDatumAt Ω a b c p p0 μ w x₀) : μ ≤ μ1 := by
  by_contra hlt
  push Not at hlt
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφL, hφB⟩ := hφ
  set ε := μ - μ1 with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨h, δ, hδ, hh2, hhB, hpert⟩ := exists_perturbation hΩ hK hp hp0 hφc hφL hφpos hε
  obtain ⟨hψpos, hψL⟩ := hpert 1 (by norm_num)
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  have hφWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ :=
    hφW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hψW := hasW2pWeakDerivs_lin hφWq (hasW2pWeakDerivs_of_contDiff hΩb.isBounded hq1 hh2)
    1 (1 * δ)
  have hψc : ContinuousOn (fun x => 1 * φ x + 1 * δ * h x) (closure Ω) :=
    (continuousOn_const.mul hφc).add (continuousOn_const.mul hh2.continuous.continuousOn)
  have hψL' : ∀ᵐ x ∂(volume.restrict Ω), -strongOp a b c (fun x => 1 * φ x + 1 * δ * h x)
      (fun i x => 1 * Dφ i x + 1 * δ * classD h i x)
      (fun i j x => 1 * D2φ i j x + 1 * δ * classD2 h i j x) x ≤
        (μ1 + ε / 2) * (1 * φ x + 1 * δ * h x) := by
    filter_upwards [hψL] with x hx
    have := (abs_le.1 hx).2
    linarith
  -- the touching point
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩
    (hψc.div hwc fun x hx => (hwpos x hx).ne')
  set k := (1 * φ x₀ + 1 * δ * h x₀) / w x₀ with hkdef
  have hk : 0 < k := div_pos (by linarith [hψpos x₀ hx₀]) (hwpos x₀ hx₀)
  have hle : ∀ x ∈ closure Ω, 1 * φ x + 1 * δ * h x ≤ k * w x := fun x hx => by
    have := hmax hx
    simp only [mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (hwpos x hx)] at this
  have hx₀eq : 1 * φ x₀ + 1 * δ * h x₀ = k * w x₀ :=
    (div_mul_cancel₀ _ (hwpos x₀ hx₀).ne').symm
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior touching point
    set G := ε / 2 * (1 * φ x₀ + 1 * δ * h x₀) with hG
    have hGpos : 0 < G := mul_pos (by linarith) (by linarith [hψpos x₀ hx₀])
    set μ' := μ1 + ε / 2 with hμ'
    obtain ⟨r, hr, hrΩ, θ, Dθ, D2θ, hθW, hθc, hwθ, hθ0, hθL⟩ :=
      (hw x₀ hx₀).1 hx₀Ω (G / (4 * k)) (by positivity)
    have hψca : ContinuousAt (fun x => 1 * φ x + 1 * δ * h x) x₀ :=
      hψc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀Ω) subset_closure)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hψca (G / (4 * (|μ'| + 1)))
      (by positivity)
    set ρ := min r r2
    have hρ : 0 < ρ := lt_min hr hr2
    have hρr : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρΩ : ball x₀ ρ ⊆ Ω := hρr.trans hrΩ
    refine false_of_strongOp_neg (a := a) (b := b) (c := c) hlam hρ
      (fun x hx => hell x (hρΩ hx)) (fun x hx => hK x (hρΩ hx))
      (hasW2pWeakDerivs_lin
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hθW hρr)
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hψW hρΩ)
        k (-1))
      ((continuousOn_const.mul (hθc.mono hρr)).add
        (continuousOn_const.mul (hψc.mono (hρΩ.trans subset_closure))))
      (fun x hx => ?_) ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_left (hwθ x (hρr hx)) hk.le
      have h2 := hle x (subset_closure (hρΩ hx))
      linarith
    · rw [hθ0, hx₀eq]
      ring
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ hψL',
        ae_restrict_of_ae_restrict_of_subset hρr hθL, ae_restrict_mem measurableSet_ball]
        with x hx1 hx2 hx
      rw [strongOp_lin]
      have hd := hr2' (show dist x x₀ < r2 from lt_of_lt_of_le hx (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have f1 := mul_le_mul_of_nonneg_left hx2 hk.le
      have e3 : k * (μ * θ x₀ - G / (4 * k)) = μ * (1 * φ x₀ + 1 * δ * h x₀) - G / 4 := by
        rw [hθ0, hx₀eq]
        field_simp
      rw [e3] at f1
      have f3 : μ' * ((1 * φ x + 1 * δ * h x) - (1 * φ x₀ + 1 * δ * h x₀)) ≤
          |μ'| * (G / (4 * (|μ'| + 1))) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hd.le (abs_nonneg _)
      have f4 : |μ'| * (G / (4 * (|μ'| + 1))) ≤ G / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg μ']
      have e4 : μ * (1 * φ x₀ + 1 * δ * h x₀) =
          μ' * (1 * φ x₀ + 1 * δ * h x₀) + G := by
        rw [hG, hμ', hεdef]
        ring
      nlinarith
  · -- boundary touching point
    have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
    obtain ⟨r, hr, θ, Dθ, hθc, hDθc, hθfd, hwθ, hθ0, hθB⟩ := (hw x₀ hx₀).2 hfr
    have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hφWq (hφc.mono subset_closure)
      fun i => (hDφc i).mono subset_closure
    have key := sum_mul_nonneg_of_isMaxOn hΩb hfr hr
      (y := fun x => 1 * (1 * φ x + 1 * δ * h x) + (-k) * θ x)
      (Dy := fun i x => 1 * (1 * Dφ i x + 1 * δ * classD h i x) + (-k) * Dθ i x)
      ((continuousOn_const.mul (hψc.mono inter_subset_left)).add (continuousOn_const.mul hθc))
      (fun i => (continuousOn_const.mul ((continuousOn_const.mul
        ((hDφc i).mono inter_subset_left)).add (continuousOn_const.mul
          (continuous_classD hh2 i).continuousOn))).add (continuousOn_const.mul (hDθc i)))
      (fun x hx => hasFDerivAt_lin (u := fun x => 1 * φ x + 1 * δ * h x)
        (Du := fun i x => 1 * Dφ i x + 1 * δ * classD h i x)
        (hasFDerivAt_lin (hφfd x hx.1) (hasFDerivAt_classD hh2 x) 1 (1 * δ)) (hθfd x hx) 1 (-k))
      (fun x hx => by
        have h1 := mul_le_mul_of_nonneg_left (hwθ x hx) hk.le
        have h2 := hle x hx.1
        have h3 : 1 * (1 * φ x₀ + 1 * δ * h x₀) + -k * θ x₀ = 0 := by
          rw [hθ0, hx₀eq]
          ring
        change 1 * (1 * φ x + 1 * δ * h x) + -k * θ x ≤
          1 * (1 * φ x₀ + 1 * δ * h x₀) + -k * θ x₀
        rw [h3]
        linarith)
      (hp x₀ hfr)
    rw [sum_mul_lin, sum_mul_lin] at key
    have hB1 := hφB x₀ hfr
    have hB2 := mul_lt_mul_of_pos_left (hhB x₀ hfr) hδ
    have hB3 := mul_le_mul_of_nonneg_left hθB hk.le
    have e : p0 x₀ * (1 * φ x₀ + 1 * δ * h x₀) = p0 x₀ * (k * w x₀) := by rw [hx₀eq]
    rw [hθ0] at hB3
    nlinarith

/-- **Comparison with a subsolution** (Lam–Lou, Lemma 1.3.13, first assertion, in local form).
Let `φ > 0` on `Ω̄` be a strong solution of `L φ = μ₁ φ`, `B φ = 0`, and let `w ≥ 0`, `w ≢ 0`,
be continuous on `Ω̄` with local subsolution data for `L w ≤ μ w`, `B w ≤ 0` at every point of
`Ω̄`. Then `μ₁ ≤ μ`. -/
theorem le_of_isSubDatumAt {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsSmoothConnectedDomain Ω) {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} {lam K : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hK : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ K) ∧ ‖b x‖ ≤ K ∧ |c x| ≤ K)
    (hp : ∀ x ∈ frontier Ω, 0 < ⟪p x, -inwardUnitNormal Ω x⟫)
    (hp0 : ∀ x ∈ frontier Ω, 0 ≤ p0 x) {μ1 : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ1 * φ x))
    (hφpos : ∀ x ∈ closure Ω, 0 < φ x) {μ : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hwc : ContinuousOn w (closure Ω)) (hwnonneg : ∀ x ∈ closure Ω, 0 ≤ w x)
    (hwne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : ∀ x₀ ∈ closure Ω, IsSubDatumAt Ω a b c p p0 μ w x₀) : μ1 ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₂, hx₂, hwx₂⟩ := hwne
  have hwx₂pos : 0 < w x₂ := lt_of_le_of_ne (hwnonneg x₂ hx₂) (Ne.symm hwx₂)
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφL, hφB⟩ := hφ
  set ε := μ1 - μ with hεdef
  have hε : 0 < ε := by linarith
  obtain ⟨h, δ, hδ, hh2, hhB, hpert⟩ := exists_perturbation hΩ hK hp hp0 hφc hφL hφpos hε
  obtain ⟨hψpos', hψL⟩ := hpert (-1) (by norm_num)
  have hψpos : ∀ x ∈ closure Ω, 0 < 1 * φ x + -1 * δ * h x := fun x hx => by
    linarith [hψpos' x hx]
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  have hφWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ :=
    hφW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hψW := hasW2pWeakDerivs_lin hφWq (hasW2pWeakDerivs_of_contDiff hΩb.isBounded hq1 hh2)
    1 (-1 * δ)
  have hψc : ContinuousOn (fun x => 1 * φ x + -1 * δ * h x) (closure Ω) :=
    (continuousOn_const.mul hφc).add (continuousOn_const.mul hh2.continuous.continuousOn)
  have hψL' : ∀ᵐ x ∂(volume.restrict Ω), (μ1 - ε / 2) * (1 * φ x + -1 * δ * h x) ≤
      -strongOp a b c (fun x => 1 * φ x + -1 * δ * h x)
        (fun i x => 1 * Dφ i x + -1 * δ * classD h i x)
        (fun i j x => 1 * D2φ i j x + -1 * δ * classD2 h i j x) x := by
    filter_upwards [hψL] with x hx
    have := (abs_le.1 hx).1
    linarith
  -- the touching point
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x₂, hx₂⟩
    (hwc.div hψc fun x hx => (hψpos x hx).ne')
  set k := w x₀ / (1 * φ x₀ + -1 * δ * h x₀) with hkdef
  have hle : ∀ x ∈ closure Ω, w x ≤ k * (1 * φ x + -1 * δ * h x) := fun x hx => by
    have := hmax hx
    simp only [mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (hψpos x hx)] at this
  have hk : 0 < k := by
    have h1 := hle x₂ hx₂
    have h2 := hψpos x₂ hx₂
    by_contra hk
    push Not at hk
    nlinarith
  have hx₀eq : w x₀ = k * (1 * φ x₀ + -1 * δ * h x₀) :=
    (div_mul_cancel₀ _ (hψpos x₀ hx₀).ne').symm
  have hwx₀ : 0 < w x₀ := by rw [hx₀eq]; exact mul_pos hk (hψpos x₀ hx₀)
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior touching point
    set G := ε / 2 * w x₀ with hG
    have hGpos : 0 < G := mul_pos (by linarith) hwx₀
    set μ' := μ1 - ε / 2 with hμ'
    obtain ⟨r, hr, hrΩ, θ, Dθ, D2θ, hθW, hθc, hθw, hθ0, hθL⟩ :=
      (hw x₀ hx₀).1 hx₀Ω (G / 4) (by positivity)
    have hψca : ContinuousAt (fun x => 1 * φ x + -1 * δ * h x) x₀ :=
      hψc.continuousAt (mem_of_superset (hΩo.mem_nhds hx₀Ω) subset_closure)
    obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hψca (G / (4 * (k * |μ'| + 1)))
      (by positivity)
    set ρ := min r r2
    have hρ : 0 < ρ := lt_min hr hr2
    have hρr : ball x₀ ρ ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
    have hρΩ : ball x₀ ρ ⊆ Ω := hρr.trans hrΩ
    refine false_of_strongOp_neg (a := a) (b := b) (c := c) hlam hρ
      (fun x hx => hell x (hρΩ hx)) (fun x hx => hK x (hρΩ hx))
      (hasW2pWeakDerivs_lin
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hψW hρΩ)
        (ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hθW hρr)
        k (-1))
      ((continuousOn_const.mul (hψc.mono (hρΩ.trans subset_closure))).add
        (continuousOn_const.mul (hθc.mono hρr)))
      (fun x hx => ?_) ?_ ?_
    · have h1 := hθw x (hρr hx)
      have h2 := hle x (subset_closure (hρΩ hx))
      linarith
    · rw [hθ0, hx₀eq]
      ring
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hρΩ hψL',
        ae_restrict_of_ae_restrict_of_subset hρr hθL, ae_restrict_mem measurableSet_ball]
        with x hx1 hx2 hx
      rw [strongOp_lin]
      have hd := hr2' (show dist x x₀ < r2 from lt_of_lt_of_le hx (min_le_right _ _))
      rw [Real.dist_eq] at hd
      have f1 := mul_le_mul_of_nonneg_left hx1 hk.le
      have f3 : k * (μ' * ((1 * φ x₀ + -1 * δ * h x₀) - (1 * φ x + -1 * δ * h x))) ≤
          k * |μ'| * (G / (4 * (k * |μ'| + 1))) := by
        rw [mul_assoc k |μ'|]
        refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hk.le
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub_comm _ _).trans_le hd.le) (abs_nonneg _)
      have f4 : k * |μ'| * (G / (4 * (k * |μ'| + 1))) ≤ G / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hk.le (abs_nonneg μ')]
      have e4 : k * (μ' * (1 * φ x₀ + -1 * δ * h x₀)) = μ * w x₀ + G := by
        rw [hG, hμ', hεdef, hx₀eq]
        ring
      rw [hθ0] at hx2
      nlinarith
  · -- boundary touching point
    have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
    obtain ⟨r, hr, θ, Dθ, hθc, hDθc, hθfd, hθw, hθ0, hθB⟩ := (hw x₀ hx₀).2 hfr
    have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hφWq (hφc.mono subset_closure)
      fun i => (hDφc i).mono subset_closure
    have key := sum_mul_nonneg_of_isMaxOn hΩb hfr hr
      (y := fun x => 1 * θ x + (-k) * (1 * φ x + -1 * δ * h x))
      (Dy := fun i x => 1 * Dθ i x + (-k) * (1 * Dφ i x + -1 * δ * classD h i x))
      ((continuousOn_const.mul hθc).add (continuousOn_const.mul (hψc.mono inter_subset_left)))
      (fun i => (continuousOn_const.mul (hDθc i)).add (continuousOn_const.mul
        ((continuousOn_const.mul ((hDφc i).mono inter_subset_left)).add
          (continuousOn_const.mul (continuous_classD hh2 i).continuousOn))))
      (fun x hx => hasFDerivAt_lin (v := fun x => 1 * φ x + -1 * δ * h x)
        (Dv := fun i x => 1 * Dφ i x + -1 * δ * classD h i x) (hθfd x hx)
        (hasFDerivAt_lin (hφfd x hx.1) (hasFDerivAt_classD hh2 x) 1 (-1 * δ)) 1 (-k))
      (fun x hx => by
        have h1 := hθw x hx
        have h2 := mul_le_mul_of_nonneg_left (hle x hx.1) hk.le
        have h3 : 1 * θ x₀ + -k * (1 * φ x₀ + -1 * δ * h x₀) = 0 := by
          rw [hθ0, hx₀eq]
          ring
        change 1 * θ x + -k * (1 * φ x + -1 * δ * h x) ≤
          1 * θ x₀ + -k * (1 * φ x₀ + -1 * δ * h x₀)
        rw [h3]
        nlinarith [hle x hx.1])
      (hp x₀ hfr)
    rw [sum_mul_lin, sum_mul_lin] at key
    have hB1 := hφB x₀ hfr
    have hB2 := mul_lt_mul_of_pos_left (hhB x₀ hfr) (mul_pos hk hδ)
    have e : p0 x₀ * w x₀ = p0 x₀ * (k * (1 * φ x₀ + -1 * δ * h x₀)) := by rw [← hx₀eq]
    rw [hθ0] at hθB
    have hB1' := congrArg (fun t => k * t) hB1
    simp only [mul_zero] at hB1'
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
