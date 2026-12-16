/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.FiniteT
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Oblique

/-!
# The flattening package: chart pairs with transport for every `T`

Flattening layer of the bounded-domain assembly. `IsFlatChartPair p hd Ω W` records, for an
open set `W` near the boundary of a `C^{1,1}` domain `Ω`, a pair of global `C^{1,1}`
antilipschitz charts `Ψ` (flat → curved) and `Φ` (curved → flat) with
`Φ ∘ Ψ = id` on `B_r(y₀)`, `Ψ ∘ Φ = id` on `W`, `Ψ y ∈ Ω ↔ y_0 > 0` on `B_r(y₀)`, and the
transport property for every `u ∈ W^{1,2}_p((T, ∞) × Ω)`, `T ∈ [−∞, ∞)`, with cut-offs supported
over `W` (`IsFlatTransport`). Every boundary point has such a bounded neighbourhood
(`exists_isFlatChartPair`), and `∂Ω` has a finite cover by them (`exists_finite_flatPair_cover`).

With the data of `IsFlatChartPair`, the other flattening results apply directly:
`ae_flat_equation_invCoeff` and `invCoeff_props` (equation, `R(y) = DΨ(y)⁻¹`),
`invCoeff_eq_of_comp` and `comp_eq_id_of_eventually` (`R(y) = DΦ(Ψ y)`),
`oblique_flat_le` and `IsFlatChartPair.oblique` (obliqueness), `IsW01pZero.comp_flat`,
`IsLiftClassG.comp_flat` (boundary data), `isW01pZero_bdryVal` (boundary values) and
`isBoundaryCoeff_ballBlend` (global boundary coefficients).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 and Lemma 7.5.
- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `W` carries a pair of global flattening charts `(Ψ, Φ)` of `Ω` with the transport
property onto `{t > T, y_0 > 0}` for every `T`. -/
def IsFlatChartPair (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (KΨ LΨ : ℝ≥0) (MΨ : ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (KΦ LΦ : ℝ≥0) (MΦ : ℝ)
    (y₀ : Fin d → ℝ) (r : ℝ),
    0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith KΨ DΨ ∧ (∀ y, ‖DΨ y‖ ≤ MΨ) ∧
    AntilipschitzWith LΨ Ψ ∧ (∀ x, HasFDerivAt Φ (DΦ x) x) ∧ LipschitzWith KΦ DΦ ∧
    (∀ x, ‖DΦ x‖ ≤ MΦ) ∧ AntilipschitzWith LΦ Φ ∧
    (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) ∧
    (∀ y ∈ ball y₀ r, Φ (Ψ y) = y) ∧ IsOpen W ∧
    (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
    (∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) ∧
    IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl ⟨0, hd⟩) ⟨0, hd⟩ y₀ r Ψ DΨ W ∧
    ∀ T : ℝ, IsFlatTransport p (parabolicCyl Ω (T : WithBot ℝ))
      (neumannCyl ⟨0, hd⟩ (T : WithBot ℝ)) ⟨0, hd⟩ y₀ r Ψ DΨ W

theorem IsFlatTransport.mono {p : ℝ≥0∞} {Q N : Set (ℝ × (Fin d → ℝ))} {k : Fin d}
    {y₀ : Fin d → ℝ} {r : ℝ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {W W' : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsFlatTransport p Q N k y₀ r Ψ DΨ W) (hW : W' ⊆ W) :
    IsFlatTransport p Q N k y₀ r Ψ DΨ W' :=
  fun hu _ hφ hsupp => h hu hφ (hsupp.trans fun _ hz => hW hz)

/-- **Every boundary point has a bounded open neighbourhood carrying a flattening chart
pair.** -/
theorem exists_isFlatChartPair {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W ∧ x₀ ∈ W ∧ Bornology.IsBounded W ∧
      IsFlatChartPair p hd Ω W := by
  obtain ⟨Ψ, DΨ, KΨ, LΨ, MΨ, Φ, DΦ, KΦ, LΦ, MΦ, y₀, r, W, hr, hΨ, hDΨ, hM, hanti, hΦ, hDΦ,
    hMΦ, hantiΦ, -, hflat, hΦΨ, hWo, hx₀W, hWsub, hΨΦ⟩ := exists_flat_chart_pair hd hΩ hx₀
  have hflat' := flat_parabolicCyl hd hflat
  have hbot : IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl ⟨0, hd⟩) ⟨0, hd⟩ y₀ r Ψ DΨ W := by
    intro u ut ux uxx hu φ hφ hφW
    refine IsW12pSobolev.comp_cut_mul hp1 hp (isOpen_parabolicCyl_bot hΩ.isOpen) hΨ hDΨ hM
      hanti (ρ := r / 2) (by linarith) hflat' hu hφ fun t y _ hyd => ?_
    refine cutoff_derivs_eq_zero fun hmem => ?_
    have h1 := hWsub y (hφW hmem)
    rw [mem_ball] at h1
    linarith
  have hT := isFlatTransport_finiteT hp1 hp hΩ.isOpen.measurableSet hΨ hDΨ hM hanti hflat' hbot
  refine ⟨W ∩ ball x₀ 1, hWo.inter isOpen_ball, ⟨hx₀W, mem_ball_self one_pos⟩,
    isBounded_ball.subset inter_subset_right, Ψ, DΨ, KΨ, LΨ, MΨ, Φ, DΦ, KΦ, LΦ, MΦ, y₀, r, hr,
    hΨ, hDΨ, hM, hanti, hΦ, hDΦ, hMΦ, hantiΦ, hflat, hΦΨ, hWo.inter isOpen_ball,
    fun y hy => hWsub y hy.1, fun x hx => hΨΦ x hx.1, IsFlatTransport.mono hbot inter_subset_left,
    fun T => IsFlatTransport.mono (hT T) inter_subset_left⟩

/-- **Finite cover of `∂Ω` by flattening chart pairs (every `T`).** -/
theorem exists_finite_flatPair_cover {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      (∀ x ∈ s, x ∈ frontier Ω ∧ IsOpen (W x) ∧ Bornology.IsBounded (W x) ∧
        IsFlatChartPair p hd Ω (W x)) ∧ frontier Ω ⊆ ⋃ x ∈ s, W x := by
  classical
  have hW : ∀ x, ∃ W : Set (EuclideanSpace ℝ (Fin d)), x ∈ frontier Ω → IsOpen W ∧ x ∈ W ∧
      Bornology.IsBounded W ∧ IsFlatChartPair p hd Ω W := by
    intro x
    by_cases hx : x ∈ frontier Ω
    · obtain ⟨W, h⟩ := exists_isFlatChartPair hp1 hp hd hΩ hx
      exact ⟨W, fun _ => h⟩
    · exact ⟨∅, fun h => absurd h hx⟩
  choose W hW using hW
  have hcpt : IsCompact (frontier Ω) := isCompact_of_isClosed_isBounded isClosed_frontier
    (hΩ.isBounded.closure.subset frontier_subset_closure)
  obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun x : frontier Ω => W x)
    (fun x => (hW x x.2).1) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, (hW x hx).2.1⟩
  refine ⟨s.image Subtype.val, W, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨y.2, (hW y y.2).1, (hW y y.2).2.2.1, (hW y y.2).2.2.2⟩
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨y, Finset.mem_image_of_mem _ hy, hxy⟩

/-- **Obliqueness on a chart pair.** With the data of `IsFlatChartPair`: if `δ ≤ |β · ν|` on
`∂Ω`, then at every flat boundary point `y` (`y_0 = 0`) over `W`,
`δ ≤ ‖e⁻¹‖ M_Ψ |β̃^0(t, y)|` with `β̃^0 = Σ_k β^k(t, Ψ y) R(y) k 0`, `R(y) = DΨ(y)⁻¹`. -/
theorem IsFlatChartPair.oblique (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {KΨ KΦ : ℝ≥0} {MΨ : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin d → ℝ} {r : ℝ}
    {W : Set (EuclideanSpace ℝ (Fin d))}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hWo : IsOpen W)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {δ : ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal hd Ω x i|)
    (t : ℝ) {y : Fin d → ℝ} (hyW : WithLp.toLp 2 (Ψ y) ∈ W) (hy0 : y ⟨0, hd⟩ = 0) :
    δ ≤ ‖(euc d).symm.toContinuousLinearMap‖ * MΨ *
      |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩| := by
  have hyB : y ∈ ball y₀ r := by
    have h1 := hWsub y hyW
    rw [mem_ball] at h1 ⊢
    have := dist_nonneg (x := y) (y := y₀)
    linarith
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  exact oblique_flat_le hd hΩo hΨ hDΨ.continuous hM hΦ hDΦ.continuous hflat hΦΨ hWo hWsub hΨΦ
    hobl t hyW (mem_frontier_of_flat hd hΩo hΨc hflat hyB hy0)

/-- Non-vacuity: the boundary of the unit ball has a nonempty finite cover by flattening
chart pairs (`p = 2`). -/
theorem exists_finite_flatPair_cover_ball (hd : 0 < d) :
    ∃ (s : Finset (EuclideanSpace ℝ (Fin d))) (W : EuclideanSpace ℝ (Fin d) →
        Set (EuclideanSpace ℝ (Fin d))),
      s.Nonempty ∧
      (∀ x ∈ s, x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧ IsOpen (W x) ∧
        Bornology.IsBounded (W x) ∧ IsFlatChartPair 2 hd (ball 0 1) (W x)) ∧
      frontier (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ⊆ ⋃ x ∈ s, W x := by
  obtain ⟨s, W, hW, hcov⟩ := exists_finite_flatPair_cover (p := 2) (by norm_num) (by norm_num)
    hd (TauCeti.PDE.isC11Domain_ball hd 0 one_pos)
  refine ⟨s, W, ?_, hW, hcov⟩
  obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hcov (single_mem_frontier_ball hd))
  exact ⟨x, hx⟩

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
