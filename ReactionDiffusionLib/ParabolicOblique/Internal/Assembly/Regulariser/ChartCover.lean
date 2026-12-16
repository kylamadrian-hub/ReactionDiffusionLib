/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.InteriorPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.FlatPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PushForwardCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.SymmetricCutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TimeMap
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.SliceCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces

/-!
# Charts for the boundary lattice boxes

Choice of a chart for each boundary lattice box, the localised chart transport, and the flat
set and flat data of a boundary lattice box.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Choice of a chart for each boundary lattice box
* Depth and margin of a boundary box in a flattening chart
* The localised chart transport, one chart at a time
* The regulariser input from the localised chart transport
* Flat data of a boundary lattice piece
* The flat set of a boundary lattice box

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
* J. R. Munkres, *Topology*, 2nd ed.
-/

/-!
## Choice of a chart for each boundary lattice box

Boundary pieces of the lattice regulariser. Let `∂Ω` be compact and covered by finitely many
open sets `W_o`, `o ∈ s` (for instance the chart pairs of `Flatten.exists_finite_flatPair_cover`).
By the Lebesgue number lemma there is one `δ > 0` such that for every lattice scale `r ≤ δ` and
every spatial box `latSpBox r q` that meets both `Ω` and its complement, one chart set `W_o`
contains every point within sup-distance `δ` of the box (`exists_chart_margin`). The box meets
`∂Ω` because it is connected (`exists_mem_frontier_of_preconnected`). Boxes that do not meet
`Ω` carry no data on `Q_T` (`latSpBox_disjoint_or_chart`).

Moreover the closed `r`-neighbourhood of the half-open lattice box `latBox r q` (sup distance on
`ℝ × ℝ^d`) lies in the enlarged box `latEnl r q` (`mem_latEnl_of_dist_le`): a flat support set
whose back-transport stays within sup-distance `r` of `latBox r q` is admissible.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (flattening the boundary).
* J. R. Munkres, *Topology*, 2nd ed., Lemma 27.5 (the Lebesgue number lemma) (item number not
  verified).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric
open scoped NNReal

variable {d : ℕ}

/-- A preconnected set meeting `t` and its complement meets `frontier t`. -/
theorem exists_mem_frontier_of_preconnected {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) (h1 : (s ∩ t).Nonempty) (h2 : (s \ t).Nonempty) :
    (s ∩ frontier t).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hsub : s ⊆ interior t ∪ interior tᶜ := by
    intro x hx
    have hxf : x ∉ frontier t := fun h => (eq_empty_iff_forall_notMem.1 hne) x ⟨hx, h⟩
    by_cases hxt : x ∈ closure t
    · left
      rw [closure_eq_interior_union_frontier] at hxt
      exact hxt.resolve_right hxf
    · right
      rwa [interior_compl, mem_compl_iff]
  obtain ⟨x, hxs, hxt⟩ := h1
  obtain ⟨y, hys, hyt⟩ := h2
  have hx : (s ∩ interior t).Nonempty := by
    refine ⟨x, hxs, ?_⟩
    rcases hsub hxs with h | h
    · exact h
    · exact absurd (interior_subset h) (not_not.2 hxt)
  have hy : (s ∩ interior tᶜ).Nonempty := by
    refine ⟨y, hys, ?_⟩
    rcases hsub hys with h | h
    · exact absurd (interior_subset h) hyt
    · exact h
  obtain ⟨z, -, hz1, hz2⟩ := hs _ _ isOpen_interior isOpen_interior hsub hx hy
  exact (interior_subset hz2) (interior_subset hz1)

/-- Two points of `latSpBox r q` are within sup-distance `3r`. -/
theorem dist_le_of_mem_latSpBox {r : ℝ} (hr : 0 < r) {q : ℤ × (Fin d → ℤ)}
    {x y : Fin d → ℝ} (hx : x ∈ latSpBox r q) (hy : y ∈ latSpBox r q) : dist x y ≤ 3 * r := by
  rw [latSpBox_eq_Icc hr] at hx hy
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  have h1 := hx.1 i
  have h2 := hx.2 i
  have h3 := hy.1 i
  have h4 := hy.2 i
  simp only at h1 h2 h3 h4
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

theorem isPreconnected_image_latSpBox {r : ℝ} (hr : 0 < r) (q : ℤ × (Fin d → ℤ)) :
    IsPreconnected (WithLp.toLp 2 '' latSpBox r q) := by
  rw [latSpBox_eq_Icc hr]
  exact (convex_Icc _ _).isPreconnected.image _
    (PiLp.continuous_toLp 2 fun _ : Fin d => ℝ).continuousOn

/-- **Chart choice with a uniform margin (Lebesgue number).** If `∂Ω` is compact and covered by
the open sets `W_o`, `o ∈ s`, there is `δ > 0` such that for every `r ∈ (0, δ]` and every box
`latSpBox r q` meeting `Ω` and its complement, some `W_o` contains all points within
sup-distance `δ` of the box. -/
theorem exists_chart_margin {Ω : Set (EuclideanSpace ℝ (Fin d))} (hfr : IsCompact (frontier Ω))
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ q : ℤ × (Fin d → ℤ),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) → (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      ∃ o ∈ s, ∀ y : Fin d → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δ) →
        WithLp.toLp 2 y ∈ W o := by
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun o : s => W o) hfr
    (fun o => hWo o o.2) (by
      intro x hx
      obtain ⟨o, ho, hxo⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨o, ho⟩, hxo⟩)
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, LipschitzWith L (WithLp.toLp 2 : (Fin d → ℝ) → _) :=
    ⟨_, PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ⟩
  have hL0 : (0 : ℝ) ≤ L := L.coe_nonneg
  set δ : ℝ := δ₀ / (5 * ((L : ℝ) + 1)) with hδ_def
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun r hr hrδ q ⟨x₁, hx₁, hx₁Ω⟩ ⟨x₂, hx₂, hx₂Ω⟩ => ?_⟩
  obtain ⟨e, ⟨b, hb, rfl⟩, hbf⟩ := exists_mem_frontier_of_preconnected
    (isPreconnected_image_latSpBox hr q) ⟨_, mem_image_of_mem _ hx₁, hx₁Ω⟩
    ⟨_, mem_image_of_mem _ hx₂, hx₂Ω⟩
  obtain ⟨⟨o, ho⟩, hball⟩ := hleb _ hbf
  refine ⟨o, ho, fun y ⟨x, hx, hyx⟩ => hball ?_⟩
  rw [mem_ball]
  have h1 : dist y b ≤ 4 * δ := by
    have := dist_triangle y x b
    have := dist_le_of_mem_latSpBox hr hx hb
    linarith
  have h2 := hL.dist_le_mul y b
  have h3 : (L : ℝ) * dist y b ≤ L * (4 * δ) := mul_le_mul_of_nonneg_left h1 hL0
  have h4 : (L : ℝ) * (4 * δ) < δ₀ := by
    have e : (L : ℝ) * (4 * δ) = δ₀ * (4 * L / (5 * (L + 1))) := by
      rw [hδ_def]; field_simp
    rw [e]
    have : 4 * (L : ℝ) / (5 * (L + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    calc δ₀ * (4 * L / (5 * (L + 1))) < δ₀ * 1 := mul_lt_mul_of_pos_left this hδ₀
      _ = δ₀ := mul_one _
  linarith

/-- **Dichotomy for the boundary indices.** With `δ` from `exists_chart_margin`: a box not
contained in `Ω` either misses `Ω` or has its `δ`-neighbourhood inside one chart set. -/
theorem latSpBox_disjoint_or_chart {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hfr : IsCompact (frontier Ω)) {ι : Type*} (s : Finset ι)
    {W : ι → Set (EuclideanSpace ℝ (Fin d))} (hWo : ∀ o ∈ s, IsOpen (W o))
    (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ → ∀ q : ℤ × (Fin d → ℤ),
      (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
      (∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) ∨
      ∃ o ∈ s, ∀ y : Fin d → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δ) →
        WithLp.toLp 2 y ∈ W o := by
  obtain ⟨δ, hδ, h⟩ := exists_chart_margin hfr s hWo hcov
  refine ⟨δ, hδ, fun r hr hrδ q hq => ?_⟩
  by_cases hin : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω
  · exact Or.inr (h r hr hrδ q hin hq)
  · exact Or.inl fun x hx hxΩ => hin ⟨x, hx, hxΩ⟩

/-- **The `r`-neighbourhood of a lattice box lies in the enlarged box** (sup distance on
`ℝ × ℝ^d`). -/
theorem mem_latEnl_of_dist_le {r : ℝ} (hr : 0 < r) {q : ℤ × (Fin d → ℤ)}
    {w z : ℝ × (Fin d → ℝ)} (hw : w ∈ latBox r q) (hz : dist z w ≤ r) : z ∈ latEnl r q := by
  have hw' : latIdx r w = q := hw
  rw [latIdx, Prod.ext_iff] at hw'
  obtain ⟨h1, h2⟩ := hw'
  have key : ∀ (s s' : ℝ) (k : ℤ), ⌊s / r⌋ = k → |s' - s| ≤ r →
      (k : ℝ) - 1 ≤ s' / r ∧ s' / r ≤ k + 2 := by
    intro s s' k hk hss
    have f1 := Int.floor_le (s / r)
    have f2 := Int.lt_floor_add_one (s / r)
    rw [hk] at f1 f2
    rw [abs_le] at hss
    have e : s' / r = s / r + (s' - s) / r := by field_simp; ring
    have g1 : -1 ≤ (s' - s) / r := by rw [le_div_iff₀ hr]; linarith
    have g2 : (s' - s) / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith
    constructor <;> linarith
  have hz1 : |z.1 - w.1| ≤ r := by
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans hz
  have hz2 : ∀ i, |z.2 i - w.2 i| ≤ r := fun i => by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist z.2 w.2 i).trans ((le_max_right _ _).trans hz)
  obtain ⟨a1, a2⟩ := key w.1 z.1 q.1 h1 hz1
  exact ⟨a1, a2, fun i => key (w.2 i) (z.2 i) (q.2 i) (congrFun h2 i) (hz2 i)⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Depth and margin of a boundary box in a flattening chart

First geometric inputs of `ChartBoxGeom` for a lattice box `latSpBox r q` over a flattening chart
pair `(Ψ, Φ)` on `W` (`Φ ∘ Ψ = id` and `Ψ(y) ∈ Ω ⟺ y_0 > 0` on `B_{r_c}(y₀)`, `Ψ ∘ Φ = id`
on `W`, `Ψ⁻¹(W) ⊆ B_{r_c/4}(y₀)`):

* `flat_mem_iff`: for `x ∈ W`, `x ∈ Ω ⟺ (Φ x)_0 > 0`;
* `abs_flat_zero_le_of_box`: a box meeting `Ω` and `Ωᶜ` inside `W` is shallow,
  `|(Φ x₀)_0| ≤ 3 M_Φ r` for every point `x₀` of the box;
* `mem_ball_of_flat_near`: if the closed `δ_m`-ball around `x` lies in `W`, then every `y` with
  `|y − Φ x| ≤ δ_m / (M_Ψ + 1)` lies in `B_{r_c/4}(y₀)` (the flat image of the box keeps a
  margin inside the chart ball).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric ReactionDiffusionLib.ParabolicOblique.Flatten

variable {n : ℕ} {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
  {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {y₀ : Fin (n + 1) → ℝ} {rc : ℝ}

/-- In the chart set, membership in `Ω` is the sign of the normal flat coordinate. -/
theorem flat_mem_iff (hflat : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) (hrc : 0 < rc)
    {x : Fin (n + 1) → ℝ} (hx : WithLp.toLp 2 x ∈ W) :
    WithLp.toLp 2 x ∈ Ω ↔ 0 < Φ x ⟨0, n.succ_pos⟩ := by
  have hid : Ψ (Φ x) = x := hΨΦ _ hx
  have hb : Φ x ∈ ball y₀ (rc / 4) := hWsub _ (by rw [hid]; exact hx)
  have h := hflat (Φ x) (ball_subset_ball (by linarith) hb)
  rwa [hid] at h

/-- **A box meeting `Ω` and `Ωᶜ` is shallow in the chart.** -/
theorem abs_flat_zero_le_of_box
    (hflat : ∀ y ∈ ball y₀ rc, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) (hrc : 0 < rc)
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΦ : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) {r : ℝ} (hr : 0 < r)
    {q : ℤ × (Fin (n + 1) → ℤ)} {x₀ x₁ x₂ : Fin (n + 1) → ℝ} (h0 : x₀ ∈ latSpBox r q)
    (h1 : x₁ ∈ latSpBox r q) (h1Ω : WithLp.toLp 2 x₁ ∈ Ω) (h1W : WithLp.toLp 2 x₁ ∈ W)
    (h2 : x₂ ∈ latSpBox r q) (h2Ω : WithLp.toLp 2 x₂ ∉ Ω) (h2W : WithLp.toLp 2 x₂ ∈ W) :
    |Φ x₀ ⟨0, n.succ_pos⟩| ≤ MΦ * (3 * r) := by
  have hM0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hcoord : ∀ x ∈ latSpBox r q, |Φ x₀ ⟨0, n.succ_pos⟩ - Φ x ⟨0, n.succ_pos⟩| ≤
      MΦ * (3 * r) := fun x hx => by
    have e1 : |Φ x₀ ⟨0, n.succ_pos⟩ - Φ x ⟨0, n.succ_pos⟩| ≤ ‖Φ x₀ - Φ x‖ := by
      rw [← Real.norm_eq_abs, ← Pi.sub_apply]
      exact norm_le_pi_norm _ _
    have e2 := norm_sub_le_of_fderiv_le hΦ hMΦ x₀ x
    have e3 : ‖x₀ - x‖ ≤ 3 * r := by
      rw [← dist_eq_norm]; exact dist_le_of_mem_latSpBox hr h0 hx
    exact e1.trans (e2.trans (mul_le_mul_of_nonneg_left e3 hM0))
  have hp1 : 0 < Φ x₁ ⟨0, n.succ_pos⟩ := (flat_mem_iff hflat hWsub hΨΦ hrc h1W).1 h1Ω
  have hp2 : Φ x₂ ⟨0, n.succ_pos⟩ ≤ 0 :=
    not_lt.1 fun h => h2Ω ((flat_mem_iff hflat hWsub hΨΦ hrc h2W).2 h)
  have c1 := abs_le.1 (hcoord x₁ h1)
  have c2 := abs_le.1 (hcoord x₂ h2)
  rw [abs_le]
  constructor <;> linarith [c1.1, c1.2, c2.1, c2.2]

/-- **The flat image of a point deep in `W` keeps a margin inside the chart ball.** -/
theorem mem_ball_of_flat_near
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (rc / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΨ : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) {δm : ℝ} (hδm : 0 < δm)
    {x : Fin (n + 1) → ℝ} (hx : ∀ z : Fin (n + 1) → ℝ, dist z x ≤ δm → WithLp.toLp 2 z ∈ W)
    {y : Fin (n + 1) → ℝ} (hy : dist y (Φ x) ≤ δm / (MΨ + 1)) : y ∈ ball y₀ (rc / 4) := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hid : Ψ (Φ x) = x := hΨΦ _ (hx x (by rw [dist_self]; exact hδm.le))
  refine hWsub y (hx (Ψ y) ?_)
  rw [dist_eq_norm, ← hid]
  refine (norm_sub_le_of_fderiv_le hΨ hM y (Φ x)).trans ?_
  rw [← dist_eq_norm]
  calc MΨ * dist y (Φ x) ≤ MΨ * (δm / (MΨ + 1)) := mul_le_mul_of_nonneg_left hy hM0
    _ ≤ δm := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The localised chart transport, one chart at a time

`BoundaryChartTransportLoc` asks for flat data and a back-transport for every boundary lattice
box `latSpBox r q` (a box with a point outside `Ω`), with constants uniform in the box. This section
reduces it to one chart at a time.

* `LocChartBody` is the statement for one box (the body of `BoundaryChartTransportLoc`), and
  `boundaryChartTransportLoc_iff` unfolds the interface into it.
* `LocChartBody.mono`: the body is monotone in the constants `C_J, K_a, K, Λ, C_t`.
* `locChartBody_of_disjoint`: a box with no point of `Ω` carries the trivial piece `u = 0`
  (then `φ_q h = 0` on `Q_T`).
* `ChartTransportOn … W`: the body for the boxes meeting `Ω` and its complement whose
  `δ`-neighbourhood lies in the open set `W` (constants allowed to depend on `δ` and `W`).
* **`boundaryChartTransportLoc_of_charts`**: if `∂Ω` is compact and covered by finitely many open
  `W_o` with `ChartTransportOn … W_o`, then `BoundaryChartTransportLoc` holds (Lebesgue number
  `exists_chart_margin`, maxima of the finitely many constants).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (flattening the boundary;
  elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The body of `BoundaryChartTransportLoc` for one box `q`, one `T`, `λ` and datum `h`. -/
def LocChartBody (p : ℝ≥0∞) (κ : ℝ) (k : Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (CJ : ℝ≥0) (ε r Ka K Λ Ct : ℝ) (T : WithBot ℝ) (lam : ℝ) (q : ℤ × (Fin d → ℤ))
    (h : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∃ (T' : WithBot ℝ) (aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (bF : Fin d → ℝ × (Fin d → ℝ) → ℝ) (cF : ℝ × (Fin d → ℝ) → ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (ζ : ℝ × (Fin d → ℝ) → ℝ) (R : ℝ)
    (φ χ : ℝ × (Fin d → ℝ) → ℝ) (S : Set (ℝ × (Fin d → ℝ))) (h' : ℝ × (Fin d → ℝ) → ℂ),
    IsCh4Coeff κ (fun _ => A) ∧ IsC2Bdd ζ ∧ Ch04d.IsLoc R ζ ∧ Ch04d.IsLoc R (dT ζ) ∧
    (∀ i, Ch04d.IsLoc R (dX ζ i)) ∧ (∀ i j, Ch04d.IsLoc R (dXX ζ i j)) ∧
    (∀ t (x : Fin d → ℝ), x k = 0 → dX ζ k (t, x) = 0) ∧ (∀ z, |ζ z| ≤ 1) ∧
    (∀ z, |dT ζ z| ≤ Λ) ∧ (∀ i z, |dX ζ i z| ≤ Λ) ∧ (∀ i j z, |dXX ζ i j z| ≤ Λ) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |ζ z * (aF z i j - A i j)| ≤ ε) ∧
    (∀ i j, AEStronglyMeasurable (fun z => aF z i j) (volume.restrict (neumannCyl k T'))) ∧
    (∀ i, AEStronglyMeasurable (bF i) (volume.restrict (neumannCyl k T'))) ∧
    AEStronglyMeasurable cF (volume.restrict (neumannCyl k T')) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j, |aF z i j| ≤ Ka) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i, |bF i z| ≤ K) ∧
    (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), |cF z| ≤ K) ∧
    AEStronglyMeasurable φ (volume.restrict (neumannCyl k T')) ∧
    (∀ z, ζ z * φ z = φ z) ∧ (∀ z, |φ z| ≤ 1) ∧ (∀ z, |φ z| ≤ |χ z|) ∧
    (∀ z ∉ S, ζ z = 0 ∧ dT ζ z = 0 ∧ (∀ i, dX ζ i z = 0) ∧ ∀ i j, dXX ζ i j z = 0) ∧
    MemLp h' p (volume.restrict (neumannCyl k T')) ∧
    eLpNorm (fun z => χ z • h' z) p (volume.restrict (neumannCyl k T')) ≤
      (CJ : ℝ≥0∞) * eLpNorm (fun z => latInd r q z • h z) p
        (volume.restrict (parabolicCyl Ω T)) ∧
    ∀ U Ut Ux Uxx, IsW12pSobolev p (neumannCyl k T') U Ut Ux Uxx →
      IsW01pZero p (neumannCyl k T') (Ux k) →
      (∀ z ∉ S, U z = 0 ∧ Ut z = 0 ∧ (∀ i, Ux i z = 0) ∧ ∀ i j, Uxx i j z = 0) →
      MemLp (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z) p
        (volume.restrict (neumannCyl k T')) →
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T')), z ∉ S →
        obliqueOpL aF bF cF lam U Ut Ux Uxx z - (φ z : ℂ) * h' z = 0) →
      ∃ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx ∧
        IsW01pZero p (parabolicCyl Ω T) (obliqueOpB β γ u ux) ∧
        MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
          (volume.restrict (parabolicCyl Ω T)) ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), z ∉ latEnl r q →
          obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z = 0) ∧
        eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (latInd r q z : ℂ) * h z) p
            (volume.restrict (parabolicCyl Ω T)) ≤
          (CJ : ℝ≥0∞) * eLpNorm (fun z => obliqueOpL aF bF cF lam U Ut Ux Uxx z -
              (φ z : ℂ) * h' z) p (volume.restrict (neumannCyl k T')) +
            ENNReal.ofReal (Ct * (Real.sqrt lam)⁻¹) *
              wNormH p (neumannCyl k T') lam U Ut Ux Uxx

/-- `BoundaryChartTransportLoc` in terms of the one-box body `LocChartBody`. -/
theorem boundaryChartTransportLoc_iff {p : ℝ≥0∞} {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} :
    BoundaryChartTransportLoc p κ k Ω a b c β γ ↔
      ∃ CJ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ Ka K Λ Ct : ℝ, 0 ≤ Ka ∧ 0 ≤ K ∧ 0 ≤ Λ ∧ 0 ≤ Ct ∧
        ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
          (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
          ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
            LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h :=
  Iff.rfl

/-- **Monotonicity of the one-box body in the constants.** -/
theorem LocChartBody.mono {p : ℝ≥0∞} {κ : ℝ} {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {CJ CJ' : ℝ≥0} {ε r Ka K Λ Ct Ka' K' Λ' Ct' : ℝ} {T : WithBot ℝ} {lam : ℝ}
    {q : ℤ × (Fin d → ℤ)} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h) (hCJ : CJ ≤ CJ')
    (hKa : Ka ≤ Ka') (hK : K ≤ K') (hΛ : Λ ≤ Λ') (hCt : Ct ≤ Ct') :
    LocChartBody p κ k Ω a b c β γ CJ' ε r Ka' K' Λ' Ct' T lam q h := by
  obtain ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11,
    x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, hχ, hb⟩ := H
  have hCJ' : (CJ : ℝ≥0∞) ≤ CJ' := ENNReal.coe_le_coe.2 hCJ
  refine ⟨T', aF, bF, cF, A, ζ, R, φ, χ, S, h', x1, x2, x3, x4, x5, x6, x7, x8,
    fun z => (x9 z).trans hΛ, fun i z => (x10 i z).trans hΛ,
    fun i j z => (x11 i j z).trans hΛ, x12, x13, x14, x15,
    x16.mono fun z hz i j => (hz i j).trans hKa, x17.mono fun z hz i => (hz i).trans hK,
    x18.mono fun z hz => hz.trans hK, x19, x20, x21, x22, x23, x24,
    hχ.trans (mul_le_mul_left hCJ' _), fun U Ut Ux Uxx hU hBU hS hE hE0 => ?_⟩
  obtain ⟨u, ut, ux, uxx, y1, y2, y3, y4, hle⟩ := hb U Ut Ux Uxx hU hBU hS hE hE0
  refine ⟨u, ut, ux, uxx, y1, y2, y3, y4, hle.trans (add_le_add (mul_le_mul_left hCJ' _)
    (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCt
      (inv_nonneg.2 (Real.sqrt_nonneg _)))) _))⟩

/-- The identity matrix is in Krylov's class `IsCh4Coeff κ` for `0 < κ ≤ 1`. -/
theorem isCh4Coeff_one_of_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) :
    IsCh4Coeff κ (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun i j => aemeasurable_const, fun t i j => ?_, fun t ξ => ?_⟩
  · simp [Matrix.one_apply, eq_comm]
  · have h : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j = ∑ i, ξ i ^ 2 := by
      simp [Matrix.one_apply, sq]
    have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hi : 1 ≤ κ⁻¹ := one_le_inv_iff₀.2 ⟨hκ, hκ1⟩
    rw [h]
    constructor <;> nlinarith

theorem dT_zero_fun : dT (fun _ : ℝ × (Fin d → ℝ) => (0 : ℝ)) = fun _ => 0 := by
  funext z
  simp [dT]

theorem dX_zero_fun (i : Fin d) : dX (fun _ : ℝ × (Fin d → ℝ) => (0 : ℝ)) i = fun _ => 0 := by
  funext z
  simp [dX]

theorem dXX_zero_fun (i j : Fin d) :
    dXX (fun _ : ℝ × (Fin d → ℝ) => (0 : ℝ)) i j = fun _ => 0 := by
  funext z
  simp [dXX, dX_zero_fun]

theorem isLoc_zero_fun (R : ℝ) : Ch04d.IsLoc R (fun _ : ℝ × (Fin d → ℝ) => (0 : ℝ)) :=
  ⟨continuous_const, ⟨0, fun _ => by simp⟩, fun _ _ => rfl⟩

/-- A point of a lattice box has its space part in the enlarged spatial box. -/
theorem snd_mem_latSpBox {r : ℝ} {q : ℤ × (Fin d → ℤ)} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ latBox r q) : z.2 ∈ latSpBox r q := by
  have hz' : latIdx r z = q := hz
  rw [latIdx, Prod.ext_iff] at hz'
  intro i
  have h2 : ⌊z.2 i / r⌋ = q.2 i := congrFun hz'.2 i
  have f1 := Int.floor_le (z.2 i / r)
  have f2 := Int.lt_floor_add_one (z.2 i / r)
  rw [h2] at f1 f2
  constructor <;> linarith

/-- **The trivial piece of a box outside `Ω`.** If no point of `latSpBox r q` lies in `Ω`, the
one-box body holds with `u = 0` (and trivial flat data), for any constants with `K_a ≥ 1`. -/
theorem locChartBody_of_disjoint {p : ℝ≥0∞} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (k : Fin d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (CJ : ℝ≥0) {ε r Ka K Λ Ct : ℝ} (hε : 0 ≤ ε) (hKa : 1 ≤ Ka) (hK : 0 ≤ K)
    (hΛ : 0 ≤ Λ) (T : WithBot ℝ) (lam : ℝ) {q : ℤ × (Fin d → ℤ)}
    (hout : ∀ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) (h : ℝ × (Fin d → ℝ) → ℂ) :
    LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h := by
  set Z : ℝ × (Fin d → ℝ) → ℝ := fun _ => 0
  have hQ : MeasurableSet (parabolicCyl Ω T) := (isOpen_parabolicCyl hΩ T).measurableSet
  have hz0 : ∀ z ∈ parabolicCyl Ω T, (latInd r q z : ℂ) * h z = 0 := by
    intro z hz
    have hnot : z ∉ latBox r q := fun hzb => hout _ (snd_mem_latSpBox hzb) hz.2
    simp [latInd, indicator_of_notMem hnot]
  have hE0 : ∀ z ∈ parabolicCyl Ω T,
      obliqueOpL a b c lam 0 0 (fun _ => 0) (fun _ _ => 0) z - (latInd r q z : ℂ) * h z = 0 :=
    fun z hz => by rw [hz0 z hz]; simp [obliqueOpL]
  have hae : (fun z => obliqueOpL a b c lam 0 0 (fun _ => 0) (fun _ _ => 0) z -
      (latInd r q z : ℂ) * h z) =ᵐ[volume.restrict (parabolicCyl Ω T)] 0 :=
    (ae_restrict_iff' hQ).2 (Eventually.of_forall fun z hz => hE0 z hz)
  have hC2 : IsC2Bdd Z := by
    refine ⟨contDiff_const, ⟨0, fun _ => by simp [Z]⟩, ⟨0, fun z => ?_⟩, fun i => ⟨0, fun z => ?_⟩,
      fun i j => ⟨0, fun z => ?_⟩⟩
    · simp [Z, dT_zero_fun]
    · simp [Z, dX_zero_fun]
    · simp [Z, dXX_zero_fun]
  refine ⟨⊥, fun _ => 1, fun _ => Z, Z, 1, Z, 0, Z, Z, ∅, 0, isCh4Coeff_one_of_le hκ hκ1, hC2,
    isLoc_zero_fun 0, by simpa [Z, dT_zero_fun] using isLoc_zero_fun (d := d) 0,
    fun i => by simpa [Z, dX_zero_fun] using isLoc_zero_fun (d := d) 0,
    fun i j => by simpa [Z, dXX_zero_fun] using isLoc_zero_fun (d := d) 0,
    fun t x _ => by simp [Z, dX_zero_fun], fun z => by simp [Z],
    fun z => by simp [Z, dT_zero_fun, hΛ], fun i z => by simp [Z, dX_zero_fun, hΛ],
    fun i j z => by simp [Z, dXX_zero_fun, hΛ], Eventually.of_forall fun z i j => by simp [Z, hε],
    fun i j => aestronglyMeasurable_const, fun i => aestronglyMeasurable_const,
    aestronglyMeasurable_const, Eventually.of_forall fun z i j => ?_,
    Eventually.of_forall fun z i => by simp [Z, hK], Eventually.of_forall fun z => by simp [Z, hK],
    aestronglyMeasurable_const, fun z => by simp [Z], fun z => by simp [Z],
    fun z => by simp [Z], fun z _ => by simp [Z, dT_zero_fun, dX_zero_fun, dXX_zero_fun],
    MemLp.zero, by simp [Z],
    fun U Ut Ux Uxx _ _ _ _ _ => ?_⟩
  · change |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ Ka
    rw [Matrix.one_apply]
    split_ifs <;> simp <;> linarith
  refine ⟨0, 0, fun _ => 0, fun _ _ => 0, IsW12pSobolev.zero p _, ?_, ?_, ?_, ?_⟩
  · have e : obliqueOpB β γ (0 : ℝ × (Fin d → ℝ) → ℂ) (fun _ => 0) = 0 := by
      funext z
      simp [obliqueOpB]
    rw [e]
    exact isW01pZero_zero p _
  · exact (memLp_congr_ae hae).2 MemLp.zero
  · filter_upwards [hae] with z hz _
    exact hz
  · rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    exact zero_le

/-- **The chart transport on one open set `W`** (explicit interface for a single chart): for
every margin `δ > 0` there is `C_J` such that, for every `ε > 0` and fine lattice `r ≤ r₀(ε)`,
the one-box body holds for the boxes meeting `Ω` and its complement whose closed
`δ`-neighbourhood (sup distance) lies in `W`. -/
def ChartTransportOn (p : ℝ≥0∞) (κ : ℝ) (k : Fin d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ CJ : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ Ka K Λ Ct : ℝ, 0 ≤ Ka ∧ 0 ≤ K ∧ 0 ≤ Λ ∧ 0 ≤ Ct ∧
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ q : ℤ × (Fin d → ℤ),
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω) →
        (∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∉ Ω) →
        (∀ y : Fin d → ℝ, (∃ x ∈ latSpBox r q, dist y x ≤ δ) → WithLp.toLp 2 y ∈ W) →
        ∀ h : ℝ × (Fin d → ℝ) → ℂ, MemLp h p (volume.restrict (parabolicCyl Ω T)) →
          LocChartBody p κ k Ω a b c β γ CJ ε r Ka K Λ Ct T lam q h

/-- A positive lower bound of finitely many positive reals. -/
theorem exists_pos_le_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ o ∈ s, 0 < f o) :
    ∃ m : ℝ, 0 < m ∧ ∀ o ∈ s, m ≤ f o := by
  obtain ⟨M, hM, hle⟩ := exists_bound_finset s fun o => (f o)⁻¹
  refine ⟨M⁻¹, inv_pos.2 hM, fun o ho => ?_⟩
  have := hle o ho
  exact (inv_le_comm₀ (hf o ho) hM).1 this

/-- **`BoundaryChartTransportLoc` from finitely many charts.** If `∂Ω` is compact and covered by
the open sets `W_o`, `o ∈ s`, each carrying `ChartTransportOn`, then the localised chart
transport holds. -/
theorem boundaryChartTransportLoc_of_charts {p : ℝ≥0∞} {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (k : Fin d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hfr : IsCompact (frontier Ω))
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o)
    (hch : ∀ o ∈ s, ChartTransportOn p κ k Ω a b c β γ (W o)) :
    BoundaryChartTransportLoc p κ k Ω a b c β γ := by
  classical
  rw [boundaryChartTransportLoc_iff]
  obtain ⟨δ, hδ, hmargin⟩ := exists_chart_margin hfr s hWo hcov
  choose! CJo hCJo using fun o (ho : o ∈ s) => hch o ho δ hδ
  refine ⟨s.sup CJo, fun ε hε => ?_⟩
  choose! r₀o hr₀o hro using fun o (ho : o ∈ s) => hCJo o ho ε hε
  obtain ⟨m, hm, hmle⟩ := exists_pos_le_finset s r₀o hr₀o
  refine ⟨min δ m, lt_min hδ hm, fun r hr hrr => ?_⟩
  have hrδ : r ≤ δ := hrr.trans (min_le_left _ _)
  have hro' : ∀ o ∈ s, r ≤ r₀o o := fun o ho => (hrr.trans (min_le_right _ _)).trans (hmle o ho)
  choose! Kao Ko Λo Cto h1 h2 h3 h4 hbody using fun o (ho : o ∈ s) => hro o ho r hr (hro' o ho)
  obtain ⟨Ka, hKa, hKale⟩ := exists_bound_finset s Kao
  obtain ⟨K, hK, hKle⟩ := exists_bound_finset s Ko
  obtain ⟨Λ, hΛ, hΛle⟩ := exists_bound_finset s Λo
  obtain ⟨Ct, hCt, hCtle⟩ := exists_bound_finset s Cto
  refine ⟨max Ka 1, K, Λ, Ct, by positivity, hK.le, hΛ.le, hCt.le,
    fun T lam hlam q hq h hh => ?_⟩
  by_cases hin : ∃ x ∈ latSpBox r q, WithLp.toLp 2 x ∈ Ω
  · obtain ⟨o, ho, hW⟩ := hmargin r hr hrδ q hin hq
    exact (hbody o ho T lam hlam q hin hq hW h hh).mono (Finset.le_sup ho)
      ((hKale o ho).trans (le_max_left _ _)) (hKle o ho) (hΛle o ho) (hCtle o ho)
  · push Not at hin
    exact locChartBody_of_disjoint hκ hκ1 k hΩ a b c β γ _ hε.le (le_max_right _ _) hK.le
      hΛ.le T lam hin h

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The regulariser input from the localised chart transport

The provider input `hreg` of `parabolic_obliqueRobin_W12p_of_inputs`,
`∃ λ_E, ∀ T λ, λ_E ≤ λ → ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ λ`, from the
hypotheses of `exists_obliqueRegulariser_of_boundary` and the chart transport near `∂Ω`:

* `exists_obliqueRegulariser_of_chartTransportLoc`: from `BoundaryChartTransportLoc`
  (via `hasBoundaryLatticePieces_of_chartTransportLoc`);
* `exists_obliqueRegulariser_of_charts`: from finitely many open sets `W_o` covering the
  compact boundary, each carrying `ChartTransportOn` (via `boundaryChartTransportLoc_of_charts`).

The space dimension is `d = n + 1`. The ellipticity constant `κ′` of the flat model may differ
from the constant `κ` of the coefficients `a`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (existence from the a-priori
  estimate and an approximate solver; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

/-- **The regulariser from the localised chart transport.** -/
theorem exists_obliqueRegulariser_of_chartTransportLoc {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {κ' : ℝ} (hκ' : 0 < κ' ∧ κ' < 1) (k : Fin (n + 1))
    (H : BoundaryChartTransportLoc p κ' k Ω a b c β γ) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam :=
  exists_obliqueRegulariser_of_boundary (Nat.succ_pos n) hp hp' hΩ hκ hK hθ a b c β γ ha_symm
    ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd
    (hasBoundaryLatticePieces_of_chartTransportLoc hκ' hp hp' k H)

/-- **The regulariser from finitely many charts.** If the compact boundary `∂Ω` is covered by
finitely many open sets `W_o` each carrying `ChartTransportOn`, the provider input `hreg`
holds. -/
theorem exists_obliqueRegulariser_of_charts {n : ℕ} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    (hfr : IsCompact (frontier Ω)) {κ K θ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 0 < θ)
    (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (c : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    {κ' : ℝ} (hκ' : 0 < κ' ∧ κ' < 1) (k : Fin (n + 1))
    {ι : Type*} (s : Finset ι) {W : ι → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : ∀ o ∈ s, IsOpen (W o)) (hcov : frontier Ω ⊆ ⋃ o ∈ s, W o)
    (hch : ∀ o ∈ s, ChartTransportOn p κ' k Ω a b c β γ (W o)) :
    ∃ lamE : ℝ, ∀ T : WithBot ℝ, ∀ lam : ℝ, lamE ≤ lam →
      ObliqueRegulariser p (parabolicCyl Ω T) a b c β γ lam :=
  exists_obliqueRegulariser_of_chartTransportLoc hp hp' hΩ hκ hK hθ a b c β γ ha_symm ha_ell
    ha_uc hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hκ' k
    (boundaryChartTransportLoc_of_charts hκ'.1 hκ'.2.le k hΩ hfr s hWo hcov hch)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Flat data of a boundary lattice piece

Three ingredients of the one-box body `LocChartBody` that do not depend on the coefficients:

* `flatCut_package`: for a bounded set `E` of the flat space-time and `δ > 0`, the flat cut-off
  `ζ̃ = flatCut k E δ`, the weight `φ̃ = χ̃ = 1_E` and the support set `S̃ = N_{2δ}(E ∪ ρ_k E)`
  satisfy all the cut-off and weight conjuncts of the body, with `R = ρ₀ + 2δ` and
  `Λ = flatLam d δ`.
* `ae_osc_flatCut`: the oscillation conjunct `|ζ̃(ã − A)| ≤ ε` a.e. on `{t > T′, y_k > 0}`
  follows from `|ã − A| ≤ ε` on the `2δ`-neighbourhood of `E` inside `{y_k > 0}`, when
  `E ⊆ {y_k ≥ 0}`.
* `eLpNorm_flatDatum_le` (the data transport): for the flat datum
  `h̃ = (1_Q g) ∘ Ψ ∘ Φ̃` (a time-dependent `C^{1,1}` family `Φ̃` with antilipschitz constant
  `L₁`, then a spatial map `Ψ` with antilipschitz constant `L₂`) and any weight `|χ̃| ≤ 1`,
  `‖χ̃h̃‖_{L_p(N)} ≤ L₁^{d/p} L₂^{d/p} ‖g‖_{L_p(Q)}` for every set `N` (`χ̃` measurable). No
  Jacobian enters: the bound only uses that the maps do not shrink distances by more than the
  factors `L₁`, `L₂`.

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §7.2 (mollifiers) and (7.31) (change of variables).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The flat cut-off package.** All cut-off and weight conjuncts of `LocChartBody` for
`ζ̃ = flatCut k E δ`, `φ̃ = χ̃ = 1_E`, `S̃ = symThick k E (2δ)`, `R = ρ₀ + 2δ`,
`Λ = flatLam d δ`. -/
theorem flatCut_package (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} (hEm : MeasurableSet E)
    {ρ₀ δ : ℝ} (hδ : 0 < δ) (hE : ∀ e ∈ E, ‖e‖ ≤ ρ₀) (μ : Measure (ℝ × (Fin d → ℝ))) :
    IsC2Bdd (flatCut k E δ) ∧ Ch04d.IsLoc (ρ₀ + 2 * δ) (flatCut k E δ) ∧
      Ch04d.IsLoc (ρ₀ + 2 * δ) (dT (flatCut k E δ)) ∧
      (∀ i, Ch04d.IsLoc (ρ₀ + 2 * δ) (dX (flatCut k E δ) i)) ∧
      (∀ i j, Ch04d.IsLoc (ρ₀ + 2 * δ) (dXX (flatCut k E δ) i j)) ∧
      (∀ t (x : Fin d → ℝ), x k = 0 → dX (flatCut k E δ) k (t, x) = 0) ∧
      (∀ z, |flatCut k E δ z| ≤ 1) ∧ (∀ z, |dT (flatCut k E δ) z| ≤ flatLam d δ) ∧
      (∀ i z, |dX (flatCut k E δ) i z| ≤ flatLam d δ) ∧
      (∀ i j z, |dXX (flatCut k E δ) i j z| ≤ flatLam d δ) ∧
      AEStronglyMeasurable (E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ)) μ ∧
      (∀ z, flatCut k E δ z * E.indicator 1 z = E.indicator 1 z) ∧
      (∀ z, |E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z| ≤ 1) ∧
      (∀ z, |E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z| ≤
        |E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z|) ∧
      (∀ z ∉ symThick k E (2 * δ), flatCut k E δ z = 0 ∧ dT (flatCut k E δ) z = 0 ∧
        (∀ i, dX (flatCut k E δ) i z = 0) ∧ ∀ i j, dXX (flatCut k E δ) i j z = 0) := by
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_flatCut k hδ hE
  refine ⟨isC2Bdd_flatCut k E hδ, l0, l1, l2, l3, fun t x hx => dX_flatCut_eq_zero k E δ t hx,
    abs_flatCut_le_one k E δ, abs_dT_flatCut_le k E hδ, abs_dX_flatCut_le k E hδ,
    abs_dXX_flatCut_le k E hδ,
    (measurable_one.indicator hEm).aestronglyMeasurable, flatCut_mul_eq k hδ fun z hz => ?_,
    fun z => ?_, fun z => le_rfl, fun z hz => flatCut_derivs_eq_zero k hδ hz⟩
  · by_contra hzE
    exact hz (indicator_of_notMem hzE _)
  · by_cases hz : z ∈ E <;> simp [hz]

/-- **The oscillation conjunct from the oscillation near `E`.** If `E ⊆ {y_k ≥ 0}` and
`|ã − A| ≤ ε` at the points of the `2δ`-neighbourhood of `E` with `y_k > 0`, then
`|ζ̃(ã − A)| ≤ ε` on `{t > T′, y_k > 0}`. -/
theorem ae_osc_flatCut (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} (hE0 : ∀ e ∈ E, 0 ≤ e.2 k)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (T' : WithBot ℝ)
    {aF : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hosc : ∀ z ∈ thickening (2 * δ) E, 0 < z.2 k → ∀ i j, |aF z i j - A i j| ≤ ε) :
    ∀ᵐ z ∂(volume.restrict (neumannCyl k T')), ∀ i j,
      |flatCut k E δ z * (aF z i j - A i j)| ≤ ε := by
  refine ae_restrict_of_forall_mem (measurableSet_neumannCyl k T') fun z hz i j => ?_
  have hzk : 0 < z.2 k := hz.2
  refine abs_mul_sub_le_of_ne_zero hε (abs_flatCut_le_one k E δ z) fun hne => ?_
  have hS : z ∈ symThick k E (2 * δ) := by
    by_contra hS
    exact hne (flatCut_derivs_eq_zero k hδ hS).1
  exact hosc z (mem_thickening_of_symThick hE0 hzk.le hS) hzk i j

/-- **The data transport.** For `h̃ = (1_Q g) ∘ Ψ ∘ Φ̃` and `|χ̃| ≤ 1`,
`‖χ̃h̃‖_{L_p(N)} ≤ L₁^{d/p} L₂^{d/p} ‖g‖_{L_p(Q)}`. -/
theorem eLpNorm_flatDatum_le {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {K L₁ : ℝ≥0} {M H : ℝ} (hfam : IsC11Family Φ DΦ Φt K L₁ M H)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L₂ : ℝ≥0} (hΨm : Measurable Ψ)
    (hΨ : AntilipschitzWith L₂ Ψ) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Q)) {χ : ℝ × (Fin d → ℝ) → ℝ}
    (hχ : ∀ z, |χ z| ≤ 1) {N : Set (ℝ × (Fin d → ℝ))}
    (hχm : AEStronglyMeasurable χ (volume.restrict N)) :
    eLpNorm (fun z => χ z • Q.indicator g (spaceMap Ψ (timeMap Φ z))) p (volume.restrict N) ≤
      ((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm g p (volume.restrict Q)) := by
  set G := Q.indicator g with hGdef
  have hG : AEStronglyMeasurable G (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (aestronglyMeasurable_indicator_iff hQ).2 hg
  have hF : AEStronglyMeasurable (fun w => G (spaceMap Ψ w)) (volume.restrict univ) := by
    have := AEStronglyMeasurable.comp_spaceMap hΨm hΨ MeasurableSet.univ hG
    rwa [preimage_univ] at this
  have hH : AEStronglyMeasurable (fun z => G (spaceMap Ψ (timeMap Φ z))) volume := by
    have := hfam.aestronglyMeasurable_comp MeasurableSet.univ hF
    rwa [preimage_univ, Measure.restrict_univ] at this
  have h1 : eLpNorm (fun z => χ z • G (spaceMap Ψ (timeMap Φ z))) p (volume.restrict N) ≤
      eLpNorm (fun z => G (spaceMap Ψ (timeMap Φ z))) p (volume.restrict N) := by
    refine eLpNorm_mono (hχm.smul (hH.mono_measure Measure.restrict_le_self)) fun z => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ z)
  have h2 : eLpNorm (fun z => G (spaceMap Ψ (timeMap Φ z))) p (volume.restrict N) ≤
      eLpNorm (fun z => G (spaceMap Ψ (timeMap Φ z))) p
        (volume.restrict (timeMap Φ ⁻¹' univ)) := by
    rw [preimage_univ, Measure.restrict_univ]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h3 := hfam.eLpNorm_comp_le MeasurableSet.univ hp hF
  have h4 := eLpNorm_comp_spaceMap_le hΨm hΨ MeasurableSet.univ hp hG
  rw [preimage_univ] at h4
  have h5 : eLpNorm G p (volume.restrict univ) = eLpNorm g p (volume.restrict Q) := by
    rw [Measure.restrict_univ, hGdef, eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet]
  calc _ ≤ _ := h1.trans (h2.trans h3)
    _ ≤ _ := by
      gcongr
      exact h4.trans (le_of_eq (by rw [h5]))

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat set of a boundary lattice box

For a back map `B` from flat space-time to original space-time (in the application
`B = spaceMap Ψ ∘ timeMap Φ̃`: first the inverse straightening, then the flattening chart), the
flat set of the lattice box `latBox r q` is the preimage `E = N ∩ B⁻¹(latBox r q)`, with `N` the
flat cylinder. This section collects what the one-box body needs of `E`.

* `flatBoxSet`, `measurableSet_flatBoxSet`: `E` is measurable when `B` is.
* `norm_le_of_mem_latBox`, `norm_le_of_mem_flatBoxSet`: `E` is bounded when `B` is
  antilipschitz (the radius `ρ₀` of `flatCut_package`).
* `dist_spaceMap_timeMap_le`: the back map `(t, y) ↦ (t, Ψ(Φ̃(t, y)))` is Lipschitz on space-time,
  with constant `max 1 (K_Ψ (M + H))`.
* `mem_latEnl_of_mem_thickening`, `mem_latEnl_of_mem_symThick`: if `2δ′ L_B ≤ r`, the back map
  sends the `2δ′`-neighbourhood of `E` (and the points of `y_k ≥ 0` of the support set
  `symThick k E (2δ′)` of the flat cut-off) into the enlarged box `latEnl r q`; the spatial
  parts stay within distance `r` of `latSpBox r q` (`exists_near_latSpBox_of_mem_thickening`),
  hence inside a chart whose margin is at least `r`.
* `not_mem_symThick_of_not_mem_latEnl`: the contrapositive used for the support of the error:
  a flat point `y` with `y_k ≥ 0` and `B y ∉ latEnl r q` is not in the support set.
* `deltaFlat`: the choice `δ′(r) = r / (2 L_B)`.
* `eLpNorm_flatDatum_gauge_le`: the data transport `eLpNorm_flatDatum_le` with a bounded gauge
  factor `|f| ≤ B` (the gauge datum `h̃ = g⁻¹ (latInd h) ∘ Ψ ∘ Φ̃`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity) and §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The flat set of the lattice box `latBox r q`: the points of `N` sent into the box by `B`. -/
def flatBoxSet (B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) (N : Set (ℝ × (Fin d → ℝ))) (r : ℝ)
    (q : ℤ × (Fin d → ℤ)) : Set (ℝ × (Fin d → ℝ)) :=
  N ∩ B ⁻¹' latBox r q

theorem measurableSet_flatBoxSet {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hB : Measurable B)
    {N : Set (ℝ × (Fin d → ℝ))} (hN : MeasurableSet N) (r : ℝ) (q : ℤ × (Fin d → ℤ)) :
    MeasurableSet (flatBoxSet B N r q) :=
  hN.inter (hB (measurableSet_latBox r q))

/-- The radius of the lattice box `q` in units of `r`. -/
def latBoxRad (q : ℤ × (Fin d → ℤ)) : ℝ :=
  |(q.1 : ℝ)| + ∑ i, |(q.2 i : ℝ)| + 1

theorem one_le_latBoxRad (q : ℤ × (Fin d → ℤ)) : 1 ≤ latBoxRad q := by
  unfold latBoxRad
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg ((q.2 i : ℤ) : ℝ)
  have := abs_nonneg ((q.1 : ℤ) : ℝ)
  linarith

theorem abs_le_of_floor_eq {r s : ℝ} (hr : 0 < r) {k : ℤ} (hk : ⌊s / r⌋ = k) :
    |s| ≤ r * (|(k : ℝ)| + 1) := by
  have f1 := Int.floor_le (s / r)
  have f2 := Int.lt_floor_add_one (s / r)
  rw [hk] at f1 f2
  have e : s = r * (s / r) := by field_simp
  have hk1 := neg_abs_le (k : ℝ)
  have hk2 := le_abs_self (k : ℝ)
  rw [abs_le]
  constructor <;> nlinarith

/-- A point of `latBox r q` has norm at most `r · latBoxRad q`. -/
theorem norm_le_of_mem_latBox {r : ℝ} (hr : 0 < r) {q : ℤ × (Fin d → ℤ)}
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ latBox r q) : ‖z‖ ≤ r * latBoxRad q := by
  have hz' : latIdx r z = q := hz
  rw [latIdx, Prod.ext_iff] at hz'
  obtain ⟨h1, h2⟩ := hz'
  have hs : 0 ≤ ∑ i, |(q.2 i : ℝ)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    refine (abs_le_of_floor_eq hr h1).trans ?_
    unfold latBoxRad
    gcongr
    linarith
  · have hq0 := abs_nonneg ((q.1 : ℤ) : ℝ)
    refine (pi_norm_le_iff_of_nonneg (by unfold latBoxRad; positivity)).2 fun i => ?_
    rw [Real.norm_eq_abs]
    refine (abs_le_of_floor_eq hr (congrFun h2 i)).trans ?_
    unfold latBoxRad
    gcongr
    have : |(q.2 i : ℝ)| ≤ ∑ j, |(q.2 j : ℝ)| :=
      Finset.single_le_sum (f := fun j => |(q.2 j : ℝ)|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    have := abs_nonneg ((q.1 : ℤ) : ℝ)
    linarith

/-- **The flat set is bounded** when the back map is antilipschitz. -/
theorem norm_le_of_mem_flatBoxSet {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {L : ℝ≥0}
    (hB : AntilipschitzWith L B) {N : Set (ℝ × (Fin d → ℝ))} {r : ℝ} (hr : 0 < r)
    {q : ℤ × (Fin d → ℤ)} {e : ℝ × (Fin d → ℝ)} (he : e ∈ flatBoxSet B N r q) :
    ‖e‖ ≤ L * (r * latBoxRad q + ‖B 0‖) := by
  have h1 := hB.le_mul_dist e 0
  rw [dist_zero_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ L.2)
  refine (dist_le_norm_add_norm _ _).trans ?_
  have he' : e ∈ N ∧ B e ∈ latBox r q := he
  gcongr
  exact norm_le_of_mem_latBox hr he'.2

/-- **The back map is Lipschitz on space-time.** For `B(t, y) = (t, Ψ(Φ(t, y)))` with `Ψ`
`K_Ψ`-Lipschitz and `Φ` a `C^{1,1}` family (`‖D_xΦ‖ ≤ M`, `H`-Lipschitz in `t`). -/
theorem dist_spaceMap_timeMap_le {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {K L : ℝ≥0} {M H : ℝ} (hfam : IsC11Family Φ DΦ Φt K L M H)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {KΨ : ℝ≥0} (hΨ : LipschitzWith KΨ Ψ)
    (z z' : ℝ × (Fin d → ℝ)) :
    dist (spaceMap Ψ (timeMap Φ z)) (spaceMap Ψ (timeMap Φ z')) ≤
      max 1 (KΨ * (M + H)) * dist z z' := by
  have hM := hfam.M_nonneg
  have hH := hfam.H_nonneg
  have hz1 : dist z.1 z'.1 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hz2 : dist z.2 z'.2 ≤ dist z z' := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hΦ : dist (Φ z.1 z.2) (Φ z'.1 z'.2) ≤ (M + H) * dist z z' := by
    calc dist (Φ z.1 z.2) (Φ z'.1 z'.2)
        ≤ dist (Φ z.1 z.2) (Φ z.1 z'.2) + dist (Φ z.1 z'.2) (Φ z'.1 z'.2) :=
          dist_triangle _ _ _
      _ ≤ M * dist z.2 z'.2 + H * dist z.1 z'.1 := by
          refine add_le_add ?_ ?_
          · rw [dist_eq_norm, dist_eq_norm]
            exact hfam.norm_sub_le z.1 z.2 z'.2
          · rw [dist_eq_norm, Real.dist_eq]
            exact hfam.lip_time z.1 z'.1 z'.2
      _ ≤ M * dist z z' + H * dist z z' := by gcongr
      _ = (M + H) * dist z z' := by ring
  have hd0 := dist_nonneg (x := z) (y := z')
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · exact hz1.trans (le_mul_of_one_le_left hd0 (le_max_left _ _))
  · calc dist (Ψ (Φ z.1 z.2)) (Ψ (Φ z'.1 z'.2)) ≤ KΨ * dist (Φ z.1 z.2) (Φ z'.1 z'.2) :=
          hΨ.dist_le_mul _ _
      _ ≤ KΨ * ((M + H) * dist z z') := by gcongr
      _ = KΨ * (M + H) * dist z z' := by ring
      _ ≤ max 1 (KΨ * (M + H)) * dist z z' := by gcongr; exact le_max_right _ _

/-- The flat scale `δ′(r) = r / (2 L_B)`. -/
noncomputable def deltaFlat (LB r : ℝ) : ℝ := r / (2 * LB)

theorem deltaFlat_pos {LB r : ℝ} (hLB : 0 < LB) (hr : 0 < r) : 0 < deltaFlat LB r := by
  unfold deltaFlat; positivity

theorem two_mul_deltaFlat {LB r : ℝ} (hLB : 0 < LB) : 2 * deltaFlat LB r * LB = r := by
  unfold deltaFlat; field_simp

/-- **The neighbourhood of the flat set maps into the enlarged box.** If
`dist (B y) (B y′) ≤ L_B dist y y′` and `2δ′ L_B ≤ r`, every point within `2δ′` of
`E = flatBoxSet B N r q` is sent within distance `r` of a point of `latBox r q`, hence into
`latEnl r q`. -/
theorem mem_latEnl_of_mem_thickening {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {LB : ℝ}
    (hB : ∀ y y', dist (B y) (B y') ≤ LB * dist y y') (hLB : 0 ≤ LB)
    {N : Set (ℝ × (Fin d → ℝ))} {r δ' : ℝ} (hr : 0 < r) (hδr : 2 * δ' * LB ≤ r)
    {q : ℤ × (Fin d → ℤ)} {y : ℝ × (Fin d → ℝ)}
    (hy : y ∈ thickening (2 * δ') (flatBoxSet B N r q)) :
    ∃ w ∈ latBox r q, dist (B y) w ≤ r ∧ B y ∈ latEnl r q := by
  obtain ⟨e, he, hde⟩ := mem_thickening_iff.1 hy
  have he' : e ∈ N ∧ B e ∈ latBox r q := he
  have hd : dist (B y) (B e) ≤ r := by
    calc dist (B y) (B e) ≤ LB * dist y e := hB y e
      _ ≤ LB * (2 * δ') := by gcongr
      _ = 2 * δ' * LB := by ring
      _ ≤ r := hδr
  exact ⟨B e, he'.2, hd, mem_latEnl_of_dist_le hr he'.2 hd⟩

/-- The spatial part of a back-mapped point of the neighbourhood is within `r` of
`latSpBox r q` (for the chart margin). -/
theorem exists_near_latSpBox_of_mem_thickening {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    {LB : ℝ} (hB : ∀ y y', dist (B y) (B y') ≤ LB * dist y y') (hLB : 0 ≤ LB)
    {N : Set (ℝ × (Fin d → ℝ))} {r δ' : ℝ} (hr : 0 < r) (hδr : 2 * δ' * LB ≤ r)
    {q : ℤ × (Fin d → ℤ)} {y : ℝ × (Fin d → ℝ)}
    (hy : y ∈ thickening (2 * δ') (flatBoxSet B N r q)) :
    ∃ x ∈ latSpBox r q, dist (B y).2 x ≤ r := by
  obtain ⟨w, hw, hd, -⟩ := mem_latEnl_of_mem_thickening hB hLB hr hδr hy
  refine ⟨w.2, snd_mem_latSpBox hw, le_trans ?_ hd⟩
  rw [Prod.dist_eq]
  exact le_max_right _ _

/-- **The support set maps into the enlarged box** at the points with `y_k ≥ 0`, when `N`
lies in `{y_k ≥ 0}`. -/
theorem mem_latEnl_of_mem_symThick {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {LB : ℝ}
    (hB : ∀ y y', dist (B y) (B y') ≤ LB * dist y y') (hLB : 0 ≤ LB) (k : Fin d)
    {N : Set (ℝ × (Fin d → ℝ))} (hN : ∀ e ∈ N, 0 ≤ e.2 k) {r δ' : ℝ} (hr : 0 < r)
    (hδr : 2 * δ' * LB ≤ r) {q : ℤ × (Fin d → ℤ)} {y : ℝ × (Fin d → ℝ)} (hy0 : 0 ≤ y.2 k)
    (hy : y ∈ symThick k (flatBoxSet B N r q) (2 * δ')) : B y ∈ latEnl r q :=
  (mem_latEnl_of_mem_thickening hB hLB hr hδr
    (mem_thickening_of_symThick
      (fun e he => hN e (show e ∈ N ∧ B e ∈ latBox r q from he).1) hy0 hy)).choose_spec.2.2

/-- **Contrapositive for the support of the error.** -/
theorem not_mem_symThick_of_not_mem_latEnl {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {LB : ℝ}
    (hB : ∀ y y', dist (B y) (B y') ≤ LB * dist y y') (hLB : 0 ≤ LB) (k : Fin d)
    {N : Set (ℝ × (Fin d → ℝ))} (hN : ∀ e ∈ N, 0 ≤ e.2 k) {r δ' : ℝ} (hr : 0 < r)
    (hδr : 2 * δ' * LB ≤ r) {q : ℤ × (Fin d → ℤ)} {y : ℝ × (Fin d → ℝ)} (hy0 : 0 ≤ y.2 k)
    (hout : B y ∉ latEnl r q) : y ∉ symThick k (flatBoxSet B N r q) (2 * δ') :=
  fun hy => hout (mem_latEnl_of_mem_symThick hB hLB k hN hr hδr hy0 hy)

/-- The flat cylinder lies in `{y_k ≥ 0}`. -/
theorem nonneg_of_mem_neumannCyl (k : Fin d) (T : WithBot ℝ) :
    ∀ e ∈ neumannCyl k T, 0 ≤ e.2 k :=
  fun _ he => he.2.le

/-- The weight `φ̃ = 1_E` of the flat set vanishes off `E` (input of `flatCut_mul_eq`). -/
theorem mem_of_indicator_ne_zero {E : Set (ℝ × (Fin d → ℝ))} {z : ℝ × (Fin d → ℝ)}
    (hz : E.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≠ 0) : z ∈ E := by
  by_contra h
  exact hz (indicator_of_notMem h _)

/-- **The pulled-back weight.** On `N`, the weight `1_E` of the flat set equals the lattice
weight at the back-mapped point: `1_E y = latInd r q (B y)`. -/
theorem indicator_flatBoxSet_eq {B : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    {N : Set (ℝ × (Fin d → ℝ))} {r : ℝ} {q : ℤ × (Fin d → ℤ)} {y : ℝ × (Fin d → ℝ)}
    (hy : y ∈ N) :
    (flatBoxSet B N r q).indicator (1 : ℝ × (Fin d → ℝ) → ℝ) y = latInd r q (B y) := by
  by_cases h : B y ∈ latBox r q
  · have hm : y ∈ flatBoxSet B N r q := ⟨hy, h⟩
    rw [indicator_of_mem hm, latInd, indicator_of_mem h]
    rfl
  · have hm : y ∉ flatBoxSet B N r q := fun h' => h (show y ∈ N ∧ B y ∈ latBox r q from h').2
    rw [indicator_of_notMem hm, latInd, indicator_of_notMem h]

/-- **The data transport with a gauge factor.** For `h̃ = f · (1_Q g) ∘ Ψ ∘ Φ̃` with
`|f| ≤ B` (in the application `f = 1/g_gauge`) and `|χ̃| ≤ 1`:
`‖χ̃h̃‖_{L_p(N)} ≤ B L₁^{d/p} L₂^{d/p} ‖g‖_{L_p(Q)}`. -/
theorem eLpNorm_flatDatum_gauge_le {Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {K L₁ : ℝ≥0} {M H : ℝ} (hfam : IsC11Family Φ DΦ Φt K L₁ M H)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {L₂ : ℝ≥0} (hΨm : Measurable Ψ)
    (hΨ : AntilipschitzWith L₂ Ψ) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {p : ℝ≥0∞} (hp : p ≠ ∞) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict Q)) {χ : ℝ × (Fin d → ℝ) → ℝ}
    (hχ : ∀ z, |χ z| ≤ 1) {N : Set (ℝ × (Fin d → ℝ))}
    (hχm : AEStronglyMeasurable χ (volume.restrict N)) {f : ℝ × (Fin d → ℝ) → ℝ} {B : ℝ≥0}
    (hf : ∀ z, |f z| ≤ B) (hfm : AEStronglyMeasurable f (volume.restrict N)) :
    eLpNorm (fun z => χ z • ((f z : ℂ) * Q.indicator g (spaceMap Ψ (timeMap Φ z)))) p
        (volume.restrict N) ≤
      (B : ℝ≥0∞) * (((L₁ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (((L₂ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * eLpNorm g p (volume.restrict Q))) := by
  set G := Q.indicator g with hGdef
  have hG : AEStronglyMeasurable G (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (aestronglyMeasurable_indicator_iff hQ).2 hg
  have hF : AEStronglyMeasurable (fun w => G (spaceMap Ψ w)) (volume.restrict univ) := by
    have := AEStronglyMeasurable.comp_spaceMap hΨm hΨ MeasurableSet.univ hG
    rwa [preimage_univ] at this
  have hH : AEStronglyMeasurable (fun z => G (spaceMap Ψ (timeMap Φ z))) volume := by
    have := hfam.aestronglyMeasurable_comp MeasurableSet.univ hF
    rwa [preimage_univ, Measure.restrict_univ] at this
  have hHN := hH.mono_measure (Measure.restrict_le_self (s := N))
  have hm : AEStronglyMeasurable
      (fun z => χ z • ((f z : ℂ) * G (spaceMap Ψ (timeMap Φ z)))) (volume.restrict N) :=
    hχm.smul ((Complex.continuous_ofReal.comp_aestronglyMeasurable hfm).mul hHN)
  have h1 : eLpNorm (fun z => χ z • ((f z : ℂ) * G (spaceMap Ψ (timeMap Φ z)))) p
      (volume.restrict N) ≤
      B • eLpNorm (fun z => χ z • G (spaceMap Ψ (timeMap Φ z))) p (volume.restrict N) := by
    refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hm (Eventually.of_forall fun z => ?_) p
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm, norm_smul, norm_smul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := hf z
    have h0 := abs_nonneg (χ z)
    have h0' := norm_nonneg (G (spaceMap Ψ (timeMap Φ z)))
    calc |χ z| * (|f z| * ‖G (spaceMap Ψ (timeMap Φ z))‖)
        ≤ |χ z| * ((B : ℝ) * ‖G (spaceMap Ψ (timeMap Φ z))‖) := by gcongr
      _ = (B : ℝ) * (|χ z| * ‖G (spaceMap Ψ (timeMap Φ z))‖) := by ring
  refine h1.trans ?_
  rw [ENNReal.smul_def, smul_eq_mul]
  gcongr
  exact eLpNorm_flatDatum_le hfam hΨm hΨ hQ hp hg hχ hχm

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
