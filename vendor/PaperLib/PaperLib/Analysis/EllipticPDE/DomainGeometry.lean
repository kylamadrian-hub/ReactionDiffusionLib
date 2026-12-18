module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import TauCeti.Analysis.PDE.Perron.Barrier

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Holder.Interpolation

/-!
# Geometry and Analytic Tools on Bounded `C^{2,α}` Domains

This module develops standardized local boundary-flattening charts, finite boundary covers,
global Lipschitz and Hölder bounds from derivative bounds, global `C^{2,α}` interpolation
inequalities, the uniform exterior sphere condition, quadratic boundary trapping, and Perron
barriers on bounded `C^{2,α}` domains (`TauCeti.PDE.IsC2AlphaDomain`).

## Main declarations

* `TauCeti.PDE.C2AlphaChart`: standardized `C^{2,α}` boundary chart centered at a boundary point
  with `Φ x₀ = 0`, `Ψ 0 = x₀`, `Φ : U ↔ ball 0 (2 * ρ)`, and uniform `C^{2,α}` and Lipschitz
  bounds.
* `TauCeti.PDE.exists_c2AlphaChart`: every boundary point of a `C^{2,α}` domain admits a
  standardized chart.
* `TauCeti.PDE.exists_finite_c2AlphaChart_cover`: finite boundary chart cover of `frontier Ω`
  with interior margin and Lebesgue covering radius.
* `TauCeti.PDE.exists_lipschitzOnWith_of_contDiffOn_one`,
  `TauCeti.PDE.exists_holderOnWith_of_contDiffOn_one`: global Lipschitz and `α`-Hölder bounds on
  `Ω` for `C¹` functions with bounded values and first derivatives.
* `TauCeti.PDE.exists_global_c2alpha_interpolation`: global `C^{2,α}` interpolation inequality
  controlling `‖Du‖_∞` and `‖D²u‖_∞` by `ε [D²u]_α + C_ε ‖u‖_∞` on `Ω`.
* `TauCeti.PDE.exists_uniform_exterior_sphere_and_quadratic_trap`: uniform exterior sphere
  condition and quadratic boundary trapping at every boundary point of `Ω`.
* `TauCeti.PDE.exists_isBarrier_of_isC2AlphaDomain`: every boundary point of a `C^{2,α}` domain
  admits a Perron barrier.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### Private coordinate helpers -/

section CoordHelpers

private def coordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

private lemma coordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordCLM i x = x i := rfl

private lemma norm_coordCLM_le {n : ℕ} (i : Fin n) : ‖coordCLM i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [one_mul, Real.norm_eq_abs, coordCLM_apply]
    exact PiLp.norm_apply_le v i

private lemma norm_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma single_one_apply_self {n : ℕ} (i : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) i = 1 := by
  simp

private lemma norm_fderiv_fderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    LinearIsometryEquiv.norm_map]

private lemma frontier_nonempty_of_isC2AlphaDomain {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    (frontier Ω).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := hΩ.nonempty
  by_contra hfr_e
  rw [not_nonempty_iff_eq_empty] at hfr_e
  have hcl : IsClosed Ω := closure_subset_iff_isClosed.mp fun x hx ↦ by
    by_contra hxΩ
    have hxfr : x ∈ frontier Ω := by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx, hxΩ⟩
    rw [hfr_e] at hxfr
    exact hxfr
  have huniv : Ω = univ := IsClopen.eq_univ ⟨hcl, hΩ.isOpen⟩ ⟨z₀, hz₀⟩
  have hbdd := hΩ.isBounded
  rw [huniv] at hbdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hle := hR ((|R| + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)) (mem_univ _)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_single_one, mul_one] at hle
  linarith [le_abs_self R]

end CoordHelpers

/-! ### Standardized local `C^{2,α}` boundary charts -/

/-- A standardized local `C^{2,α}` boundary-flattening chart centered at `x₀ ∈ frontier Ω`,
mapping an open neighborhood `U ∋ x₀` diffeomorphically onto `ball 0 (2 * ρ)` with `Φ x₀ = 0`
and uniform first-, second-derivative, Lipschitz, and `α`-Hölder bounds. -/
structure C2AlphaChart {n : ℕ} (hn : 0 < n) (Ω : Set (EuclideanSpace ℝ (Fin n))) (α : ℝ≥0) where
  /-- Boundary center point. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- The center lies on `frontier Ω`. -/
  hx₀ : x₀ ∈ frontier Ω
  /-- Open domain neighborhood in physical space. -/
  U : Set (EuclideanSpace ℝ (Fin n))
  /-- Flattening diffeomorphism `U → ball 0 (2 * ρ)`. -/
  Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Inverse diffeomorphism `ball 0 (2 * ρ) → U`. -/
  Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)
  /-- Half-radius of the flattened ball `ball 0 (2 * ρ)`. -/
  ρ : ℝ
  /-- Uniform bound `≥ 1` on `DΦ`, `D²Φ`, `DΨ`, `D²Ψ`, and Lipschitz constants. -/
  M : ℝ
  /-- Uniform `α`-Hölder constant for `D²Φ` and `D²Ψ`. -/
  K : ℝ≥0
  /-- Positivity of the chart radius. -/
  hρ : 0 < ρ
  /-- Lower bound on the uniform derivative constant. -/
  hM : 1 ≤ M
  /-- Openness of `U`. -/
  hU : IsOpen U
  /-- The center belongs to `U`. -/
  hx₀U : x₀ ∈ U
  /-- Center normalization `Φ x₀ = 0`. -/
  hΦx₀ : Φ x₀ = 0
  /-- Inverse center normalization `Ψ 0 = x₀`. -/
  hΨ0 : Ψ 0 = x₀
  /-- `Φ` maps `U` into `ball 0 (2 * ρ)`. -/
  hΦ_maps : MapsTo Φ U (ball 0 (2 * ρ))
  /-- `Ψ` maps `ball 0 (2 * ρ)` into `U`. -/
  hΨ_maps : MapsTo Ψ (ball 0 (2 * ρ)) U
  /-- Left inverse identity `Ψ (Φ x) = x` on `U`. -/
  hLeft : LeftInvOn Ψ Φ U
  /-- Right inverse identity `Φ (Ψ y) = y` on `ball 0 (2 * ρ)`. -/
  hRight : RightInvOn Ψ Φ (ball 0 (2 * ρ))
  /-- `C²` regularity of `Φ` on `U`. -/
  hΦ_cd : ContDiffOn ℝ 2 Φ U
  /-- `C²` regularity of `Ψ` on `ball 0 (2 * ρ)`. -/
  hΨ_cd : ContDiffOn ℝ 2 Ψ (ball 0 (2 * ρ))
  /-- Uniform bound on `‖DΦ‖` on `U`. -/
  hΦ_d1 : ∀ x ∈ U, ‖fderiv ℝ Φ x‖ ≤ M
  /-- Uniform bound on `‖D²Φ‖` on `U`. -/
  hΦ_d2 : ∀ x ∈ U, ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ M
  /-- Uniform bound on `‖DΨ‖` on `ball 0 (2 * ρ)`. -/
  hΨ_d1 : ∀ y ∈ ball 0 (2 * ρ), ‖fderiv ℝ Ψ y‖ ≤ M
  /-- Uniform bound on `‖D²Ψ‖` on `ball 0 (2 * ρ)`. -/
  hΨ_d2 : ∀ y ∈ ball 0 (2 * ρ), ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ M
  /-- Lipschitz bound on `Φ` on `U`. -/
  hΦ_lip : LipschitzOnWith M.toNNReal Φ U
  /-- Lipschitz bound on `Ψ` on `ball 0 (2 * ρ)`. -/
  hΨ_lip : LipschitzOnWith M.toNNReal Ψ (ball 0 (2 * ρ))
  /-- `α`-Hölder bound on `D²Φ` on `U`. -/
  hΦ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U
  /-- `α`-Hölder bound on `D²Ψ` on `ball 0 (2 * ρ)`. -/
  hΨ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) (ball 0 (2 * ρ))
  /-- Domain flattening equivalence on `U`. -/
  hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩

namespace C2AlphaChart

variable {n : ℕ} {hn : 0 < n} {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : ℝ≥0}

/-- The open sub-neighborhood `U ∩ Φ⁻¹(ball 0 r)` corresponding to `ball 0 r` in flattened
coordinates. -/
def subDomain (c : C2AlphaChart hn Ω α) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  c.U ∩ c.Φ ⁻¹' ball 0 r

theorem isOpen_subDomain (c : C2AlphaChart hn Ω α) (r : ℝ) : IsOpen (c.subDomain r) :=
  c.hΦ_cd.continuousOn.isOpen_inter_preimage c.hU isOpen_ball

theorem mem_subDomain_self (c : C2AlphaChart hn Ω α) {r : ℝ} (hr : 0 < r) :
    c.x₀ ∈ c.subDomain r :=
  ⟨c.hx₀U, by rw [mem_preimage, c.hΦx₀]; exact mem_ball_self hr⟩

theorem subDomain_subset (c : C2AlphaChart hn Ω α) (r : ℝ) : c.subDomain r ⊆ c.U :=
  inter_subset_left

theorem mapsTo_Φ_subDomain (c : C2AlphaChart hn Ω α) (r : ℝ) :
    MapsTo c.Φ (c.subDomain r) (ball 0 r) :=
  fun _ hx ↦ hx.2

theorem mapsTo_Ψ_subDomain (c : C2AlphaChart hn Ω α) {r : ℝ} (hr : r ≤ 2 * c.ρ) :
    MapsTo c.Ψ (ball 0 r) (c.subDomain r) := fun y hy ↦ by
  have hy2 : y ∈ ball 0 (2 * c.ρ) := ball_subset_ball hr hy
  refine ⟨c.hΨ_maps hy2, ?_⟩
  rw [mem_preimage, c.hRight hy2]
  exact hy

theorem mem_Ω_iff_pos (c : C2AlphaChart hn Ω α) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ball 0 (2 * c.ρ)) : c.Ψ y ∈ Ω ↔ 0 < y ⟨0, hn⟩ := by
  rw [c.hmem (c.Ψ y) (c.hΨ_maps hy), c.hRight hy]

theorem mem_closure_iff_nonneg (c : C2AlphaChart hn Ω α) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ ball 0 (2 * c.ρ)) : c.Ψ y ∈ closure Ω ↔ 0 ≤ y ⟨0, hn⟩ := by
  constructor
  · intro hcl
    by_contra hlt
    push Not at hlt
    have hcont0 : ContinuousOn (fun x ↦ c.Φ x ⟨0, hn⟩) c.U :=
      (coordCLM ⟨0, hn⟩).continuous.comp_continuousOn c.hΦ_cd.continuousOn
    have hopen : IsOpen (c.U ∩ {x | c.Φ x ⟨0, hn⟩ < 0}) :=
      hcont0.isOpen_inter_preimage c.hU isOpen_Iio
    have hmemU : c.Ψ y ∈ c.U ∩ {x | c.Φ x ⟨0, hn⟩ < 0} :=
      ⟨c.hΨ_maps hy, by rw [mem_ofPred_eq, c.hRight hy]; exact hlt⟩
    obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.mp hcl _ hopen hmemU
    have hpos : 0 < c.Φ z ⟨0, hn⟩ := (c.hmem z hzU.1).mp hzΩ
    have hneg : c.Φ z ⟨0, hn⟩ < 0 := hzU.2
    linarith
  · intro hnn
    rcases eq_or_lt_of_le hnn with hy0 | hpos
    · have hcont : ContinuousAt c.Ψ y :=
        c.hΨ_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds hy)
      rw [mem_closure_iff_nhds]
      intro W hW
      obtain ⟨δ, hδ, hδW⟩ := Metric.mem_nhds_iff.mp (hcont.preimage_mem_nhds hW)
      have hdist : ‖y‖ < 2 * c.ρ := by simpa only [mem_ball, dist_zero_right] using hy
      set t : ℝ := min (δ / 2) ((2 * c.ρ - ‖y‖) / 2)
      have ht : 0 < t := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hdist))
      let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)
      set y' : EuclideanSpace ℝ (Fin n) := y + t • e₀
      have hnorm_t : ‖t • e₀‖ = t := by
        rw [norm_smul, Real.norm_of_nonneg ht.le, norm_single_one, mul_one]
      have hy'ball : y' ∈ ball 0 (2 * c.ρ) := by
        rw [mem_ball, dist_zero_right]
        calc ‖y'‖ ≤ ‖y‖ + ‖t • e₀‖ := norm_add_le _ _
          _ = ‖y‖ + t := by rw [hnorm_t]
          _ ≤ ‖y‖ + (2 * c.ρ - ‖y‖) / 2 := add_le_add_right (min_le_right _ _) _
          _ < 2 * c.ρ := by linarith
      have hy'δ : y' ∈ ball y δ := by
        rw [mem_ball, dist_eq_norm, show y' - y = t • e₀ by simp only [y', add_sub_cancel_left],
          hnorm_t]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hy'pos : 0 < y' ⟨0, hn⟩ := by
        have h1 : y' ⟨0, hn⟩ = y ⟨0, hn⟩ + t * e₀ ⟨0, hn⟩ := rfl
        rw [h1, ← hy0, single_one_apply_self, mul_one, zero_add]
        exact ht
      exact ⟨c.Ψ y', hδW hy'δ, (c.mem_Ω_iff_pos hy'ball).mpr hy'pos⟩
    · exact subset_closure ((c.mem_Ω_iff_pos hy).mpr hpos)

theorem mem_frontier_iff_eq_zero (c : C2AlphaChart hn Ω α) (hΩ : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ ball 0 (2 * c.ρ)) :
    c.Ψ y ∈ frontier Ω ↔ y ⟨0, hn⟩ = 0 := by
  rw [frontier, hΩ.interior_eq]
  constructor
  · rintro ⟨hcl, hnot⟩
    have hge : 0 ≤ y ⟨0, hn⟩ := (c.mem_closure_iff_nonneg hy).mp hcl
    have hle : ¬0 < y ⟨0, hn⟩ := fun hpos ↦ hnot ((c.mem_Ω_iff_pos hy).mpr hpos)
    linarith
  · intro h0
    exact ⟨(c.mem_closure_iff_nonneg hy).mpr h0.ge,
      fun hΩm ↦ by linarith [(c.mem_Ω_iff_pos hy).mp hΩm]⟩

theorem mem_closure_iff_Φ_nonneg (c : C2AlphaChart hn Ω α) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ c.U) : x ∈ closure Ω ↔ 0 ≤ c.Φ x ⟨0, hn⟩ := by
  have h := c.mem_closure_iff_nonneg (c.hΦ_maps hx)
  rwa [c.hLeft hx] at h

theorem mem_frontier_iff_Φ_eq_zero (c : C2AlphaChart hn Ω α) (hΩ : IsOpen Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ c.U) : x ∈ frontier Ω ↔ c.Φ x ⟨0, hn⟩ = 0 := by
  have h := c.mem_frontier_iff_eq_zero hΩ (c.hΦ_maps hx)
  rwa [c.hLeft hx] at h

end C2AlphaChart

/-! ### Existence of standardized charts and finite covers -/

section ChartConstruction

/-- Helper: `Φ x₀` has vanishing zeroth coordinate at any boundary point `x₀ ∈ frontier Ω`. -/
private lemma chart_coord_zero_at_frontier {n : ℕ} {hn : 0 < n}
    {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hx₀ : x₀ ∈ frontier Ω)
    (hΦc : ContinuousOn Φ U) (hmem : ∀ x ∈ U, x ∈ Ω ↔ 0 < Φ x ⟨0, hn⟩) :
    Φ x₀ ⟨0, hn⟩ = 0 := by
  have hnotΩ : x₀ ∉ Ω := by
    have := hx₀.2
    rwa [hΩ.interior_eq] at this
  have hle : Φ x₀ ⟨0, hn⟩ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    exact hnotΩ ((hmem x₀ hx₀U).mpr hpos)
  have hge : 0 ≤ Φ x₀ ⟨0, hn⟩ := by
    by_contra hlt
    push Not at hlt
    have hcont0 : ContinuousOn (fun x ↦ Φ x ⟨0, hn⟩) U :=
      (coordCLM ⟨0, hn⟩).continuous.comp_continuousOn hΦc
    have hopen : IsOpen (U ∩ {x | Φ x ⟨0, hn⟩ < 0}) :=
      hcont0.isOpen_inter_preimage hU isOpen_Iio
    obtain ⟨z, hzU, hzΩ⟩ := mem_closure_iff.mp hx₀.1 _ hopen ⟨hx₀U, hlt⟩
    have hpos : 0 < Φ z ⟨0, hn⟩ := (hmem z hzU.1).mp hzΩ
    have hneg : Φ z ⟨0, hn⟩ < 0 := hzU.2
    linarith
  linarith

/-- Every boundary point `x₀ ∈ frontier Ω` of a `C^{2,α}` domain admits a standardized
`C^{2,α}` boundary chart centered at `x₀`. -/
theorem exists_c2AlphaChart {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ c : C2AlphaChart hn Ω α, c.x₀ = x₀ := by
  obtain ⟨-, -, -, hcharts⟩ := (isC2AlphaDomain_iff hn Ω α).mp hΩ
  obtain ⟨U₀, V₀, Φ₀, Ψ₀, K, hU₀, hV₀, hx₀U₀, hΦ₀m, hΨ₀m, hL₀, hR₀, hΦ₀cd, hΨ₀cd,
    hΦ₀hol, hΨ₀hol, hmem₀⟩ := hcharts x₀ hx₀
  have h0coord : Φ₀ x₀ ⟨0, hn⟩ = 0 :=
    chart_coord_zero_at_frontier hΩ.isOpen hU₀ hx₀U₀ hx₀ hΦ₀cd.continuousOn hmem₀
  set y₀ : EuclideanSpace ℝ (Fin n) := Φ₀ x₀
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ Φ₀ x - y₀
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ Ψ₀ (y + y₀)
  let V₁ : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ y + y₀) ⁻¹' V₀
  have hV₁ : IsOpen V₁ := hV₀.preimage (continuous_id.add continuous_const)
  have h0V₁ : (0 : EuclideanSpace ℝ (Fin n)) ∈ V₁ := by
    simp only [V₁, mem_preimage, zero_add, y₀]
    exact hΦ₀m hx₀U₀
  obtain ⟨r₁, hr₁, hr₁U₀⟩ := Metric.isOpen_iff.mp hU₀ x₀ hx₀U₀
  set r₂ : ℝ := r₁ / 2
  have hr₂ : 0 < r₂ := half_pos hr₁
  have hcb_U₀ : closedBall x₀ r₂ ⊆ U₀ :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U₀
  have hΨ_cont_V₁ : ContinuousOn Ψ V₁ :=
    hΨ₀cd.continuousOn.comp (continuous_id.add continuous_const).continuousOn (fun _ hy ↦ hy)
  have hΨ0 : Ψ 0 = x₀ := by simp only [Ψ, zero_add, y₀]; exact hL₀ hx₀U₀
  have hΨ_cont0 : ContinuousAt Ψ 0 := hΨ_cont_V₁.continuousAt (hV₁.mem_nhds h0V₁)
  have hnhds : V₁ ∩ Ψ ⁻¹' ball x₀ r₂ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
    Filter.inter_mem (hV₁.mem_nhds h0V₁)
      (hΨ_cont0.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΨ0]; exact mem_ball_self hr₂)))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hnhds
  set ρ : ℝ := R / 4
  have hρ : 0 < ρ := by positivity
  have h2ρ_lt_R : 2 * ρ < R := by dsimp only [ρ]; linarith
  have hcb_V₁ : closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) ⊆ V₁ :=
    ((closedBall_subset_ball h2ρ_lt_R).trans hRsub).trans inter_subset_left
  have hcb_Ψ : MapsTo Ψ (closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)) (ball x₀ r₂) :=
    ((closedBall_subset_ball h2ρ_lt_R).trans hRsub).trans inter_subset_right
  set U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ r₂ ∩ Φ ⁻¹' ball 0 (2 * ρ)
  have hU_sub_b : U ⊆ ball x₀ r₂ := inter_subset_left
  have hU_sub_U₀ : U ⊆ U₀ := hU_sub_b.trans (ball_subset_closedBall.trans hcb_U₀)
  have hΦ_cd_U₀ : ContDiffOn ℝ 2 Φ U₀ := hΦ₀cd.sub contDiffOn_const
  have hΨ_cd_V₁ : ContDiffOn ℝ 2 Ψ V₁ :=
    hΨ₀cd.comp (contDiffOn_id.add contDiffOn_const) (fun _ hy ↦ hy)
  have hU_open : IsOpen U := by
    have heq : U = ball x₀ r₂ ∩ (U₀ ∩ Φ ⁻¹' ball 0 (2 * ρ)) :=
      Subset.antisymm (fun _ hx ↦ ⟨hx.1, hcb_U₀ (ball_subset_closedBall hx.1), hx.2⟩)
        (fun _ hx ↦ ⟨hx.1, hx.2.2⟩)
    rw [heq]
    exact isOpen_ball.inter (hΦ_cd_U₀.continuousOn.isOpen_inter_preimage hU₀ isOpen_ball)
  have hΦx₀ : Φ x₀ = 0 := sub_self y₀
  have hx₀U : x₀ ∈ U :=
    ⟨mem_ball_self hr₂, by rw [mem_preimage, hΦx₀]; exact mem_ball_self (mul_pos two_pos hρ)⟩
  have hLeft_U₀ : LeftInvOn Ψ Φ U₀ := fun x hx ↦ by
    simp only [Ψ, Φ, sub_add_cancel]
    exact hL₀ hx
  have hRight_V₁ : RightInvOn Ψ Φ V₁ := fun y hy ↦ by
    simp only [Φ, Ψ]
    rw [hR₀ hy, add_sub_cancel_right]
  have hΨ_maps : MapsTo Ψ (ball 0 (2 * ρ)) U := fun y hy ↦ by
    have hycb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ) := ball_subset_closedBall hy
    refine ⟨hcb_Ψ hycb, ?_⟩
    rw [mem_preimage, hRight_V₁ (hcb_V₁ hycb)]
    exact hy
  have hΦ1_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ Φ x‖) (closedBall x₀ r₂) :=
    ((hΦ_cd_U₀.fderiv_of_isOpen hU₀ (m := 1) le_rfl).continuousOn.mono hcb_U₀).norm
  have hΦ2_cont : ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ 2 Φ x‖) (closedBall x₀ r₂) :=
    ((hΦ_cd_U₀.continuousOn_iteratedFDerivWithin le_rfl hU₀.uniqueDiffOn).congr fun x hx ↦
      (iteratedFDerivWithin_of_isOpen 2 hU₀ hx).symm).mono hcb_U₀ |>.norm
  have hΨ1_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ Ψ y‖) (closedBall 0 (2 * ρ)) :=
    ((hΨ_cd_V₁.fderiv_of_isOpen hV₁ (m := 1) le_rfl).continuousOn.mono hcb_V₁).norm
  have hΨ2_cont : ContinuousOn (fun y ↦ ‖iteratedFDeriv ℝ 2 Ψ y‖) (closedBall 0 (2 * ρ)) :=
    ((hΨ_cd_V₁.continuousOn_iteratedFDerivWithin le_rfl hV₁.uniqueDiffOn).congr fun y hy ↦
      (iteratedFDerivWithin_of_isOpen 2 hV₁ hy).symm).mono hcb_V₁ |>.norm
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn hΦ1_cont
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall x₀ r₂).exists_bound_of_continuousOn hΦ2_cont
  obtain ⟨M₃, hM₃⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).exists_bound_of_continuousOn
      hΨ1_cont
  obtain ⟨M₄, hM₄⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * ρ)).exists_bound_of_continuousOn
      hΨ2_cont
  set M : ℝ := max 1 (max (max M₁ M₂) (max M₃ M₄))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := by linarith
  have hΦ_d1_ball : ∀ x ∈ ball x₀ r₂, ‖fderiv ℝ Φ x‖ ≤ M := fun x hx ↦ by
    have h := hM₁ x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hΦ_d2_ball : ∀ x ∈ ball x₀ r₂, ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ M := fun x hx ↦ by
    have h := hM₂ x (ball_subset_closedBall hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hΨ_d1_ball : ∀ y ∈ ball 0 (2 * ρ), ‖fderiv ℝ Ψ y‖ ≤ M := fun y hy ↦ by
    have h := hM₃ y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΨ_d2_ball : ∀ y ∈ ball 0 (2 * ρ), ‖iteratedFDeriv ℝ 2 Ψ y‖ ≤ M := fun y hy ↦ by
    have h := hM₄ y (ball_subset_closedBall hy)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hΦ_lip : LipschitzOnWith M.toNNReal Φ U :=
    (Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦
        (hΦ_cd_U₀.contDiffAt (hU₀.mem_nhds (hcb_U₀ (ball_subset_closedBall hx)))).differentiableAt
          two_ne_zero)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        exact hΦ_d1_ball x hx)
      (convex_ball x₀ r₂)).mono hU_sub_b
  have hΨ_lip : LipschitzOnWith M.toNNReal Ψ (ball 0 (2 * ρ)) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy ↦
        (hΨ_cd_V₁.contDiffAt (hV₁.mem_nhds (hcb_V₁ (ball_subset_closedBall hy)))).differentiableAt
          two_ne_zero)
      (fun y hy ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal M hM_nn]
        exact hΨ_d1_ball y hy)
      (convex_ball 0 (2 * ρ))
  have hΦ_d2_eq : ∀ x ∈ U, iteratedFDeriv ℝ 2 Φ x = iteratedFDeriv ℝ 2 Φ₀ x := fun x hx ↦ by
    have hcd : ContDiffAt ℝ 2 Φ₀ x := hΦ₀cd.contDiffAt (hU₀.mem_nhds (hU_sub_U₀ hx))
    rw [show Φ = Φ₀ - fun _ ↦ y₀ from rfl,
      iteratedFDeriv_sub_apply hcd contDiffAt_const,
      iteratedFDeriv_const_of_ne two_ne_zero, Pi.zero_apply, sub_zero]
  have hΨ_d2_eq : ∀ y ∈ ball 0 (2 * ρ), iteratedFDeriv ℝ 2 Ψ y = iteratedFDeriv ℝ 2 Ψ₀ (y + y₀) :=
    fun y _ ↦ iteratedFDeriv_comp_add_right 2 y₀ y
  have hΦ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Φ) U := fun x hx z hz ↦ by
    rw [hΦ_d2_eq x hx, hΦ_d2_eq z hz]
    exact hΦ₀hol x (hU_sub_U₀ hx) z (hU_sub_U₀ hz)
  have hΨ_hol : HolderOnWith K α (iteratedFDeriv ℝ 2 Ψ) (ball 0 (2 * ρ)) := fun y hy z hz ↦ by
    rw [hΨ_d2_eq y hy, hΨ_d2_eq z hz]
    have h1 := hΨ₀hol (y + y₀) (hcb_V₁ (ball_subset_closedBall hy)) (z + y₀)
      (hcb_V₁ (ball_subset_closedBall hz))
    simpa only [edist_add_right] using h1
  refine ⟨⟨x₀, hx₀, U, Φ, Ψ, ρ, M, K, hρ, hM1, hU_open, hx₀U, hΦx₀, hΨ0,
    fun _ hx ↦ hx.2, hΨ_maps, hLeft_U₀.mono hU_sub_U₀,
    hRight_V₁.mono (ball_subset_closedBall.trans hcb_V₁),
    hΦ_cd_U₀.mono hU_sub_U₀, hΨ_cd_V₁.mono (ball_subset_closedBall.trans hcb_V₁),
    fun x hx ↦ hΦ_d1_ball x (hU_sub_b hx), fun x hx ↦ hΦ_d2_ball x (hU_sub_b hx),
    hΨ_d1_ball, hΨ_d2_ball, hΦ_lip, hΨ_lip, hΦ_hol, hΨ_hol, fun x hx ↦ ?_⟩, rfl⟩
  rw [hmem₀ x (hU_sub_U₀ hx)]
  simp only [Φ, PiLp.sub_apply, y₀, h0coord, sub_zero]

/-- Finite boundary-chart cover of `frontier Ω` together with an interior ball margin `δ_int`
and a Lebesgue covering radius `δ_cov` on `closure Ω`. -/
theorem exists_finite_c2AlphaChart_cover {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ (k : ℕ) (charts : Fin k → C2AlphaChart hn Ω α) (δ_int δ_cov : ℝ),
      0 < δ_int ∧ 0 < δ_cov ∧
      frontier Ω ⊆ ⋃ i, (charts i).subDomain ((charts i).ρ / 2) ∧
      (∀ x ∈ closure Ω, x ∉ ⋃ i, (charts i).subDomain ((charts i).ρ / 2) →
        closedBall x (2 * δ_int) ⊆ Ω) ∧
      (∀ x ∈ closure Ω,
        (∃ i, ball x δ_cov ⊆ (charts i).subDomain ((charts i).ρ)) ∨
        ball x δ_cov ⊆ {z | closedBall z δ_int ⊆ Ω}) := by
  have hchart : ∀ x : frontier Ω, ∃ c : C2AlphaChart hn Ω α, c.x₀ = x.1 :=
    fun x ↦ exists_c2AlphaChart hΩ x.2
  choose ch hch using hchart
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hcover : frontier Ω ⊆ ⋃ x : frontier Ω, (ch x).subDomain ((ch x).ρ / 2) := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, by
      have hmem := (ch ⟨x, hx⟩).mem_subDomain_self (half_pos (ch ⟨x, hx⟩).hρ)
      rwa [hch ⟨x, hx⟩] at hmem⟩
  obtain ⟨t, ht⟩ := hfr_compact.elim_finite_subcover
    (fun x : frontier Ω ↦ (ch x).subDomain ((ch x).ρ / 2))
    (fun x ↦ (ch x).isOpen_subDomain _) hcover
  obtain ⟨k, charts, hfr_sub⟩ :
      ∃ (k : ℕ) (charts : Fin k → C2AlphaChart hn Ω α),
        frontier Ω ⊆ ⋃ i, (charts i).subDomain ((charts i).ρ / 2) := by
    let e : Fin (Fintype.card ↥t) ≃ ↥t := (Fintype.equivFin ↥t).symm
    refine ⟨Fintype.card ↥t, fun i ↦ ch (e i).1, fun x hx ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨y, hy⟩, ?_⟩
    simpa only [Equiv.apply_symm_apply] using hxy
  set W_half : Set (EuclideanSpace ℝ (Fin n)) := ⋃ i, (charts i).subDomain ((charts i).ρ / 2)
  have hW_half_open : IsOpen W_half := isOpen_iUnion fun i ↦ (charts i).isOpen_subDomain _
  set K_int : Set (EuclideanSpace ℝ (Fin n)) := closure Ω \ W_half
  have hK_compact : IsCompact K_int := hΩ.isCompact_closure.diff hW_half_open
  have hK_sub_Ω : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact hx.2 (hfr_sub (by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx.1, hxΩ⟩))
  have hδ_int_ex : ∃ δ_int > 0, ∀ x ∈ K_int, closedBall x (2 * δ_int) ⊆ Ω := by
    by_cases hKne : K_int.Nonempty
    · obtain ⟨r, hr, hrsub⟩ := hK_compact.exists_thickening_subset_open hΩ.isOpen hK_sub_Ω
      refine ⟨r / 4, by positivity, fun x hx z hz ↦ hrsub ?_⟩
      rw [mem_thickening_iff]
      exact ⟨x, hx, (mem_closedBall.mp hz).trans_lt (by linarith)⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun x hx ↦ (by rw [hKne] at hx; exact hx.elim)⟩
  obtain ⟨δ_int, hδ_int, hK_ball⟩ := hδ_int_ex
  set W_int : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ K_int, ball x δ_int
  have hW_int_open : IsOpen W_int := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hW_int_sub : W_int ⊆ {z | closedBall z δ_int ⊆ Ω} := fun z hz w hw ↦ by
    obtain ⟨x, hxK, hzx⟩ := mem_iUnion₂.mp hz
    refine hK_ball x hxK ?_
    rw [mem_closedBall] at hw ⊢
    linarith [dist_triangle w z x, mem_ball.mp hzx]
  set fam : Set (Set (EuclideanSpace ℝ (Fin n))) :=
    insert W_int (range fun i ↦ (charts i).subDomain (charts i).ρ)
  have hfam_open : ∀ s ∈ fam, IsOpen s := by
    rintro s (rfl | ⟨i, rfl⟩)
    · exact hW_int_open
    · exact (charts i).isOpen_subDomain _
  have hfam_cover : closure Ω ⊆ ⋃₀ fam := fun x hx ↦ by
    by_cases hxW : x ∈ W_half
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxW
      have hball_i : (charts i).Φ x ∈ ball 0 (charts i).ρ :=
        ball_subset_ball (half_le_self (charts i).hρ.le) (mem_preimage.mp hi.2)
      exact mem_sUnion.mpr ⟨(charts i).subDomain (charts i).ρ,
        mem_insert_of_mem W_int ⟨i, rfl⟩, ⟨hi.1, mem_preimage.mpr hball_i⟩⟩
    · exact mem_sUnion.mpr ⟨W_int, mem_insert _ _,
        mem_iUnion₂.mpr ⟨x, ⟨hx, hxW⟩, mem_ball_self hδ_int⟩⟩
  obtain ⟨δ_cov, hδ_cov, hleb⟩ :=
    lebesgue_number_lemma_of_metric_sUnion hΩ.isCompact_closure hfam_open hfam_cover
  refine ⟨k, charts, δ_int, δ_cov, hδ_int, hδ_cov, hfr_sub,
    fun x hx hnot ↦ hK_ball x ⟨hx, hnot⟩, fun x hx ↦ ?_⟩
  obtain ⟨s, hs, hxs⟩ := hleb x hx
  rcases hs with rfl | ⟨i, rfl⟩
  · exact Or.inr (hxs.trans hW_int_sub)
  · exact Or.inl ⟨i, hxs⟩

end ChartConstruction

/-! ### Global Lipschitz and Hölder bounds on `C^{2,α}` domains -/

section GlobalLipschitz

/-- Global Lipschitz bound on a `C^{2,α}` domain: there exists `C > 0` depending only on `Ω`
such that every `C¹` function `g : E → F` on `Ω` with `‖g x‖ ≤ M` and `‖fderiv ℝ g x‖ ≤ M`
on `Ω` is `(C * M)`-Lipschitz on `Ω`. -/
theorem exists_lipschitzOnWith_of_contDiffOn_one {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {g : EuclideanSpace ℝ (Fin n) → F} {M : ℝ},
        0 ≤ M → ContDiffOn ℝ 1 g Ω →
        (∀ x ∈ Ω, ‖g x‖ ≤ M) → (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ M) →
        LipschitzOnWith (C * M).toNNReal g Ω := by
  obtain ⟨k, charts, δ_int, δ_cov, hδ_int, hδ_cov, -, -, hleb⟩ :=
    exists_finite_c2AlphaChart_cover hΩ
  set M_ch : ℝ := 1 + ∑ i : Fin k, (charts i).M ^ 2
  have hM_ch_ge1 : 1 ≤ M_ch := by
    have hsum : 0 ≤ ∑ i : Fin k, (charts i).M ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    linarith
  have hM_ch_ge : ∀ i : Fin k, (charts i).M ^ 2 ≤ M_ch := fun i ↦ by
    have hle : (charts i).M ^ 2 ≤ ∑ j : Fin k, (charts j).M ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin k ↦ (charts j).M ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
    linarith
  set C : ℝ := max (2 / δ_cov) M_ch
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos two_pos hδ_cov) (le_max_left _ _)
  refine ⟨C, hC_pos, fun {F} _ _ {g M} hM hg hgb hgd ↦ ?_⟩
  have hCM : 0 ≤ C * M := mul_nonneg hC_pos.le hM
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [Real.coe_toNNReal _ hCM]
  by_cases hdist : dist x y < δ_cov
  · rcases hleb x (subset_closure hx) with ⟨i, hi⟩ | hint
    · set c := charts i
      have hx_sub : x ∈ c.subDomain c.ρ := hi (mem_ball_self hδ_cov)
      have hy_sub : y ∈ c.subDomain c.ρ := hi (by rwa [mem_ball, dist_comm])
      set H : Set (EuclideanSpace ℝ (Fin n)) := ball 0 c.ρ ∩ {z | 0 < z ⟨0, hn⟩}
      have hH_conv : Convex ℝ H := (convex_ball 0 c.ρ).inter
        (convex_halfSpace_gt (coordCLM ⟨0, hn⟩).toLinearMap.isLinear 0)
      have hH_ball2 : H ⊆ ball 0 (2 * c.ρ) :=
        inter_subset_left.trans (ball_subset_ball (by linarith [c.hρ]))
      have hH_ΨΩ : MapsTo c.Ψ H Ω := fun z hz ↦ (c.mem_Ω_iff_pos (hH_ball2 hz)).mpr hz.2
      have hcomp_diff : ∀ z ∈ H, DifferentiableAt ℝ (g ∘ c.Ψ) z := fun z hz ↦
        ((hg.contDiffAt (hΩ.isOpen.mem_nhds (hH_ΨΩ hz))).differentiableAt one_ne_zero).comp z
          ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hH_ball2 hz))).differentiableAt two_ne_zero)
      have hcomp_bound : ∀ z ∈ H, ‖fderiv ℝ (g ∘ c.Ψ) z‖ ≤ M * c.M := fun z hz ↦ by
        rw [fderiv_comp z
          ((hg.contDiffAt (hΩ.isOpen.mem_nhds (hH_ΨΩ hz))).differentiableAt one_ne_zero)
          ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (hH_ball2 hz))).differentiableAt two_ne_zero)]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hgd _ (hH_ΨΩ hz)) (c.hΨ_d1 z (hH_ball2 hz)) (norm_nonneg _) hM)
      have hΦxH : c.Φ x ∈ H := ⟨hx_sub.2, (c.hmem x hx_sub.1).mp hx⟩
      have hΦyH : c.Φ y ∈ H := ⟨hy_sub.2, (c.hmem y hy_sub.1).mp hy⟩
      have hmvt := hH_conv.norm_image_sub_le_of_norm_fderiv_le hcomp_diff hcomp_bound hΦyH hΦxH
      have hlipΦ := c.hΦ_lip.dist_le_mul x hx_sub.1 y hy_sub.1
      rw [Real.coe_toNNReal c.M (by linarith [c.hM])] at hlipΦ
      have hgx : (g ∘ c.Ψ) (c.Φ x) = g x := by simp only [Function.comp_apply, c.hLeft hx_sub.1]
      have hgy : (g ∘ c.Ψ) (c.Φ y) = g y := by simp only [Function.comp_apply, c.hLeft hy_sub.1]
      rw [hgx, hgy, ← dist_eq_norm, ← dist_eq_norm] at hmvt
      have hMc : c.M ^ 2 ≤ C := (hM_ch_ge i).trans (le_max_right _ _)
      calc dist (g x) (g y) ≤ M * c.M * dist (c.Φ x) (c.Φ y) := hmvt
        _ ≤ M * c.M * (c.M * dist x y) :=
            mul_le_mul_of_nonneg_left hlipΦ (mul_nonneg hM (by linarith [c.hM]))
        _ = c.M ^ 2 * M * dist x y := by ring
        _ ≤ C * M * dist x y := by gcongr
    · have hball_Ω : ball x δ_cov ⊆ Ω := fun z hz ↦ hint hz (mem_closedBall_self hδ_int.le)
      have hdiff : ∀ z ∈ ball x δ_cov, DifferentiableAt ℝ g z := fun z hz ↦
        (hg.contDiffAt (hΩ.isOpen.mem_nhds (hball_Ω hz))).differentiableAt one_ne_zero
      have hmvt := (convex_ball x δ_cov).norm_image_sub_le_of_norm_fderiv_le hdiff
        (fun z hz ↦ hgd z (hball_Ω hz)) (by rwa [mem_ball, dist_comm]) (mem_ball_self hδ_cov)
      rw [← dist_eq_norm, ← dist_eq_norm] at hmvt
      have h1C : 1 ≤ C := hM_ch_ge1.trans (le_max_right _ _)
      calc dist (g x) (g y) ≤ M * dist x y := hmvt
        _ = 1 * M * dist x y := by ring
        _ ≤ C * M * dist x y := by gcongr
  · push Not at hdist
    calc dist (g x) (g y) = ‖g x - g y‖ := dist_eq_norm _ _
      _ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add (hgb x hx) (hgb y hy)
      _ = (2 / δ_cov) * M * δ_cov := by field_simp; ring
      _ ≤ C * M * dist x y := by
          have h2C : 2 / δ_cov ≤ C := le_max_left _ _
          gcongr

/-- Global `α`-Hölder bound on a bounded `C^{2,α}` domain for `C¹` functions with bounded values
and first derivatives (`α ≤ 1`). -/
theorem exists_holderOnWith_of_contDiffOn_one {n : ℕ} {hn : 0 < n} {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
        {g : EuclideanSpace ℝ (Fin n) → F} {M : ℝ},
        0 ≤ M → ContDiffOn ℝ 1 g Ω →
        (∀ x ∈ Ω, ‖g x‖ ≤ M) → (∀ x ∈ Ω, ‖fderiv ℝ g x‖ ≤ M) →
        HolderOnWith (C * M).toNNReal α g Ω := by
  obtain ⟨C₁, hC₁, hlip⟩ := exists_lipschitzOnWith_of_contDiffOn_one hΩ
  set D : ℝ := Metric.diam Ω + 1
  have hD_pos : 0 < D := by linarith [Metric.diam_nonneg (s := Ω)]
  set C : ℝ := C₁ * D ^ ((1 : ℝ) - α)
  have hC_pos : 0 < C := mul_pos hC₁ (Real.rpow_pos_of_pos hD_pos _)
  refine ⟨C, hC_pos, fun {F} _ _ {g M} hM hg hgb hgd ↦ ?_⟩
  have hL := hlip hM hg hgb hgd
  have hHolder := hL.holderOnWith.of_le (D := D.toNNReal) (fun x hx y hy ↦ by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal D hD_pos.le]
    exact ENNReal.ofReal_le_ofReal ((Metric.dist_le_diam_of_mem hΩ.isBounded hx hy).trans
      (by linarith))) hα1
  refine hHolder.mono_const ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_rpow,
    Real.coe_toNNReal _ (mul_nonneg hC₁.le hM), Real.coe_toNNReal _ hD_pos.le,
    Real.coe_toNNReal _ (mul_nonneg hC_pos.le hM), NNReal.coe_one]
  exact le_of_eq (by ring)

end GlobalLipschitz

/-! ### Global `C^{2,α}` interpolation inequality on `C^{2,α}` domains -/

section GlobalInterpolation

/-- Three-point one-sided second-order interpolation along a segment `[x, x + 2η • w] ⊆ Ω`:
controls `|Du(x) w|` and `|D²u(x)(w, w)|` in terms of `M₀ = sup |u|` and `H = [D²u]_α` without
requiring a priori bounds on `Du` or `D²u`. -/
private lemma directional_c2alpha_interpolation {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {α H : ℝ≥0} (hα1 : α ≤ 1) (hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) Ω)
    {M₀ : ℝ} (hM₀ : ∀ z ∈ Ω, |u z| ≤ M₀)
    {x w : EuclideanSpace ℝ (Fin n)} {η : ℝ} (hη : 0 < η)
    (hseg : segment ℝ x (x + (2 * η) • w) ⊆ Ω) :
    |fderiv ℝ u x w| ≤ 4 * M₀ / η + 6 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (1 + (α : ℝ)) ∧
    |fderiv ℝ (fderiv ℝ u) x w w| ≤
      4 * M₀ / η ^ 2 + 10 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (α : ℝ) := by
  have hd1 : ∀ z ∈ Ω, HasFDerivWithinAt u (fderiv ℝ u z) Ω z := fun z hz ↦
    ((hu.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt
  have hd2 : ∀ z ∈ Ω, HasFDerivWithinAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) z) Ω z := fun z hz ↦
    ((hu.contDiffAt (hΩ.mem_nhds hz)).hasFDerivAt_fderiv le_rfl).hasFDerivWithinAt
  have hH' : HolderOnWith H α (fderiv ℝ (fderiv ℝ u)) Ω :=
    (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).2 hH
  have hx_mem : x ∈ Ω := hseg (left_mem_segment ℝ _ _)
  have hseg1 : segment ℝ x (x + η • w) ⊆ Ω := by
    have hmid : x + η • w ∈ segment ℝ x (x + (2 * η) • w) := by
      rw [segment_eq_image']
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only
      have hhalf : (1 / 2 : ℝ) * (2 * η) = η := by ring
      rw [add_sub_cancel_left, smul_smul, hhalf]
    exact ((convex_segment x (x + (2 * η) • w)).segment_subset
      (left_mem_segment ℝ _ _) hmid).trans hseg
  have h1 := hH'.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2 hseg1
  have h2 := hH'.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2 hseg
  simp only [Real.norm_eq_abs, smul_eq_mul, map_smul, smul_apply] at h1 h2
  have hnorm1 : ‖η • w‖ ^ (2 + (α : ℝ)) = η ^ (2 + (α : ℝ)) * ‖w‖ ^ (2 + (α : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg hη.le, Real.mul_rpow hη.le (norm_nonneg w)]
  have hnorm2 : ‖(2 * η) • w‖ ^ (2 + (α : ℝ)) =
      (2 : ℝ) ^ (2 + (α : ℝ)) * η ^ (2 + (α : ℝ)) * ‖w‖ ^ (2 + (α : ℝ)) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
      Real.mul_rpow (by norm_num) (mul_nonneg hη.le (norm_nonneg w)),
      Real.mul_rpow hη.le (norm_nonneg w), mul_assoc]
  rw [hnorm1] at h1
  rw [hnorm2] at h2
  have h2pow : (2 : ℝ) ^ (2 + (α : ℝ)) ≤ 8 := by
    have hle : (2 : ℝ) ^ (2 + (α : ℝ)) ≤ (2 : ℝ) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [show (α : ℝ) ≤ 1 from hα1])
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    linarith
  have hM1 : |u (x + η • w)| ≤ M₀ := hM₀ _ (hseg1 (right_mem_segment ℝ _ _))
  have hM2 : |u (x + (2 * η) • w)| ≤ M₀ := hM₀ _ (hseg (right_mem_segment ℝ _ _))
  have hM0 : |u x| ≤ M₀ := hM₀ x hx_mem
  set E₁ : ℝ := u (x + η • w) - u x - η * fderiv ℝ u x w -
    (2 : ℝ)⁻¹ * (η * (η * fderiv ℝ (fderiv ℝ u) x w w))
  set E₂ : ℝ := u (x + (2 * η) • w) - u x - 2 * η * fderiv ℝ u x w -
    (2 : ℝ)⁻¹ * (2 * η * (2 * η * fderiv ℝ (fderiv ℝ u) x w w))
  have hE1 : |E₁| ≤ H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (2 + (α : ℝ)) := by
    refine h1.trans_eq ?_; ring
  have hE2 : |E₂| ≤ 8 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (2 + (α : ℝ)) := by
    have h2' : |E₂| ≤ H * (8 * η ^ (2 + (α : ℝ)) * ‖w‖ ^ (2 + (α : ℝ))) := h2.trans (by gcongr)
    refine h2'.trans_eq ?_; ring
  have hid2 : η ^ 2 * fderiv ℝ (fderiv ℝ u) x w w =
      u (x + (2 * η) • w) - 2 * u (x + η • w) + u x - (E₂ - 2 * E₁) := by
    simp only [E₁, E₂]; ring
  have h2_raw : η ^ 2 * |fderiv ℝ (fderiv ℝ u) x w w| ≤
      4 * M₀ + 10 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (2 + (α : ℝ)) := by
    rw [← abs_of_pos (sq_pos_of_pos hη), ← abs_mul, hid2]
    have htri1 := abs_sub (u (x + (2 * η) • w) - 2 * u (x + η • w) + u x) (E₂ - 2 * E₁)
    have htri2 := abs_add_le (u (x + (2 * η) • w) - 2 * u (x + η • w)) (u x)
    have htri3 := abs_sub (u (x + (2 * η) • w)) (2 * u (x + η • w))
    have htri4 := abs_sub E₂ (2 * E₁)
    rw [abs_mul, abs_two] at htri3 htri4
    linarith
  have hrpow2 : η ^ (2 + (α : ℝ)) = η ^ 2 * η ^ (α : ℝ) := by
    rw [Real.rpow_add hη, Real.rpow_two]
  have hrpow1 : η ^ (2 + (α : ℝ)) = η * η ^ (1 + (α : ℝ)) := by
    rw [show (2 : ℝ) + α = 1 + (1 + (α : ℝ)) by ring, Real.rpow_add hη, Real.rpow_one]
  have hd2_bound : |fderiv ℝ (fderiv ℝ u) x w w| ≤
      4 * M₀ / η ^ 2 + 10 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (α : ℝ) := by
    have h2' := h2_raw
    rw [hrpow2] at h2'
    rw [div_add' _ _ _ (sq_pos_of_pos hη).ne', le_div_iff₀ (sq_pos_of_pos hη)]
    linarith
  have hid1 : η * fderiv ℝ u x w =
      u (x + η • w) - u x - (2 : ℝ)⁻¹ * (η ^ 2 * fderiv ℝ (fderiv ℝ u) x w w) - E₁ := by
    simp only [E₁]; ring
  have h1_raw : η * |fderiv ℝ u x w| ≤
      4 * M₀ + 6 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (2 + (α : ℝ)) := by
    rw [show η * |fderiv ℝ u x w| = |η * fderiv ℝ u x w| by rw [abs_mul, abs_of_pos hη], hid1]
    have htri1 := abs_sub
      (u (x + η • w) - u x - (2 : ℝ)⁻¹ * (η ^ 2 * fderiv ℝ (fderiv ℝ u) x w w)) E₁
    have htri2 := abs_sub (u (x + η • w) - u x)
      ((2 : ℝ)⁻¹ * (η ^ 2 * fderiv ℝ (fderiv ℝ u) x w w))
    have htri3 := abs_sub (u (x + η • w)) (u x)
    have habs_inv : |(2 : ℝ)⁻¹ * (η ^ 2 * fderiv ℝ (fderiv ℝ u) x w w)| =
        (2 : ℝ)⁻¹ * (η ^ 2 * |fderiv ℝ (fderiv ℝ u) x w w|) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹), abs_mul,
        abs_of_pos (sq_pos_of_pos hη)]
    rw [habs_inv] at htri2
    linarith
  have hd1_bound : |fderiv ℝ u x w| ≤
      4 * M₀ / η + 6 * H * ‖w‖ ^ (2 + (α : ℝ)) * η ^ (1 + (α : ℝ)) := by
    rw [hrpow1] at h1_raw
    rw [div_add' _ _ _ hη.ne', le_div_iff₀ hη]
    linarith
  exact ⟨hd1_bound, hd2_bound⟩

/-- Polarization bound for a symmetric continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ`:
if `|B v v| ≤ K` for all unit vectors `‖v‖ = 1`, then `‖B‖ ≤ 3 * K`. -/
private lemma opNorm_le_of_symmetric_diag {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsym : ∀ v w, B v w = B w v)
    {K : ℝ} (hK : 0 ≤ K) (hdiag : ∀ v : E, ‖v‖ = 1 → |B v v| ≤ K) : ‖B‖ ≤ 3 * K := by
  have hquad : ∀ v : E, |B v v| ≤ K * ‖v‖ ^ 2 := fun v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set u : E := ‖v‖⁻¹ • v
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne']
      have hB : B v v = ‖v‖ ^ 2 * B u u := by
        simp only [u, map_smul, smul_apply, smul_eq_mul]
        field_simp [hnv.ne']
      rw [hB, abs_mul, abs_of_pos (sq_pos_of_pos hnv), mul_comm]
      exact mul_le_mul_of_nonneg_right (hdiag u hu) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun v hv ↦ ?_
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun w hw ↦ ?_
  have hpol : B v w = (B (v + w) (v + w) - B v v - B w w) / 2 := by
    simp only [map_add, add_apply, hsym w v]
    ring
  rw [Real.norm_eq_abs, hpol, abs_div, abs_two]
  have hvw : ‖v + w‖ ≤ 2 := (norm_add_le v w).trans (by rw [hv, hw]; norm_num)
  have hvw2 : ‖v + w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (v + w)]
  have h1 : |B (v + w) (v + w)| ≤ 4 * K :=
    (hquad (v + w)).trans (by nlinarith)
  have h2 : |B v v| ≤ K := hdiag v hv
  have h3 : |B w w| ≤ K := hdiag w hw
  have htri1 := abs_sub (B (v + w) (v + w) - B v v) (B w w)
  have htri2 := abs_sub (B (v + w) (v + w)) (B v v)
  linarith

/-- Local inward cone property at a boundary point `x₀ ∈ frontier Ω` of a `C^{2,α}` domain. -/
private lemma exists_inward_cone_at_frontier {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (δ c_cone : ℝ) (ν : EuclideanSpace ℝ (Fin n)),
      0 < δ ∧ 1 ≤ c_cone ∧ 0 < ‖ν‖ ∧
      ∀ x ∈ Ω ∩ ball x₀ δ, ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        segment ℝ x (x + δ • (e + c_cone • ν)) ⊆ Ω := by
  obtain ⟨ch, hch⟩ := exists_c2AlphaChart hΩ hx₀
  subst hch
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  let ν : EuclideanSpace ℝ (Fin n) := fderiv ℝ ch.Ψ 0 e₀
  have h2ρ : 0 < 2 * ch.ρ := mul_pos two_pos ch.hρ
  have hcomp_id : (fderiv ℝ ch.Φ ch.x₀).comp (fderiv ℝ ch.Ψ 0) = ContinuousLinearMap.id ℝ _ := by
    have hev : id =ᶠ[𝓝 0] ch.Φ ∘ ch.Ψ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self h2ρ)) fun y hy ↦
        (ch.hRight hy).symm
    have hΦd : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ 0)) (ch.Ψ 0) := by
      rw [ch.hΨ0]
      exact ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds ch.hx₀U)).differentiableAt
        two_ne_zero).hasFDerivAt
    have hΨd : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ 0) 0 :=
      ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self h2ρ))).differentiableAt
        two_ne_zero).hasFDerivAt
    have h1 := (hΦd.comp 0 hΨd).congr_of_eventuallyEq hev
    rw [ch.hΨ0] at h1
    exact h1.unique (hasFDerivAt_id 0)
  have hDΦν : fderiv ℝ ch.Φ ch.x₀ ν = e₀ := by
    have h := congrArg (fun L : _ →L[ℝ] _ ↦ L e₀) hcomp_id
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ν] using h
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h1 : e₀ = 0 := by rw [← hDΦν, h0, map_zero]
    have h2 : e₀ ⟨0, hn⟩ = 1 := single_one_apply_self ⟨0, hn⟩
    rw [h1] at h2
    norm_num at h2
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.mpr hν_ne
  let p₀ := coordCLM (n := n) ⟨0, hn⟩
  have hcont : ContinuousAt (fun x ↦ p₀ (fderiv ℝ ch.Φ x ν)) ch.x₀ :=
    p₀.continuous.continuousAt.comp
      ((((ch.hΦ_cd.fderiv_of_isOpen ch.hU (m := 1) le_rfl).continuousOn.continuousAt
        (ch.hU.mem_nhds ch.hx₀U))).clm_apply continuousAt_const)
  have hval : p₀ (fderiv ℝ ch.Φ ch.x₀ ν) = 1 := by
    rw [hDΦν, coordCLM_apply]; exact single_one_apply_self ⟨0, hn⟩
  have hnhds : ch.U ∩ {x | (1 / 2 : ℝ) < p₀ (fderiv ℝ ch.Φ x ν)} ∈ 𝓝 ch.x₀ :=
    Filter.inter_mem (ch.hU.mem_nhds ch.hx₀U)
      (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hval]; norm_num)))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hnhds
  set c_cone : ℝ := 2 * ch.M + 1
  have hc_cone : 1 ≤ c_cone := by linarith [ch.hM]
  set δ : ℝ := R / (2 * (1 + c_cone * ‖ν‖ + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, c_cone, ν, hδ, hc_cone, hν_pos, fun x ⟨hxΩ, hxB⟩ e he z hz ↦ ?_⟩
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  set w : EuclideanSpace ℝ (Fin n) := e + c_cone • ν
  have hw_norm : ‖w‖ ≤ 1 + c_cone * ‖ν‖ := by
    calc ‖w‖ ≤ ‖e‖ + ‖c_cone • ν‖ := norm_add_le _ _
      _ = ‖e‖ + c_cone * ‖ν‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      _ ≤ 1 + c_cone * ‖ν‖ := by gcongr
  have hseg_R : ∀ s ∈ Icc (0 : ℝ) t, x + (s * δ) • w ∈ ball ch.x₀ R := fun s hs ↦ by
    rw [mem_ball] at hxB ⊢
    have hs1 : s ≤ 1 := hs.2.trans ht1
    have hstep : ‖(s * δ) • w‖ ≤ δ * (1 + c_cone * ‖ν‖) := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 hδ.le)]
      calc s * δ * ‖w‖ ≤ 1 * δ * (1 + c_cone * ‖ν‖) := by gcongr
        _ = δ * (1 + c_cone * ‖ν‖) := by ring
    have hdenom : 0 < 1 + c_cone * ‖ν‖ + 1 := by positivity
    have hδ_half : δ * (1 + c_cone * ‖ν‖) ≤ R / 2 := by
      have heq : δ * (1 + c_cone * ‖ν‖) =
          (R / 2) * ((1 + c_cone * ‖ν‖) / (1 + c_cone * ‖ν‖ + 1)) := by
        simp only [δ]; field_simp
      rw [heq]
      exact mul_le_of_le_one_right (half_pos hR).le ((div_le_one hdenom).mpr (by linarith))
    have hδ_lt_half : δ ≤ R / 2 := by
      rw [show δ = R / (2 * (1 + c_cone * ‖ν‖ + 1)) from rfl]
      exact div_le_div_of_nonneg_left hR.le two_pos (by nlinarith)
    calc dist (x + (s * δ) • w) ch.x₀
        ≤ dist (x + (s * δ) • w) x + dist x ch.x₀ := dist_triangle _ _ _
      _ = ‖(s * δ) • w‖ + dist x ch.x₀ := by rw [dist_self_add_left]
      _ < δ * (1 + c_cone * ‖ν‖) + δ := add_lt_add_of_le_of_lt hstep hxB
      _ ≤ R / 2 + R / 2 := add_le_add hδ_half hδ_lt_half
      _ = R := by ring
  let γ : ℝ → ℝ := fun s ↦ p₀ (ch.Φ (x + (s * δ) • w))
  have hγ_deriv : ∀ s ∈ Icc (0 : ℝ) t,
      HasDerivAt γ (δ * p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) w)) s := fun s hs ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x + (r * δ) • w) (δ • w) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r * δ) δ s := by
        simpa only [one_mul] using (hasDerivAt_id' s).mul_const δ
      exact (h1.smul_const w).const_add x
    have hΦd : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (x + (s * δ) • w)) (x + (s * δ) • w) :=
      ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (hRsub (hseg_R s hs)).1)).differentiableAt
        two_ne_zero).hasFDerivAt
    have hΦline : HasDerivAt (fun r : ℝ ↦ ch.Φ (x + (r * δ) • w))
        (fderiv ℝ ch.Φ (x + (s * δ) • w) (δ • w)) s :=
      hΦd.comp_hasDerivAt s hline
    have hcomp : HasDerivAt γ (p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) (δ • w))) s :=
      (p₀.hasFDerivAt (x := ch.Φ (x + (s * δ) • w))).comp_hasDerivAt s hΦline
    simpa only [map_smul, smul_eq_mul] using hcomp
  have hγ_pos : ∀ s ∈ Icc (0 : ℝ) t, 0 ≤ δ * p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) w) := fun s hs ↦ by
    have hmemR := hRsub (hseg_R s hs)
    have hν_gt : (1 / 2 : ℝ) < p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) ν) := hmemR.2
    have he_le : |p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) e)| ≤ ch.M := by
      rw [← Real.norm_eq_abs]
      calc ‖p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) e)‖
          ≤ ‖p₀‖ * ‖fderiv ℝ ch.Φ (x + (s * δ) • w) e‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * (‖fderiv ℝ ch.Φ (x + (s * δ) • w)‖ * ‖e‖) :=
            mul_le_mul (norm_coordCLM_le _) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              zero_le_one
        _ ≤ 1 * (ch.M * 1) := by
            have hd1 := ch.hΦ_d1 _ hmemR.1
            have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
            gcongr
        _ = ch.M := by ring
    have hpw : (1 / 2 : ℝ) ≤ p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) w) := by
      simp only [w, map_add, map_smul, smul_eq_mul]
      have hlow : -ch.M ≤ p₀ (fderiv ℝ ch.Φ (x + (s * δ) • w) e) := (abs_le.mp he_le).1
      nlinarith [ch.hM]
    exact mul_nonneg hδ.le (by linarith)
  have hγ_mono : γ 0 ≤ γ t :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hγ_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hγ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [(hγ_deriv s (interior_subset hs)).deriv]
        exact hγ_pos s (interior_subset hs))
      (left_mem_Icc.mpr ht0) (right_mem_Icc.mpr ht0) ht0
  have hz_memR := hRsub (hseg_R t (right_mem_Icc.mpr ht0))
  have hx_memR := hRsub (hseg_R 0 (left_mem_Icc.mpr ht0))
  have hγ0_pos : 0 < γ 0 := by
    have hxU : x ∈ ch.U := by simpa only [zero_mul, zero_smul, add_zero] using hx_memR.1
    change 0 < (ch.Φ (x + (0 * δ) • w)) ⟨0, hn⟩
    rw [zero_mul, zero_smul, add_zero]
    exact (ch.hmem x hxU).mp hxΩ
  have hγt_pos : 0 < (ch.Φ (x + (t * δ) • w)) ⟨0, hn⟩ := lt_of_lt_of_le hγ0_pos hγ_mono
  have hpt : x + t • (x + δ • w - x) = x + (t * δ) • w := by
    rw [add_sub_cancel_left, smul_smul]
  dsimp only
  rw [hpt]
  exact (ch.hmem _ hz_memR.1).mpr hγt_pos

/-- **Global `C^{2,α}` interpolation inequality on a `C^{2,α}` domain `Ω`.** For `0 < α ≤ 1` and
every `ε > 0`, there exists `C > 0` (depending only on `Ω`, `α`, `ε`) such that every `u ∈ C²(Ω)`
bounded by `M₀` on `Ω` with `D²u` `(H, α)`-Hölder on `Ω` satisfies
`‖Du(x)‖ ≤ ε * H + C * M₀` and `‖D²u(x)‖ ≤ ε * H + C * M₀` for all `x ∈ Ω`. -/
theorem exists_global_c2alpha_interpolation {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α ≤ 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {u : EuclideanSpace ℝ (Fin n) → ℝ} {M₀ : ℝ} {H : ℝ≥0},
        ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, |u x| ≤ M₀) →
        HolderOnWith H α (iteratedFDeriv ℝ 2 u) Ω →
        ∀ x ∈ Ω, ‖fderiv ℝ u x‖ ≤ ε * H + C * M₀ ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ ε * H + C * M₀ := by
  choose δ_fn c_fn ν_fn hδ_fn hc_fn hν_fn hcone_fn using
    fun x₀ : frontier Ω ↦ exists_inward_cone_at_frontier hΩ x₀.2
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨t, ht⟩ := hfr_compact.elim_finite_subcover
    (fun x : frontier Ω ↦ ball x.1 (δ_fn x))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hδ_fn ⟨x, hx⟩)⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hz⟩ := frontier_nonempty_of_isC2AlphaDomain hΩ
    obtain ⟨y, hy, _⟩ := mem_iUnion₂.mp (ht hz)
    exact ⟨y, hy⟩
  set W_bdry : Set (EuclideanSpace ℝ (Fin n)) := ⋃ x ∈ t, ball x.1 (δ_fn x)
  have hW_open : IsOpen W_bdry := isOpen_biUnion fun _ _ ↦ isOpen_ball
  set K_int : Set (EuclideanSpace ℝ (Fin n)) := closure Ω \ W_bdry
  have hK_compact : IsCompact K_int := hΩ.isCompact_closure.diff hW_open
  have hK_sub_Ω : K_int ⊆ Ω := fun x hx ↦ by
    by_contra hxΩ
    exact hx.2 (ht (by rw [frontier, hΩ.isOpen.interior_eq]; exact ⟨hx.1, hxΩ⟩))
  have hδ_int_ex : ∃ δ_int > 0, ∀ x ∈ K_int, closedBall x (2 * δ_int) ⊆ Ω := by
    by_cases hKne : K_int.Nonempty
    · obtain ⟨r, hr, hrsub⟩ := hK_compact.exists_thickening_subset_open hΩ.isOpen hK_sub_Ω
      refine ⟨r / 4, by positivity, fun x hx z hz ↦ hrsub ?_⟩
      rw [mem_thickening_iff]
      exact ⟨x, hx, (mem_closedBall.mp hz).trans_lt (by linarith)⟩
    · rw [not_nonempty_iff_eq_empty] at hKne
      exact ⟨1, zero_lt_one, fun x hx ↦ (by rw [hKne] at hx; exact hx.elim)⟩
  obtain ⟨δ_int, hδ_int, hK_ball⟩ := hδ_int_ex
  set A_max : ℝ := 1 + ∑ x ∈ t, (1 + c_fn x * ‖ν_fn x‖) ^ 3
  have hA_ge1 : 1 ≤ A_max := by
    have : 0 ≤ ∑ x ∈ t, (1 + c_fn x * ‖ν_fn x‖) ^ 3 :=
      Finset.sum_nonneg fun x _ ↦ pow_nonneg (by nlinarith [hc_fn x, hν_fn x]) 3
    linarith
  have hA_cone : ∀ x ∈ t, (1 + c_fn x * ‖ν_fn x‖) ^ 3 ≤ A_max := fun x hx ↦ by
    have hle : (1 + c_fn x * ‖ν_fn x‖) ^ 3 ≤ ∑ y ∈ t, (1 + c_fn y * ‖ν_fn y‖) ^ 3 :=
      Finset.single_le_sum (f := fun y : frontier Ω ↦ (1 + c_fn y * ‖ν_fn y‖) ^ 3)
        (fun y _ ↦ pow_nonneg (by nlinarith [hc_fn y, hν_fn y]) 3) hx
    linarith
  set δ_min : ℝ := min δ_int (t.inf' ht_ne fun x ↦ δ_fn x / 2)
  have hδ_min_pos : 0 < δ_min := lt_min hδ_int (by
    rw [Finset.lt_inf'_iff]
    exact fun x _ ↦ half_pos (hδ_fn x))
  have hδ_min_int : δ_min ≤ δ_int := min_le_left _ _
  have hδ_min_bdry : ∀ x ∈ t, 2 * δ_min ≤ δ_fn x := fun x hx ↦ by
    have hle : δ_min ≤ δ_fn x / 2 := (min_le_right _ _).trans (Finset.inf'_le _ hx)
    linarith
  set K_coeff : ℝ := 60 * A_max
  have hK_pos : 0 < K_coeff := by positivity
  set η : ℝ := min (min 1 δ_min) ((ε / K_coeff) ^ ((α : ℝ)⁻¹))
  have hη_pos : 0 < η := lt_min (lt_min zero_lt_one hδ_min_pos)
    (Real.rpow_pos_of_pos (div_pos hε hK_pos) _)
  have hη_le1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_leδ : η ≤ δ_min := (min_le_left _ _).trans (min_le_right _ _)
  have hη_eps : K_coeff * η ^ (α : ℝ) ≤ ε := by
    have hle : η ≤ (ε / K_coeff) ^ ((α : ℝ)⁻¹) := min_le_right _ _
    have hrpow : η ^ (α : ℝ) ≤ ((ε / K_coeff) ^ ((α : ℝ)⁻¹)) ^ (α : ℝ) :=
      Real.rpow_le_rpow hη_pos.le hle α.coe_nonneg
    rw [← Real.rpow_mul (div_pos hε hK_pos).le, inv_mul_cancel₀ (NNReal.coe_pos.mpr hα).ne',
      Real.rpow_one] at hrpow
    calc K_coeff * η ^ (α : ℝ) ≤ K_coeff * (ε / K_coeff) := by gcongr
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  set C : ℝ := 24 * A_max / η ^ 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {u M₀ H} hu hM₀ hH x hxΩ ↦ ?_⟩
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (u x)).trans (hM₀ x hxΩ)
  have hη_pow : η ^ (1 + (α : ℝ)) ≤ η ^ (α : ℝ) := by
    rw [Real.rpow_add hη_pos, Real.rpow_one]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hη_pos.le _) hη_le1
  have hM_div : 1 / η ≤ 1 / η ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hη_pos) (by nlinarith)
  by_cases hxW : x ∈ W_bdry
  · obtain ⟨p, hpt, hxp⟩ := mem_iUnion₂.mp hxW
    set c := c_fn p
    set ν := ν_fn p
    have hc : 1 ≤ c := hc_fn p
    have hν : 0 < ‖ν‖ := hν_fn p
    have hδp : 0 < δ_fn p := hδ_fn p
    have h2η_le : 2 * η ≤ δ_fn p :=
      (mul_le_mul_of_nonneg_left hη_leδ two_pos.le).trans (hδ_min_bdry p hpt)
    have hseg_dir : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        segment ℝ x (x + (2 * η) • (e + c • ν)) ⊆ Ω := fun e he ↦ by
      have hfull := hcone_fn p x ⟨hxΩ, hxp⟩ e he
      have hend : x + (2 * η) • (e + c • ν) ∈ segment ℝ x (x + δ_fn p • (e + c • ν)) := by
        rw [segment_eq_image']
        refine ⟨(2 * η) / δ_fn p, ⟨div_nonneg (by positivity) hδp.le,
          (div_le_one hδp).mpr h2η_le⟩, ?_⟩
        dsimp only
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hδp.ne']
      exact ((convex_segment x (x + δ_fn p • (e + c • ν))).segment_subset
        (left_mem_segment ℝ _ _) hend).trans hfull
    have hnorm_w : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ ≤ 1 →
        ‖e + c • ν‖ ^ (2 + (α : ℝ)) ≤ A_max := fun e he ↦ by
      have h1 : ‖e + c • ν‖ ≤ 1 + c * ‖ν‖ := by
        calc ‖e + c • ν‖ ≤ ‖e‖ + ‖c • ν‖ := norm_add_le _ _
          _ = ‖e‖ + c * ‖ν‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith)]
          _ ≤ 1 + c * ‖ν‖ := by gcongr
      have hge1 : 1 ≤ 1 + c * ‖ν‖ := by nlinarith
      calc ‖e + c • ν‖ ^ (2 + (α : ℝ))
          ≤ (1 + c * ‖ν‖) ^ (2 + (α : ℝ)) := Real.rpow_le_rpow (norm_nonneg _) h1 (by positivity)
        _ ≤ (1 + c * ‖ν‖) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith [show (α : ℝ) ≤ 1 from hα1])
        _ = (1 + c * ‖ν‖) ^ 3 := by norm_cast
        _ ≤ A_max := hA_cone p hpt
    have h0 := directional_c2alpha_interpolation hΩ.isOpen hu hα1 hH hM₀ hη_pos
      (hseg_dir 0 (by simp))
    have h0_w : (0 : EuclideanSpace ℝ (Fin n)) + c • ν = c • ν := zero_add _
    rw [h0_w] at h0
    have h0_norm : ‖c • ν‖ ^ (2 + (α : ℝ)) ≤ A_max := by
      simpa only [zero_add] using hnorm_w 0 (by simp)
    have hM_term1 : 8 * M₀ / η ≤ C * M₀ := by
      have h1 : 8 * M₀ / η = 8 * (1 / η) * M₀ := by ring
      have h2 : C * M₀ = 24 * A_max * (1 / η ^ 2) * M₀ := by simp only [C]; ring
      rw [h1, h2]
      have h8 : 8 * (1 / η) ≤ 24 * A_max * (1 / η ^ 2) := by
        calc 8 * (1 / η) ≤ 8 * (1 / η ^ 2) := by gcongr
          _ ≤ 24 * A_max * (1 / η ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith [hA_ge1]) (by positivity)
      exact mul_le_mul_of_nonneg_right h8 hM₀_nn
    have hM_term2 : 8 * M₀ / η ^ 2 ≤ C * M₀ / 3 := by
      have h1 : 8 * M₀ / η ^ 2 = (8 / η ^ 2) * M₀ := by ring
      have h2 : C * M₀ / 3 = (8 * A_max / η ^ 2) * M₀ := by simp only [C]; ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [hA_ge1]) (sq_nonneg η)) hM₀_nn
    have hdir1 : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        |fderiv ℝ u x e| ≤ ε * H + C * M₀ := fun e he ↦ by
      have hp := directional_c2alpha_interpolation hΩ.isOpen hu hα1 hH hM₀ hη_pos
        (hseg_dir e he.le)
      have hwp : ‖e + c • ν‖ ^ (2 + (α : ℝ)) ≤ A_max := hnorm_w e he.le
      have htri : |fderiv ℝ u x e| ≤ |fderiv ℝ u x (e + c • ν)| + |fderiv ℝ u x (c • ν)| := by
        rw [show fderiv ℝ u x e = fderiv ℝ u x (e + c • ν) - fderiv ℝ u x (c • ν) by
          rw [map_add, add_sub_cancel_right]]
        exact abs_sub _ _
      have h1 : 6 * (H : ℝ) * ‖e + c • ν‖ ^ (2 + (α : ℝ)) * η ^ (1 + (α : ℝ)) ≤
          6 * H * A_max * η ^ (α : ℝ) := by gcongr
      have h2 : 6 * (H : ℝ) * ‖c • ν‖ ^ (2 + (α : ℝ)) * η ^ (1 + (α : ℝ)) ≤
          6 * H * A_max * η ^ (α : ℝ) := by gcongr
      have h3 : 12 * (H : ℝ) * A_max * η ^ (α : ℝ) ≤ ε * H := by
        have : 12 * A_max * η ^ (α : ℝ) ≤ ε := by
          have : 60 * A_max * η ^ (α : ℝ) ≤ ε := hη_eps
          nlinarith [Real.rpow_nonneg hη_pos.le (α : ℝ)]
        have hmul := mul_le_mul_of_nonneg_right this H.coe_nonneg
        linarith [show 12 * (H : ℝ) * A_max * η ^ (α : ℝ) =
          12 * A_max * η ^ (α : ℝ) * H by ring]
      have hMsum : 4 * M₀ / η + 4 * M₀ / η = 8 * M₀ / η := by ring
      linarith [hp.1, h0.1, hMsum]
    have hdir2 : ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        |fderiv ℝ (fderiv ℝ u) x e e| ≤ (ε * H + C * M₀) / 3 := fun e he ↦ by
      have hne : ‖-e‖ ≤ 1 := by rw [norm_neg]; exact he.le
      have hp := directional_c2alpha_interpolation hΩ.isOpen hu hα1 hH hM₀ hη_pos
        (hseg_dir e he.le)
      have hm := directional_c2alpha_interpolation hΩ.isOpen hu hα1 hH hM₀ hη_pos
        (hseg_dir (-e) hne)
      have hwp : ‖e + c • ν‖ ^ (2 + (α : ℝ)) ≤ A_max := hnorm_w e he.le
      have hwm : ‖-e + c • ν‖ ^ (2 + (α : ℝ)) ≤ A_max := hnorm_w (-e) hne
      have hpar : fderiv ℝ (fderiv ℝ u) x e e =
          (fderiv ℝ (fderiv ℝ u) x (e + c • ν) (e + c • ν) +
            fderiv ℝ (fderiv ℝ u) x (-e + c • ν) (-e + c • ν)) / 2 -
            fderiv ℝ (fderiv ℝ u) x (c • ν) (c • ν) := by
        simp only [map_add, map_neg, add_apply, neg_apply]
        ring
      have htri : |fderiv ℝ (fderiv ℝ u) x e e| ≤
          (|fderiv ℝ (fderiv ℝ u) x (e + c • ν) (e + c • ν)| +
            |fderiv ℝ (fderiv ℝ u) x (-e + c • ν) (-e + c • ν)|) / 2 +
            |fderiv ℝ (fderiv ℝ u) x (c • ν) (c • ν)| := by
        rw [hpar]
        have h1 := abs_sub
          ((fderiv ℝ (fderiv ℝ u) x (e + c • ν) (e + c • ν) +
            fderiv ℝ (fderiv ℝ u) x (-e + c • ν) (-e + c • ν)) / 2)
          (fderiv ℝ (fderiv ℝ u) x (c • ν) (c • ν))
        rw [abs_div, abs_two] at h1
        have h2 := abs_add_le
          (fderiv ℝ (fderiv ℝ u) x (e + c • ν) (e + c • ν))
          (fderiv ℝ (fderiv ℝ u) x (-e + c • ν) (-e + c • ν))
        linarith
      have h1 : 10 * (H : ℝ) * ‖e + c • ν‖ ^ (2 + (α : ℝ)) * η ^ (α : ℝ) ≤
          10 * H * A_max * η ^ (α : ℝ) := by gcongr
      have h2 : 10 * (H : ℝ) * ‖-e + c • ν‖ ^ (2 + (α : ℝ)) * η ^ (α : ℝ) ≤
          10 * H * A_max * η ^ (α : ℝ) := by gcongr
      have h3 : 10 * (H : ℝ) * ‖c • ν‖ ^ (2 + (α : ℝ)) * η ^ (α : ℝ) ≤
          10 * H * A_max * η ^ (α : ℝ) := by gcongr
      have h4 : 20 * (H : ℝ) * A_max * η ^ (α : ℝ) ≤ (ε / 3) * H := by
        have : 20 * A_max * η ^ (α : ℝ) ≤ ε / 3 := by
          have : 60 * A_max * η ^ (α : ℝ) ≤ ε := hη_eps
          linarith
        have hmul := mul_le_mul_of_nonneg_right this H.coe_nonneg
        linarith [show 20 * (H : ℝ) * A_max * η ^ (α : ℝ) =
          20 * A_max * η ^ (α : ℝ) * H by ring]
      have hMsum2 : (4 * M₀ / η ^ 2 + 4 * M₀ / η ^ 2) / 2 + 4 * M₀ / η ^ 2 = 8 * M₀ / η ^ 2 := by
        ring
      have hdiv3 : (ε / 3) * (H : ℝ) + C * M₀ / 3 = (ε * H + C * M₀) / 3 := by ring
      linarith [hp.2, hm.2, h0.2, hMsum2, hdiv3]
    refine ⟨ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun e he ↦ ?_, ?_⟩
    · rw [Real.norm_eq_abs]; exact hdir1 e he
    · rw [← norm_fderiv_fderiv_eq]
      have hsym : ∀ v w, fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
        fun v w ↦ (hu.contDiffAt (hΩ.isOpen.mem_nhds hxΩ)).isSymmSndFDerivAt (by norm_num) v w
      have hpol := opNorm_le_of_symmetric_diag (fderiv ℝ (fderiv ℝ u) x) hsym (by positivity) hdir2
      linarith
  · have hcb : closedBall x (2 * η) ⊆ Ω :=
      (closedBall_subset_closedBall (by linarith)).trans (hK_ball x ⟨subset_closure hxΩ, hxW⟩)
    have h1 := (hH.mono hcb).norm_fderiv_le_of_contDiffOn hΩ.isOpen hu hcb
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hM₀ y (hcb hy)) hη_pos
      (closedBall_subset_closedBall (by linarith))
    have h2 := (hH.mono hcb).norm_iteratedFDeriv_two_le_of_contDiffOn hΩ.isOpen hu hcb
      (fun y hy ↦ by rw [Real.norm_eq_abs]; exact hM₀ y (hcb hy)) hη_pos subset_rfl
    have hH_le : 3 * (H : ℝ) * η ^ (α : ℝ) ≤ ε * H := by
      have h3K : 3 ≤ K_coeff := by simp only [K_coeff]; linarith
      have : 3 * η ^ (α : ℝ) ≤ ε :=
        (mul_le_mul_of_nonneg_right h3K (Real.rpow_nonneg hη_pos.le _)).trans hη_eps
      have := mul_le_mul_of_nonneg_right this H.coe_nonneg
      linarith
    have hH_le1 : (H : ℝ) * η ^ (1 + (α : ℝ)) ≤ ε * H := by
      have : (H : ℝ) * η ^ (1 + (α : ℝ)) ≤ (H : ℝ) * η ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hη_pow H.coe_nonneg
      linarith [mul_nonneg H.coe_nonneg (Real.rpow_nonneg hη_pos.le (α : ℝ))]
    have hM_le2 : 2 * M₀ / η ^ 2 ≤ C * M₀ := by
      have h1' : 2 * M₀ / η ^ 2 = (2 / η ^ 2) * M₀ := by ring
      have h2' : C * M₀ = (24 * A_max / η ^ 2) * M₀ := by simp only [C]
      rw [h1', h2']
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith [hA_ge1]) (sq_nonneg η)) hM₀_nn
    have hM_le1 : M₀ / η ≤ C * M₀ := by
      have hstep1 : M₀ / η ≤ M₀ / η ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hM_div) hM₀_nn
      have hstep2 : M₀ / η ^ 2 ≤ 2 * M₀ / η ^ 2 := by
        rw [show 2 * M₀ / η ^ 2 = 2 * (M₀ / η ^ 2) by ring]
        linarith [div_nonneg hM₀_nn (sq_nonneg η)]
      linarith
    exact ⟨by linarith, by linarith⟩

end GlobalInterpolation

/-! ### Uniform exterior sphere condition, quadratic trapping, and Perron barriers -/

section ExteriorSphere

/-- **Uniform exterior sphere condition and quadratic boundary trapping** for every bounded
`C^{2,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 1`). -/
theorem exists_uniform_exterior_sphere_and_quadratic_trap {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∃ (r₀ K : ℝ), 0 < r₀ ∧ 1 ≤ K ∧
      ∀ x₀ ∈ frontier Ω, ∃ ν : EuclideanSpace ℝ (Fin n), ‖ν‖ = 1 ∧
        (∀ x ∈ closure Ω, x ≠ x₀ → r₀ < dist x (x₀ - r₀ • ν)) ∧
        (∀ x ∈ ball x₀ r₀, x ∈ closure Ω → -(K * ‖x - x₀‖ ^ 2) ≤ ⟪x - x₀, ν⟫) ∧
        (∀ x ∈ ball x₀ r₀, K * ‖x - x₀‖ ^ 2 < ⟪x - x₀, ν⟫ → x ∈ Ω) ∧
        (∀ x ∈ ball x₀ r₀, ⟪x - x₀, ν⟫ < -(K * ‖x - x₀‖ ^ 2) → x ∉ closure Ω) := by
  obtain ⟨k, charts, -, -, -, -, hfr_sub, -, -⟩ := exists_finite_c2AlphaChart_cover hΩ
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨δ_b, hδ_b, hleb_b⟩ := lebesgue_number_lemma_of_metric hfr_compact
    (fun i ↦ (charts i).isOpen_subDomain ((charts i).ρ / 2)) hfr_sub
  set M_max : ℝ := 1 + ∑ i : Fin k, (charts i).M
  have hM_ge : ∀ i : Fin k, (charts i).M ≤ M_max := fun i ↦ by
    have hle : (charts i).M ≤ ∑ j : Fin k, (charts j).M :=
      Finset.single_le_sum (f := fun j : Fin k ↦ (charts j).M)
        (fun j _ ↦ by linarith [(charts j).hM]) (Finset.mem_univ i)
    linarith
  have hM_ge1 : 1 ≤ M_max := by
    have : 0 ≤ ∑ i : Fin k, (charts i).M :=
      Finset.sum_nonneg fun i _ ↦ by linarith [(charts i).hM]
    linarith
  set K : ℝ := M_max ^ 2
  have hK1 : 1 ≤ K := by nlinarith
  set r₀ : ℝ := min (δ_b / 3) (1 / (4 * K))
  have hr₀ : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr₀_δ : r₀ < δ_b := (min_le_left _ _).trans_lt (by linarith)
  have hr₀_K : 2 * r₀ * K ≤ 1 / 2 := by
    have hle : r₀ ≤ 1 / (4 * K) := min_le_right _ _
    have hKpos : 0 < K := by linarith
    have := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * K)
    rw [show 2 * K * (1 / (4 * K)) = 1 / 2 by field_simp; ring] at this
    linarith
  refine ⟨r₀, K, hr₀, hK1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨i, hi⟩ := hleb_b x₀ hx₀
  set c := charts i
  have hball_U : ball x₀ δ_b ⊆ c.U := hi.trans (c.subDomain_subset _)
  have hx₀U : x₀ ∈ c.U := hball_U (mem_ball_self hδ_b)
  let p₀ := coordCLM (n := n) ⟨0, hn⟩
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ p₀ (c.Φ x)
  have hg_cd : ContDiffOn ℝ 2 g c.U := p₀.contDiff.comp_contDiffOn c.hΦ_cd
  have hgx₀ : g x₀ = 0 := (c.mem_frontier_iff_Φ_eq_zero hΩ.isOpen hx₀U).mp hx₀
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hΦx₀_ball : c.Φ x₀ ∈ ball 0 (2 * c.ρ) := c.hΦ_maps hx₀U
  have hcomp_id : (fderiv ℝ c.Φ x₀).comp (fderiv ℝ c.Ψ (c.Φ x₀)) = ContinuousLinearMap.id ℝ _ := by
    have hev : id =ᶠ[𝓝 (c.Φ x₀)] c.Φ ∘ c.Ψ :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hΦx₀_ball) fun y hy ↦ (c.hRight hy).symm
    have hΨ_at : HasFDerivAt c.Ψ (fderiv ℝ c.Ψ (c.Φ x₀)) (c.Φ x₀) :=
      ((c.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hΦx₀_ball)).differentiableAt
        two_ne_zero).hasFDerivAt
    have hΦ_at : HasFDerivAt c.Φ (fderiv ℝ c.Φ x₀) (c.Ψ (c.Φ x₀)) := by
      rw [c.hLeft hx₀U]
      exact ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds hx₀U)).differentiableAt
        two_ne_zero).hasFDerivAt
    exact ((hΦ_at.comp (c.Φ x₀) hΨ_at).congr_of_eventuallyEq hev).unique (hasFDerivAt_id (c.Φ x₀))
  have hDg_apply : ∀ x ∈ c.U, fderiv ℝ g x = p₀.comp (fderiv ℝ c.Φ x) := fun x hx ↦
    (p₀.hasFDerivAt.comp x
      ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds hx)).differentiableAt two_ne_zero).hasFDerivAt).fderiv
  set G : EuclideanSpace ℝ (Fin n) := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ g x₀)
  have hG_inner : ∀ v, ⟪v, G⟫ = fderiv ℝ g x₀ v := fun v ↦ by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply
  have hG_norm_eq : ‖G‖ = ‖fderiv ℝ g x₀‖ := LinearIsometryEquiv.norm_map _ _
  have hG_ge : 1 / c.M ≤ ‖G‖ := by
    have h1 : fderiv ℝ g x₀ (fderiv ℝ c.Ψ (c.Φ x₀) e₀) = 1 := by
      rw [hDg_apply x₀ hx₀U, ContinuousLinearMap.comp_apply]
      have h2 := congrArg (fun L : _ →L[ℝ] _ ↦ L e₀) hcomp_id
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h2
      rw [h2, coordCLM_apply]
      exact single_one_apply_self ⟨0, hn⟩
    have h2 : (1 : ℝ) ≤ ‖fderiv ℝ g x₀‖ * ‖fderiv ℝ c.Ψ (c.Φ x₀) e₀‖ := by
      rw [← h1]
      exact (le_abs_self _).trans (by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
    have h3 : ‖fderiv ℝ c.Ψ (c.Φ x₀) e₀‖ ≤ c.M := by
      calc ‖fderiv ℝ c.Ψ (c.Φ x₀) e₀‖
          ≤ ‖fderiv ℝ c.Ψ (c.Φ x₀)‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ c.M * 1 := by
            rw [norm_single_one]
            exact mul_le_mul_of_nonneg_right (c.hΨ_d1 _ hΦx₀_ball) zero_le_one
        _ = c.M := mul_one _
    rw [hG_norm_eq, div_le_iff₀ (by linarith [c.hM])]
    nlinarith [norm_nonneg (fderiv ℝ g x₀)]
  have hG_pos : 0 < ‖G‖ := lt_of_lt_of_le (div_pos one_pos (by linarith [c.hM])) hG_ge
  set ν : EuclideanSpace ℝ (Fin n) := ‖G‖⁻¹ • G
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hG_pos.le), inv_mul_cancel₀ hG_pos.ne']
  have hg_d2 : ∀ z ∈ ball x₀ δ_b, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ c.M := fun z hz ↦ by
    have hzU := hball_U hz
    have hfg : fderiv ℝ g =ᶠ[𝓝 z] fun w ↦ p₀.comp (fderiv ℝ c.Φ w) :=
      Filter.eventually_of_mem (c.hU.mem_nhds hzU) hDg_apply
    let compP₀ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ p₀
    have hderiv : HasFDerivAt (fun w ↦ p₀.comp (fderiv ℝ c.Φ w))
        (compP₀.comp (fderiv ℝ (fderiv ℝ c.Φ) z)) z :=
      (compP₀.hasFDerivAt (x := fderiv ℝ c.Φ z)).comp z
        ((c.hΦ_cd.contDiffAt (c.hU.mem_nhds hzU)).hasFDerivAt_fderiv le_rfl)
    rw [(hderiv.congr_of_eventuallyEq hfg).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hcompL : ‖compP₀‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
        calc ‖p₀.comp L‖ ≤ ‖p₀‖ * ‖L‖ := ContinuousLinearMap.opNorm_comp_le p₀ L
          _ ≤ 1 * ‖L‖ := mul_le_mul_of_nonneg_right (norm_coordCLM_le ⟨0, hn⟩) (norm_nonneg L)
    have hd2Φ : ‖fderiv ℝ (fderiv ℝ c.Φ) z‖ ≤ c.M := by
      rw [norm_fderiv_fderiv_eq]
      exact c.hΦ_d2 z hzU
    exact (mul_le_mul hcompL hd2Φ (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
  have hg_taylor : ∀ x ∈ ball x₀ δ_b, |g x - ‖G‖ * ⟪x - x₀, ν⟫| ≤ c.M * ‖x - x₀‖ ^ 2 := by
    intro x hx
    have hlin : ‖G‖ * ⟪x - x₀, ν⟫ = fderiv ℝ g x₀ (x - x₀) := by
      simp only [ν, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hG_pos.ne', one_mul, hG_inner]
    rw [hlin]
    let r : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ g z - g x₀ - fderiv ℝ g x₀ (z - x₀)
    have hrx : r x = g x - fderiv ℝ g x₀ (x - x₀) := by simp [r, hgx₀]
    have hrx₀ : r x₀ = 0 := by simp [r]
    rw [← hrx]
    have hseg : segment ℝ x₀ x ⊆ ball x₀ δ_b :=
      (convex_ball x₀ δ_b).segment_subset (mem_ball_self hδ_b) hx
    have hr_diff : ∀ z ∈ segment ℝ x₀ x,
        HasFDerivAt r (fderiv ℝ g z - fderiv ℝ g x₀) z := fun z hz ↦ by
      have hzU := hball_U (hseg hz)
      have h1 := ((hg_cd.contDiffAt (c.hU.mem_nhds hzU)).differentiableAt two_ne_zero).hasFDerivAt
      have h2 : HasFDerivAt (fun w ↦ fderiv ℝ g x₀ (w - x₀)) (fderiv ℝ g x₀) z := by
        have h := ((fderiv ℝ g x₀).hasFDerivAt (x := z - x₀)).comp z
          ((hasFDerivAt_id z).sub_const x₀)
        rwa [ContinuousLinearMap.comp_id] at h
      exact (h1.sub_const (g x₀)).sub h2
    have hr_bound : ∀ z ∈ segment ℝ x₀ x, ‖fderiv ℝ g z - fderiv ℝ g x₀‖ ≤ c.M * ‖x - x₀‖ := by
      intro z hz
      have hmvt_d := (convex_ball x₀ δ_b).norm_image_sub_le_of_norm_fderiv_le
        (fun w hw ↦
          ((hg_cd.contDiffAt (c.hU.mem_nhds (hball_U hw))).hasFDerivAt_fderiv
            le_rfl).differentiableAt)
        hg_d2 (mem_ball_self hδ_b) (hseg hz)
      have hzx : ‖z - x₀‖ ≤ ‖x - x₀‖ := by
        have hcb := mem_closedBall.mp (segment_subset_closedBall_left x₀ x hz)
        rw [dist_eq_norm, dist_eq_norm, norm_sub_rev x₀ x] at hcb
        exact hcb
      exact hmvt_d.trans (mul_le_mul_of_nonneg_left hzx (by linarith [c.hM]))
    have hmvt := (convex_segment x₀ x).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hr_diff z hz).hasFDerivWithinAt) hr_bound
      (left_mem_segment ℝ x₀ x) (right_mem_segment ℝ x₀ x)
    rw [hrx₀, sub_zero, Real.norm_eq_abs] at hmvt
    rw [sq]
    linarith
  have hK_ratio : c.M / ‖G‖ ≤ K := by
    rw [div_le_iff₀ hG_pos]
    have h1 : c.M ≤ c.M ^ 2 * ‖G‖ := by
      have := mul_le_mul_of_nonneg_left hG_ge (sq_nonneg c.M)
      rw [show c.M ^ 2 * (1 / c.M) = c.M by field_simp [(by linarith [c.hM] : c.M ≠ 0)]] at this
      exact this
    have h2 : c.M ^ 2 ≤ K := by have := hM_ge i; nlinarith [c.hM]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hG_pos.le)
  have hcMK : c.M ≤ K * ‖G‖ := (div_le_iff₀ hG_pos).mp hK_ratio
  have htrap_cl : ∀ x ∈ ball x₀ r₀, x ∈ closure Ω → -(K * ‖x - x₀‖ ^ 2) ≤ ⟪x - x₀, ν⟫ := by
    intro x hx hxcl
    have hxδ : x ∈ ball x₀ δ_b := ball_subset_ball hr₀_δ.le hx
    have hgx : 0 ≤ g x := (c.mem_closure_iff_Φ_nonneg (hball_U hxδ)).mp hxcl
    have ht := (abs_le.mp (hg_taylor x hxδ)).2
    have h2 : -(K * ‖G‖ * ‖x - x₀‖ ^ 2) ≤ ‖G‖ * ⟪x - x₀, ν⟫ := by nlinarith [sq_nonneg ‖x - x₀‖]
    nlinarith
  have htrap_in : ∀ x ∈ ball x₀ r₀, K * ‖x - x₀‖ ^ 2 < ⟪x - x₀, ν⟫ → x ∈ Ω := by
    intro x hx hlt
    have hxδ : x ∈ ball x₀ δ_b := ball_subset_ball hr₀_δ.le hx
    have ht := (abs_le.mp (hg_taylor x hxδ)).1
    have hgx : 0 < g x := by nlinarith [sq_nonneg ‖x - x₀‖]
    exact (c.hmem x (hball_U hxδ)).mpr hgx
  have htrap_out : ∀ x ∈ ball x₀ r₀, ⟪x - x₀, ν⟫ < -(K * ‖x - x₀‖ ^ 2) → x ∉ closure Ω :=
    fun x hx hlt hxcl ↦ by linarith [htrap_cl x hx hxcl]
  refine ⟨ν, hν_norm, fun x hxcl hne ↦ ?_, htrap_cl, htrap_in, htrap_out⟩
  by_cases hxδ : x ∈ ball x₀ δ_b
  · have hgx : 0 ≤ g x := (c.mem_closure_iff_Φ_nonneg (hball_U hxδ)).mp hxcl
    have ht := (abs_le.mp (hg_taylor x hxδ)).2
    have hinner : -(K * ‖x - x₀‖ ^ 2) ≤ ⟪x - x₀, ν⟫ := by
      have : -(K * ‖G‖ * ‖x - x₀‖ ^ 2) ≤ ‖G‖ * ⟪x - x₀, ν⟫ := by nlinarith [sq_nonneg ‖x - x₀‖]
      nlinarith
    have hdiff : x - (x₀ - r₀ • ν) = (x - x₀) + r₀ • ν := by abel
    have hsq : ‖x - (x₀ - r₀ • ν)‖ ^ 2 =
        ‖x - x₀‖ ^ 2 + 2 * r₀ * ⟪x - x₀, ν⟫ + r₀ ^ 2 := by
      rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr₀.le, hν_norm, mul_one,
        inner_smul_right]
      ring
    have hnorm_pos : 0 < ‖x - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    have hgt : r₀ ^ 2 < ‖x - (x₀ - r₀ • ν)‖ ^ 2 := by rw [hsq]; nlinarith [hr₀_K, hinner]
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - (x₀ - r₀ • ν))]
  · rw [mem_ball, not_lt] at hxδ
    have hdist_x0 : dist x₀ (x₀ - r₀ • ν) = r₀ := by
      rw [dist_eq_norm, show x₀ - (x₀ - r₀ • ν) = r₀ • ν by abel, norm_smul,
        Real.norm_of_nonneg hr₀.le, hν_norm, mul_one]
    have htri := dist_triangle x (x₀ - r₀ • ν) x₀
    rw [dist_comm (x₀ - r₀ • ν) x₀, hdist_x0] at htri
    have h2r₀ : 2 * r₀ < δ_b := by linarith [min_le_left (δ_b / 3) (1 / (4 * K))]
    linarith

/-- Every boundary point of a bounded `C^{2,α}` domain admits a Perron barrier. -/
theorem exists_isBarrier_of_isC2AlphaDomain {n : ℕ} {hn : 0 < n} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC2AlphaDomain hn Ω α) :
    ∀ ξ ∈ frontier Ω, ∃ w, IsBarrier Ω ξ w := by
  obtain ⟨r₀, K, hr₀, -, hext⟩ := exists_uniform_exterior_sphere_and_quadratic_trap hΩ
  intro ξ hξ
  obtain ⟨ν, hν, hball, -, -, -⟩ := hext ξ hξ
  set y : EuclideanSpace ℝ (Fin n) := ξ - r₀ • ν
  have hξy : ξ ≠ y := by
    intro h
    have h1 : r₀ • ν = 0 := by
      have h0 : ξ - y = 0 := sub_eq_zero.mpr h
      simpa only [y, sub_sub_cancel] using h0
    have h2 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg hr₀.le, hν, mul_one, norm_zero] at h2
    linarith
  have hdist_ξy : dist ξ y = r₀ := by
    rw [dist_eq_norm, show ξ - y = r₀ • ν by simp only [y]; abel, norm_smul,
      Real.norm_of_nonneg hr₀.le, hν, mul_one]
  have hstrict : ∀ x ∈ closure Ω, x ≠ ξ → dist ξ y < dist x y := fun x hx hne ↦ by
    rw [hdist_ξy]
    exact hball x hx hne
  rcases eq_or_ne n 2 with rfl | hn2
  · exact ⟨_, isBarrier_log_norm_sub finrank_euclideanSpace_fin hξy hstrict⟩
  · exact ⟨_, isBarrier_newtonianKernel_sub hn2 hξy hstrict⟩

end ExteriorSphere

end TauCeti.PDE
