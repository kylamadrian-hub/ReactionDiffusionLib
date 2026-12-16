/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Holder
import ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.NormalDirection
import ReactionDiffusionLib.ObliqueProblem.Internal.HalfSpacePoisson.Tangential
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

/-!
# Weighted derivative bounds for the half-space Poisson integral of `C^{1,α}` data

Let `v` be a unit vector of `ℝⁿ` (`n ≥ 1`), `H = (ℝ ∙ v)ᗮ` the bounding hyperplane, and let
`g ∈ C¹(H)` satisfy `|g| ≤ K`, `‖Dg‖ ≤ K` and `‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖^α` with `0 < α < 1`.
For the Poisson integral `V = P[g]` (`TauCeti.halfSpacePoissonIntegral`) and every point `x` at
height `t = ⟪v, x⟫ > 0`, with `C = C(n, α)`:

* `|V(x)| ≤ K`;
* `‖DV(x)‖ ≤ C K`;
* `‖D²V(x)‖ ≤ C K t^(α - 1)`;
* `‖D³V(x)‖ ≤ C K t^(α - 2)`

(`ReactionDiffusionLib.ObliqueProblem.exists_halfSpacePoissonIntegral_bounds`). These are
Kellogg-type boundary estimates (compare Gilbarg–Trudinger, §4.4 and Lemma 6.18).

## The argument

A derivative with one tangential direction `w ∈ H` is a derivative of `P[D_w g]`
(`ReactionDiffusionLib.ObliqueProblem.fderiv_halfSpacePoissonIntegral_apply`), and `D_w g` is
bounded and `α`-Hölder, so the Hölder estimate
`ReactionDiffusionLib.ObliqueProblem.exists_norm_iteratedFDeriv_halfSpacePoissonIntegral_le`
bounds it. Purely normal second and third derivatives are reduced to tangential ones by
`D_{vv} = -Δ'` (`ReactionDiffusionLib.ObliqueProblem.norm_iteratedFDeriv_two_le_of_tangential`,
`ReactionDiffusionLib.ObliqueProblem.norm_iteratedFDeriv_three_le_of_tangential`). For the normal
first derivative, the interior gradient estimate bounds `D_v V` at height `1` (and at every
height `t ≥ 1`), and below height `1` the bound on `D_{vv} V`, which is integrable in `t` since
`α > 0`, controls the change of `D_v V` along the normal line.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem

open InnerProductSpace MeasureTheory Metric Module Set Filter Real TauCeti

open scoped RealInnerProductSpace Topology

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "U" => {w : EuclideanSpace ℝ (Fin n) // ‖w‖ = 1}

/-- A tangential derivative of `C^{1,α}` data is bounded, measurable and `α`-Hölder. -/
private theorem directional_data {v : U} {g : (ℝ ∙ (v : E))ᗮ → ℝ} {K α : ℝ}
    (hg : ContDiff ℝ 1 g) (hK1 : ∀ y, ‖fderiv ℝ g y‖ ≤ K)
    (hKα : ∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K * ‖y - z‖ ^ α) (w : (ℝ ∙ (v : E))ᗮ) :
    AEStronglyMeasurable (fun y ↦ fderiv ℝ g y w) ∧ (∀ y, |fderiv ℝ g y w| ≤ K * ‖w‖) ∧
      ∀ y z, |fderiv ℝ g y w - fderiv ℝ g z w| ≤ K * ‖w‖ * ‖y - z‖ ^ α := by
  refine ⟨((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable,
    fun y ↦ ?_, fun y z ↦ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g y).le_opNorm w).trans (mul_le_mul_of_nonneg_right (hK1 y) (norm_nonneg _))
  · rw [← Real.norm_eq_abs, ← sub_apply]
    refine ((fderiv ℝ g y - fderiv ℝ g z).le_opNorm w).trans ?_
    calc ‖fderiv ℝ g y - fderiv ℝ g z‖ * ‖w‖ ≤ K * ‖y - z‖ ^ α * ‖w‖ :=
          mul_le_mul_of_nonneg_right (hKα y z) (norm_nonneg _)
      _ = K * ‖w‖ * ‖y - z‖ ^ α := by ring

/-- Near a point of the open half-space, `D_w P[g]` coincides with `P[D_w g]`. -/
private theorem fderiv_apply_eventuallyEq {v : U} {g : (ℝ ∙ (v : E))ᗮ → ℝ} {K : ℝ}
    (hg : ContDiff ℝ 1 g) (hK0 : ∀ y, |g y| ≤ K) (hK1 : ∀ y, ‖fderiv ℝ g y‖ ≤ K) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) (w : (ℝ ∙ (v : E))ᗮ) :
    (fun y ↦ fderiv ℝ (halfSpacePoissonIntegral v g) y w) =ᶠ[𝓝 x]
      halfSpacePoissonIntegral v (fun y ↦ fderiv ℝ g y w) := by
  have hΩ : IsOpen {x : E | 0 < ⟪(v : E), x⟫} := isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact fderiv_halfSpacePoissonIntegral_apply v hg hK0 hK1 hy w

/-- A derivative of order `k + 1` of `P[g]` whose last argument `w` is tangential is the
`k`-th derivative of `P[D_w g]`; hence it is bounded by `‖D^k P[D_w g](x)‖ ∏ ‖mᵢ‖ / ‖w‖`. -/
private theorem abs_iteratedFDeriv_succ_le {v : U} {g : (ℝ ∙ (v : E))ᗮ → ℝ} {K : ℝ}
    (hg : ContDiff ℝ 1 g) (hK0 : ∀ y, |g y| ≤ K) (hK1 : ∀ y, ‖fderiv ℝ g y‖ ≤ K) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) {k : ℕ} (m : Fin (k + 1) → E) (hm : ⟪(v : E), m (Fin.last k)⟫ = 0) :
    |iteratedFDeriv ℝ (k + 1) (halfSpacePoissonIntegral v g) x m| ≤
      ‖iteratedFDeriv ℝ k (halfSpacePoissonIntegral v
        (fun y ↦ fderiv ℝ g y ⟨m (Fin.last k),
          Submodule.mem_orthogonal_singleton_iff_inner_right.2 hm⟩)) x‖ *
        ∏ i : Fin k, ‖m (Fin.castSucc i)‖ := by
  set w : (ℝ ∙ (v : E))ᗮ :=
    ⟨m (Fin.last k), Submodule.mem_orthogonal_singleton_iff_inner_right.2 hm⟩
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v
    (hg.continuous.aestronglyMeasurable) hK0
  have hcd : ContDiffAt ℝ (k + 1) (halfSpacePoissonIntegral v g) x :=
    (hharm x hx).analyticAt.contDiffAt
  have h1 := ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc hcd (w : E)
    (Fin.init m)
  have hsn : (Fin.snoc (Fin.init m) (w : E) : Fin (k + 1) → E) = m := Fin.snoc_init_self m
  rw [hsn, ((fderiv_apply_eventuallyEq hg hK0 hK1 hx w).iteratedFDeriv ℝ k).self_of_nhds] at h1
  rw [← h1, ← Real.norm_eq_abs]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq rfl

/-- **Second and third derivatives of the Poisson integral of `C^{1,α}` data.** For
`0 ≤ α < 1` there is `C = C(n, α) ≥ 0` such that, if `g ∈ C¹` on the hyperplane `⟪v, ·⟫ = 0` has
`|g| ≤ K`, `‖Dg‖ ≤ K` and `‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖ ^ α`, then at height `t = ⟪v, x⟫ > 0`
`‖D² P[g](x)‖ ≤ C K t ^ (α - 1)` and `‖D³ P[g](x)‖ ≤ C K t ^ (α - 2)`. -/
theorem exists_norm_iteratedFDeriv_two_three_halfSpacePoissonIntegral_le {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : U) (g : (ℝ ∙ (v : E))ᗮ → ℝ) (K : ℝ), ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ K) → (∀ y, ‖fderiv ℝ g y‖ ≤ K) →
      (∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K * ‖y - z‖ ^ α) → ∀ x : E, 0 < ⟪(v : E), x⟫ →
        ‖iteratedFDeriv ℝ 2 (halfSpacePoissonIntegral v g) x‖ ≤
            C * K * ⟪(v : E), x⟫ ^ (α - 1) ∧
          ‖iteratedFDeriv ℝ 3 (halfSpacePoissonIntegral v g) x‖ ≤
            C * K * ⟪(v : E), x⟫ ^ (α - 2) := by
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_iteratedFDeriv_halfSpacePoissonIntegral_le (n := n) hα0 hα1 one_ne_zero
  obtain ⟨C₂, hC₂⟩ :=
    exists_norm_iteratedFDeriv_halfSpacePoissonIntegral_le (n := n) hα0 hα1 two_ne_zero
  refine ⟨8 * n * (|C₁| + |C₂|), by positivity, ?_⟩
  intro v g K hg hK0 hK1 hKα x hx
  set t := ⟪(v : E), x⟫
  have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0)
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v (hg.continuous.aestronglyMeasurable) hK0
  -- Bound for a derivative of order `k + 1` with a tangential last argument.
  have htan : ∀ (k : ℕ) (C' : ℝ), k ≠ 0 →
      (∀ (h : (ℝ ∙ (v : E))ᗮ → ℝ) (M H : ℝ), AEStronglyMeasurable h → (∀ y, |h y| ≤ M) →
        0 ≤ H → (∀ y z, |h y - h z| ≤ H * ‖y - z‖ ^ α) →
        ‖iteratedFDeriv ℝ k (halfSpacePoissonIntegral v h) x‖ ≤ C' * H * t ^ (α - k)) →
      ∀ m : Fin (k + 1) → E, ⟪(v : E), m (Fin.last k)⟫ = 0 →
        |iteratedFDeriv ℝ (k + 1) (halfSpacePoissonIntegral v g) x m| ≤
          |C'| * K * t ^ (α - k) * ∏ i, ‖m i‖ := by
    intro k C' _ hC' m hm
    set w : (ℝ ∙ (v : E))ᗮ :=
      ⟨m (Fin.last k), Submodule.mem_orthogonal_singleton_iff_inner_right.2 hm⟩
    obtain ⟨hwm, hwb, hwh⟩ := directional_data hg hK1 hKα w
    have h1 := hC' _ _ _ hwm hwb (by positivity) hwh
    have hw : ‖w‖ = ‖m (Fin.last k)‖ := rfl
    refine (abs_iteratedFDeriv_succ_le hg hK0 hK1 hx m hm).trans ?_
    rw [Fin.prod_univ_castSucc]
    calc ‖iteratedFDeriv ℝ k (halfSpacePoissonIntegral v fun y ↦ fderiv ℝ g y w) x‖ *
          ∏ i : Fin k, ‖m (Fin.castSucc i)‖
        ≤ |C'| * (K * ‖w‖) * t ^ (α - k) * ∏ i : Fin k, ‖m (Fin.castSucc i)‖ := by
          gcongr
          exact h1.trans (by gcongr; exact le_abs_self C')
      _ = _ := by rw [hw]; ring
  have hd : (finrank ℝ E : ℝ) = n := by rw [finrank_euclideanSpace_fin]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have htpos : ∀ s : ℝ, 0 ≤ t ^ s := fun s ↦ Real.rpow_nonneg hx.le s
  have hP : ∀ s : ℝ, 0 ≤ (n : ℝ) * K * t ^ s := fun s ↦ by have := htpos s; positivity
  constructor
  · have h2 := norm_iteratedFDeriv_two_le_of_tangential (hharm x hx) v.2
      (B := |C₁| * K * t ^ (α - 1)) (by have := htpos (α - 1); positivity)
      (by simpa using htan 1 C₁ one_ne_zero fun h M H hm hb hH hh ↦ hC₁ v h M H hm hb hH hh x hx)
    rw [hd] at h2
    refine h2.trans ?_
    nlinarith [mul_nonneg (hP (α - 1)) (abs_nonneg C₁), mul_nonneg (hP (α - 1)) (abs_nonneg C₂)]
  · have h3 := norm_iteratedFDeriv_three_le_of_tangential (hharm x hx) v.2
      (B := |C₂| * K * t ^ (α - 2)) (by have := htpos (α - 2); positivity)
      (by simpa using htan 2 C₂ two_ne_zero fun h M H hm hb hH hh ↦ hC₂ v h M H hm hb hH hh x hx)
    rw [hd] at h3
    refine h3.trans ?_
    nlinarith [mul_nonneg (hP (α - 2)) (abs_nonneg C₁), mul_nonneg (hP (α - 2)) (abs_nonneg C₂)]

/-- **Interior gradient estimate in the half-space.** At height `s = ⟪v, y⟫ > 0`, the Poisson
integral of data bounded by `K` has `‖D P[g](y)‖ ≤ 2 ^ (n + 2) n K / s`. -/
private theorem norm_fderiv_halfSpacePoissonIntegral_le_div {v : U} {g : (ℝ ∙ (v : E))ᗮ → ℝ}
    {K : ℝ} (hg : AEStronglyMeasurable g) (hK0 : ∀ y, |g y| ≤ K) {y : E}
    (hy : 0 < ⟪(v : E), y⟫) :
    ‖fderiv ℝ (halfSpacePoissonIntegral v g) y‖ ≤ 2 ^ (n + 2) * n * K / ⟪(v : E), y⟫ := by
  set s := ⟪(v : E), y⟫
  have hball : ball y (s / 2) ⊆ {x : E | 0 < ⟪(v : E), x⟫} := by
    intro z hz
    have hzy : ‖z - y‖ < s / 2 := mem_ball_iff_norm.1 hz
    have hin : |⟪(v : E), z - y⟫| ≤ ‖z - y‖ := by
      simpa [v.2] using abs_real_inner_le_norm (v : E) (z - y)
    rw [inner_sub_right] at hin
    change 0 < ⟪(v : E), z⟫
    linarith [neg_abs_le (⟪(v : E), z⟫ - s)]
  have hharm := (harmonicOnNhd_halfSpacePoissonIntegral v hg hK0).mono hball
  have h := hharm.norm_iteratedFDeriv_le_of_norm_le
    (fun z hz ↦ (abs_halfSpacePoissonIntegral_le v hg hK0 (hball hz)).trans_eq' rfl)
    (half_pos hy) 1
  rw [norm_iteratedFDeriv_one, finrank_euclideanSpace_fin] at h
  refine h.trans_eq ?_
  field_simp
  ring

/-- At a point of the open half-space, the derivative of `D_v P[g]` is bounded by `‖D² P[g]‖`. -/
private theorem norm_fderiv_fderiv_apply_le {v : U} {g : (ℝ ∙ (v : E))ᗮ → ℝ} {K : ℝ}
    (hg : AEStronglyMeasurable g) (hK0 : ∀ y, |g y| ≤ K) {y : E} (hy : 0 < ⟪(v : E), y⟫) :
    ‖fderiv ℝ (fun z ↦ fderiv ℝ (halfSpacePoissonIntegral v g) z (v : E)) y‖ ≤
      ‖iteratedFDeriv ℝ 2 (halfSpacePoissonIntegral v g) y‖ := by
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v hg hK0
  have hcd : ContDiffAt ℝ (1 + 1) (halfSpacePoissonIntegral v g) y :=
    (hharm y hy).analyticAt.contDiffAt
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_
  have h1 := ContDiffAt.iteratedFDeriv_fderiv_apply_eq_iteratedFDeriv_snoc hcd (v : E) ![a]
  rw [iteratedFDeriv_one_apply] at h1
  simp only [Matrix.cons_val_zero] at h1
  rw [h1]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
  simp [Fin.prod_univ_two, Fin.snoc, v.2]

/-- **First derivatives of the Poisson integral of `C^{1,α}` data.** For `0 < α < 1` there is
`C = C(n, α) ≥ 0` such that, if `g ∈ C¹` on the hyperplane `⟪v, ·⟫ = 0` has `|g| ≤ K`,
`‖Dg‖ ≤ K` and `‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖ ^ α`, then `‖D P[g](x)‖ ≤ C K` in the open
half-space. -/
theorem exists_norm_fderiv_halfSpacePoissonIntegral_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : U) (g : (ℝ ∙ (v : E))ᗮ → ℝ) (K : ℝ), ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ K) → (∀ y, ‖fderiv ℝ g y‖ ≤ K) →
      (∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K * ‖y - z‖ ^ α) → ∀ x : E, 0 < ⟪(v : E), x⟫ →
        ‖fderiv ℝ (halfSpacePoissonIntegral v g) x‖ ≤ C * K := by
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_iteratedFDeriv_two_three_halfSpacePoissonIntegral_le (n := n) hα0.le hα1
  refine ⟨1 + 2 ^ (n + 2) * n + C₂ / α, by positivity, ?_⟩
  intro v g K hg hK0 hK1 hKα x hx
  set t := ⟪(v : E), x⟫
  set P := halfSpacePoissonIntegral v g
  have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0)
  have hgm : AEStronglyMeasurable g := hg.continuous.aestronglyMeasurable
  have hharm := harmonicOnNhd_halfSpacePoissonIntegral v hgm hK0
  have hG : 0 ≤ (2 : ℝ) ^ (n + 2) * n * K := by positivity
  have hCα : 0 ≤ C₂ / α * K := by positivity
  -- The normal derivative.
  have hnormal : |fderiv ℝ P x (v : E)| ≤ (2 ^ (n + 2) * n + C₂ / α) * K := by
    have hgrad : ∀ y : E, 1 ≤ ⟪(v : E), y⟫ → |fderiv ℝ P y (v : E)| ≤ 2 ^ (n + 2) * n * K := by
      intro y hy
      rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ P y).le_opNorm _).trans ?_
      rw [v.2, mul_one]
      refine (norm_fderiv_halfSpacePoissonIntegral_le_div hgm hK0 (by linarith)).trans ?_
      exact div_le_self hG hy
    by_cases ht : 1 ≤ t
    · exact (hgrad x ht).trans (by nlinarith)
    push Not at ht
    set y : ℝ → E := fun s ↦ x + (s - t) • (v : E)
    have hyh : ∀ s, ⟪(v : E), y s⟫ = s := fun s ↦ by
      simp only [y, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, v.2]
      change t + (s - t) * 1 ^ 2 = s
      ring
    set φ : ℝ → ℝ := fun s ↦ fderiv ℝ P (y s) (v : E)
    have hφ : ∀ s, 0 < s → HasDerivAt φ
        (fderiv ℝ (fun z ↦ fderiv ℝ P z (v : E)) (y s) (v : E)) s := by
      intro s hs
      have hys : y s ∈ {x : E | 0 < ⟪(v : E), x⟫} := by
        change 0 < ⟪(v : E), y s⟫
        rw [hyh]
        exact hs
      have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ P z (v : E)) (y s) :=
        (hharm.fderiv_apply (v : E) (y s) hys).analyticAt.differentiableAt
      have hl : HasDerivAt y (v : E) s := by
        have h := (((hasDerivAt_id s).sub_const t).smul_const (v : E)).const_add x
        rw [one_smul] at h
        exact h
      exact hd.hasFDerivAt.comp_hasDerivAt s hl
    have hB : ∀ s, 0 < s → HasDerivAt (fun s : ℝ ↦ C₂ * K * (s ^ α - t ^ α) / α)
        (C₂ * K * s ^ (α - 1)) s := by
      intro s hs
      refine ((((Real.hasDerivAt_rpow_const (p := α) (Or.inl hs.ne')).sub_const (t ^ α)).const_mul
        (C₂ * K)).div_const α).congr_deriv ?_
      field_simp
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := t) (b := 1)
      (f := fun s ↦ φ s - φ t)
      (f' := fun s ↦ fderiv ℝ (fun z ↦ fderiv ℝ P z (v : E)) (y s) (v : E))
      (B := fun s : ℝ ↦ C₂ * K * (s ^ α - t ^ α) / α) (B' := fun s ↦ C₂ * K * s ^ (α - 1))
      (fun s hs ↦ ((hφ s (hx.trans_le hs.1)).continuousAt.sub
        continuousAt_const).continuousWithinAt)
      (fun s hs ↦ ((hφ s (hx.trans_le hs.1)).sub_const (φ t)).hasDerivWithinAt)
      (by simp) (fun s hs ↦ (hB s (hx.trans_le hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hB s (hx.trans_le hs.1)).hasDerivWithinAt)
      (fun s hs ↦ by
        have hs0 : 0 < s := hx.trans_le hs.1
        have hys : 0 < ⟪(v : E), y s⟫ := by rw [hyh]; exact hs0
        refine ((fderiv ℝ (fun z ↦ fderiv ℝ P z (v : E)) (y s)).le_opNorm _).trans ?_
        rw [v.2, mul_one]
        refine (norm_fderiv_fderiv_apply_le hgm hK0 hys).trans ?_
        have := (hC₂ v g K hg hK0 hK1 hKα (y s) hys).1
        rwa [hyh] at this)
      (right_mem_Icc.2 ht.le)
    have hφt : φ t = fderiv ℝ P x (v : E) := by simp [φ, y]
    have h1 : |φ 1| ≤ 2 ^ (n + 2) * n * K := hgrad (y 1) (by rw [hyh])
    have h2 : |φ 1 - φ t| ≤ C₂ / α * K := by
      rw [← Real.norm_eq_abs]
      refine hmain.trans ?_
      have : 0 ≤ t ^ α := Real.rpow_nonneg hx.le α
      rw [Real.one_rpow]
      calc C₂ * K * (1 - t ^ α) / α ≤ C₂ * K * 1 / α := by gcongr; linarith
        _ = C₂ / α * K := by ring
    rw [← hφt]
    calc |φ t| = |φ 1 - (φ 1 - φ t)| := by ring_nf
      _ ≤ |φ 1| + |φ 1 - φ t| := abs_sub _ _
      _ ≤ 2 ^ (n + 2) * n * K + C₂ / α * K := add_le_add h1 h2
      _ = (2 ^ (n + 2) * n + C₂ / α) * K := by ring
  -- Tangential part plus normal part.
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e ↦ ?_
  set e' : (ℝ ∙ (v : E))ᗮ := ⟨e - ⟪(v : E), e⟫ • (v : E), by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, v.2]
    ring⟩
  have hdec : fderiv ℝ P x e = fderiv ℝ P x (e' : E) + ⟪(v : E), e⟫ * fderiv ℝ P x (v : E) := by
    simp only [e', map_sub, map_smul, smul_eq_mul]
    ring
  obtain ⟨hwm, hwb, -⟩ := directional_data hg hK1 hKα e'
  have htan : |fderiv ℝ P x (e' : E)| ≤ K * ‖e‖ := by
    rw [fderiv_halfSpacePoissonIntegral_apply v hg hK0 hK1 hx e']
    refine (abs_halfSpacePoissonIntegral_le v hwm hwb hx).trans ?_
    exact mul_le_mul_of_nonneg_left (norm_sub_inner_smul_le v.2 e) hK
  have hve : |⟪(v : E), e⟫| ≤ ‖e‖ := by simpa [v.2] using abs_real_inner_le_norm (v : E) e
  rw [hdec, Real.norm_eq_abs]
  calc |fderiv ℝ P x (e' : E) + ⟪(v : E), e⟫ * fderiv ℝ P x (v : E)|
      ≤ |fderiv ℝ P x (e' : E)| + |⟪(v : E), e⟫| * |fderiv ℝ P x (v : E)| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ K * ‖e‖ + ‖e‖ * ((2 ^ (n + 2) * n + C₂ / α) * K) := by
        gcongr
    _ = (1 + 2 ^ (n + 2) * n + C₂ / α) * K * ‖e‖ := by ring

/-- **Kellogg-type bounds for the half-space Poisson integral of `C^{1,α}` data.** For
`0 < α < 1` there is `C = C(n, α) ≥ 0` such that, if `g ∈ C¹` on the hyperplane `⟪v, ·⟫ = 0`
satisfies `|g| ≤ K`, `‖Dg‖ ≤ K` and `‖Dg(y) - Dg(z)‖ ≤ K ‖y - z‖ ^ α`, then `V = P[g]` satisfies,
at every point `x` at height `t = ⟪v, x⟫ > 0`,
`|V(x)| ≤ K`, `‖DV(x)‖ ≤ C K`, `‖D²V(x)‖ ≤ C K t ^ (α - 1)` and `‖D³V(x)‖ ≤ C K t ^ (α - 2)`. -/
theorem exists_halfSpacePoissonIntegral_bounds {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : U) (g : (ℝ ∙ (v : E))ᗮ → ℝ) (K : ℝ), ContDiff ℝ 1 g →
      (∀ y, |g y| ≤ K) → (∀ y, ‖fderiv ℝ g y‖ ≤ K) →
      (∀ y z, ‖fderiv ℝ g y - fderiv ℝ g z‖ ≤ K * ‖y - z‖ ^ α) → ∀ x : E, 0 < ⟪(v : E), x⟫ →
        |halfSpacePoissonIntegral v g x| ≤ K ∧
          ‖fderiv ℝ (halfSpacePoissonIntegral v g) x‖ ≤ C * K ∧
          ‖iteratedFDeriv ℝ 2 (halfSpacePoissonIntegral v g) x‖ ≤
            C * K * ⟪(v : E), x⟫ ^ (α - 1) ∧
          ‖iteratedFDeriv ℝ 3 (halfSpacePoissonIntegral v g) x‖ ≤
            C * K * ⟪(v : E), x⟫ ^ (α - 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fderiv_halfSpacePoissonIntegral_le (n := n) hα0 hα1
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    exists_norm_iteratedFDeriv_two_three_halfSpacePoissonIntegral_le (n := n) hα0.le hα1
  refine ⟨C₁ + C₂, by positivity, fun v g K hg hK0 hK1 hKα x hx ↦ ?_⟩
  have hK : 0 ≤ K := (abs_nonneg _).trans (hK0 0)
  have ht : ∀ s : ℝ, 0 ≤ ⟪(v : E), x⟫ ^ s := fun s ↦ Real.rpow_nonneg hx.le s
  obtain ⟨h2, h3⟩ := hC₂ v g K hg hK0 hK1 hKα x hx
  refine ⟨abs_halfSpacePoissonIntegral_le v hg.continuous.aestronglyMeasurable hK0 hx,
    (hC₁ v g K hg hK0 hK1 hKα x hx).trans (by nlinarith), h2.trans ?_, h3.trans ?_⟩
  · nlinarith [mul_nonneg (mul_nonneg hC₁0 hK) (ht (α - 1))]
  · nlinarith [mul_nonneg (mul_nonneg hC₁0 hK) (ht (α - 2))]

end ReactionDiffusionLib.ObliqueProblem
