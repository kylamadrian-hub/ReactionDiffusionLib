module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic

/-!
# Whole-Space Coercive and Bounded-Domain Elliptic Maximum Principles

This module proves the whole-space coercive elliptic maximum principle and global uniqueness
theorem on `ℝⁿ` via quadratic barrier penalization (`ψ(x) = K + ‖x‖²`), together with the clean
two-sided supremum bound on the closure of a bounded open domain `Ω ⊆ ℝ^{n+1}` requiring
regularity and uniform ellipticity only on `Ω` itself rather than `interior (closure Ω)`.

## Main declarations

* `TauCeti.PDE.le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul`: one-sided whole-space
  coercive elliptic maximum principle via quadratic barrier penalization.
* `TauCeti.PDE.abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le`: two-sided
  whole-space coercive elliptic supremum bound.
* `TauCeti.PDE.eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd`: global uniqueness for
  coercive non-divergence elliptic equations under bounded difference.
* `TauCeti.PDE.abs_le_add_exp_diam_of_uniformlyEllipticOn_isOpen`: two-sided supremum bound on the
  closure of a bounded open domain `Ω` without slit-domain `interior (closure Ω)` hypotheses.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Metric Set RealInnerProductSpace

/-! ### Whole-space coercive elliptic maximum principle -/

section WholeSpaceMaximumPrinciple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One-sided whole-space coercive elliptic maximum principle via quadratic barrier penalization:
if `a` has nonnegative quadratic form and trace bounded above by `T`, `b` has Euclidean norm at
most `β`, `γ ≥ γ₀ > 0`, and `u ∈ C²(ℝⁿ)` is bounded above and satisfies
`-F ≤ ∑ i, ∑ j, aᵢⱼ D²u(eᵢ, eⱼ) + Du(b) - γ u` everywhere with `F ≥ 0`, then `u(x) ≤ F / γ₀` for
all `x`. -/
theorem le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u : EuclideanSpace ℝ ι → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u)
    (hbdd : BddAbove (range u))
    (hsub : ∀ x, -F ≤ ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x)
    (x : EuclideanSpace ℝ ι) :
    u x ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := hbdd
  have hMu : ∀ y, u y ≤ M := fun y ↦ hM ⟨y, rfl⟩
  set K : ℝ := (2 * |T| + β ^ 2 / γ₀ + 1) / γ₀
  have hK : 0 < K := by positivity
  set ψ : EuclideanSpace ℝ ι → ℝ := fun y ↦ K + ‖y‖ ^ 2
  have hψ_pos : ∀ y, 0 < ψ y := fun y ↦ add_pos_of_pos_of_nonneg hK (sq_nonneg _)
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_const.add (contDiff_norm_sq ℝ)
  have hLψ : ∀ y, ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ ψ) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ ψ y (b y) ≤
      2 * |T| + 2 * β * ‖y‖ := fun y ↦ by
    have hψ_eq : ψ = (fun _ ↦ K) + (1 : ℝ) • fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ 2 := by
      ext z; simp [ψ]
    rw [hψ_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul contDiffAt_const
      (contDiff_norm_sq ℝ).contDiffAt, sum_mul_fderiv_fderiv_add_fderiv_norm_sq]
    simp only [fderiv_fun_const, fderiv_zero, Pi.zero_apply, _root_.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, one_mul]
    have htr : (a y).trace ≤ |T| := (ha_tr y).trans (le_abs_self T)
    have hin : ⟪y, b y⟫ ≤ β * ‖y‖ := by
      calc ⟪y, b y⟫ ≤ ‖y‖ * ‖b y‖ := real_inner_le_norm y (b y)
        _ ≤ ‖y‖ * β := mul_le_mul_of_nonneg_left (hb y) (norm_nonneg y)
        _ = β * ‖y‖ := mul_comm _ _
    linarith
  have hγψ : ∀ y, 2 * |T| + 2 * β * ‖y‖ + 1 ≤ γ₀ * ψ y := fun y ↦ by
    have hsq : 0 ≤ γ₀ * (‖y‖ - β / γ₀) ^ 2 := mul_nonneg hγ₀.le (sq_nonneg _)
    have hid : γ₀ * ψ y = 2 * |T| + 2 * β * ‖y‖ + 1 + γ₀ * (‖y‖ - β / γ₀) ^ 2 := by
      simp only [ψ, K]
      field_simp
      ring
    linarith
  suffices hε_all : ∀ ε : ℝ, 0 < ε → u x ≤ F / γ₀ + ε * ψ x by
    by_contra hlt
    rw [not_le] at hlt
    have hε : 0 < (u x - F / γ₀) / (2 * ψ x) := div_pos (sub_pos.mpr hlt) (by positivity [hψ_pos x])
    have h1 := hε_all _ hε
    have h2 : (u x - F / γ₀) / (2 * ψ x) * ψ x = (u x - F / γ₀) / 2 := by
      have hne : ψ x ≠ 0 := (hψ_pos x).ne'
      field_simp
    linarith
  intro ε hε
  set u₀ : EuclideanSpace ℝ ι → ℝ := fun y ↦ u y - F / γ₀
  have hu₀_cd : ContDiff ℝ 2 u₀ := hu.sub contDiff_const
  set w : EuclideanSpace ℝ ι → ℝ := u₀ + (-ε) • ψ
  have hw_apply : ∀ y, w y = u y - F / γ₀ - ε * ψ y := fun y ↦ by
    simp only [w, u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  set R : ℝ := max 1 (|M - F / γ₀ - w 0| / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hw_cd : ContDiff ℝ 2 w := hu₀_cd.add (hψ_cd.const_smul (-ε))
  obtain ⟨xStar, hxStarB, hxStarMax⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) R).exists_isMaxOn
      ⟨0, mem_closedBall_self hR_pos.le⟩ hw_cd.continuous.continuousOn
  have hw0_le : w 0 ≤ w xStar := isMaxOn_iff.mp hxStarMax 0 (mem_closedBall_self hR_pos.le)
  have hglobal : ∀ y, w y ≤ w xStar := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ ι) R
    · exact isMaxOn_iff.mp hxStarMax y hy
    · rw [mem_closedBall, dist_zero_right, not_le] at hy
      have hy2 : R < ‖y‖ ^ 2 := by nlinarith
      have hR_gt : |M - F / γ₀ - w 0| / ε < R := by
        have := le_max_right 1 (|M - F / γ₀ - w 0| / ε + 1)
        linarith
      have hεR : M - F / γ₀ - w 0 < ε * R := by
        have h1 : |M - F / γ₀ - w 0| < ε * R := by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hR_gt
        exact (le_abs_self _).trans_lt h1
      have hεψ : ε * R < ε * ψ y := by
        refine mul_lt_mul_of_pos_left ?_ hε
        simp only [ψ]
        linarith
      have hwy : w y < w 0 := by
        rw [hw_apply y]
        linarith [hMu y]
      exact hwy.le.trans hw0_le
  have hLocMax : IsLocalMax w xStar := Filter.eventually_of_mem Filter.univ_mem fun y _ ↦ hglobal y
  have hw_nonpos : w xStar ≤ 0 := by
    by_contra hpos
    rw [not_le] at hpos
    have hFγ : 0 ≤ F / γ₀ := div_nonneg hF hγ₀.le
    have hu_gt : F / γ₀ + ε * ψ xStar < u xStar := by
      have := hw_apply xStar; linarith
    have hu_pos : 0 < u xStar := by linarith [mul_pos hε (hψ_pos xStar)]
    have hγu : F + ε * (2 * |T| + 2 * β * ‖xStar‖ + 1) ≤ γ xStar * u xStar := by
      have h1 : γ₀ * (F / γ₀ + ε * ψ xStar) ≤ γ₀ * u xStar :=
        mul_le_mul_of_nonneg_left hu_gt.le hγ₀.le
      have h2 : γ₀ * u xStar ≤ γ xStar * u xStar :=
        mul_le_mul_of_nonneg_right (hγ xStar) hu_pos.le
      have h3 : γ₀ * (F / γ₀) = F := mul_div_cancel₀ F hγ₀.ne'
      nlinarith [hγψ xStar]
    have hu₀_eq : u₀ = u + (-1 : ℝ) • fun _ ↦ F / γ₀ := by ext z; simp [u₀, sub_eq_add_neg]
    have hLu₀ : ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u₀) xStar
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u₀ xStar (b xStar) =
        ∑ i, ∑ j, a xStar i j * fderiv ℝ (fderiv ℝ u) xStar
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          fderiv ℝ u xStar (b xStar) := by
      rw [hu₀_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu.contDiffAt contDiffAt_const]
      simp
    refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (ha_nonneg xStar)
      hw_cd.contDiffAt (v := b xStar) ?_ hLocMax
    rw [sum_mul_fderiv_fderiv_add_fderiv_add_smul hu₀_cd.contDiffAt hψ_cd.contDiffAt, hLu₀]
    nlinarith [hsub xStar, hLψ xStar]
  have hwx : w x ≤ 0 := (hglobal x).trans hw_nonpos
  rw [hw_apply x] at hwx
  linarith

/-- Two-sided whole-space coercive elliptic supremum bound: if `u ∈ C²(ℝⁿ)` has bounded range and
`|∑ i, ∑ j, aᵢⱼ D²u(eᵢ, eⱼ) + Du(b) - γ u| ≤ F` everywhere with `γ ≥ γ₀ > 0`, then
`|u(x)| ≤ F / γ₀` for all `x`. -/
theorem abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u : EuclideanSpace ℝ ι → ℝ} {γ₀ β T F : ℝ}
    (hγ₀ : 0 < γ₀) (hF : 0 ≤ F)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u)
    (hbdd : Bornology.IsBounded (range u))
    (hL : ∀ x, |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ u x (b x) - γ x * u x| ≤ F)
    (x : EuclideanSpace ℝ ι) :
    |u x| ≤ F / γ₀ := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hMu : ∀ y, |u y| ≤ M := fun y ↦ by simpa [Real.norm_eq_abs] using hM (u y) ⟨y, rfl⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul (u := -u)
      hγ₀ hF ha_nonneg ha_tr hb hγ hu.neg
      ⟨M, by rintro _ ⟨y, rfl⟩; simp only [Pi.neg_apply]; linarith [(abs_le.mp (hMu y)).1]⟩
      (fun y ↦ by
        rw [sum_mul_fderiv_fderiv_add_fderiv_neg, Pi.neg_apply, mul_neg]
        linarith [(abs_le.mp (hL y)).2]) x
    rw [Pi.neg_apply] at hneg
    linarith
  · exact le_div_of_neg_le_sum_mul_fderiv_fderiv_add_fderiv_sub_mul hγ₀ hF ha_nonneg ha_tr
      hb hγ hu ⟨M, by rintro _ ⟨y, rfl⟩; exact le_of_abs_le (hMu y)⟩
      (fun y ↦ (abs_le.mp (hL y)).1) x

/-- Global uniqueness for coercive non-divergence elliptic equations on `ℝⁿ`: two `C²` solutions
whose difference is bounded coincide everywhere. -/
theorem eq_of_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_eq_of_bdd
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {γ u v : EuclideanSpace ℝ ι → ℝ} {γ₀ β T : ℝ}
    (hγ₀ : 0 < γ₀)
    (ha_nonneg : ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a x).toQuadraticForm' ξ)
    (ha_tr : ∀ x, (a x).trace ≤ T)
    (hb : ∀ x, ‖b x‖ ≤ β)
    (hγ : ∀ x, γ₀ ≤ γ x)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hbdd : Bornology.IsBounded (range (u - v)))
    (hL : ∀ x,
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (b x) - γ x * u x =
      ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ v) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ v x (b x) - γ x * v x) :
    u = v := by
  funext x
  have hsub_eq : u - v = u + (-1 : ℝ) • v := by ext y; simp [sub_eq_add_neg]
  have hzero := abs_le_div_of_abs_sum_mul_fderiv_fderiv_add_fderiv_sub_mul_le (u := u - v) (F := 0)
    hγ₀ le_rfl ha_nonneg ha_tr hb hγ (hu.sub hv) hbdd
    (fun y ↦ by
      rw [hsub_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hu.contDiffAt hv.contDiffAt,
        ← hsub_eq, Pi.sub_apply]
      have hy := hL y
      have hdiff : ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ u) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ u y (b y) +
          -1 * (∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) + fderiv ℝ v y (b y)) -
          γ y * (u y - v y) = 0 := by linarith
      rw [hdiff, abs_zero]) x
  rw [zero_div, abs_nonpos_iff, Pi.sub_apply, sub_eq_zero] at hzero
  exact hzero

end WholeSpaceMaximumPrinciple

/-! ### Two-sided maximum principle on bounded open domains -/

section BoundedOpenMaximumPrinciple

variable {n : ℕ}

/-- Clean two-sided supremum bound on the closure of a bounded open domain `Ω ⊆ ℝ^{n+1}` (requiring
regularity and ellipticity on `Ω` itself rather than `interior (closure Ω)`): if `u` is continuous
on `closure Ω`, `C²` on `Ω`, bounded by `M_bdry` on `frontier Ω`, and satisfies
`|∑ i, ∑ j, aᵢⱼ D²u(eᵢ, eⱼ)| ≤ F₀` on `Ω` (`F₀ ≥ 0`), then
`|u(x)| ≤ M_bdry + (exp (diam Ω) - 1) / lam * F₀` for all `x ∈ closure Ω`. -/
theorem abs_le_add_exp_diam_of_uniformlyEllipticOn_isOpen
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω)
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam Lam M_bdry F₀ : ℝ}
    (hEll : UniformlyEllipticOn Ω a lam Lam) (hF₀ : 0 ≤ F₀)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hu_cont : ContinuousOn u (closure Ω))
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hbdry : ∀ z ∈ frontier Ω, |u z| ≤ M_bdry)
    (hL : ∀ x ∈ Ω, |∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ u) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ F₀) :
    ∀ x ∈ closure Ω, |u x| ≤ M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * F₀ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  have hlam : 0 < lam := hEll.pos
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  set e : E := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0
  have hone_sided : ∀ {v : E → ℝ}, ContinuousOn v (closure Ω) → ContDiffOn ℝ 2 v Ω →
      (∀ z ∈ frontier Ω, v z ≤ M_bdry) →
      (∀ y ∈ Ω, -F₀ ≤ ∑ i, ∑ j, a y i j * fderiv ℝ (fderiv ℝ v) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) →
      ∀ x ∈ closure Ω, v x ≤ M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * F₀ := by
    intro v hv_cont hv_cd hv_bdry hv_sub x hx
    obtain ⟨y₀, hy₀, hy₀_min⟩ := hK.exists_isMinOn ⟨x, hx⟩
      (by fun_prop : Continuous fun y : E ↦ ⟪e, y⟫).continuousOn
    have hslab : ∀ y ∈ closure Ω, 0 ≤ ⟪e, y - y₀⟫ ∧ ⟪e, y - y₀⟫ ≤ Metric.diam Ω := fun y hy ↦ by
      refine ⟨by rw [inner_sub_right, sub_nonneg]; exact isMinOn_iff.mp hy₀_min y hy, ?_⟩
      calc ⟪e, y - y₀⟫ ≤ ‖e‖ * ‖y - y₀‖ := real_inner_le_norm _ _
        _ = dist y y₀ := by rw [he, one_mul, dist_eq_norm]
        _ ≤ Metric.diam (closure Ω) := Metric.dist_le_diam_of_mem hK.isBounded hy hy₀
        _ = Metric.diam Ω := Metric.diam_closure Ω
    suffices hε_all : ∀ ε : ℝ, 0 < ε →
        v x ≤ M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * (F₀ + ε) by
      by_contra hlt
      rw [not_le] at hlt
      set D := (Real.exp (Metric.diam Ω) - 1) / lam
      have hD_nonneg : 0 ≤ D :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_exp Metric.diam_nonneg)) hlam.le
      set gap := v x - (M_bdry + D * F₀)
      have hgap : 0 < gap := sub_pos.mpr hlt
      have hε : 0 < gap / (2 * (D + 1)) := div_pos hgap (by positivity)
      have h1 := hε_all _ hε
      have h2 : D * (gap / (2 * (D + 1))) ≤ gap / 2 := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
        nlinarith
      linarith
    intro ε hε
    set Fε : ℝ := F₀ + ε
    have hFε : 0 < Fε := by linarith
    set w : E → ℝ := fun y ↦ Real.exp ((0 / lam + 1) * ⟪e, y⟫)
    have hw_cd : ContDiff ℝ 2 w := (contDiff_exp_inner _ e).of_le (by norm_cast)
    set r₀ : ℝ := Fε / lam * Real.exp (-⟪e, y₀⟫)
    have hr₀ : 0 < r₀ := by positivity [Real.exp_pos (-⟪e, y₀⟫)]
    set g : E → ℝ := (fun _ ↦ M_bdry + Fε / lam * Real.exp (Metric.diam Ω)) + (-r₀) • w
    have hg_apply : ∀ y, g y = M_bdry + Fε / lam *
        (Real.exp (Metric.diam Ω) - Real.exp ⟪e, y - y₀⟫) := fun y ↦ by
      simp only [g, r₀, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_div, zero_add, one_mul,
        inner_sub_right, sub_eq_add_neg (⟪e, y⟫), Real.exp_add]
      ring
    have hg_cd : ContDiff ℝ 2 g := contDiff_const.add (hw_cd.const_smul (-r₀))
    obtain ⟨yStar, hyStarCl, hyStarMax⟩ := hK.exists_isMaxOn ⟨x, hx⟩
      (hv_cont.sub hg_cd.continuous.continuousOn)
    have hvy_le : v yStar - g yStar ≤ 0 := by
      by_cases hyΩ : yStar ∈ Ω
      · exfalso
        have hv_at : ContDiffAt ℝ 2 v yStar := hv_cd.contDiffAt (hopen.mem_nhds hyΩ)
        have hvg_at : ContDiffAt ℝ 2 (v - g) yStar := hv_at.sub hg_cd.contDiffAt
        have hvg_eq : v - g = v + (-1 : ℝ) • g := by ext z; simp [sub_eq_add_neg]
        have hLw : lam * Real.exp ⟪e, yStar⟫ ≤
            ∑ i, ∑ j, a yStar i j * fderiv ℝ (fderiv ℝ w) yStar
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          have h0 := mul_exp_le_sum_mul_fderiv_fderiv_add_fderiv_exp_inner hlam
            (hEll.lower_bound hyΩ) he (β := 0) (b := 0) norm_zero.le yStar
          simpa only [w, ContinuousLinearMap.map_zero, add_zero, zero_div, zero_add, one_mul]
            using h0
        have hLg : ∑ i, ∑ j, a yStar i j * fderiv ℝ (fderiv ℝ g) yStar
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ -Fε := by
          have h1 := sum_mul_fderiv_fderiv_add_fderiv_add_smul (A := a yStar) (x := yStar)
            (f := fun _ ↦ M_bdry + Fε / lam * Real.exp (Metric.diam Ω)) (g := w)
            contDiffAt_const hw_cd.contDiffAt (-r₀) 0
          simp only [ContinuousLinearMap.map_zero, add_zero, fderiv_fun_const, fderiv_zero,
            Pi.zero_apply, _root_.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h1
          rw [h1]
          have hexp_add : Real.exp (-⟪e, y₀⟫) * Real.exp ⟪e, yStar⟫ =
              Real.exp ⟪e, yStar - y₀⟫ := by
            rw [← Real.exp_add, inner_sub_right]
            congr 1
            ring
          have hprod : r₀ * (lam * Real.exp ⟪e, yStar⟫) = Fε * Real.exp ⟪e, yStar - y₀⟫ := by
            calc r₀ * (lam * Real.exp ⟪e, yStar⟫)
                = Fε / lam * lam * (Real.exp (-⟪e, y₀⟫) * Real.exp ⟪e, yStar⟫) := by
                    simp only [r₀]; ring
              _ = Fε * Real.exp ⟪e, yStar - y₀⟫ := by
                    rw [div_mul_cancel₀ Fε hlam.ne', hexp_add]
          have hexp1 : 1 ≤ Real.exp ⟪e, yStar - y₀⟫ := Real.one_le_exp (hslab yStar hyStarCl).1
          nlinarith [mul_le_mul_of_nonneg_left hLw hr₀.le,
            mul_le_mul_of_nonneg_left hexp1 hFε.le]
        refine not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos (f := v - g) (v := 0)
          (hEll.quadraticForm_nonneg hyΩ) hvg_at ?_
          (hyStarMax.isLocalMax (Filter.mem_of_superset (hopen.mem_nhds hyΩ) subset_closure))
        rw [hvg_eq, sum_mul_fderiv_fderiv_add_fderiv_add_smul hv_at hg_cd.contDiffAt]
        simp only [ContinuousLinearMap.map_zero, add_zero]
        linarith [hv_sub yStar hyΩ]
      · have hyFr : yStar ∈ frontier Ω := ⟨hyStarCl, by rwa [hopen.interior_eq]⟩
        have hv_le_M : v yStar ≤ M_bdry := hv_bdry yStar hyFr
        have hM_le_g : M_bdry ≤ g yStar := by
          rw [hg_apply yStar]
          have hexp_le : Real.exp ⟪e, yStar - y₀⟫ ≤ Real.exp (Metric.diam Ω) :=
            Real.exp_le_exp.mpr (hslab yStar hyStarCl).2
          have hnonneg : 0 ≤ Fε / lam * (Real.exp (Metric.diam Ω) - Real.exp ⟪e, yStar - y₀⟫) :=
            mul_nonneg (div_nonneg hFε.le hlam.le) (sub_nonneg.mpr hexp_le)
          linarith
        linarith
    have hvx_le : v x - g x ≤ v yStar - g yStar := isMaxOn_iff.mp hyStarMax x hx
    have hexp_ge : 1 ≤ Real.exp ⟪e, x - y₀⟫ := Real.one_le_exp (hslab x hx).1
    have hgx_le : g x ≤ M_bdry + (Real.exp (Metric.diam Ω) - 1) / lam * Fε := by
      rw [hg_apply x]
      have h1 : Fε / lam * (Real.exp (Metric.diam Ω) - Real.exp ⟪e, x - y₀⟫) ≤
          Fε / lam * (Real.exp (Metric.diam Ω) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hFε.le hlam.le)
      linarith [show Fε / lam * (Real.exp (Metric.diam Ω) - 1) =
        (Real.exp (Metric.diam Ω) - 1) / lam * Fε by ring]
    linarith
  intro x hx
  refine abs_le.mpr ⟨?_, hone_sided hu_cont hu_cd
    (fun z hz ↦ (abs_le.mp (hbdry z hz)).2) (fun y hy ↦ (abs_le.mp (hL y hy)).1) x hx⟩
  have hneg := hone_sided (v := -u) hu_cont.neg hu_cd.neg
    (fun z hz ↦ by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hbdry z hz)).1])
    (fun y hy ↦ by
      have h1 := sum_mul_fderiv_fderiv_add_fderiv_neg (a y) u y 0
      simp only [ContinuousLinearMap.map_zero, add_zero] at h1
      rw [h1]
      linarith [(abs_le.mp (hL y hy)).2]) x hx
  rw [Pi.neg_apply] at hneg
  linarith

end BoundedOpenMaximumPrinciple

end TauCeti.PDE
