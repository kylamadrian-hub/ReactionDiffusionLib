module

public import PaperLib.Dynamics.Hamiltonian.LaxOleinik.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Fiberwise `C²` Legendre–Fenchel Duality

This module develops single-fiber and parametric `C²` Legendre–Fenchel duality on a
finite-dimensional real inner product space `E`, supporting Aubry–Mather and Tonelli Hamiltonian
theory:

- Local uniform convexity (`Dynamics.IsLocallyUniformlyConvex`), superlinearity
  (`Dynamics.IsSuperlinear`), and the real-valued Fenchel conjugate (`Dynamics.fenchelDual`),
  together with nontrivial positive and negative witnesses.
- Single-fiber `C²` Legendre–Fenchel regularity: second-order Taylor and monotonicity bounds on
  balls, global strict convexity and injectivity of `gradient f`, coercive attainment and
  `Dynamics.legendreInv`, Young–Fenchel duality with exact equality characterization, invertibility
  of the Hessian `fderiv ℝ (gradient f) p`, `C¹` regularity of `legendreInv f` via the Inverse
  Function Theorem, `C²` regularity and `gradient (fenchelDual f) = legendreInv f`, preservation of
  local uniform convexity and superlinearity, and exact biconjugacy
  `fenchelDual (fenchelDual f) = f`.
- Parametric `C²` Legendre–Fenchel regularity for `H : E × E → ℝ`: the Legendre Lagrangian
  (`Dynamics.fenchelLagrangian`), inverse Legendre momentum (`Dynamics.legendreMomentum`), `C¹`
  regularity of the global Legendre diffeomorphism, the envelope theorem for
  `fderiv ℝ (fenchelLagrangian H)`, `C²` regularity of `fenchelLagrangian H`, exact biconjugacy
  bridges to `Dynamics.tonelliDualHamiltonian` and `TauCeti.legendreHamiltonian`, and the momentum
  tilting identity.

## Main declarations

- `Dynamics.IsLocallyUniformlyConvex`, `Dynamics.IsSuperlinear`, `Dynamics.fenchelDual`:
  single-fiber convexity, superlinearity, and Fenchel conjugate with nontrivial witnesses.
- `Dynamics.legendreInv`, `Dynamics.gradient_legendreInv`, `Dynamics.legendreInv_gradient`,
  `Dynamics.inner_le_add_fenchelDual`, `Dynamics.inner_eq_add_fenchelDual_iff`:
  Legendre inverse and Young–Fenchel duality.
- `Dynamics.inner_fderiv_gradient_eq_iteratedFDeriv`, `Dynamics.fderivGradientEquiv`,
  `Dynamics.contDiff_legendreInv`, `Dynamics.hasFDerivAt_fenchelDual`,
  `Dynamics.gradient_fenchelDual`, `Dynamics.contDiff_fenchelDual`,
  `Dynamics.isLocallyUniformlyConvex_fenchelDual`, `Dynamics.isSuperlinear_fenchelDual`,
  `Dynamics.fenchelDual_fenchelDual`: single-fiber `C²` Legendre regularity and biconjugacy.
- `Dynamics.fenchelLagrangian`, `Dynamics.legendreMomentum`, `Dynamics.contDiff_fiberGradientMap`,
  `Dynamics.contDiff_legendreMomentum`, `Dynamics.hasFDerivAt_fenchelLagrangian`,
  `Dynamics.contDiff_fenchelLagrangian`, `Dynamics.tonelliDualHamiltonian_fenchelLagrangian`,
  `Dynamics.legendreHamiltonian_fenchelLagrangian`, `Dynamics.fenchelLagrangian_tilt`:
  parametric `C²` Legendre duality, bridges, and momentum tilting.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap InnerProductSpace Topology
open scoped RealInnerProductSpace

/-! ### Local uniform convexity, superlinearity, and the Fenchel conjugate -/

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `f : E → ℝ` is **locally uniformly convex** if it is `C²` and on every closed ball
of radius `R > 0` its second Fréchet derivative satisfies `α ‖h‖² ≤ D²f(p)[h, h]` for some
`α > 0`. -/
def IsLocallyUniformlyConvex (f : E → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ R : ℝ, 0 < R →
    ∃ α : ℝ, 0 < α ∧ ∀ p h : E, ‖p‖ ≤ R → α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f p ![h, h]

lemma isLocallyUniformlyConvex_def (f : E → ℝ) :
    IsLocallyUniformlyConvex f =
      (ContDiff ℝ 2 f ∧ ∀ R : ℝ, 0 < R →
        ∃ α : ℝ, 0 < α ∧ ∀ p h : E, ‖p‖ ≤ R → α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f p ![h, h]) := rfl

@[simp, grind =]
lemma isLocallyUniformlyConvex_iff {f : E → ℝ} :
    IsLocallyUniformlyConvex f ↔
      ContDiff ℝ 2 f ∧ ∀ R : ℝ, 0 < R →
        ∃ α : ℝ, 0 < α ∧ ∀ p h : E, ‖p‖ ≤ R → α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f p ![h, h] :=
  Iff.rfl

/-- A locally uniformly convex function is `C²`. -/
lemma IsLocallyUniformlyConvex.contDiff {f : E → ℝ} (hf : IsLocallyUniformlyConvex f) :
    ContDiff ℝ 2 f := hf.1

/-- Extract the uniform Hessian lower bound on a ball of radius `R > 0`. -/
lemma IsLocallyUniformlyConvex.exists_hessian_bound {f : E → ℝ} (hf : IsLocallyUniformlyConvex f)
    {R : ℝ} (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ p h : E, ‖p‖ ≤ R → α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f p ![h, h] :=
  hf.2 R hR

/-- Negative witness: on any nontrivial real normed space, the zero function is not locally
uniformly convex. -/
theorem not_isLocallyUniformlyConvex_zero [Nontrivial E] :
    ¬ IsLocallyUniformlyConvex (fun _ : E ↦ (0 : ℝ)) := by
  intro hf
  obtain ⟨α, hα, hbound⟩ := hf.exists_hessian_bound one_pos
  obtain ⟨h, hh⟩ := exists_ne (0 : E)
  have h0 := hbound 0 h (by simp)
  have hzero : iteratedFDeriv ℝ 2 (fun _ : E ↦ (0 : ℝ)) 0 ![h, h] = 0 := by
    rw [iteratedFDeriv_two_apply]; simp
  rw [hzero] at h0
  linarith [mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hh))]

end Predicates

section Superlinear

variable {E : Type*} [NormedAddCommGroup E]

/-- A function `f : E → ℝ` is **superlinear** if for every slope `M : ℝ` there exists `R > 0`
such that `M ‖p‖ ≤ f p` whenever `R ≤ ‖p‖`. -/
def IsSuperlinear (f : E → ℝ) : Prop :=
  ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ p : E, R ≤ ‖p‖ → M * ‖p‖ ≤ f p

lemma isSuperlinear_def (f : E → ℝ) :
    IsSuperlinear f = (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ p : E, R ≤ ‖p‖ → M * ‖p‖ ≤ f p) := rfl

@[simp, grind =]
lemma isSuperlinear_iff {f : E → ℝ} :
    IsSuperlinear f ↔ ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ p : E, R ≤ ‖p‖ → M * ‖p‖ ≤ f p := Iff.rfl

/-- A continuous superlinear function on a proper normed space admits a global affine minorant of
every slope `M : ℝ`. -/
theorem IsSuperlinear.exists_linear_lower_bound [ProperSpace E] {f : E → ℝ}
    (hf_sup : IsSuperlinear f) (hf_cont : Continuous f) (M : ℝ) :
    ∃ C : ℝ, ∀ p : E, M * ‖p‖ - C ≤ f p := by
  obtain ⟨R, hR, htail⟩ := hf_sup M
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    ((continuous_const.mul continuous_norm).sub hf_cont).continuousOn
  refine ⟨max 0 (M * ‖p₀‖ - f p₀), fun p ↦ ?_⟩
  by_cases hp : ‖p‖ ≤ R
  · have hle : M * ‖p‖ - f p ≤ M * ‖p₀‖ - f p₀ := hp₀ (by simpa [Metric.mem_closedBall] using hp)
    linarith [le_max_right (0 : ℝ) (M * ‖p₀‖ - f p₀)]
  · linarith [htail p (le_of_not_ge hp), le_max_left (0 : ℝ) (M * ‖p₀‖ - f p₀)]

/-- Positive witness: `p ↦ (1 / 2) ‖p‖²` is superlinear on any normed additive group. -/
theorem isSuperlinear_half_norm_sq :
    IsSuperlinear (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := fun M ↦
  ⟨max 1 (2 * M), lt_of_lt_of_le one_pos (le_max_left _ _), fun p hp ↦ by
    nlinarith [norm_nonneg p, le_trans (le_max_right 1 (2 * M)) hp]⟩

/-- Negative witness: on any nontrivial real normed space, the zero function is not superlinear. -/
theorem not_isSuperlinear_zero [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsSuperlinear (fun _ : E ↦ (0 : ℝ)) := by
  intro hsup
  obtain ⟨R, hR, htail⟩ := hsup 1
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set p : E := (R / ‖e‖) • e
  have hnorm : ‖p‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg e)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  have hle := htail p hnorm.ge
  rw [hnorm, one_mul] at hle
  linarith

/-- On any nontrivial real normed space, there exist both a superlinear function and a smooth
non-superlinear function. -/
theorem exists_isSuperlinear_and_not [NormedSpace ℝ E] [Nontrivial E] :
    ∃ f₁ f₂ : E → ℝ, IsSuperlinear f₁ ∧ ¬ IsSuperlinear f₂ :=
  ⟨fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2, fun _ ↦ 0, isSuperlinear_half_norm_sq, not_isSuperlinear_zero⟩

end Superlinear

section InnerPredicates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive witness: on any real inner product space, `p ↦ (1 / 2) ‖p‖²` is locally uniformly
convex with modulus `1`. -/
theorem isLocallyUniformlyConvex_half_norm_sq :
    IsLocallyUniformlyConvex (fun p : E ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
  refine ⟨contDiff_const.mul (contDiff_norm_sq ℝ), fun _ _ ↦ ⟨1, one_pos, fun p h _ ↦ ?_⟩⟩
  have hfderiv : fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) = innerSL ℝ := by
    ext u w
    rw [((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
  rw [iteratedFDeriv_two_apply, hfderiv, ContinuousLinearMap.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]

/-- On any nontrivial real inner product space, there exist both a locally uniformly convex
function and a smooth function failing local uniform convexity. -/
theorem exists_isLocallyUniformlyConvex_and_not [Nontrivial E] :
    ∃ f₁ f₂ : E → ℝ, IsLocallyUniformlyConvex f₁ ∧ ¬ IsLocallyUniformlyConvex f₂ :=
  ⟨fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2, fun _ ↦ 0,
    isLocallyUniformlyConvex_half_norm_sq, not_isLocallyUniformlyConvex_zero⟩

/-- The real-valued **Fenchel conjugate** `f*(v) = sup_{p ∈ E} (⟪p, v⟫ - f p)`. -/
noncomputable def fenchelDual (f : E → ℝ) (v : E) : ℝ :=
  sSup (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p)

lemma fenchelDual_def (f : E → ℝ) :
    fenchelDual f = fun v ↦ sSup (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p) := rfl

@[simp, grind =]
lemma fenchelDual_apply (f : E → ℝ) (v : E) :
    fenchelDual f v = sSup (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p) := rfl

/-- Translation in the argument tilts the Fenchel conjugate by subtracting `⟪P, v⟫`, provided the
Fenchel range is bounded above. -/
theorem fenchelDual_comp_add_left {f : E → ℝ} {v : E}
    (hbdd : BddAbove (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p)) (P : E) :
    fenchelDual (fun p ↦ f (P + p)) v = fenchelDual f v - ⟪P, v⟫_ℝ := by
  rw [fenchelDual_apply, fenchelDual_apply]
  have hbdd' : BddAbove (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f (P + p)) := by
    obtain ⟨B, hB⟩ := hbdd
    refine ⟨B - ⟪P, v⟫_ℝ, by
      rintro _ ⟨p, rfl⟩
      have hle : ⟪P + p, v⟫_ℝ - f (P + p) ≤ B := hB ⟨P + p, rfl⟩
      rw [inner_add_left] at hle; linarith⟩
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_) (sub_le_iff_le_add.mpr (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_))
  · rintro _ ⟨p, rfl⟩
    have hle : ⟪P + p, v⟫_ℝ - f (P + p) ≤ sSup (Set.range fun q : E ↦ ⟪q, v⟫_ℝ - f q) :=
      le_csSup hbdd ⟨P + p, rfl⟩
    rw [inner_add_left] at hle; linarith
  · rintro _ ⟨q, rfl⟩
    have hle : ⟪q - P, v⟫_ℝ - f (P + (q - P)) ≤
        sSup (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f (P + p)) := le_csSup hbdd' ⟨q - P, rfl⟩
    rw [add_sub_cancel, inner_sub_left] at hle; linarith

end InnerPredicates

/-! ### Single-fiber `C²` Legendre–Fenchel regularity -/

section SingleFiber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Second-order Taylor and monotonicity bounds along a segment inside a closed ball where the
Hessian has a uniform lower bound `α`. -/
private lemma taylor_and_mono_of_hessian_bound {f : E → ℝ} (hf_cd : ContDiff ℝ 2 f)
    {R α : ℝ} (hbound : ∀ x h : E, ‖x‖ ≤ R → α * ‖h‖ ^ 2 ≤ iteratedFDeriv ℝ 2 f x ![h, h])
    {p q : E} (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) :
    f p + ⟪gradient f p, q - p⟫_ℝ + (α / 2) * ‖q - p‖ ^ 2 ≤ f q ∧
      α * ‖q - p‖ ^ 2 ≤ ⟪gradient f q - gradient f p, q - p⟫_ℝ := by
  let γ : ℝ → E := fun t ↦ p + t • (q - p)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (q - p)).const_add p
  have hγ_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ ≤ R := fun t ht ↦ by
    have hrewrite : γ t = (1 - t) • p + t • q := by
      simp only [γ, sub_smul, one_smul, smul_sub]; abel
    rw [hrewrite]
    calc ‖(1 - t) • p + t • q‖ ≤ ‖(1 - t) • p‖ + ‖t • q‖ := norm_add_le _ _
      _ = (1 - t) * ‖p‖ + t * ‖q‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
      _ ≤ (1 - t) * R + t * R := by nlinarith [ht.1, ht.2]
      _ = R := by ring
  let φ : ℝ → ℝ := fun t ↦ f (γ t)
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ f (γ t) (q - p)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t ↦
    ((hf_cd.differentiable (by norm_num)) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (iteratedFDeriv ℝ 2 f (γ t) ![q - p, q - p]) t := fun t ↦ by
    have h1 := (((hf_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)
      (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact (h1.clm_apply (hasDerivAt_const t (q - p))).congr_deriv (by
      simp [iteratedFDeriv_two_apply])
  let g₁ : ℝ → ℝ := fun t ↦ ψ t - α * ‖q - p‖ ^ 2 * t
  have hg₁_deriv : ∀ t : ℝ,
      HasDerivAt g₁ (iteratedFDeriv ℝ 2 f (γ t) ![q - p, q - p] - α * ‖q - p‖ ^ 2) t := fun t ↦
    ((hψ_deriv t).sub ((hasDerivAt_id' t).const_mul (α * ‖q - p‖ ^ 2))).congr_deriv (by ring)
  have hg₁_mono : MonotoneOn g₁ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hg₁_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₁_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hg₁_deriv t).deriv]
        exact sub_nonneg.mpr (hbound (γ t) (q - p) (hγ_norm t (interior_subset ht)))
  let g₂ : ℝ → ℝ := fun t ↦ φ t - φ 0 - ψ 0 * t - (α / 2) * ‖q - p‖ ^ 2 * t ^ 2
  have hg₂_deriv : ∀ t : ℝ, HasDerivAt g₂ (g₁ t - g₁ 0) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ (α / 2) * ‖q - p‖ ^ 2 * s ^ 2) (α * ‖q - p‖ ^ 2 * t) t := by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      exact (hpow.const_mul ((α / 2) * ‖q - p‖ ^ 2)).congr_deriv (by ring)
    have hlin : HasDerivAt (fun s : ℝ ↦ ψ 0 * s) (ψ 0) t :=
      ((hasDerivAt_id' t).const_mul (ψ 0)).congr_deriv (by ring)
    exact ((((hφ_deriv t).sub_const (φ 0)).sub hlin).sub hsq).congr_deriv (by
      simp only [g₁, mul_zero, sub_zero]; ring)
  have hg₂_mono : MonotoneOn g₂ (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t _ ↦ (hg₂_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg₂_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hg₂_deriv t).deriv]
        exact sub_nonneg.mpr (hg₁_mono (Set.left_mem_Icc.mpr zero_le_one) (interior_subset ht)
          (interior_subset ht).1)
  have h01 := hg₁_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h02 := hg₂_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ]
  have hψ0 : ψ 0 = ⟪gradient f p, q - p⟫_ℝ := by simp only [ψ, hγ0, inner_gradient_left]
  have hψ1 : ψ 1 = ⟪gradient f q, q - p⟫_ℝ := by simp only [ψ, hγ1, inner_gradient_left]
  refine ⟨?_, ?_⟩
  · simp only [g₂, φ, hγ0, hγ1, hψ0, mul_zero, zero_pow two_ne_zero, mul_one, one_pow,
      sub_self] at h02; linarith
  · rw [inner_sub_left, ← hψ0, ← hψ1]; simp only [g₁, mul_zero, sub_zero, mul_one] at h01; linarith

/-- **Second-order Taylor and monotonicity bounds on balls.** For a locally uniformly convex
function `f` and any `R > 0`, there is `α > 0` such that all `p, q` with `‖p‖ ≤ R`, `‖q‖ ≤ R`
satisfy both `f p + ⟪gradient f p, q - p⟫ + (α / 2) ‖q - p‖² ≤ f q` and
`α ‖q - p‖² ≤ ⟪gradient f q - gradient f p, q - p⟫`. -/
theorem IsLocallyUniformlyConvex.exists_taylor_and_gradient_mono_on_ball {f : E → ℝ}
    (hf : IsLocallyUniformlyConvex f) {R : ℝ} (hR : 0 < R) :
    ∃ α : ℝ, 0 < α ∧ ∀ p q : E, ‖p‖ ≤ R → ‖q‖ ≤ R →
      f p + ⟪gradient f p, q - p⟫_ℝ + (α / 2) * ‖q - p‖ ^ 2 ≤ f q ∧
        α * ‖q - p‖ ^ 2 ≤ ⟪gradient f q - gradient f p, q - p⟫_ℝ := by
  obtain ⟨α, hα, hbound⟩ := hf.exists_hessian_bound hR
  exact ⟨α, hα, fun p q hp hq ↦ taylor_and_mono_of_hessian_bound hf.contDiff hbound hp hq⟩

/-- **Global strict monotonicity of `gradient f`:**
`0 < ⟪gradient f q - gradient f p, q - p⟫` whenever `q ≠ p`. -/
theorem IsLocallyUniformlyConvex.inner_gradient_sub_pos {f : E → ℝ}
    (hf : IsLocallyUniformlyConvex f) {p q : E} (hpq : q ≠ p) :
    0 < ⟪gradient f q - gradient f p, q - p⟫_ℝ := by
  obtain ⟨α, hα, hball⟩ := hf.exists_taylor_and_gradient_mono_on_ball
    (lt_of_lt_of_le one_pos (le_max_right (max ‖p‖ ‖q‖) 1))
  have hmono := (hball p q (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))).2
  linarith [mul_pos hα (sq_pos_of_pos (norm_sub_pos_iff.mpr hpq))]

/-- **Global strict supporting hyperplane inequality:**
`f p + ⟪gradient f p, q - p⟫ < f q` whenever `q ≠ p`. -/
theorem IsLocallyUniformlyConvex.add_inner_gradient_lt {f : E → ℝ}
    (hf : IsLocallyUniformlyConvex f) {p q : E} (hpq : q ≠ p) :
    f p + ⟪gradient f p, q - p⟫_ℝ < f q := by
  obtain ⟨α, hα, hball⟩ := hf.exists_taylor_and_gradient_mono_on_ball
    (lt_of_lt_of_le one_pos (le_max_right (max ‖p‖ ‖q‖) 1))
  have htaylor := (hball p q (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))).1
  have hpos : 0 < (α / 2) * ‖q - p‖ ^ 2 := by
    have hn : 0 < ‖q - p‖ := norm_sub_pos_iff.mpr hpq; positivity
  linarith

/-- Global supporting hyperplane inequality for a locally uniformly convex function. -/
theorem IsLocallyUniformlyConvex.add_inner_gradient_le {f : E → ℝ}
    (hf : IsLocallyUniformlyConvex f) (p q : E) :
    f p + ⟪gradient f p, q - p⟫_ℝ ≤ f q := by
  rcases eq_or_ne q p with rfl | hpq
  · simp
  · exact (hf.add_inner_gradient_lt hpq).le

/-- The gradient of a locally uniformly convex function is globally injective. -/
theorem IsLocallyUniformlyConvex.gradient_injective {f : E → ℝ}
    (hf : IsLocallyUniformlyConvex f) : Function.Injective (gradient f) := fun p q h ↦ by
  by_contra hpq
  have hpos := hf.inner_gradient_sub_pos (Ne.symm hpq)
  rw [h, sub_self, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- For a continuous superlinear function `f`, the Fenchel range `p ↦ ⟪p, v⟫ - f p` is bounded
above for every `v : E`. -/
theorem bddAbove_fenchelDual_range {f : E → ℝ} (hf_cont : Continuous f)
    (hf_sup : IsSuperlinear f) (v : E) :
    BddAbove (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - f p) := by
  obtain ⟨C, hC⟩ := hf_sup.exists_linear_lower_bound hf_cont (‖v‖ + 1)
  exact ⟨C, by rintro _ ⟨p, rfl⟩; linarith [real_inner_le_norm p v, hC p, norm_nonneg p]⟩

/-- **Coercive attainment of the Legendre equation.** If `f` is locally uniformly convex and
superlinear, then for every `v : E` there exists a unique `p : E` with `gradient f p = v`. -/
theorem existsUnique_gradient_eq {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (v : E) :
    ∃! p : E, gradient f p = v := by
  let g : E → ℝ := fun p ↦ f p - ⟪p, v⟫_ℝ
  obtain ⟨C, hC⟩ := hf_sup.exists_linear_lower_bound hf_conv.contDiff.continuous (‖v‖ + 1)
  set R : ℝ := max 1 (C + g 0 + 1)
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨p₀, _, hp₀_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    (hf_conv.contDiff.continuous.sub (continuous_id.inner continuous_const)).continuousOn
  have hmin : IsLocalMin g p₀ := Filter.Eventually.of_forall fun p ↦ by
    by_cases hp : ‖p‖ ≤ R
    · exact hp₀_min (by simpa [Metric.mem_closedBall] using hp)
    · have h0 : g p₀ ≤ g 0 := hp₀_min (Metric.mem_closedBall_self hR.le)
      dsimp only [g] at h0 ⊢
      linarith [lt_of_not_ge hp, le_max_right (1 : ℝ) (C + g 0 + 1), real_inner_le_norm p v, hC p]
  have hfd_g : HasFDerivAt g (fderiv ℝ f p₀ - toDual ℝ E v) p₀ := by
    have hlin : HasFDerivAt (fun p : E ↦ ⟪p, v⟫_ℝ) (toDual ℝ E v) p₀ := by
      rw [show (fun p : E ↦ ⟪p, v⟫_ℝ) = (toDual ℝ E v : E → ℝ) from funext (real_inner_comm v)]
      exact (toDual ℝ E v).hasFDerivAt
    exact ((hf_conv.contDiff.differentiable (by norm_num)) p₀).hasFDerivAt.sub hlin
  have hgrad : gradient f p₀ = v := (toDual ℝ E).injective <| by
    rw [toDual_gradient]; exact sub_eq_zero.mp (hfd_g.fderiv.symm.trans hmin.fderiv_eq_zero)
  exact ⟨p₀, hgrad, fun q hq ↦ hf_conv.gradient_injective (hq.trans hgrad.symm)⟩

/-- At a point `p` with `gradient f p = v`, the Fenchel conjugate attains its supremum:
`fenchelDual f v = ⟪p, v⟫ - f p`. -/
theorem fenchelDual_eq_of_gradient_eq {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    {p v : E} (hp : gradient f p = v) :
    fenchelDual f v = ⟪p, v⟫_ℝ - f p := by
  have hupper : ∀ q : E, ⟪q, v⟫_ℝ - f q ≤ ⟪p, v⟫_ℝ - f p := fun q ↦ by
    have h := hf_conv.add_inner_gradient_le p q
    rw [hp, inner_sub_right, real_inner_comm q v, real_inner_comm p v] at h; linarith
  exact le_antisymm (csSup_le ⟨_, ⟨p, rfl⟩⟩ (by rintro _ ⟨q, rfl⟩; exact hupper q))
    (le_csSup ⟨⟪p, v⟫_ℝ - f p, by rintro _ ⟨q, rfl⟩; exact hupper q⟩ ⟨p, rfl⟩)

/-- **Unique maximization of the Fenchel integrand.** When `gradient f p = v`, every `q ≠ p`
satisfies `⟪q, v⟫ - f q < fenchelDual f v`. -/
theorem inner_sub_lt_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    {p q v : E} (hp : gradient f p = v) (hqp : q ≠ p) :
    ⟪q, v⟫_ℝ - f q < fenchelDual f v := by
  rw [fenchelDual_eq_of_gradient_eq hf_conv hp]
  have h := hf_conv.add_inner_gradient_lt hqp
  rw [hp, inner_sub_right, real_inner_comm q v, real_inner_comm p v] at h; linarith

/-- The **inverse Legendre map** `legendreInv f : E → E`, defined as
`Function.invFun (gradient f)`. -/
noncomputable def legendreInv (f : E → ℝ) (v : E) : E :=
  Function.invFun (gradient f) v

lemma legendreInv_def (f : E → ℝ) : legendreInv f = Function.invFun (gradient f) := rfl

@[simp, grind =]
lemma legendreInv_apply (f : E → ℝ) (v : E) : legendreInv f v = Function.invFun (gradient f) v :=
  rfl

/-- Right-inverse property: `gradient f (legendreInv f v) = v`. -/
theorem gradient_legendreInv {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (v : E) :
    gradient f (legendreInv f v) = v := by
  obtain ⟨p, hp, _⟩ := existsUnique_gradient_eq hf_conv hf_sup v
  exact Function.invFun_eq ⟨p, hp⟩

/-- Left-inverse property: `legendreInv f (gradient f p) = p`. -/
theorem legendreInv_gradient {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f) (p : E) :
    legendreInv f (gradient f p) = p :=
  Function.leftInverse_invFun hf_conv.gradient_injective p

/-- Characterization of the Legendre inverse: `legendreInv f v = p ↔ gradient f p = v`. -/
theorem legendreInv_eq_iff {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) {v p : E} :
    legendreInv f v = p ↔ gradient f p = v :=
  ⟨fun h ↦ by rw [← h]; exact gradient_legendreInv hf_conv hf_sup v,
   fun h ↦ by rw [← h]; exact legendreInv_gradient hf_conv p⟩

/-- Exact formula `fenchelDual f v = ⟪legendreInv f v, v⟫ - f (legendreInv f v)`. -/
theorem fenchelDual_eq_inner_sub {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (v : E) :
    fenchelDual f v = ⟪legendreInv f v, v⟫_ℝ - f (legendreInv f v) :=
  fenchelDual_eq_of_gradient_eq hf_conv (gradient_legendreInv hf_conv hf_sup v)

/-- **Young–Fenchel inequality:** `⟪p, v⟫ ≤ f p + fenchelDual f v`. -/
theorem inner_le_add_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (p v : E) :
    ⟪p, v⟫_ℝ ≤ f p + fenchelDual f v := by
  have hle : ⟪p, v⟫_ℝ - f p ≤ fenchelDual f v :=
    le_csSup (bddAbove_fenchelDual_range hf_conv.contDiff.continuous hf_sup v) ⟨p, rfl⟩
  linarith

/-- **Young–Fenchel equality characterization:**
`⟪p, v⟫ = f p + fenchelDual f v ↔ gradient f p = v`. -/
theorem inner_eq_add_fenchelDual_iff {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (p v : E) :
    ⟪p, v⟫_ℝ = f p + fenchelDual f v ↔ gradient f p = v := by
  refine ⟨fun heq ↦ ?_, fun hgrad ↦ by rw [fenchelDual_eq_of_gradient_eq hf_conv hgrad]; ring⟩
  by_contra hne
  have hpv : p ≠ legendreInv f v := fun h ↦ hne ((legendreInv_eq_iff hf_conv hf_sup).mp h.symm)
  linarith [inner_sub_lt_fenchelDual hf_conv (gradient_legendreInv hf_conv hf_sup v) hpv]

/-- The derivative of `gradient f` computes the second Fréchet derivative of `f`:
`⟪fderiv ℝ (gradient f) p u, w⟫ = iteratedFDeriv ℝ 2 f p ![u, w]`. -/
theorem inner_fderiv_gradient_eq_iteratedFDeriv {f : E → ℝ} (hf_cd : ContDiff ℝ 2 f) (p u w : E) :
    ⟪fderiv ℝ (gradient f) p u, w⟫_ℝ = iteratedFDeriv ℝ 2 f p ![u, w] := by
  have hf'_diff := (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p
  have hfd : fderiv ℝ (gradient f) p =
      ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        (fderiv ℝ (fderiv ℝ f) p) :=
    (((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp p
      hf'_diff.hasFDerivAt).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply]
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    toDual_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

private lemma contDiff_gradient_of_contDiff_two {f : E → ℝ} (hf_cd : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) :=
  ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (hf_cd.fderiv_right (m := 1) (by norm_num))

/-- The Hessian operator `fderiv ℝ (gradient f) p` of a locally uniformly convex function is
injective at every `p : E`. -/
theorem fderiv_gradient_injective {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f) (p : E) :
    Function.Injective (fderiv ℝ (gradient f) p) := by
  obtain ⟨α, hα, hbound⟩ :=
    hf_conv.exists_hessian_bound (lt_of_lt_of_le one_pos (le_max_right ‖p‖ 1))
  intro u w huw
  have hker : fderiv ℝ (gradient f) p (u - w) = 0 := by rw [map_sub, huw, sub_self]
  have hle := hbound p (u - w) (le_max_left ‖p‖ 1)
  rw [← inner_fderiv_gradient_eq_iteratedFDeriv hf_conv.contDiff, hker, inner_zero_left] at hle
  have hsq : ‖u - w‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hα
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u - w)]))

/-- The Hessian `fderiv ℝ (gradient f) p` as a `ContinuousLinearEquiv` on finite-dimensional `E`. -/
noncomputable def fderivGradientEquiv {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f) (p : E) :
    E ≃L[ℝ] E :=
  (LinearEquiv.ofBijective (fderiv ℝ (gradient f) p).toLinearMap
    ⟨fderiv_gradient_injective hf_conv p,
      LinearMap.injective_iff_surjective.mp (fderiv_gradient_injective hf_conv p)⟩
  ).toContinuousLinearEquiv

@[simp]
lemma fderivGradientEquiv_toContinuousLinearMap {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (p : E) : (fderivGradientEquiv hf_conv p : E →L[ℝ] E) = fderiv ℝ (gradient f) p := rfl

@[simp]
lemma fderivGradientEquiv_apply {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f) (p u : E) :
    fderivGradientEquiv hf_conv p u = fderiv ℝ (gradient f) p u := rfl

/-- **Inverse Function Theorem for `legendreInv f`.** At `gradient f p`, the Legendre inverse is
strictly differentiable with derivative `(fderivGradientEquiv hf_conv p).symm` and `C¹`. -/
theorem hasStrictFDerivAt_and_contDiffAt_legendreInv {f : E → ℝ}
    (hf_conv : IsLocallyUniformlyConvex f) (p : E) :
    HasStrictFDerivAt (legendreInv f) ((fderivGradientEquiv hf_conv p).symm : E →L[ℝ] E)
      (gradient f p) ∧ ContDiffAt ℝ 1 (legendreInv f) (gradient f p) := by
  have hcd := (contDiff_gradient_of_contDiff_two hf_conv.contDiff).contDiffAt (x := p)
  have hfd : HasFDerivAt (gradient f) (fderivGradientEquiv hf_conv p : E →L[ℝ] E) p :=
    (hcd.differentiableAt one_ne_zero).hasFDerivAt
  have hstrict := hcd.hasStrictFDerivAt hfd one_ne_zero
  have heq : legendreInv f =ᶠ[𝓝 (gradient f p)]
      hstrict.localInverse (gradient f) (fderivGradientEquiv hf_conv p) p :=
    hstrict.localInverse_unique (Filter.Eventually.of_forall (legendreInv_gradient hf_conv))
  exact ⟨hstrict.to_localInverse.congr_of_eventuallyEq heq.symm,
    (hcd.to_localInverse hfd one_ne_zero).congr_of_eventuallyEq heq⟩

/-- **`C¹` regularity of the inverse Legendre map.** -/
theorem contDiff_legendreInv {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : ContDiff ℝ 1 (legendreInv f) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  have h := (hasStrictFDerivAt_and_contDiffAt_legendreInv hf_conv (legendreInv f v)).2
  rwa [gradient_legendreInv hf_conv hf_sup v] at h

/-- Derivative composition identity:
`(fderiv ℝ (gradient f) (legendreInv f v)).comp (fderiv ℝ (legendreInv f) v) = id`. -/
theorem fderiv_gradient_comp_fderiv_legendreInv {f : E → ℝ}
    (hf_conv : IsLocallyUniformlyConvex f) (hf_sup : IsSuperlinear f) (v : E) :
    (fderiv ℝ (gradient f) (legendreInv f v)).comp (fderiv ℝ (legendreInv f) v) =
      ContinuousLinearMap.id ℝ E := by
  have h := (hasStrictFDerivAt_and_contDiffAt_legendreInv hf_conv (legendreInv f v)).1
  rw [gradient_legendreInv hf_conv hf_sup v] at h
  rw [h.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext (fderivGradientEquiv hf_conv (legendreInv f v)).apply_symm_apply

/-- Reverse derivative composition identity:
`(fderiv ℝ (legendreInv f) (gradient f p)).comp (fderiv ℝ (gradient f) p) = id`. -/
theorem fderiv_legendreInv_comp_fderiv_gradient {f : E → ℝ}
    (hf_conv : IsLocallyUniformlyConvex f) (p : E) :
    (fderiv ℝ (legendreInv f) (gradient f p)).comp (fderiv ℝ (gradient f) p) =
      ContinuousLinearMap.id ℝ E := by
  rw [(hasStrictFDerivAt_and_contDiffAt_legendreInv hf_conv p).1.hasFDerivAt.fderiv]
  exact ContinuousLinearMap.ext (fderivGradientEquiv hf_conv p).symm_apply_apply

/-- **Derivative of the Fenchel conjugate:** `fenchelDual f` has Fréchet derivative
`toDual ℝ E (legendreInv f v)` at `v`. -/
theorem hasFDerivAt_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (v : E) :
    HasFDerivAt (fenchelDual f) (toDual ℝ E (legendreInv f v)) v := by
  rw [show fenchelDual f = fun w ↦ ⟪legendreInv f w, w⟫_ℝ - f (legendreInv f w) from
    funext (fenchelDual_eq_inner_sub hf_conv hf_sup)]
  have hinv := (contDiff_legendreInv hf_conv hf_sup).differentiable one_ne_zero v
  have hf := (hf_conv.contDiff.differentiable (by norm_num)) (legendreInv f v)
  refine ((hinv.hasFDerivAt.inner ℝ (hasFDerivAt_id v)).sub
    (hf.hasFDerivAt.comp v hinv.hasFDerivAt)).congr_fderiv (ContinuousLinearMap.ext fun δv ↦ ?_)
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, toDual_apply_apply, id_eq,
    ← inner_gradient_left, gradient_legendreInv hf_conv hf_sup v,
    real_inner_comm (fderiv ℝ (legendreInv f) v δv) v]
  ring

/-- The gradient of `fenchelDual f` at `v` is `legendreInv f v`. -/
theorem gradient_fenchelDual_apply {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (v : E) : gradient (fenchelDual f) v = legendreInv f v := by
  simpa using (hasFDerivAt_fenchelDual hf_conv hf_sup v).hasGradientAt.gradient

/-- Function-level gradient identity `gradient (fenchelDual f) = legendreInv f`. -/
theorem gradient_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : gradient (fenchelDual f) = legendreInv f :=
  funext (gradient_fenchelDual_apply hf_conv hf_sup)

/-- **`C²` regularity of the Fenchel conjugate.** -/
theorem contDiff_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : ContDiff ℝ 2 (fenchelDual f) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun v ↦ (hasFDerivAt_fenchelDual hf_conv hf_sup v).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  rw [show fderiv ℝ (fenchelDual f) =
      ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap) ∘ (legendreInv f) from
    funext fun v ↦ (hasFDerivAt_fenchelDual hf_conv hf_sup v).fderiv]
  exact ((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (contDiff_legendreInv hf_conv hf_sup)

/-- **Local uniform convexity of the Fenchel conjugate.** On any ball `‖v‖ ≤ R`, the Hessian of
`fenchelDual f` is uniformly positive definite with explicit lower bound from the inverse Hessian
of `f`. -/
theorem isLocallyUniformlyConvex_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : IsLocallyUniformlyConvex (fenchelDual f) := by
  have hcd_dual := contDiff_fenchelDual hf_conv hf_sup
  refine ⟨hcd_dual, fun R hR ↦ ?_⟩
  have hcomp := isCompact_closedBall (0 : E) R
  have hne : (Metric.closedBall (0 : E) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR.le⟩
  have hinv_cont := (contDiff_legendreInv hf_conv hf_sup).continuous
  obtain ⟨v₁, _, hv₁⟩ := hcomp.exists_isMaxOn hne hinv_cont.norm.continuousOn
  obtain ⟨α, hα, hbound⟩ := hf_conv.exists_hessian_bound
    (lt_of_lt_of_le one_pos (le_max_right ‖legendreInv f v₁‖ 1))
  have hA_cont : Continuous (fun v : E ↦ ‖fderiv ℝ (gradient f) (legendreInv f v)‖) :=
    (((contDiff_gradient_of_contDiff_two hf_conv.contDiff).continuous_fderiv one_ne_zero).comp
      hinv_cont).norm
  obtain ⟨v₂, _, hv₂⟩ := hcomp.exists_isMaxOn hne hA_cont.continuousOn
  set M : ℝ := max ‖fderiv ℝ (gradient f) (legendreInv f v₂)‖ 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨α / M ^ 2, div_pos hα (sq_pos_of_pos hM), fun v h hv ↦ ?_⟩
  have hv_mem : v ∈ Metric.closedBall (0 : E) R := by simpa [Metric.mem_closedBall] using hv
  set u : E := fderiv ℝ (legendreInv f) v h
  have hAu : fderiv ℝ (gradient f) (legendreInv f v) u = h := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun L : E →L[ℝ] E ↦ L h) (fderiv_gradient_comp_fderiv_legendreInv hf_conv hf_sup v)
  have hnorm_h : ‖h‖ ≤ M * ‖u‖ := by
    rw [← hAu]
    exact (le_opNorm _ u).trans
      (mul_le_mul_of_nonneg_right (le_trans (hv₂ hv_mem) (le_max_left _ _)) (norm_nonneg u))
  have hsq_h : ‖h‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    nlinarith [norm_nonneg h, mul_nonneg hM.le (norm_nonneg u)]
  have hhess : iteratedFDeriv ℝ 2 (fenchelDual f) v ![h, h] =
      iteratedFDeriv ℝ 2 f (legendreInv f v) ![u, u] := by
    rw [← inner_fderiv_gradient_eq_iteratedFDeriv hcd_dual,
      ← inner_fderiv_gradient_eq_iteratedFDeriv hf_conv.contDiff,
      gradient_fenchelDual hf_conv hf_sup]
    change ⟪u, h⟫_ℝ = ⟪fderiv ℝ (gradient f) (legendreInv f v) u, u⟫_ℝ
    rw [hAu, real_inner_comm]
  rw [hhess]
  have hdiv : α / M ^ 2 * ‖h‖ ^ 2 ≤ α * ‖u‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM)]; nlinarith [hα]
  exact hdiv.trans (hbound (legendreInv f v) u (le_trans (hv₁ hv_mem) (le_max_left _ _)))

/-- **Superlinearity of the Fenchel conjugate.** -/
theorem isSuperlinear_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : IsSuperlinear (fenchelDual f) := fun M ↦ by
  set r : ℝ := max M 0 + 1
  have hr : 0 < r := by linarith [le_max_right M 0]
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBall (0 : E) r).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr.le⟩ hf_conv.contDiff.continuous.continuousOn
  refine ⟨max 1 (f p₀), lt_of_lt_of_le one_pos (le_max_left _ _), fun v hv ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hv
  set p : E := (r / ‖v‖) • v
  have hp_norm : ‖p‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hv_pos.le),
      div_mul_cancel₀ _ hv_pos.ne']
  have hfp : f p ≤ f p₀ := hp₀ (by simp [Metric.mem_closedBall, hp_norm])
  have hinner : ⟪p, v⟫_ℝ = r * ‖v‖ := by
    rw [inner_smul_left, real_inner_self_eq_norm_sq]; simp only [RCLike.conj_to_real]
    field_simp [hv_pos.ne']
  have hfy := inner_le_add_fenchelDual hf_conv hf_sup p v
  rw [hinner] at hfy
  nlinarith [le_max_left M 0, le_trans (le_max_right 1 (f p₀)) hv]

/-- **Exact biconjugacy** pointwise: `fenchelDual (fenchelDual f) p = f p`. -/
theorem fenchelDual_fenchelDual_apply {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) (p : E) : fenchelDual (fenchelDual f) p = f p := by
  have hgrad' : gradient (fenchelDual f) (gradient f p) = p := by
    rw [gradient_fenchelDual_apply hf_conv hf_sup, legendreInv_gradient hf_conv]
  rw [fenchelDual_eq_of_gradient_eq (isLocallyUniformlyConvex_fenchelDual hf_conv hf_sup) hgrad',
    fenchelDual_eq_of_gradient_eq hf_conv rfl, real_inner_comm p (gradient f p)]
  ring

/-- **Exact biconjugacy** as a function equality: `fenchelDual (fenchelDual f) = f`. -/
theorem fenchelDual_fenchelDual {f : E → ℝ} (hf_conv : IsLocallyUniformlyConvex f)
    (hf_sup : IsSuperlinear f) : fenchelDual (fenchelDual f) = f :=
  funext (fenchelDual_fenchelDual_apply hf_conv hf_sup)

end SingleFiber

/-! ### Parametric `C²` Legendre–Fenchel duality -/

section Parametric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **parametric Fenchel Lagrangian** associated to a Hamiltonian `H : E × E → ℝ`:
`L(x, v) = sup_{p ∈ E} (⟪p, v⟫ - H(x, p))`. -/
noncomputable def fenchelLagrangian (H : E × E → ℝ) (xv : E × E) : ℝ :=
  fenchelDual (fun p ↦ H (xv.1, p)) xv.2

lemma fenchelLagrangian_def (H : E × E → ℝ) :
    fenchelLagrangian H = fun xv ↦ fenchelDual (fun p ↦ H (xv.1, p)) xv.2 := rfl

@[simp, grind =]
lemma fenchelLagrangian_apply (H : E × E → ℝ) (xv : E × E) :
    fenchelLagrangian H xv = fenchelDual (fun p ↦ H (xv.1, p)) xv.2 := rfl

/-- Momentum tilting identity for `Dynamics.fenchelLagrangian` under a boundedness-above guard. -/
theorem fenchelLagrangian_tilt_of_bddAbove {H : E × E → ℝ} {x v : E}
    (hbdd : BddAbove (Set.range fun p : E ↦ ⟪p, v⟫_ℝ - H (x, p))) (P : E) :
    fenchelLagrangian (fun xp ↦ H (xp.1, P + xp.2)) (x, v) =
      fenchelLagrangian H (x, v) - ⟪P, v⟫_ℝ :=
  fenchelDual_comp_add_left hbdd P

end Parametric

section ParametricFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **Legendre momentum map** `legendreMomentum H (x, v) = (∇_p H(x, ·))⁻¹(v)`. -/
noncomputable def legendreMomentum (H : E × E → ℝ) (xv : E × E) : E :=
  legendreInv (fun p ↦ H (xv.1, p)) xv.2

lemma legendreMomentum_def (H : E × E → ℝ) :
    legendreMomentum H = fun xv ↦ legendreInv (fun p ↦ H (xv.1, p)) xv.2 := rfl

@[simp, grind =]
lemma legendreMomentum_apply (H : E × E → ℝ) (xv : E × E) :
    legendreMomentum H xv = legendreInv (fun p ↦ H (xv.1, p)) xv.2 := rfl

private lemma contDiff_fiberGradient {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun xp : E × E ↦ gradient (fun p' ↦ H (xp.1, p')) xp.2) := by
  have heq : (fun xp : E × E ↦ gradient (fun p' ↦ H (xp.1, p')) xp.2) =
      fun xp ↦ (toDual ℝ E).symm (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)) (fderiv ℝ H xp)) := by
    ext ⟨x, p⟩
    change (toDual ℝ E).symm (fderiv ℝ (fun p' ↦ H (x, p')) p) = _
    rw [TauCeti.fderiv_slice_right ((hH_cd.differentiable (by norm_num)) (x, p))]; rfl
  rw [heq]
  exact ((toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp
    (((compL ℝ E (E × E) ℝ).flip (inr ℝ E E)).contDiff.comp
      (hH_cd.fderiv_right (m := 1) (by norm_num)))

/-- The parametric Legendre map `(x, p) ↦ (x, ∇_p H(x, p))` is `C¹` when `H` is `C²`. -/
theorem contDiff_fiberGradientMap {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H) :
    ContDiff ℝ 1 (fun xp : E × E ↦ (xp.1, gradient (fun p' ↦ H (xp.1, p')) xp.2)) :=
  contDiff_fst.prodMk (contDiff_fiberGradient hH_cd)

/-- **`C¹` regularity of the inverse Legendre momentum.** If `H : E × E → ℝ` is `C²` and each
fiber `p ↦ H (x, p)` is locally uniformly convex and superlinear, then `legendreMomentum H` is
`C¹` on `E × E`. -/
theorem contDiff_legendreMomentum {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧ IsSuperlinear (fun p ↦ H (x, p))) :
    ContDiff ℝ 1 (legendreMomentum H) := by
  let Φ : E × E → E × E := fun xp ↦ (xp.1, gradient (fun p' ↦ H (xp.1, p')) xp.2)
  let Ψ : E × E → E × E := fun xv ↦ (xv.1, legendreMomentum H xv)
  have hΦ_cd := contDiff_fiberGradientMap hH_cd
  have hΨΦ : ∀ xp : E × E, Ψ (Φ xp) = xp := fun ⟨x, p⟩ ↦
    Prod.ext rfl (legendreInv_gradient (hH_fib x).1 p)
  have hΦΨ : ∀ xv : E × E, Φ (Ψ xv) = xv := fun ⟨x, v⟩ ↦
    Prod.ext rfl (gradient_legendreInv (hH_fib x).1 (hH_fib x).2 v)
  have hΨ_cd : ContDiff ℝ 1 Ψ := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨x, v⟩
    let p : E := legendreMomentum H (x, v)
    let u : E × E → E := fun z ↦ gradient (fun p' ↦ H (z.1, p')) z.2
    have hu_diff := (contDiff_fiberGradient hH_cd).differentiable one_ne_zero (x, p)
    let A : E →L[ℝ] E := fderiv ℝ (fun q ↦ u (q, p)) x
    let B : E ≃L[ℝ] E := fderivGradientEquiv (hH_fib x).1 p
    let e : (E × E) ≃L[ℝ] (E × E) := (ContinuousLinearEquiv.refl ℝ E).skewProd B A
    have hΦ_fd : HasFDerivAt Φ (e : (E × E) →L[ℝ] (E × E)) (x, p) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, p))).prodMk hu_diff.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun δ ↦ Prod.ext rfl <| by
          simpa only [ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe, e, A, B, u,
            ContinuousLinearEquiv.skewProd_apply, ContinuousLinearEquiv.refl_apply,
            fderivGradientEquiv_apply, add_comm] using
            TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hu_diff δ)
    have hΦ_strict := hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fd one_ne_zero
    have heq := hΦ_strict.localInverse_unique (Filter.Eventually.of_forall hΨΦ)
    rw [← hΦΨ (x, v)]
    exact (hΦ_cd.contDiffAt.to_localInverse hΦ_fd one_ne_zero).congr_of_eventuallyEq heq
  exact contDiff_snd.comp hΨ_cd

/-- **Envelope theorem for `Dynamics.fenchelLagrangian`.** At every `xv = (x, v) : E × E`, the
Fréchet derivative of `fenchelLagrangian H` is
`(δx, δv) ↦ -∂_x H(x, legendreMomentum H (x, v)) δx + ⟪legendreMomentum H (x, v), δv⟫`. -/
theorem hasFDerivAt_fenchelLagrangian {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧ IsSuperlinear (fun p ↦ H (x, p)))
    (xv : E × E) :
    HasFDerivAt (fenchelLagrangian H)
      ((-fderiv ℝ (fun q ↦ H (q, legendreMomentum H xv)) xv.1).coprod
        (toDual ℝ E (legendreMomentum H xv))) xv := by
  have heq : fenchelLagrangian H =
      fun z ↦ ⟪legendreMomentum H z, z.2⟫_ℝ - H (z.1, legendreMomentum H z) :=
    funext fun ⟨x, v⟩ ↦ fenchelDual_eq_inner_sub (hH_fib x).1 (hH_fib x).2 v
  rw [heq]
  have hp_diff := (contDiff_legendreMomentum hH_cd hH_fib).differentiable one_ne_zero xv
  have hH_diff := (hH_cd.differentiable (by norm_num)) (xv.1, legendreMomentum H xv)
  refine ((hp_diff.hasFDerivAt.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (p := xv))).sub
    (hH_diff.hasFDerivAt.comp xv
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := xv)).prodMk hp_diff.hasFDerivAt))).congr_fderiv
    (ContinuousLinearMap.ext fun δ ↦ ?_)
  have hsplit := TauCeti.fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hH_diff
    (δ.1, fderiv ℝ (legendreMomentum H) xv δ)
  have hgrad_p : fderiv ℝ (fun p ↦ H (xv.1, p)) (legendreMomentum H xv)
      (fderiv ℝ (legendreMomentum H) xv δ) =
      ⟪xv.2, fderiv ℝ (legendreMomentum H) xv δ⟫_ℝ := by
    rw [← inner_gradient_left, legendreMomentum_apply,
      gradient_legendreInv (hH_fib xv.1).1 (hH_fib xv.1).2 xv.2]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coprod_apply,
    neg_apply, fderivInnerCLM_apply, toDual_apply_apply, hsplit, hgrad_p,
    real_inner_comm (fderiv ℝ (legendreMomentum H) xv δ) xv.2]
  ring

/-- Pointwise evaluation of `fderiv ℝ (fenchelLagrangian H) xv` on a tangent vector `δ`. -/
theorem fderiv_fenchelLagrangian_apply {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧ IsSuperlinear (fun p ↦ H (x, p)))
    (xv δ : E × E) :
    fderiv ℝ (fenchelLagrangian H) xv δ =
      -fderiv ℝ (fun q ↦ H (q, legendreMomentum H xv)) xv.1 δ.1 +
        ⟪legendreMomentum H xv, δ.2⟫_ℝ := by
  rw [(hasFDerivAt_fenchelLagrangian hH_cd hH_fib xv).fderiv]
  simp only [ContinuousLinearMap.coprod_apply, neg_apply, toDual_apply_apply]

/-- **`C²` regularity of the parametric Fenchel Lagrangian.** -/
theorem contDiff_fenchelLagrangian {H : E × E → ℝ} (hH_cd : ContDiff ℝ 2 H)
    (hH_fib : ∀ x : E,
      IsLocallyUniformlyConvex (fun p ↦ H (x, p)) ∧ IsSuperlinear (fun p ↦ H (x, p))) :
    ContDiff ℝ 2 (fenchelLagrangian H) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨fun xv ↦ (hasFDerivAt_fenchelLagrangian hH_cd hH_fib xv).differentiableAt,
    fun h ↦ by simp at h, ?_⟩
  have hmom_cd := contDiff_legendreMomentum hH_cd hH_fib
  have hfd_eq : fderiv ℝ (fenchelLagrangian H) =
      fun xv ↦
        -((compL ℝ (E × E) E ℝ).flip (fst ℝ E E))
          (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E))
            (fderiv ℝ H (xv.1, legendreMomentum H xv))) +
        ((compL ℝ (E × E) E ℝ).flip (snd ℝ E E))
          (toDual ℝ E (legendreMomentum H xv)) := by
    refine funext fun xv ↦ ContinuousLinearMap.ext fun δ ↦ ?_
    rw [(hasFDerivAt_fenchelLagrangian hH_cd hH_fib xv).fderiv]
    have hslice := TauCeti.fderiv_slice_left
      ((hH_cd.differentiable (by norm_num)) (xv.1, legendreMomentum H xv))
    simp only [ContinuousLinearMap.coprod_apply, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      hslice]
  rw [hfd_eq]
  have h1 := (hH_cd.fderiv_right (m := 1) (by norm_num)).comp (contDiff_fst.prodMk hmom_cd)
  exact ((((compL ℝ (E × E) E ℝ).flip (fst ℝ E E)).contDiff.comp
    (((compL ℝ E (E × E) ℝ).flip (inl ℝ E E)).contDiff.comp h1)).neg).add
    (((compL ℝ (E × E) E ℝ).flip (snd ℝ E E)).contDiff.comp
      (((toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap).contDiff.comp hmom_cd))

/-- **Fiberwise biconjugacy** for `Dynamics.fenchelLagrangian`:
`fenchelDual (fun v ↦ fenchelLagrangian H (x, v)) p = H (x, p)`. -/
theorem fenchelDual_fenchelLagrangian {H : E × E → ℝ} {x : E}
    (hH_conv : IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : IsSuperlinear (fun p ↦ H (x, p))) (p : E) :
    fenchelDual (fun v ↦ fenchelLagrangian H (x, v)) p = H (x, p) :=
  fenchelDual_fenchelDual_apply hH_conv hH_sup p

/-- **Bridge to `Dynamics.tonelliDualHamiltonian`.** Evaluating the Tonelli dual Hamiltonian of
`fenchelLagrangian H` at `(x, toDual ℝ E p)` recovers `H (x, p)`. -/
theorem tonelliDualHamiltonian_fenchelLagrangian {H : E × E → ℝ} {x : E}
    (hH_conv : IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : IsSuperlinear (fun p ↦ H (x, p))) (p : E) :
    tonelliDualHamiltonian (fenchelLagrangian H) x (toDual ℝ E p) = H (x, p) := by
  have heq : (Set.range fun v : E ↦ toDual ℝ E p v - fenchelLagrangian H (x, v)) =
      (Set.range fun v : E ↦ ⟪v, p⟫_ℝ - fenchelLagrangian H (x, v)) := by
    congr 1; ext v; rw [toDual_apply_apply, real_inner_comm]
  rw [tonelliDualHamiltonian_apply, heq, ← fenchelDual_apply]
  exact fenchelDual_fenchelLagrangian hH_conv hH_sup p

/-- **Bridge to `TauCeti.legendreHamiltonian` (biconjugacy direction).** With velocity solver
`w(x, ξ) = ∇_p H(x, ξ♯)`, `TauCeti.legendreHamiltonian` of `fenchelLagrangian H` recovers
`H (x, p)`. -/
theorem legendreHamiltonian_fenchelLagrangian {H : E × E → ℝ} {x : E}
    (hH_conv : IsLocallyUniformlyConvex (fun p ↦ H (x, p))) (p : E) :
    TauCeti.legendreHamiltonian (fenchelLagrangian H)
      (fun z ↦ gradient (fun p' ↦ H (z.1, p')) ((toDual ℝ E).symm z.2))
      (x, toDual ℝ E p) = H (x, p) := by
  rw [TauCeti.legendreHamiltonian_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply, toDual_apply_apply, fenchelLagrangian_apply]
  rw [fenchelDual_eq_of_gradient_eq hH_conv rfl]; ring

/-- **Bridge to `TauCeti.legendreHamiltonian` (forward direction).** With momentum solver
`w(x, ξ) = legendreMomentum H (x, ξ♯)`, `TauCeti.legendreHamiltonian H w (x, toDual ℝ E v)`
equals `fenchelLagrangian H (x, v)`. -/
theorem legendreHamiltonian_eq_fenchelLagrangian {H : E × E → ℝ} {x : E}
    (hH_conv : IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : IsSuperlinear (fun p ↦ H (x, p))) (v : E) :
    TauCeti.legendreHamiltonian H
      (fun z ↦ legendreMomentum H (z.1, (toDual ℝ E).symm z.2))
      (x, toDual ℝ E v) = fenchelLagrangian H (x, v) := by
  rw [TauCeti.legendreHamiltonian_apply]
  simp only [LinearIsometryEquiv.symm_apply_apply, toDual_apply_apply, fenchelLagrangian_apply,
    legendreMomentum_apply]
  rw [fenchelDual_eq_inner_sub hH_conv hH_sup v, real_inner_comm]

/-- **Momentum tilting identity.** Shifting the momentum argument of a locally uniformly convex
superlinear Hamiltonian `H` by `P : E` subtracts `⟪P, v⟫` from `fenchelLagrangian H (x, v)`. -/
theorem fenchelLagrangian_tilt {H : E × E → ℝ} {x : E}
    (hH_conv : IsLocallyUniformlyConvex (fun p ↦ H (x, p)))
    (hH_sup : IsSuperlinear (fun p ↦ H (x, p))) (P v : E) :
    fenchelLagrangian (fun xp ↦ H (xp.1, P + xp.2)) (x, v) =
      fenchelLagrangian H (x, v) - ⟪P, v⟫_ℝ :=
  fenchelLagrangian_tilt_of_bddAbove
    (bddAbove_fenchelDual_range hH_conv.contDiff.continuous hH_sup v) P

end ParametricFiniteDim

end Dynamics
