module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Exponential Gradient-Squared Supersolution for Quasilinear Parabolic PDEs

This module establishes the coordinate calculus identities for `C³` space-time functions and the
exact-factorization exponential gradient-squared supersolution estimate
(`quasilinear_exp_supersolution`) for uniformly parabolic quasilinear equations
`∂_t u - ∑ i j, a_{ij}(x, u, ∇u) D²_{ij} u = b(x, u, ∇u) + F(x, t)`.

## Main declarations

* `TauCeti.PDE.quasilinear_exp_supersolution`: for any `c ∈ ℝⁿ` with `‖∇u - c‖ ≤ D` and
  `‖∇u - c‖² ≤ M_c`, `v = 1 - exp(K₀ (‖∇u - c‖² - M_c))` satisfies `L_a v ≥ -K₀ * A_rhs * (1 + D²)`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

variable {n : ℕ}

/-! ### Coordinate calculus identities for `C³` space-time functions -/

section CalculusHelpers

lemma norm_euclideanSingle (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Finset.sum_ite_eq']

lemma qb_grad_apply_eq_fderiv (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h1 : inner ℝ (gradient f x) (EuclideanSpace.single i 1) = gradient f x i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [EuclideanSpace.single]
  have h2 : inner ℝ (gradient f x) (EuclideanSpace.single i 1) =
      fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  exact h1.symm.trans h2

private lemma hasFDerivAt_gradient_apply {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (j : Fin n) :
    HasFDerivAt (fun y ↦ gradient f y j)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp (fderiv ℝ (fderiv ℝ f) x))
      x := by
  have heq : (fun y ↦ gradient f y j) =
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘ fderiv ℝ f := by
    ext y; exact qb_grad_apply_eq_fderiv f y j
  rw [heq]
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.hasFDerivAt _).comp x hfd.hasFDerivAt

private lemma fderiv_gradient_apply_single {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    fderiv ℝ (fun y ↦ gradient f y j) x (EuclideanSpace.single i 1) = hessianMatrix f x i j := by
  rw [(hasFDerivAt_gradient_apply hf j).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hessianMatrix_apply]

private lemma differentiableAt_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  have heq : gradient f = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
      fderiv ℝ f := rfl
  rw [heq]
  have hlin : DifferentiableAt ℝ
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap)
      (fderiv ℝ f x) := ContinuousLinearMap.differentiableAt _
  exact hlin.comp x ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)

private lemma fderiv_gradient_single {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (m : Fin n) :
    fderiv ℝ (gradient f) x (EuclideanSpace.single m 1) =
      ∑ l : Fin n, hessianMatrix f x m l • EuclideanSpace.single l (1 : ℝ) := by
  ext j
  have hcoord : (fderiv ℝ (gradient f) x (EuclideanSpace.single m 1)) j =
      fderiv ℝ (fun y ↦ gradient f y j) x (EuclideanSpace.single m 1) := by
    have hcomp := ((EuclideanSpace.proj j).hasFDerivAt.comp x
      (differentiableAt_gradient hf).hasFDerivAt).fderiv
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single m 1)) hcomp
    simpa [Function.comp_def] using hval.symm
  rw [hcoord, fderiv_gradient_apply_single hf m j]
  simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]

lemma contDiffAt_space_of_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) :
    ContDiffAt ℝ k (fun y ↦ u y t) x := by
  have heq : (fun y ↦ u y t) = uncurry u ∘ fun y ↦ (y, t) := rfl
  rw [heq]; exact hu.comp x (contDiffAt_id.prodMk contDiffAt_const)

lemma contDiffAt_time_of_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} {k : WithTop ℕ∞}
    (hu : ContDiffAt ℝ k (uncurry u) (x, t)) :
    ContDiffAt ℝ k (u x) t := by
  have heq : u x = uncurry u ∘ fun s ↦ (x, s) := rfl
  rw [heq]; exact hu.comp t (contDiffAt_const.prodMk contDiffAt_id)

lemma contDiffAt_gradient_apply_uncurry {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} {k : ℕ}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) (uncurry u) (x, t)) (m : Fin n) :
    ContDiffAt ℝ k (uncurry fun y s ↦ gradient (fun z ↦ u z s) y m) (x, t) := by
  have hev : (uncurry fun y s ↦ gradient (fun z ↦ u z s) y m) =ᶠ[𝓝 (x, t)]
      fun w : EuclideanSpace ℝ (Fin n) × ℝ ↦
        fderiv ℝ (uncurry u) w (EuclideanSpace.single m (1 : ℝ), (0 : ℝ)) := by
    filter_upwards [hu.eventually (by simp : ((k + 1 : ℕ) : WithTop ℕ∞) ≠ ∞)] with w hw
    have hdiff : DifferentiableAt ℝ (uncurry u) w :=
      hw.differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp w.1
      ((hasFDerivAt_id (𝕜 := ℝ) w.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) w.2 w.1))).fderiv
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single m (1 : ℝ))) hcomp
    dsimp only [uncurry]
    rw [qb_grad_apply_eq_fderiv]
    simpa [Function.comp_def] using hval
  have hsm : ContDiffAt ℝ k
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ), (0 : ℝ))) ∘
        fderiv ℝ (uncurry u)) (x, t) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single m (1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp
      (x, t) (hu.fderiv_right (m := k) (by norm_cast))
  exact hsm.congr_of_eventuallyEq hev

lemma deriv_gradient_eq_fderiv_deriv {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hu : ContDiffAt ℝ 2 (uncurry u) (x, t)) (m : Fin n) :
    deriv (fun s ↦ gradient (fun y ↦ u y s) x m) t =
      fderiv ℝ (fun y ↦ deriv (u y) t) x (EuclideanSpace.single m 1) := by
  have hev_g : (fun s ↦ gradient (fun y ↦ u y s) x m) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ (uncurry u) (x, s) (EuclideanSpace.single m (1 : ℝ), (0 : ℝ)) := by
    have hcont : Continuous (fun s : ℝ ↦ (x, s)) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.eventually (hu.eventually (by decide))] with s hs
    have hdiff := hs.differentiableAt (by decide)
    have hcomp := (hdiff.hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) s x))).fderiv
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single m (1 : ℝ))) hcomp
    rw [qb_grad_apply_eq_fderiv]
    simpa [Function.comp_def] using hval
  have hev_t : (fun y ↦ deriv (u y) t) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (uncurry u) (y, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t)) :=
      continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.eventually (hu.eventually (by decide))] with y hy
    have hdiff := hy.differentiableAt (by decide)
    have hcomp := (hdiff.hasFDerivAt.comp t
      ((hasFDerivAt_const (𝕜 := ℝ) y t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))).hasDerivAt.deriv
    simpa [Function.comp_def] using hcomp
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (uncurry u)) (x, t) :=
    (hu.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hd_lhs : deriv (fun s ↦ fderiv ℝ (uncurry u) (x, s)
        (EuclideanSpace.single m (1 : ℝ), (0 : ℝ))) t =
      fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) (0, 1) (EuclideanSpace.single m 1, 0) := by
    have happ := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ), (0 : ℝ)))
      (x := fderiv ℝ (uncurry u) (x, t))
    have h1 := (happ.comp (x, t) hfd2.hasFDerivAt).comp t
      ((hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t))
    simpa [Function.comp_def] using h1.hasDerivAt.deriv
  have hd_rhs : fderiv ℝ (fun y ↦ fderiv ℝ (uncurry u) (y, t)
        ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) x (EuclideanSpace.single m 1) =
      fderiv ℝ (fderiv ℝ (uncurry u)) (x, t) (EuclideanSpace.single m 1, 0) (0, 1) := by
    have happ := ContinuousLinearMap.hasFDerivAt
      (ContinuousLinearMap.apply ℝ ℝ ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)))
      (x := fderiv ℝ (uncurry u) (x, t))
    have h1 := (happ.comp (x, t) hfd2.hasFDerivAt).comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single m (1 : ℝ))) h1.fderiv
    simpa [Function.comp_def] using hval
  rw [hev_g.deriv_eq, hev_t.fderiv_eq, hd_lhs, hd_rhs]
  exact hu.isSymmSndFDerivAt (by simp) _ _

lemma fderiv_hessian_eq_hessian_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 3 f x) (i j m : Fin n) :
    fderiv ℝ (fun y ↦ hessianMatrix f y i j) x (EuclideanSpace.single m 1) =
      hessianMatrix (fun y ↦ gradient f y m) x i j := by
  have hg_cd : ∀ k, ContDiffAt ℝ 2 (fun y ↦ gradient f y k) x := fun k ↦ by
    have heq : (fun y ↦ gradient f y k) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘ fderiv ℝ f := by
      ext y; exact qb_grad_apply_eq_fderiv f y k
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).contDiff.contDiffAt.comp
      x (hf.fderiv_right (m := 2) (by decide))
  have h1 : (fun y ↦ hessianMatrix f y i j) =ᶠ[𝓝 x]
      fun y ↦ gradient (fun z ↦ gradient f z j) y i := by
    filter_upwards [hf.eventually (by decide)] with y hy
    rw [qb_grad_apply_eq_fderiv, fderiv_gradient_apply_single (hy.of_le (m := 2) (by decide)) i j]
  have h2 : (fun y ↦ gradient (fun z ↦ gradient f z m) y j) =ᶠ[𝓝 x]
      fun y ↦ gradient (fun z ↦ gradient f z j) y m := by
    filter_upwards [hf.eventually (by decide)] with y hy
    have hy2 : ContDiffAt ℝ 2 f y := hy.of_le (m := 2) (by decide)
    rw [qb_grad_apply_eq_fderiv, qb_grad_apply_eq_fderiv,
      fderiv_gradient_apply_single hy2 j m, fderiv_gradient_apply_single hy2 m j,
      (hessianMatrix_isSymm hy2).apply m j]
  calc fderiv ℝ (fun y ↦ hessianMatrix f y i j) x (EuclideanSpace.single m 1)
      = fderiv ℝ (fun y ↦ gradient (fun z ↦ gradient f z j) y i) x (EuclideanSpace.single m 1) := by
          rw [h1.fderiv_eq]
    _ = hessianMatrix (fun z ↦ gradient f z j) x m i :=
          fderiv_gradient_apply_single (hg_cd j) m i
    _ = hessianMatrix (fun z ↦ gradient f z j) x i m :=
          (hessianMatrix_isSymm (hg_cd j)).apply i m
    _ = fderiv ℝ (fun y ↦ gradient (fun z ↦ gradient f z j) y m) x (EuclideanSpace.single i 1) :=
          (fderiv_gradient_apply_single (hg_cd j) i m).symm
    _ = fderiv ℝ (fun y ↦ gradient (fun z ↦ gradient f z m) y j) x (EuclideanSpace.single i 1) := by
          rw [h2.fderiv_eq]
    _ = hessianMatrix (fun z ↦ gradient f z m) x i j :=
          fderiv_gradient_apply_single (hg_cd m) i j

private lemma fderiv_comp_jet {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x)
    (hG : DifferentiableAt ℝ G (x, f x, gradient f x)) (m : Fin n) :
    HasFDerivAt (fun y ↦ G (y, f y, gradient f y))
      ((fderiv ℝ G (x, f x, gradient f x)).comp
        ((ContinuousLinearMap.id ℝ _).prod
          ((fderiv ℝ f x).prod (fderiv ℝ (gradient f) x)))) x ∧
    fderiv ℝ (fun y ↦ G (y, f y, gradient f y)) x (EuclideanSpace.single m 1) =
      fderiv ℝ G (x, f x, gradient f x) (EuclideanSpace.single m 1, 0, 0) +
        gradient f x m * fderiv ℝ G (x, f x, gradient f x) (0, 1, 0) +
        ∑ l : Fin n, hessianMatrix f x m l *
          fderiv ℝ G (x, f x, gradient f x) (0, 0, EuclideanSpace.single l 1) := by
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt (by decide)
  have hg_diff : DifferentiableAt ℝ (gradient f) x := differentiableAt_gradient hf
  have hγ : HasFDerivAt (fun y ↦ (y, f y, gradient f y))
      ((ContinuousLinearMap.id ℝ _).prod
        ((fderiv ℝ f x).prod (fderiv ℝ (gradient f) x))) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hf_diff.hasFDerivAt.prodMk hg_diff.hasFDerivAt)
  have hcomp : HasFDerivAt (fun y ↦ G (y, f y, gradient f y))
      ((fderiv ℝ G (x, f x, gradient f x)).comp
        ((ContinuousLinearMap.id ℝ _).prod
          ((fderiv ℝ f x).prod (fderiv ℝ (gradient f) x)))) x :=
    hG.hasFDerivAt.comp x hγ
  refine ⟨hcomp, ?_⟩
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hv : ((ContinuousLinearMap.id ℝ _).prod
      ((fderiv ℝ f x).prod (fderiv ℝ (gradient f) x))) (EuclideanSpace.single m 1) =
      (EuclideanSpace.single m 1, (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        gradient f x m • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) +
        ∑ l : Fin n, hessianMatrix f x m l •
          ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single l 1) := by
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      ← qb_grad_apply_eq_fderiv, fderiv_gradient_single hf m]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, EuclideanSpace.single,
      Pi.single_apply]
  rw [hv, map_add, map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul]

private lemma deriv_sub_sum_mul_hessian_sum_sq {A : Matrix (Fin n) (Fin n) ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hg_x : ∀ m, ContDiffAt ℝ 2 (fun y ↦ g m y t) x)
    (hg_t : ∀ m, DifferentiableAt ℝ (g m x) t) :
    let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ ∑ m : Fin n, (g m y s - c m) ^ 2
    deriv (W x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j =
      2 * ∑ m : Fin n, (g m x t - c m) *
        (deriv (g m x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g m y t) x i j) -
      2 * ∑ m : Fin n, ∑ i, ∑ j, A i j *
        (fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1)) *
        (fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1)) := by
  intro W
  have hdt : deriv (W x) t = 2 * ∑ m : Fin n, (g m x t - c m) * deriv (g m x) t := by
    have hterm : ∀ m, HasDerivAt (fun s ↦ (g m x s - c m) ^ 2)
        (2 * (g m x t - c m) * deriv (g m x) t) t := fun m ↦ by
      have h1 := ((hg_t m).hasDerivAt.sub_const (c m)).fun_pow 2
      simpa [pow_one, mul_assoc] using h1
    have hsum := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m
    rw [show W x = fun s ↦ ∑ m : Fin n, (g m x s - c m) ^ 2 from rfl, hsum.deriv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  have hhess : ∀ i j, hessianMatrix (fun y ↦ W y t) x i j =
      2 * ∑ m : Fin n, ((g m x t - c m) * hessianMatrix (fun y ↦ g m y t) x i j +
        fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1)) := fun i j ↦ by
    have hfd_ev : fderiv ℝ (fun y ↦ W y t) =ᶠ[𝓝 x]
        fun y ↦ ∑ m : Fin n, (2 * (g m y t - c m)) • fderiv ℝ (fun z ↦ g m z t) y := by
      have hall : ∀ᶠ y in 𝓝 x, ∀ m, ContDiffAt ℝ 2 (fun z ↦ g m z t) y :=
        Filter.eventually_all.mpr fun m ↦ (hg_x m).eventually (by decide)
      filter_upwards [hall] with y hy
      have hterm : ∀ m, HasFDerivAt (fun z ↦ (g m z t - c m) ^ 2)
          ((2 * (g m y t - c m)) • fderiv ℝ (fun z ↦ g m z t) y) y := fun m ↦ by
        have hd := ((hy m).differentiableAt (by decide)).hasFDerivAt.sub_const (c m)
        simpa [pow_one, mul_comm, smul_smul] using hd.pow 2
      exact (HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m).fderiv
    have hterm2 : ∀ m, HasFDerivAt
        (fun y ↦ (2 * (g m y t - c m)) • fderiv ℝ (fun z ↦ g m z t) y)
        ((2 * (g m x t - c m)) • fderiv ℝ (fderiv ℝ (fun z ↦ g m z t)) x +
          ((2 : ℝ) • fderiv ℝ (fun z ↦ g m z t) x).smulRight
            (fderiv ℝ (fun z ↦ g m z t) x)) x := fun m ↦ by
      have h1 : HasFDerivAt (fun y ↦ 2 * (g m y t - c m))
          ((2 : ℝ) • fderiv ℝ (fun z ↦ g m z t) x) x :=
        (((hg_x m).differentiableAt (by decide)).hasFDerivAt.sub_const (c m)).const_mul 2
      have h2 : HasFDerivAt (fderiv ℝ (fun z ↦ g m z t))
          (fderiv ℝ (fderiv ℝ (fun z ↦ g m z t)) x) x :=
        ((hg_x m).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero |>.hasFDerivAt
      simpa [add_comm] using h1.fun_smul h2
    have hsum2 := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hterm2 m
    rw [hessianMatrix_apply, hfd_ev.fderiv_eq, hsum2.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ← hessianMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hdt]
  simp_rw [hhess]
  have h1 : ∑ i, ∑ j, A i j * (2 * ∑ m : Fin n, ((g m x t - c m) *
        hessianMatrix (fun y ↦ g m y t) x i j +
        fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1))) =
      2 * ∑ m : Fin n, (g m x t - c m) *
        (∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g m y t) x i j) +
      2 * ∑ m : Fin n, ∑ i, ∑ j, A i j *
        (fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1)) *
        (fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1)) := by
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1
    · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private lemma deriv_sub_sum_mul_hessian_one_sub_exp {A : Matrix (Fin n) (Fin n) ℝ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {K₀ M_c : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun y ↦ W y t) x) (hW_t : DifferentiableAt ℝ (W x) t) :
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ 1 - Real.exp (K₀ * (W y s - M_c))
    deriv (v x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ v y t) x i j =
      -K₀ * Real.exp (K₀ * (W x t - M_c)) *
        (deriv (W x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j -
          K₀ * ∑ i, ∑ j, A i j *
            fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single i 1) *
            fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single j 1)) := by
  intro v
  let E : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ Real.exp (K₀ * (W y s - M_c))
  have hdt : deriv (v x) t = -K₀ * E x t * deriv (W x) t := by
    have h1 : HasDerivAt (fun s ↦ K₀ * (W x s - M_c)) (K₀ * deriv (W x) t) t :=
      (hW_t.hasDerivAt.sub_const M_c).const_mul K₀
    have h2 : HasDerivAt (v x) (-(E x t * (K₀ * deriv (W x) t))) t := by
      simpa [v, E] using (h1.exp).const_sub (1 : ℝ)
    rw [h2.deriv]; ring
  have hhess : ∀ i j, hessianMatrix (fun y ↦ v y t) x i j =
      -K₀ * E x t * (hessianMatrix (fun y ↦ W y t) x i j +
        K₀ * fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single j 1)) := fun i j ↦ by
    have hfd_ev : fderiv ℝ (fun y ↦ v y t) =ᶠ[𝓝 x]
        fun y ↦ (-K₀ * E y t) • fderiv ℝ (fun z ↦ W z t) y := by
      filter_upwards [hW_x.eventually (by decide)] with y hy
      have h1 : HasFDerivAt (fun z ↦ K₀ * (W z t - M_c))
          (K₀ • fderiv ℝ (fun z ↦ W z t) y) y :=
        ((hy.differentiableAt (by decide)).hasFDerivAt.sub_const M_c).const_mul K₀
      have h2 : HasFDerivAt (fun z ↦ v z t)
          (-(E y t • (K₀ • fderiv ℝ (fun z ↦ W z t) y))) y := by
        simpa [v, E] using (h1.exp).const_sub (1 : ℝ)
      rw [h2.fderiv]
      ext w; simp [smul_eq_mul]; ring
    have hE_fd : HasFDerivAt (fun y ↦ -K₀ * E y t)
        ((-K₀ ^ 2 * E x t) • fderiv ℝ (fun z ↦ W z t) x) x := by
      have h1 : HasFDerivAt (fun z ↦ K₀ * (W z t - M_c))
          (K₀ • fderiv ℝ (fun z ↦ W z t) x) x :=
        ((hW_x.differentiableAt (by decide)).hasFDerivAt.sub_const M_c).const_mul K₀
      have h2 := (h1.exp).const_mul (-K₀)
      convert h2 using 1
      ext w; simp [E, smul_eq_mul]; ring
    have hW_fd : HasFDerivAt (fderiv ℝ (fun z ↦ W z t))
        (fderiv ℝ (fderiv ℝ (fun z ↦ W z t)) x) x :=
      (hW_x.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero |>.hasFDerivAt
    rw [hessianMatrix_apply, hfd_ev.fderiv_eq, (hE_fd.fun_smul hW_fd).fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul, ← hessianMatrix_apply]
    ring
  rw [hdt]
  simp_rw [hhess]
  have hsum : ∑ i, ∑ j, A i j * (-K₀ * E x t * (hessianMatrix (fun y ↦ W y t) x i j +
        K₀ * fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single j 1))) =
      -K₀ * E x t * (∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j +
        K₀ * ∑ i, ∑ j, A i j *
          fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single j 1)) := by
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; ring

end CalculusHelpers

/-! ### Exponential gradient-squared supersolution estimate -/

section QuasilinearBarrierEstimate

/-- For a `C³` solution `u` of `∂_t u - a(x, u, ∇u) : D²u = b(x, u, ∇u) + F(x, t)` and any
vector `c ∈ ℝⁿ` with `‖∇u - c‖ ≤ D` and `‖∇u - c‖² ≤ M_c`, the exponential transform
`v(x, t) = 1 - exp(K₀ (‖∇u(x, t) - c‖² - M_c))` with fixed `K₀` independent of `(c, D, M_c)`
is a `[0, 1]`-valued supersolution with `L_a v ≥ -K₀ * A_rhs * (1 + D²)`. -/
theorem quasilinear_exp_supersolution (hn : 0 < n) {lam Lam M₁ L_a L_b L_F : ℝ}
    (hlam : 0 < lam) (hM₁ : 0 ≤ M₁) (hLa : 0 ≤ L_a) (hLb : 0 ≤ L_b) (hLF : 0 ≤ L_F)
    {a : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {F u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {x c : EuclideanSpace ℝ (Fin n)} {t D M_c : ℝ}
    (hu_cd : ContDiffAt ℝ 3 (uncurry u) (x, t))
    (ha_parab : IsUniformlyParabolicMatrix lam Lam (a x (u x t) (gradient (fun y ↦ u y t) x)))
    (ha_diff : ∀ i j, DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
      (x, u x t, gradient (fun y ↦ u y t) x))
    (ha_bd : ∀ i j, ‖fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ a q.1 q.2.1 q.2.2 i j)
      (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_a)
    (hb_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
      (x, u x t, gradient (fun y ↦ u y t) x))
    (hb_bd : ‖fderiv ℝ
      (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦ b q.1 q.2.1 q.2.2)
      (x, u x t, gradient (fun y ↦ u y t) x)‖ ≤ L_b)
    (hF_diff : DifferentiableAt ℝ (fun y ↦ F y t) x)
    (hF_bd : ‖fderiv ℝ (fun y ↦ F y t) x‖ ≤ L_F)
    (hpde : ∀ᶠ y in 𝓝 x, deriv (u y) t =
      (∑ i, ∑ j, a y (u y t) (gradient (fun z ↦ u z t) y) i j *
        hessianMatrix (fun z ↦ u z t) y i j) +
      b y (u y t) (gradient (fun z ↦ u z t) y) + F y t)
    (hgrad_bd : ‖gradient (fun y ↦ u y t) x‖ ≤ M₁)
    (hD_nn : 0 ≤ D) (hD_bd : ‖gradient (fun y ↦ u y t) x - c‖ ≤ D)
    (hMc_bd : ‖gradient (fun y ↦ u y t) x - c‖ ^ 2 ≤ M_c) :
    let K₀ : ℝ := (n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam ^ 2) + 1;
    let A_rhs : ℝ :=
      2 * (n : ℝ) ^ 4 * (L_a * (1 + M₁)) ^ 2 / lam +
      2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam +
      (n : ℝ) * (L_b * (1 + M₁) + L_F);
    let v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
      fun y s ↦ 1 - Real.exp (K₀ * (‖gradient (fun z ↦ u z s) y - c‖ ^ 2 - M_c));
    -(K₀ * A_rhs * (1 + D ^ 2)) ≤
      deriv (v x) t -
        ∑ i, ∑ j, a x (u x t) (gradient (fun z ↦ u z t) x) i j *
          hessianMatrix (fun y ↦ v y t) x i j := by
  intro K₀ A_rhs v
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK₀_pos : 0 < K₀ := by positivity
  have hArhs_nn : 0 ≤ A_rhs := by positivity
  let A : Matrix (Fin n) (Fin n) ℝ := a x (u x t) (gradient (fun y ↦ u y t) x)
  let g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ → ℝ :=
    fun m y s ↦ gradient (fun z ↦ u z s) y m
  let W : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s ↦ ∑ m : Fin n, (g m y s - c m) ^ 2
  have hW_eq : ∀ y s, W y s = ‖gradient (fun z ↦ u z s) y - c‖ ^ 2 := fun y s ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [g]
  have hv_eq : v = fun y s ↦ 1 - Real.exp (K₀ * (W y s - M_c)) := by
    ext y s; simp [v, hW_eq]
  have hu_x3 : ContDiffAt ℝ 3 (fun y ↦ u y t) x := contDiffAt_space_of_uncurry hu_cd
  have hu_x2 : ContDiffAt ℝ 2 (fun y ↦ u y t) x := hu_x3.of_le (by decide)
  have hg_cd : ∀ m, ContDiffAt ℝ 2 (uncurry (g m)) (x, t) := fun m ↦
    contDiffAt_gradient_apply_uncurry hu_cd m
  have hg_x : ∀ m, ContDiffAt ℝ 2 (fun y ↦ g m y t) x := fun m ↦
    contDiffAt_space_of_uncurry (hg_cd m)
  have hg_t : ∀ m, DifferentiableAt ℝ (g m x) t := fun m ↦
    (contDiffAt_time_of_uncurry (hg_cd m)).differentiableAt (by decide)
  have hW_x : ContDiffAt ℝ 2 (fun y ↦ W y t) x :=
    ContDiffAt.sum fun m _ ↦ ((hg_x m).sub contDiffAt_const).pow 2
  have hW_t : DifferentiableAt ℝ (W x) t :=
    DifferentiableAt.fun_sum fun m _ ↦ ((hg_t m).sub_const (c m)).pow 2
  -- Step 1: Differentiate the PDE in direction `e_m` to get `L_A (g m)`.
  let q₀ : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) :=
    (x, u x t, gradient (fun y ↦ u y t) x)
  let da_x : Fin n → Fin n → Fin n → ℝ := fun i j m ↦
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀ (EuclideanSpace.single m 1, 0, 0)
  let da_z : Fin n → Fin n → ℝ := fun i j ↦
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀ (0, 1, 0)
  let da_p : Fin n → Fin n → Fin n → ℝ := fun i j l ↦
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀ (0, 0, EuclideanSpace.single l 1)
  let db_x : Fin n → ℝ := fun m ↦
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀ (EuclideanSpace.single m 1, 0, 0)
  let db_z : ℝ :=
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀ (0, 1, 0)
  let db_p : Fin n → ℝ := fun l ↦
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀ (0, 0, EuclideanSpace.single l 1)
  let dF_x : Fin n → ℝ := fun m ↦ fderiv ℝ (fun y ↦ F y t) x (EuclideanSpace.single m 1)
  let H : Fin n → Fin n → ℝ := fun i j ↦ hessianMatrix (fun y ↦ u y t) x i j
  have hnorm_e1 : ∀ m : Fin n,
      ‖(EuclideanSpace.single m (1 : ℝ), (0 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := fun m ↦ by
    simp [Prod.norm_def]
  have hnorm_e2 :
      ‖((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ), (0 : EuclideanSpace ℝ (Fin n)))‖ = 1 := by
    simp [Prod.norm_def]
  have hnorm_e3 : ∀ l : Fin n,
      ‖((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ), EuclideanSpace.single l (1 : ℝ))‖ = 1 := fun l ↦ by
    simp [Prod.norm_def]
  have hda_x_bd : ∀ i j m, |da_x i j m| ≤ L_a := fun i j m ↦ by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀).le_opNorm (EuclideanSpace.single m 1, 0, 0)
    rw [Real.norm_eq_abs, hnorm_e1, mul_one] at h; exact h.trans (ha_bd i j)
  have hda_z_bd : ∀ i j, |da_z i j| ≤ L_a := fun i j ↦ by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀).le_opNorm (0, 1, 0)
    rw [Real.norm_eq_abs, hnorm_e2, mul_one] at h; exact h.trans (ha_bd i j)
  have hda_p_bd : ∀ i j l, |da_p i j l| ≤ L_a := fun i j l ↦ by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      a q.1 q.2.1 q.2.2 i j) q₀).le_opNorm (0, 0, EuclideanSpace.single l 1)
    rw [Real.norm_eq_abs, hnorm_e3, mul_one] at h; exact h.trans (ha_bd i j)
  have hdb_x_bd : ∀ m, |db_x m| ≤ L_b := fun m ↦ by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀).le_opNorm (EuclideanSpace.single m 1, 0, 0)
    rw [Real.norm_eq_abs, hnorm_e1, mul_one] at h; exact h.trans hb_bd
  have hdb_z_bd : |db_z| ≤ L_b := by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀).le_opNorm (0, 1, 0)
    rw [Real.norm_eq_abs, hnorm_e2, mul_one] at h; exact h.trans hb_bd
  have hdb_p_bd : ∀ l, |db_p l| ≤ L_b := fun l ↦ by
    have h := (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin n) × ℝ × EuclideanSpace ℝ (Fin n) ↦
      b q.1 q.2.1 q.2.2) q₀).le_opNorm (0, 0, EuclideanSpace.single l 1)
    rw [Real.norm_eq_abs, hnorm_e3, mul_one] at h; exact h.trans hb_bd
  have hdF_bd : ∀ m, |dF_x m| ≤ L_F := fun m ↦ by
    have h := (fderiv ℝ (fun y ↦ F y t) x).le_opNorm (EuclideanSpace.single m 1)
    rw [Real.norm_eq_abs, norm_euclideanSingle, mul_one] at h; exact h.trans hF_bd
  have hH_diff : ∀ i j, DifferentiableAt ℝ (fun y ↦ hessianMatrix (fun z ↦ u z t) y i j) x :=
    fun i j ↦ by
      have hev : (fun y ↦ hessianMatrix (fun z ↦ u z t) y i j) =ᶠ[𝓝 x]
          fun y ↦ fderiv ℝ (fun z ↦ g j z t) y (EuclideanSpace.single i 1) := by
        filter_upwards [hu_x3.eventually (by decide)] with y hy
        exact (fderiv_gradient_apply_single (hy.of_le (by decide)) i j).symm
      have hd : DifferentiableAt ℝ
          (fun y ↦ fderiv ℝ (fun z ↦ g j z t) y (EuclideanSpace.single i 1)) x := by
        change DifferentiableAt ℝ
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)) ∘
            fderiv ℝ (fun z ↦ g j z t)) x
        exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).differentiableAt.comp x
          (((hg_x j).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero)
      exact hd.congr_of_eventuallyEq hev
  have hL_gm : ∀ m, deriv (g m x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g m y t) x i j =
      (∑ i, ∑ j, (da_x i j m + g m x t * da_z i j + ∑ l, H m l * da_p i j l) * H i j) +
      (db_x m + g m x t * db_z + ∑ l, H m l * db_p l) + dF_x m := fun m ↦ by
    have h1 := deriv_gradient_eq_fderiv_deriv (hu_cd.of_le (by decide)) m
    rw [Filter.EventuallyEq.fderiv_eq hpde] at h1
    have hterm_fd : ∀ i j,
        DifferentiableAt ℝ (fun y ↦ a y (u y t) (gradient (fun z ↦ u z t) y) i j *
          hessianMatrix (fun z ↦ u z t) y i j) x ∧
        fderiv ℝ (fun y ↦ a y (u y t) (gradient (fun z ↦ u z t) y) i j *
          hessianMatrix (fun z ↦ u z t) y i j) x (EuclideanSpace.single m 1) =
          A i j * hessianMatrix (fun y ↦ g m y t) x i j +
          (da_x i j m + g m x t * da_z i j + ∑ l, H m l * da_p i j l) * H i j := fun i j ↦ by
      obtain ⟨ha_fd, ha_val⟩ := fderiv_comp_jet hu_x2 (ha_diff i j) m
      have hprod := ha_fd.fun_mul (hH_diff i j).hasFDerivAt
      refine ⟨hprod.differentiableAt, ?_⟩
      rw [hprod.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← ha_fd.fderiv, ha_val, fderiv_hessian_eq_hessian_gradient hu_x3 i j m]
      ring
    have hsum_fd : DifferentiableAt ℝ (fun y ↦ ∑ i, ∑ j,
        a y (u y t) (gradient (fun z ↦ u z t) y) i j *
          hessianMatrix (fun z ↦ u z t) y i j) x ∧
        fderiv ℝ (fun y ↦ ∑ i, ∑ j, a y (u y t) (gradient (fun z ↦ u z t) y) i j *
          hessianMatrix (fun z ↦ u z t) y i j) x (EuclideanSpace.single m 1) =
        ∑ i, ∑ j, (A i j * hessianMatrix (fun y ↦ g m y t) x i j +
          (da_x i j m + g m x t * da_z i j + ∑ l, H m l * da_p i j l) * H i j) := by
      have hd_inner : ∀ i, DifferentiableAt ℝ (fun y ↦ ∑ j,
          a y (u y t) (gradient (fun z ↦ u z t) y) i j *
            hessianMatrix (fun z ↦ u z t) y i j) x := fun i ↦
        DifferentiableAt.fun_sum fun j _ ↦ (hterm_fd i j).1
      refine ⟨DifferentiableAt.fun_sum fun i _ ↦ hd_inner i, ?_⟩
      rw [fderiv_fun_sum fun i _ ↦ hd_inner i, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [fderiv_fun_sum fun j _ ↦ (hterm_fd i j).1, FunLike.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ (hterm_fd i j).2
    obtain ⟨hb_fd, hb_val⟩ := fderiv_comp_jet hu_x2 hb_diff m
    have htot := ((hsum_fd.1.hasFDerivAt.add hb_fd).add hF_diff.hasFDerivAt).fderiv
    have hval := congrArg (fun L ↦ L (EuclideanSpace.single m 1)) htot
    simp only [add_apply, hsum_fd.2, ← hb_fd.fderiv, hb_val, Finset.sum_add_distrib] at hval
    have h1' : deriv (g m x) t = (∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g m y t) x i j) +
        (∑ i, ∑ j, (da_x i j m + g m x t * da_z i j + ∑ l, H m l * da_p i j l) * H i j) +
        (db_x m + g m x t * db_z + ∑ l, H m l * db_p l) + dF_x m := by
      exact h1.trans hval
    linarith only [h1']
  -- Step 2: Compute `L_A W` and bound it by `A_grad * ‖∇W‖² + A_rhs * (1 + D²)`.
  let dW : Fin n → ℝ := fun l ↦ fderiv ℝ (fun y ↦ W y t) x (EuclideanSpace.single l 1)
  have hdW_eq : ∀ l, dW l = 2 * ∑ m : Fin n, (g m x t - c m) * H m l := fun l ↦ by
    have hterm : ∀ m, HasFDerivAt (fun y ↦ (g m y t - c m) ^ 2)
        ((2 * (g m x t - c m)) • fderiv ℝ (fun z ↦ g m z t) x) x := fun m ↦ by
      have hd := ((hg_x m).differentiableAt (by decide)).hasFDerivAt.sub_const (c m)
      simpa [pow_one, mul_comm, smul_smul] using hd.pow 2
    have hsum := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦ hterm m
    dsimp only [dW]
    rw [show (fun y ↦ W y t) = fun y ↦ ∑ m : Fin n, (g m y t - c m) ^ 2 from rfl,
      hsum.fderiv, FunLike.coe_sum, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [smul_apply, smul_eq_mul, fderiv_gradient_apply_single hu_x2 l m,
      (hessianMatrix_isSymm hu_x2).apply m l]
    dsimp only [H]
    ring
  let S_hess : ℝ := ∑ i, ∑ j, H i j ^ 2
  let G_W : ℝ := ∑ l, dW l ^ 2
  have hS_nn : 0 ≤ S_hess := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ G_W := Finset.sum_nonneg fun l _ ↦ sq_nonneg _
  -- Ellipticity lower bound on the quadratic Hessian dissipation term:
  have hdiss : lam * S_hess ≤
      ∑ m : Fin n, ∑ i, ∑ j, A i j *
        fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1) *
        fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1) := by
    obtain ⟨_, _, _, hquad⟩ := isUniformlyParabolicMatrix_iff.mp ha_parab
    have hrow : ∀ m : Fin n, lam * ∑ i, H m i ^ 2 ≤
        ∑ i, ∑ j, A i j * fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y ↦ g m y t) x (EuclideanSpace.single j 1) := fun m ↦ by
      let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ H i m)
      have hq := (hquad ξ).1
      have hnorm_sq : ‖ξ‖ ^ 2 = ∑ i, H m i ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsym : H i m = H m i := (hessianMatrix_isSymm hu_x2).apply m i
        rw [Real.norm_eq_abs, sq_abs]
        exact congrArg (· ^ 2) hsym
      rw [hnorm_sq] at hq
      refine hq.trans_eq (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [fderiv_gradient_apply_single hu_x2 i m, fderiv_gradient_apply_single hu_x2 j m]
    calc lam * S_hess = ∑ m, lam * ∑ i, H m i ^ 2 := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun m _ ↦ hrow m
  -- Pointwise bounds on `|g m x t|` and `|g m x t - c m|`:
  have hgm_bd : ∀ m, |g m x t| ≤ M₁ := fun m ↦
    (PiLp.norm_apply_le (gradient (fun y ↦ u y t) x) m).trans hgrad_bd
  have hdiff_bd : ∀ m, |g m x t - c m| ≤ D := fun m ↦ by
    have h := PiLp.norm_apply_le (gradient (fun y ↦ u y t) x - c) m
    exact h.trans hD_bd
  -- Part I (exact factorization of the `da_p` term into `dW l`!):
  have hPartI : 2 * ∑ m : Fin n, (g m x t - c m) *
        (∑ i, ∑ j, (∑ l, H m l * da_p i j l) * H i j) ≤
      lam * S_hess + ((n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam)) * G_W := by
    have hfact : 2 * ∑ m : Fin n, (g m x t - c m) *
          (∑ i, ∑ j, (∑ l, H m l * da_p i j l) * H i j) =
        ∑ i, ∑ j, ∑ l, da_p i j l * H i j * dW l := by
      simp only [hdW_eq, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfact]
    have hpt : ∀ i j l : Fin n, da_p i j l * H i j * dW l ≤
        (lam / (n : ℝ)) * H i j ^ 2 + ((n : ℝ) * L_a ^ 2 / (4 * lam)) * dW l ^ 2 := fun i j l ↦ by
      have habs : da_p i j l * H i j * dW l ≤ L_a * |H i j| * |dW l| := by
        calc da_p i j l * H i j * dW l
            ≤ |da_p i j l * H i j * dW l| := le_abs_self _
          _ = |da_p i j l| * |H i j| * |dW l| := by rw [abs_mul, abs_mul]
          _ ≤ L_a * |H i j| * |dW l| := by
                gcongr; exact hda_p_bd i j l
      have hsq : 0 ≤ (2 * lam * |H i j| - (n : ℝ) * L_a * |dW l|) ^ 2 := sq_nonneg _
      have hmul : 4 * (n : ℝ) * lam *
          ((lam / (n : ℝ)) * H i j ^ 2 + ((n : ℝ) * L_a ^ 2 / (4 * lam)) * dW l ^ 2 -
            L_a * |H i j| * |dW l|) =
          (2 * lam * |H i j| - (n : ℝ) * L_a * |dW l|) ^ 2 := by
        have h1 : H i j ^ 2 = |H i j| ^ 2 := (sq_abs _).symm
        have h2 : dW l ^ 2 = |dW l| ^ 2 := (sq_abs _).symm
        rw [h1, h2]; field_simp [hn_pos.ne', hlam.ne']; ring
      have hpos4 : 0 < 4 * (n : ℝ) * lam := by positivity
      have hy : L_a * |H i j| * |dW l| ≤
          (lam / (n : ℝ)) * H i j ^ 2 + ((n : ℝ) * L_a ^ 2 / (4 * lam)) * dW l ^ 2 := by
        nlinarith only [hsq, hmul, hpos4]
      exact habs.trans hy
    calc ∑ i, ∑ j, ∑ l, da_p i j l * H i j * dW l
        ≤ ∑ i, ∑ j, ∑ l, ((lam / (n : ℝ)) * H i j ^ 2 +
            ((n : ℝ) * L_a ^ 2 / (4 * lam)) * dW l ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun l _ ↦ hpt i j l
      _ = lam * S_hess + ((n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam)) * G_W := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          dsimp only [S_hess, G_W]
          simp only [← mul_assoc]
          rw [mul_comm (n : ℝ) (lam / (n : ℝ)), div_mul_cancel₀ lam hn_pos.ne']
          ring
  -- Part IIa (`da_x + g_m * da_z` term):
  let B₁ : ℝ := L_a * (1 + M₁)
  have hB₁_nn : 0 ≤ B₁ := by positivity
  have hPartIIa : 2 * ∑ m : Fin n, (g m x t - c m) *
        (∑ i, ∑ j, (da_x i j m + g m x t * da_z i j) * H i j) ≤
      (lam / 2) * S_hess + (2 * (n : ℝ) ^ 4 * B₁ ^ 2 / lam) * D ^ 2 := by
    have hpt : ∀ m i j : Fin n,
        2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j) ≤
          (lam / (2 * (n : ℝ))) * H i j ^ 2 + (2 * (n : ℝ) * B₁ ^ 2 / lam) * D ^ 2 := fun m i j ↦ by
      have hcoef : |da_x i j m + g m x t * da_z i j| ≤ B₁ := by
        calc |da_x i j m + g m x t * da_z i j|
            ≤ |da_x i j m| + |g m x t * da_z i j| := abs_add_le _ _
          _ = |da_x i j m| + |g m x t| * |da_z i j| := by rw [abs_mul]
          _ ≤ L_a + M₁ * L_a := add_le_add (hda_x_bd i j m)
                (mul_le_mul (hgm_bd m) (hda_z_bd i j) (abs_nonneg _) hM₁)
          _ = B₁ := by dsimp only [B₁]; ring
      have habs : 2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j) ≤
          2 * D * B₁ * |H i j| := by
        calc 2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j)
            ≤ |2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j)| := le_abs_self _
          _ = 2 * |g m x t - c m| * |da_x i j m + g m x t * da_z i j| * |H i j| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
          _ ≤ 2 * D * B₁ * |H i j| := by
                gcongr; exact hdiff_bd m
      have hsq : 0 ≤ (lam * |H i j| - 2 * (n : ℝ) * B₁ * D) ^ 2 := sq_nonneg _
      have hmul : 2 * (n : ℝ) * lam *
          ((lam / (2 * (n : ℝ))) * H i j ^ 2 + (2 * (n : ℝ) * B₁ ^ 2 / lam) * D ^ 2 -
            2 * D * B₁ * |H i j|) =
          (lam * |H i j| - 2 * (n : ℝ) * B₁ * D) ^ 2 := by
        rw [show H i j ^ 2 = |H i j| ^ 2 from (sq_abs _).symm]
        field_simp [hn_pos.ne', hlam.ne']; ring
      have hpos2 : 0 < 2 * (n : ℝ) * lam := by positivity
      exact habs.trans (by nlinarith only [hsq, hmul, hpos2])
    have hrew : 2 * ∑ m : Fin n, (g m x t - c m) *
          (∑ i, ∑ j, (da_x i j m + g m x t * da_z i j) * H i j) =
        ∑ m, ∑ i, ∑ j, 2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j) := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    calc ∑ m, ∑ i, ∑ j, 2 * (g m x t - c m) * ((da_x i j m + g m x t * da_z i j) * H i j)
        ≤ ∑ _m : Fin n, ∑ i, ∑ j,
            ((lam / (2 * (n : ℝ))) * H i j ^ 2 + (2 * (n : ℝ) * B₁ ^ 2 / lam) * D ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ hpt m i j
      _ = (lam / 2) * S_hess + (2 * (n : ℝ) ^ 4 * B₁ ^ 2 / lam) * D ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          dsimp only [S_hess]
          field_simp [hn_pos.ne', hlam.ne']
  -- Part IIb (`db_p` term):
  have hPartIIb : 2 * ∑ m : Fin n, (g m x t - c m) * (∑ l, H m l * db_p l) ≤
      (lam / 2) * S_hess + (2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam) * D ^ 2 := by
    have hpt : ∀ m l : Fin n, 2 * (g m x t - c m) * (H m l * db_p l) ≤
        (lam / 2) * H m l ^ 2 + (2 * L_b ^ 2 / lam) * D ^ 2 := fun m l ↦ by
      have habs : 2 * (g m x t - c m) * (H m l * db_p l) ≤ 2 * D * L_b * |H m l| := by
        calc 2 * (g m x t - c m) * (H m l * db_p l)
            ≤ |2 * (g m x t - c m) * (H m l * db_p l)| := le_abs_self _
          _ = 2 * |g m x t - c m| * |db_p l| * |H m l| := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]; ring
          _ ≤ 2 * D * L_b * |H m l| := by
                gcongr
                · exact hdiff_bd m
                · exact hdb_p_bd l
      have hsq : 0 ≤ (lam * |H m l| - 2 * L_b * D) ^ 2 := sq_nonneg _
      have hmul : 2 * lam * ((lam / 2) * H m l ^ 2 + (2 * L_b ^ 2 / lam) * D ^ 2 -
            2 * D * L_b * |H m l|) = (lam * |H m l| - 2 * L_b * D) ^ 2 := by
        rw [show H m l ^ 2 = |H m l| ^ 2 from (sq_abs _).symm]
        field_simp [hlam.ne']; ring
      exact habs.trans (by nlinarith only [hsq, hmul, hlam])
    have hrew : 2 * ∑ m : Fin n, (g m x t - c m) * (∑ l, H m l * db_p l) =
        ∑ m, ∑ l, 2 * (g m x t - c m) * (H m l * db_p l) := by
      simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hrew]
    calc ∑ m, ∑ l, 2 * (g m x t - c m) * (H m l * db_p l)
        ≤ ∑ m : Fin n, ∑ l : Fin n, ((lam / 2) * H m l ^ 2 + (2 * L_b ^ 2 / lam) * D ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun l _ ↦ hpt m l
      _ = (lam / 2) * S_hess + (2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam) * D ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          dsimp only [S_hess]; ring
  -- Part III (zeroth-order terms):
  have hPartIII : 2 * ∑ m : Fin n, (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m) ≤
      (n : ℝ) * (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) := by
    have hpt : ∀ m : Fin n, 2 * (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m) ≤
        (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) := fun m ↦ by
      have hcoef : |db_x m + g m x t * db_z + dF_x m| ≤ L_b * (1 + M₁) + L_F := by
        calc |db_x m + g m x t * db_z + dF_x m|
            ≤ |db_x m + g m x t * db_z| + |dF_x m| := abs_add_le _ _
          _ ≤ |db_x m| + |g m x t| * |db_z| + |dF_x m| := by
                have htri := abs_add_le (db_x m) (g m x t * db_z)
                rw [abs_mul] at htri
                linarith only [htri]
          _ ≤ L_b + M₁ * L_b + L_F := add_le_add (add_le_add (hdb_x_bd m)
                (mul_le_mul (hgm_bd m) hdb_z_bd (abs_nonneg _) hM₁)) (hdF_bd m)
          _ = L_b * (1 + M₁) + L_F := by ring
      have h2D : 2 * D ≤ 1 + D ^ 2 := by nlinarith only [sq_nonneg (D - 1)]
      calc 2 * (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m)
          ≤ |2 * (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m)| := le_abs_self _
        _ = 2 * |g m x t - c m| * |db_x m + g m x t * db_z + dF_x m| := by
              rw [abs_mul, abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * D * (L_b * (1 + M₁) + L_F) := by gcongr; exact hdiff_bd m
        _ ≤ (1 + D ^ 2) * (L_b * (1 + M₁) + L_F) :=
              mul_le_mul_of_nonneg_right h2D (by positivity)
        _ = (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) := mul_comm _ _
    rw [Finset.mul_sum]
    calc ∑ m : Fin n, 2 * ((g m x t - c m) * (db_x m + g m x t * db_z + dF_x m))
        = ∑ m : Fin n, 2 * (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m) :=
          Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ ∑ _m : Fin n, (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hpt m
      _ = (n : ℝ) * (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Combine Parts I, IIa, IIb, III with `deriv_sub_sum_mul_hessian_sum_sq`:
  have hLW : deriv (W x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j ≤
      ((n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam)) * G_W + A_rhs * (1 + D ^ 2) := by
    have hW_id := deriv_sub_sum_mul_hessian_sum_sq (A := A) (c := c) hg_x hg_t
    have hsplit : 2 * ∑ m : Fin n, (g m x t - c m) *
          (deriv (g m x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ g m y t) x i j) =
        2 * ∑ m : Fin n, (g m x t - c m) *
          (∑ i, ∑ j, (∑ l, H m l * da_p i j l) * H i j) +
        2 * ∑ m : Fin n, (g m x t - c m) *
          (∑ i, ∑ j, (da_x i j m + g m x t * da_z i j) * H i j) +
        2 * ∑ m : Fin n, (g m x t - c m) * (∑ l, H m l * db_p l) +
        2 * ∑ m : Fin n, (g m x t - c m) * (db_x m + g m x t * db_z + dF_x m) := by
      simp_rw [hL_gm]
      simp only [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
      ring
    have hD2_le : D ^ 2 ≤ 1 + D ^ 2 := by linarith only
    have hcoef_nn1 : 0 ≤ 2 * (n : ℝ) ^ 4 * B₁ ^ 2 / lam := by positivity
    have hcoef_nn2 : 0 ≤ 2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam := by positivity
    have hArhs_eq : A_rhs * (1 + D ^ 2) =
        (2 * (n : ℝ) ^ 4 * B₁ ^ 2 / lam) * (1 + D ^ 2) +
        (2 * (n : ℝ) ^ 2 * L_b ^ 2 / lam) * (1 + D ^ 2) +
        (n : ℝ) * (L_b * (1 + M₁) + L_F) * (1 + D ^ 2) := by dsimp only [A_rhs, B₁]; ring
    linarith only [hW_id, hsplit, hdiss, hPartI, hPartIIa, hPartIIb, hPartIII, hArhs_eq,
      mul_le_mul_of_nonneg_left hD2_le hcoef_nn1, mul_le_mul_of_nonneg_left hD2_le hcoef_nn2]
  -- Step 3: Exponential transform eliminates `G_W` completely!
  have hG_quad : lam * G_W ≤ ∑ i, ∑ j, A i j * dW i * dW j := by
    obtain ⟨_, _, _, hquad⟩ := isUniformlyParabolicMatrix_iff.mp ha_parab
    let ξ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 dW
    have hq := (hquad ξ).1
    have hnorm_sq : ‖ξ‖ ^ 2 = G_W := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [ξ]
    rw [hnorm_sq] at hq
    exact hq
  have hv_id := deriv_sub_sum_mul_hessian_one_sub_exp (A := A) (K₀ := K₀) (M_c := M_c) hW_x hW_t
  rw [hv_eq]
  change -(K₀ * A_rhs * (1 + D ^ 2)) ≤
    deriv (fun s ↦ 1 - Real.exp (K₀ * (W x s - M_c))) t -
      ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ 1 - Real.exp (K₀ * (W y t - M_c))) x i j
  rw [hv_id]
  have hE_le1 : Real.exp (K₀ * (W x t - M_c)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hK₀_pos.le ?_)
    rw [hW_eq]; linarith only [hMc_bd]
  have hK₀_lam : (n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam) ≤ K₀ * lam := by
    dsimp only [K₀]; field_simp [hlam.ne']; nlinarith only [sq_nonneg lam]
  have hbracket : deriv (W x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j -
      K₀ * ∑ i, ∑ j, A i j * dW i * dW j ≤ A_rhs * (1 + D ^ 2) := by
    have h1 : K₀ * (lam * G_W) ≤ K₀ * ∑ i, ∑ j, A i j * dW i * dW j :=
      mul_le_mul_of_nonneg_left hG_quad hK₀_pos.le
    have h2 : ((n : ℝ) ^ 3 * L_a ^ 2 / (4 * lam)) * G_W ≤ K₀ * lam * G_W :=
      mul_le_mul_of_nonneg_right hK₀_lam hG_nn
    linarith only [hLW, h1, h2]
  have hmul1 : K₀ * Real.exp (K₀ * (W x t - M_c)) *
      (deriv (W x) t - ∑ i, ∑ j, A i j * hessianMatrix (fun y ↦ W y t) x i j -
        K₀ * ∑ i, ∑ j, A i j * dW i * dW j) ≤
      K₀ * Real.exp (K₀ * (W x t - M_c)) * (A_rhs * (1 + D ^ 2)) :=
    mul_le_mul_of_nonneg_left hbracket (by positivity)
  have hmul2 : K₀ * Real.exp (K₀ * (W x t - M_c)) * (A_rhs * (1 + D ^ 2)) ≤
      K₀ * 1 * (A_rhs * (1 + D ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE_le1 hK₀_pos.le) (by positivity)
  linarith only [hmul1, hmul2]

end QuasilinearBarrierEstimate

end TauCeti.PDE

end
