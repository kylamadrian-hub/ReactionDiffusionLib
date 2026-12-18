module

public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderHierarchy
public import PaperLib.Analysis.ParabolicEllipticSchauder.UnitBallDomain

/-!
# Unit-Ball Radial Neumann Witnesses, Non-Tautology, and Sharpness Counterexamples

This module constructs explicit (under standard Lean axioms) positive witnesses, non-tautology
counterexamples,
base-case solutions, and hypothesis-sharpness refutations for the spatial and anisotropic parabolic
homogeneous Neumann Schauder theory on `unitBallNeumannDomain` and general smooth $C^{2,\theta}$
Neumann domains:

1. **Radial quartic elliptic Neumann witness**: $\phi_{\mathrm{rad}}(x) = (1 - \|x\|^2)^2$ with
   closed-form gradient $\nabla \phi_{\mathrm{rad}}(x) = -4(1 - \|x\|^2)x$, Laplacian
   $\Delta \phi_{\mathrm{rad}}(x) = (4n + 8)\|x\|^2 - 4n$, $C^{2,\theta}(\overline{B(0, 1)})$
   regularity, and classical screened Neumann solvability for every $\lambda \in \mathbb{R}$.
2. **Radial space-time parabolic Neumann witness**: $u_{\mathrm{rad}}(x, t) = e^{-t}(1 - \|x\|^2)^2$
   with variable $\delta$-Hölder regular drift $b(x, t) = x$ and potential $c(x, t) = \|x\|^2 + t$,
   belonging to $C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times [0, T])$,
   $C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times (0, T))$, and
   $C^{2+\theta, \theta/2}(\overline{B(0, 1)} \times [0, T])$ and solving the classical parabolic
   homogeneous Neumann problem on $B(0, 1) \times (0, T]$.
3. **Unbounded and inhomogeneous non-tautology counterexamples**: refuting membership of unbounded
   coordinate projections on $\mathbb{R}^n$ across all spatial, parabolic, parametric, and
   coefficient Hölder predicates, and refuting zero solutions under unit forcing.
4. **Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples**:
   explicit constant elliptic solutions ($V \equiv c_0 / \lambda$, forcing $C_{\mathrm{ell}} \ge
   \lambda^{-1}$), explicit exponential-decay and time-linear parabolic solutions on arbitrary
   smooth Neumann domains, sharpness of Neumann boundary compatibility for $u_0(x) = x_0$ on
   $B(0, 1)$, constant and radial quartic compatible initial-data approximations, and sharpness of
   both nonnegativity ($u_0 \ge 0$) and the exponent ordering ($\delta < \theta$).

## Main declarations

* `TauCeti.PDE.radialQuarticProfile`, `TauCeti.PDE.radialQuarticProfile_nonneg`,
  `TauCeti.PDE.radialQuarticProfile_le_one`, `TauCeti.PDE.radialQuarticProfile_ne_const`,
  `TauCeti.PDE.contDiff_radialQuarticProfile`, `TauCeti.PDE.gradient_radialQuarticProfile`,
  `TauCeti.PDE.laplacian_radialQuarticProfile`,
  `TauCeti.PDE.memSpatialC2Holder_radialQuarticProfile`,
  `TauCeti.PDE.memSpatialHolder_radialQuarticProfile`,
  `TauCeti.PDE.isClassicalScreenedNeumannSolution_radialQuarticProfile`: radial quartic elliptic
  Neumann witness on `unitBallNeumannDomain`.
* `TauCeti.PDE.radialParabolicProfile`, `TauCeti.PDE.contDiff_radialParabolicProfile`,
  `TauCeti.PDE.memParabolicC21Holder_radialParabolicProfile`,
  `TauCeti.PDE.memParabolicInteriorC21Holder_radialParabolicProfile`,
  `TauCeti.PDE.memParametricEllipticC2Holder_radialParabolicProfile`,
  `TauCeti.PDE.radialParabolicDrift`, `TauCeti.PDE.radialParabolicPotential`,
  `TauCeti.PDE.isHolderRegularParabolicCoeffs_radial`,
  `TauCeti.PDE.isClassicalParabolicNeumannSolution_radialParabolicProfile`: radial space-time
  parabolic Neumann witness with variable Hölder coefficients.
* `TauCeti.PDE.not_memSpatialHolder_univ_coord`,
  `TauCeti.PDE.not_memSpatialC2Holder_univ_coord`,
  `TauCeti.PDE.not_memParabolicC21Holder_univ_coord`,
  `TauCeti.PDE.not_memParabolicInteriorC21Holder_univ_coord`,
  `TauCeti.PDE.not_memParametricEllipticC2Holder_univ_coord`,
  `TauCeti.PDE.not_isHolderRegularParabolicCoeffs_univ_id`,
  `TauCeti.PDE.not_isClassicalScreenedNeumannSolution_zero_one`,
  `TauCeti.PDE.not_isClassicalParabolicNeumannSolution_zero_one`: unbounded and inhomogeneous
  non-tautology counterexamples.
* `TauCeti.PDE.spatialHolderNorm_const`, `TauCeti.PDE.spatialC2HolderNorm_const`,
  `TauCeti.PDE.isClassicalScreenedNeumannSolution_const`,
  `TauCeti.PDE.isClassicalParabolicNeumannSolution_exp_decay`,
  `TauCeti.PDE.isClassicalParabolicNeumannSolution_time_linear`,
  `TauCeti.PDE.exists_neumannCompatibleApprox_const`,
  `TauCeti.PDE.exists_neumannCompatibleApprox_radialQuartic`,
  `TauCeti.PDE.not_exists_parabolicC21_of_nonzero_normalDeriv_init`,
  `TauCeti.PDE.not_exists_nonneg_approx_of_neg_init`,
  `TauCeti.PDE.not_exists_holder_approx_of_lt_exponent`: proved under standard Lean axioms,
  base-case witnesses and
  hypothesis-sharpness counterexamples.
-/

public section

noncomputable section

open MeasureTheory Metric Set TauCeti ParabolicSpaceTime
open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Topology

namespace TauCeti.PDE

/-! ### Private Differential and Norm Helpers -/

section PrivateHelpers

variable {n : ℕ}

private lemma gradient_const_eq_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  ext i; rw [gradient_apply_eq_fderiv, (hasFDerivAt_const c x).fderiv]; simp

private lemma laplacian_const_eq_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Δ (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  rw [← fderivDivergence_gradient_eq_laplacian (contDiff_const (c := c)) x]
  have hgrad : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = fun _ ↦ 0 :=
    funext (gradient_const_eq_zero c)
  rw [hgrad, fderivDivergence_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : EuclideanSpace ℝ (Fin n)) j) = fun _ ↦ 0 :=
    rfl
  rw [h0, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp

private lemma gradient_const_mul_eq (κ : ℝ) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    gradient (fun y ↦ κ * φ y) x = κ • gradient φ x := by
  ext i
  rw [gradient_apply_eq_fderiv, PiLp.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv,
    fderiv_const_mul hφ]
  simp

private lemma gradient_coord_eq_single (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) x = EuclideanSpace.single i 1 := by
  ext j
  rw [gradient_apply_eq_fderiv]
  let pi : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpi : (fun y : EuclideanSpace ℝ (Fin n) ↦ y i) = pi := rfl
  rw [hpi, pi.hasFDerivAt.fderiv]
  simp [pi, PiLp.single_apply, eq_comm]

private lemma spatialC0ENorm_const_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    (c₀ : ℝ) : spatialC0ENorm Ω (fun _ ↦ c₀) = ENNReal.ofReal |c₀| := by
  rw [spatialC0ENorm_apply]
  refine le_antisymm (iSup₂_le fun _ _ ↦ le_rfl) ?_
  obtain ⟨x₀, hx₀⟩ := hΩ
  exact le_biSup (fun _ : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal |c₀|) (subset_closure hx₀)

private lemma spatialHolderENorm_const_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    (θ c₀ : ℝ) : spatialHolderENorm θ Ω (fun _ ↦ c₀) = ENNReal.ofReal |c₀| := by
  rw [spatialHolderENorm_apply, spatialC0ENorm_const_eq hΩ c₀]
  have hsemi :
      (⨆ x ∈ closure Ω, ⨆ y ∈ closure Ω \ {x},
        ENNReal.ofReal (|c₀ - c₀| / ‖x - y‖ ^ θ)) = 0 := by
    simp
  rw [hsemi, add_zero]

private lemma spatialC2HolderENorm_const_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    (θ c₀ : ℝ) : spatialC2HolderENorm θ Ω (fun _ ↦ c₀) = ENNReal.ofReal |c₀| := by
  rw [spatialC2HolderENorm_apply, spatialHolderENorm_const_eq hΩ θ c₀]
  have hgrad0 : ∀ i : Fin n,
      (fun x : EuclideanSpace ℝ (Fin n) ↦ gradient (fun _ ↦ c₀) x i) = fun _ ↦ 0 := fun i ↦ by
    funext x; rw [gradient_const_eq_zero]; simp
  have hsec0 : ∀ i j : Fin n,
      spatialSecondPartial i j (fun _ : EuclideanSpace ℝ (Fin n) ↦ c₀) = fun _ ↦ 0 := fun i j ↦ by
    funext x; rw [spatialSecondPartial_apply, hgrad0 j, (hasFDerivAt_const (0 : ℝ) x).fderiv]; simp
  have h0_norm : spatialHolderENorm θ Ω (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 := by
    rw [spatialHolderENorm_const_eq hΩ θ 0]; simp
  simp_rw [hgrad0, hsec0, h0_norm, Finset.sum_const_zero, add_zero]

private lemma spatialHolderNorm_mono_unitBall {δ θ : ℝ} (hδ0 : 0 < δ) (hδθ : δ ≤ θ)
    (hθ1 : θ < 1) {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemSpatialHolder θ (ball 0 1) f) :
    spatialHolderNorm δ (ball 0 1) f ≤ 2 * spatialHolderNorm θ (ball 0 1) f := by
  have hlt : spatialHolderENorm θ (ball 0 1) f < ⊤ := (memSpatialHolder_iff.mp hf).2.2.2
  have hen : spatialHolderENorm δ (ball 0 1) f ≤ 2 * spatialHolderENorm θ (ball 0 1) f := by
    rw [spatialHolderENorm_apply, spatialHolderENorm_apply, mul_add]
    refine add_le_add
      ((one_mul _).symm.trans_le (by gcongr; norm_num))
      (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ ?_)
    have hx_norm : ‖x‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using closure_ball_subset_closedBall hx
    have hy_norm : ‖y‖ ≤ 1 := by
      simpa [mem_closedBall_zero_iff] using closure_ball_subset_closedBall hy.1
    have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm hy.2)
    have hrpow_le : ‖x - y‖ ^ (θ - δ) ≤ 2 :=
      (Real.rpow_le_rpow hxy_pos.le (by linarith [norm_sub_le x y]) (sub_nonneg.mpr hδθ)).trans
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2))
    have hquot : |f x - f y| / ‖x - y‖ ^ δ ≤ 2 * (|f x - f y| / ‖x - y‖ ^ θ) := by
      have hexp : ‖x - y‖ ^ θ = ‖x - y‖ ^ δ * ‖x - y‖ ^ (θ - δ) := by
        rw [← Real.rpow_add hxy_pos, add_sub_cancel]
      have hrew : |f x - f y| / ‖x - y‖ ^ δ = (|f x - f y| / ‖x - y‖ ^ θ) * ‖x - y‖ ^ (θ - δ) := by
        rw [hexp, div_mul_eq_div_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hxy_pos _).ne']
      rw [hrew, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hrpow_le
        (div_nonneg (abs_nonneg _) (Real.rpow_pos_of_pos hxy_pos θ).le)
    have hof : ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ δ) ≤
        2 * ENNReal.ofReal (|f x - f y| / ‖x - y‖ ^ θ) :=
      (ENNReal.ofReal_le_ofReal hquot).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num)
    have hsup := (le_biSup (fun y' ↦ ENNReal.ofReal (|f x - f y'| / ‖x - y'‖ ^ θ)) hy).trans
      (le_biSup (fun x' ↦ ⨆ y' ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) \ {x'},
        ENNReal.ofReal (|f x' - f y'| / ‖x' - y'‖ ^ θ)) hx)
    exact hof.trans (by gcongr)
  rw [spatialHolderNorm_apply, spatialHolderNorm_apply]
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hlt.ne) hen).trans_eq
    (by rw [ENNReal.toReal_mul]; norm_num)

private lemma rpow_add_le_add_rpow_of_le_one {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : (a + b) ^ θ ≤ a ^ θ + b ^ θ := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add, Real.zero_rpow hθ0.ne', zero_add]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rw [add_zero, Real.zero_rpow hθ0.ne', add_zero]
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ (a / (a + b)) ^ θ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab)
      ((div_le_one hab).mpr (by linarith)) hθ1
  have hb_le : b / (a + b) ≤ (b / (a + b)) ^ θ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab)
      ((div_le_one hab).mpr (by linarith)) hθ1
  have hsum : 1 ≤ (a / (a + b)) ^ θ + (b / (a + b)) ^ θ := by
    have h1 : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  rwa [Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le, ← add_div,
    one_le_div (Real.rpow_pos_of_pos hab θ)] at hsum

end PrivateHelpers

/-! ### Radial Quartic Elliptic Witness on `unitBallNeumannDomain` -/

section RadialEllipticWitness

/-- Non-constant radial quartic Neumann profile $\phi_{\mathrm{rad}}(x) = (1 - \|x\|^2)^2$ on
$\mathbb{R}^n$, whose gradient vanishes identically on the unit sphere $S^{n-1}$. -/
def radialQuarticProfile {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ 2

/-- Definitional unfolding of `radialQuarticProfile` as `x ↦ (1 - ‖x‖ ^ 2) ^ 2`. -/
theorem radialQuarticProfile_def {n : ℕ} :
    radialQuarticProfile (n := n) = fun x ↦ (1 - ‖x‖ ^ 2) ^ 2 := by rfl

/-- Pointwise evaluation of `radialQuarticProfile` at `x ∈ ℝⁿ`. -/
@[simp, grind =] theorem radialQuarticProfile_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    radialQuarticProfile x = (1 - ‖x‖ ^ 2) ^ 2 := by rfl

/-- `radialQuarticProfile` is everywhere nonnegative on $\mathbb{R}^n$. -/
theorem radialQuarticProfile_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ radialQuarticProfile x := by
  rw [radialQuarticProfile_apply]; exact sq_nonneg _

/-- On the closed unit ball $\|x\| \le 1$, `radialQuarticProfile` is bounded above by $1$. -/
theorem radialQuarticProfile_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≤ 1) :
    radialQuarticProfile x ≤ 1 := by
  rw [radialQuarticProfile_apply]
  have hsq : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  nlinarith [sq_nonneg ‖x‖]

/-- `radialQuarticProfile` is genuinely non-constant on $\mathbb{R}^n$ for $n \ge 1$
(evaluating to $1$ at $0$ and $0$ at $e_0$). -/
theorem radialQuarticProfile_ne_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    radialQuarticProfile (n := n) ≠ fun _ ↦ c := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h (EuclideanSpace.single ⟨0, hn⟩ 1)
  simp only [radialQuarticProfile_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero, one_pow, PiLp.norm_single, Real.norm_eq_abs, abs_one, sub_self] at h0 h1
  linarith

/-- `radialQuarticProfile` is smooth of every order $k$ on $\mathbb{R}^n$. -/
theorem contDiff_radialQuarticProfile (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (radialQuarticProfile (n := n)) :=
  ((contDiff_const (c := (1 : ℝ))).sub (contDiff_norm_sq ℝ)).pow 2

/-- Closed-form Euclidean gradient $\nabla \phi_{\mathrm{rad}}(x) = -4 (1 - \|x\|^2) x$. -/
theorem gradient_radialQuarticProfile {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    gradient radialQuarticProfile x = (-4 * (1 - ‖x‖ ^ 2)) • x := by
  have hsub := (hasFDerivAt_const (1 : ℝ) x).fun_sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hq : HasFDerivAt (radialQuarticProfile (n := n)) _ x :=
    (hsub.fun_mul hsub).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by rw [radialQuarticProfile_apply]; ring)
  ext i
  rw [gradient_apply_eq_fderiv, hq.fderiv]
  simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.smul_apply]
  ring

/-- Closed-form Euclidean Laplacian $\Delta \phi_{\mathrm{rad}}(x) = (4n + 8)\|x\|^2 - 4n$. -/
theorem laplacian_radialQuarticProfile {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Δ radialQuarticProfile x = (4 * (n : ℝ) + 8) * ‖x‖ ^ 2 - 4 * (n : ℝ) := by
  have hgrad_eq : gradient (radialQuarticProfile (n := n)) =
      fun y ↦ (-4 * (1 - ‖y‖ ^ 2)) • y := funext gradient_radialQuarticProfile
  have hφ : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin n) ↦ -4 * (1 - ‖y‖ ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hgrad_φ : gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ -4 * (1 - ‖y‖ ^ 2)) x =
      (8 : ℝ) • x := by
    have hd := ((hasFDerivAt_const (1 : ℝ) x).fun_sub
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_mul (-4 : ℝ)
    ext i
    rw [gradient_apply_eq_fderiv, hd.fderiv]
    simp only [smul_apply, sub_apply, zero_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.smul_apply]
    ring
  rw [← fderivDivergence_gradient_eq_laplacian (contDiff_radialQuarticProfile n) x, hgrad_eq,
    fderivDivergence_smul_eq (F := fun y ↦ y) hφ contDiff_id x, hgrad_φ, fderivDivergence_id,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- Positive witness for `MemSpatialC2Holder`: `radialQuarticProfile` belongs to
$C^{2,\theta}(\overline{B(0, 1)})$ for all $\theta \in (0, 1)$. -/
theorem memSpatialC2Holder_radialQuarticProfile (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MemSpatialC2Holder θ (unitBallNeumannDomain n).interiorSet (radialQuarticProfile (n := n)) :=
  MemSpatialC2Holder.of_contDiff hθ0 hθ1
    (by rw [unitBallNeumannDomain_interiorSet]; exact isBounded_ball)
    (contDiff_radialQuarticProfile n)

/-- Positive witness for `MemSpatialHolder`: `radialQuarticProfile` belongs to
$C^\theta(\overline{B(0, 1)})$ for all $\theta \in (0, 1)$. -/
theorem memSpatialHolder_radialQuarticProfile (n : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    MemSpatialHolder θ (unitBallNeumannDomain n).interiorSet (radialQuarticProfile (n := n)) :=
  (memSpatialC2Holder_radialQuarticProfile n hθ0 hθ1).memSpatialHolder

/-- Non-constant classical screened Neumann solution witness on `unitBallNeumannDomain`: for
every $\lambda \in \mathbb{R}$, `radialQuarticProfile` solves $-\Delta V + \lambda V = g$ in
$B(0, 1)$ with $\langle \nabla V, \nu \rangle = 0$ on $S^{n-1}$. -/
theorem isClassicalScreenedNeumannSolution_radialQuarticProfile (n : ℕ) (lam : ℝ) :
    IsClassicalScreenedNeumannSolution (unitBallNeumannDomain n) lam
      (fun x ↦ -((4 * (n : ℝ) + 8) * ‖x‖ ^ 2 - 4 * (n : ℝ)) + lam * (1 - ‖x‖ ^ 2) ^ 2)
      radialQuarticProfile := by
  rw [isClassicalScreenedNeumannSolution_iff]
  refine ⟨contDiff_radialQuarticProfile n, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [laplacian_radialQuarticProfile, radialQuarticProfile_apply]
  · rw [unitBallNeumannDomain_boundarySet, mem_sphere_zero_iff_norm] at hx
    rw [gradient_radialQuarticProfile, hx, one_pow, sub_self, mul_zero, zero_smul, inner_zero_left]

end RadialEllipticWitness

/-! ### Radial Space-Time Parabolic Witness on `unitBallNeumannDomain` -/

section RadialParabolicWitness

/-- Non-constant space-time radial parabolic Neumann witness
$u_{\mathrm{rad}}(x, t) = e^{-t} (1 - \|x\|^2)^2$ on `ParabolicSpaceTime`. -/
def radialParabolicProfile {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Real.exp (-p.time) * radialQuarticProfile p.space

/-- Definitional unfolding of `radialParabolicProfile` as
`p ↦ exp (-p.time) * radialQuarticProfile p.space`. -/
theorem radialParabolicProfile_def {n : ℕ} :
    radialParabolicProfile (n := n) = fun p ↦ Real.exp (-p.time) * radialQuarticProfile p.space :=
  by rfl

/-- Pointwise evaluation of `radialParabolicProfile` at a space-time point `p`. -/
@[simp, grind =] theorem radialParabolicProfile_apply {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    radialParabolicProfile p = Real.exp (-p.time) * (1 - ‖p.space‖ ^ 2) ^ 2 := by rfl

/-- The coordinate representation of `radialParabolicProfile` is smooth of every order $k$ on
$\mathbb{R}^n \times \mathbb{R}$. -/
theorem contDiff_radialParabolicProfile (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (radialParabolicProfile (n := n) ∘ coordsHomeomorph.symm) := by
  have hfun : radialParabolicProfile (n := n) ∘ coordsHomeomorph.symm =
      fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ Real.exp (-z.2) * radialQuarticProfile z.1 := by
    ext z; simp [radialParabolicProfile_def, coordsHomeomorph_symm_apply]
  rw [hfun]
  exact (Real.contDiff_exp.comp contDiff_snd.neg).mul
    ((contDiff_radialQuarticProfile n).comp contDiff_fst)

/-- Positive witness for `MemParabolicC21Holder`: `radialParabolicProfile` belongs to
$C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times [0, T])$ for $\delta \in (0, 1)$ and
$T > 0$. -/
theorem memParabolicC21Holder_radialParabolicProfile (n : ℕ) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) :
    MemParabolicC21Holder δ (unitBallNeumannDomain n).interiorSet T
      (radialParabolicProfile (n := n)) :=
  MemParabolicC21Holder.of_contDiff hδ0 hδ1 hT
    (by rw [unitBallNeumannDomain_interiorSet]; exact isBounded_ball)
    (contDiff_radialParabolicProfile n)

/-- Positive witness for `MemParabolicInteriorC21Holder`: `radialParabolicProfile` belongs to
$C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times (0, T))$. -/
theorem memParabolicInteriorC21Holder_radialParabolicProfile (n : ℕ) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) :
    MemParabolicInteriorC21Holder δ (unitBallNeumannDomain n).interiorSet T
      (radialParabolicProfile (n := n)) :=
  (memParabolicC21Holder_radialParabolicProfile n hδ0 hδ1 hT).memParabolicInteriorC21Holder

/-- Positive witness for `MemParametricEllipticC2Holder`: `radialParabolicProfile` belongs to
$C^{2+\theta, \theta/2}(\overline{B(0, 1)} \times [0, T])$ for $\theta \in (0, 1)$ and
$T > 0$. -/
theorem memParametricEllipticC2Holder_radialParabolicProfile (n : ℕ) {θ T : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hT : 0 < T) :
    MemParametricEllipticC2Holder θ (unitBallNeumannDomain n).interiorSet T
      (radialParabolicProfile (n := n)) :=
  MemParametricEllipticC2Holder.of_contDiff hθ0 hθ1 hT
    (by rw [unitBallNeumannDomain_interiorSet]; exact isBounded_ball)
    (contDiff_radialParabolicProfile n)

/-- Explicit smooth variable drift vector field $b(x, t) = x$ on `ParabolicSpaceTime`. -/
def radialParabolicDrift {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : EuclideanSpace ℝ (Fin n) :=
  p.space

/-- Definitional unfolding of `radialParabolicDrift` as the spatial projection `p ↦ p.space`. -/
theorem radialParabolicDrift_def {n : ℕ} :
    radialParabolicDrift (n := n) = fun p ↦ p.space := by rfl

/-- Pointwise evaluation of `radialParabolicDrift` at a space-time point `p`. -/
@[simp, grind =] theorem radialParabolicDrift_apply {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    radialParabolicDrift p = p.space := by rfl

/-- Explicit smooth variable zero-order potential $c(x, t) = \|x\|^2 + t$ on
`ParabolicSpaceTime`. -/
def radialParabolicPotential {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ‖p.space‖ ^ 2 + p.time

/-- Definitional unfolding of `radialParabolicPotential` as `p ↦ ‖p.space‖ ^ 2 + p.time`. -/
theorem radialParabolicPotential_def {n : ℕ} :
    radialParabolicPotential (n := n) = fun p ↦ ‖p.space‖ ^ 2 + p.time := by rfl

/-- Pointwise evaluation of `radialParabolicPotential` at a space-time point `p`. -/
@[simp, grind =] theorem radialParabolicPotential_apply {n : ℕ}
    (p : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n))) :
    radialParabolicPotential p = ‖p.space‖ ^ 2 + p.time := by rfl

/-- Positive witness for `IsHolderRegularParabolicCoeffs`: the variable drift $b(x, t) = x$ and
potential $c(x, t) = \|x\|^2 + t$ are $\delta$-Hölder regular on
$\overline{B(0, 1)} \times [0, T]$. -/
theorem isHolderRegularParabolicCoeffs_radial (n : ℕ) {δ T : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) :
    IsHolderRegularParabolicCoeffs δ (unitBallNeumannDomain n).interiorSet T
      (radialParabolicDrift (n := n)) (radialParabolicPotential (n := n)) := by
  have hbdd : Bornology.IsBounded (unitBallNeumannDomain n).interiorSet := by
    rw [unitBallNeumannDomain_interiorSet]; exact isBounded_ball
  rw [isHolderRegularParabolicCoeffs_iff]
  refine ⟨fun i ↦ MemParabolicHolder.of_contDiff hδ0 hδ1 hT hbdd ?_,
    MemParabolicHolder.of_contDiff hδ0 hδ1 hT hbdd ?_⟩
  · have hfun : (fun p ↦ radialParabolicDrift (n := n) p i) ∘ coordsHomeomorph.symm =
        fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ z.1 i := by
      ext z; simp [coordsHomeomorph_symm_apply]
    rw [hfun]
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp contDiff_fst
  · have hfun : radialParabolicPotential (n := n) ∘ coordsHomeomorph.symm =
        fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖z.1‖ ^ 2 + z.2 := by
      ext z; simp [coordsHomeomorph_symm_apply]
    rw [hfun]
    exact ((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_snd

/-- Non-constant classical parabolic Neumann solution witness on `unitBallNeumannDomain`:
`radialParabolicProfile` solves $\mathcal{P}_{b,c} u = f_{\mathrm{rad}}$ in $B(0, 1) \times
(0, T]$ with variable drift `radialParabolicDrift`, potential `radialParabolicPotential`,
homogeneous Neumann boundary trace on $S^{n-1} \times (0, T]$, and initial datum
`radialQuarticProfile`. -/
theorem isClassicalParabolicNeumannSolution_radialParabolicProfile (n : ℕ) {T : ℝ} (hT : 0 < T) :
    IsClassicalParabolicNeumannSolution (unitBallNeumannDomain n) T
      (radialParabolicDrift (n := n)) (radialParabolicPotential (n := n))
      (parabolicNeumannOp radialParabolicDrift radialParabolicPotential radialParabolicProfile)
      radialQuarticProfile radialParabolicProfile := by
  have hreg := memParabolicC21Holder_radialParabolicProfile n (δ := 1 / 2)
    (by norm_num) (by norm_num) hT
  obtain ⟨_, _, _, hsp2, htdiff, hcont, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hreg
  rw [isClassicalParabolicNeumannSolution_iff]
  refine ⟨hT, hcont, fun t ht ↦ hsp2 t ⟨ht.1.le, ht.2⟩,
    fun x hx t ht ↦ htdiff x (subset_closure hx) t ht, fun _ _ _ _ ↦ rfl, fun x hx t _ ↦ ?_,
    fun x _ ↦ ?_⟩
  · rw [unitBallNeumannDomain_boundarySet, mem_sphere_zero_iff_norm] at hx
    have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ radialParabolicProfile (ofCoords y t)) =
        fun y ↦ Real.exp (-t) * radialQuarticProfile y := by
      funext y; simp
    rw [hfn, gradient_const_mul_eq (Real.exp (-t))
      ((contDiff_radialQuarticProfile n (k := 2)).differentiable (by norm_num) x),
      gradient_radialQuarticProfile, hx, one_pow, sub_self, mul_zero, zero_smul, smul_zero,
      inner_zero_left]
  · simp

end RadialParabolicWitness

/-! ### Non-Tautology and Unbounded Counterexamples -/

section NonTautologyCounterexamples

/-- Negative witness for `MemSpatialHolder`: on the unbounded domain $\Omega = \mathbb{R}^n$
($n \ge 1$), the coordinate projection $x \mapsto x_0$ fails to belong to
$C^\theta(\mathbb{R}^n)$. -/
theorem not_memSpatialHolder_univ_coord {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ¬ MemSpatialHolder θ (univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ x ⟨0, hn⟩) := by
  intro h
  set M := spatialHolderNorm θ (univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ x ⟨0, hn⟩)
  have hM : 0 ≤ M := by dsimp [M]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (M + 1)
  have hle := abs_le_spatialHolderNorm h (show x ∈ closure (univ : Set _) by simp)
  have hx0 : x ⟨0, hn⟩ = M + 1 := by simp [x]
  rw [hx0, abs_of_nonneg (by linarith)] at hle
  linarith

/-- Negative witness for `MemSpatialC2Holder`: on $\Omega = \mathbb{R}^n$ ($n \ge 1$), the
smooth coordinate projection $x \mapsto x_0$ fails to belong to $C^{2,\theta}(\mathbb{R}^n)$. -/
theorem not_memSpatialC2Holder_univ_coord {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ¬ MemSpatialC2Holder θ (univ : Set (EuclideanSpace ℝ (Fin n))) (fun x ↦ x ⟨0, hn⟩) :=
  fun h ↦ not_memSpatialHolder_univ_coord hn θ h.memSpatialHolder

/-- Negative witness for `MemParabolicC21Holder`: on $\Omega = \mathbb{R}^n$ ($n \ge 1$) and
$T = 1$, $(x, t) \mapsto x_0$ fails `MemParabolicC21Holder`. -/
theorem not_memParabolicC21Holder_univ_coord {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    ¬ MemParabolicC21Holder δ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
      (fun p ↦ p.space ⟨0, hn⟩) :=
  fun h ↦ not_memSpatialHolder_univ_coord hn δ
    (by
      simpa using memSpatialHolder_slice_of_memParabolicHolder zero_lt_one
        h.memParabolicHolder (t := 0) ⟨le_rfl, zero_le_one⟩)

/-- Negative witness for `MemParabolicInteriorC21Holder`: on $\Omega = \mathbb{R}^n$ ($n \ge 1$)
and $T = 1$, $(x, t) \mapsto x_0$ fails `MemParabolicInteriorC21Holder`. -/
theorem not_memParabolicInteriorC21Holder_univ_coord {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    ¬ MemParabolicInteriorC21Holder δ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
      (fun p ↦ p.space ⟨0, hn⟩) := by
  intro h
  have hhalf := (memParabolicInteriorC21Holder_iff.mp h).2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  exact not_memSpatialHolder_univ_coord hn δ
    (by
      simpa using memSpatialHolder_slice_of_memParabolicHolder (by norm_num : (0 : ℝ) < 1 - 1 / 2)
        hhalf.memParabolicHolder (t := 0) ⟨le_rfl, by norm_num⟩)

/-- Negative witness for `MemParametricEllipticC2Holder`: on $\Omega = \mathbb{R}^n$ ($n \ge 1$)
and $T = 1$, $(x, t) \mapsto x_0$ fails `MemParametricEllipticC2Holder`. -/
theorem not_memParametricEllipticC2Holder_univ_coord {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    ¬ MemParametricEllipticC2Holder θ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
      (fun p ↦ p.space ⟨0, hn⟩) :=
  fun h ↦ not_memSpatialC2Holder_univ_coord hn θ
    (by simpa using (memParametricEllipticC2Holder_iff.mp h).2.2.2.1 0 ⟨le_rfl, zero_le_one⟩)

/-- Negative witness for `IsHolderRegularParabolicCoeffs`: on $\Omega = \mathbb{R}^n$ ($n \ge 1$)
and $T = 1$, any coefficient pair $(b, c)$ with spatial drift $b(x, t) = x$ fails to be
$\delta$-Hölder regular. -/
theorem not_isHolderRegularParabolicCoeffs_univ_id {n : ℕ} (hn : 1 ≤ n) (δ : ℝ)
    (c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    ¬ IsHolderRegularParabolicCoeffs δ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
      (fun p ↦ p.space) c :=
  fun h ↦ not_memSpatialHolder_univ_coord hn δ
    (by
      simpa using memSpatialHolder_slice_of_memParabolicHolder zero_lt_one
        ((isHolderRegularParabolicCoeffs_iff.mp h).1 ⟨0, hn⟩) (t := 0) ⟨le_rfl, zero_le_one⟩)

/-- Negative witness for `IsClassicalScreenedNeumannSolution`: on any domain with nonempty
interior, $V \equiv 0$ does not solve $-\Delta V + \lambda V = 1$. -/
theorem not_isClassicalScreenedNeumannSolution_zero_one {n : ℕ} {D : GaussGreenBundle n}
    (hD : D.interiorSet.Nonempty) (lam : ℝ) :
    ¬ IsClassicalScreenedNeumannSolution D lam (fun _ ↦ 1) (fun _ ↦ 0) := by
  obtain ⟨x₀, hx₀⟩ := hD
  intro h
  have hpde := (isClassicalScreenedNeumannSolution_iff.mp h).2.1 x₀ hx₀
  rw [laplacian_const_eq_zero] at hpde
  norm_num at hpde

/-- Negative witness for `IsClassicalParabolicNeumannSolution`: on any domain with nonempty
interior and any horizon $T \in \mathbb{R}$, $u \equiv 0$ does not solve $\mathcal{P}_{b,c} u = 1$.
-/
theorem not_isClassicalParabolicNeumannSolution_zero_one {n : ℕ} {D : GaussGreenBundle n}
    (hD : D.interiorSet.Nonempty) (T : ℝ)
    (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
    (c : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ) :
    ¬ IsClassicalParabolicNeumannSolution D T b c (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) := by
  obtain ⟨x₀, hx₀⟩ := hD
  intro h
  obtain ⟨hT, _, _, _, hpde, _, _⟩ := isClassicalParabolicNeumannSolution_iff.mp h
  have h1 := hpde x₀ hx₀ T ⟨hT, le_rfl⟩
  rw [parabolicNeumannOp_apply, space_ofCoords, parabolicTimeDeriv_apply,
    parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords, deriv_const,
    laplacian_const_eq_zero, gradient_const_eq_zero, inner_zero_right] at h1
  norm_num at h1

end NonTautologyCounterexamples

/-! ### Base-Case (under standard Lean axioms) Witnesses and Hypothesis-Sharpness Counterexamples -/

section BaseCaseWitnessesAndSharpness

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^n$, the spatial Hölder norm of a constant
function $c_0$ equals $|c_0|$. -/
theorem spatialHolderNorm_const {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    (θ c₀ : ℝ) : spatialHolderNorm θ Ω (fun _ ↦ c₀) = |c₀| := by
  rw [spatialHolderNorm_apply, spatialHolderENorm_const_eq hΩ θ c₀,
    ENNReal.toReal_ofReal (abs_nonneg c₀)]

/-- On any nonempty set $\Omega \subseteq \mathbb{R}^n$, the spatial
$C^{2,\theta}(\overline{\Omega})$ norm of a constant function $c_0$ equals $|c_0|$. -/
theorem spatialC2HolderNorm_const {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Ω.Nonempty)
    (θ c₀ : ℝ) : spatialC2HolderNorm θ Ω (fun _ ↦ c₀) = |c₀| := by
  rw [spatialC2HolderNorm_apply, spatialC2HolderENorm_const_eq hΩ θ c₀,
    ENNReal.toReal_ofReal (abs_nonneg c₀)]

/-- Under standard Lean axioms, elliptic base-case witness on any smooth $C^{2,\theta}$ Neumann
domain $D$: for
$\lambda > 0$ and $c_0 \in \mathbb{R}$, the constant $V \equiv c_0 / \lambda$ belongs to
$C^{2,\theta}(\overline{\Omega})$, solves $-\Delta V + \lambda V = c_0$ with homogeneous Neumann
boundary condition, and satisfies $\|V\|_{C^{2,\theta}} = |c_0| / \lambda$ while
$\|c_0\|_{C^\theta} = |c_0|$ (forcing any Schauder constant to satisfy
$C_{\mathrm{ell}} \ge \lambda^{-1}$). -/
theorem isClassicalScreenedNeumannSolution_const {n : ℕ} {θ lam : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam) (c₀ : ℝ) :
    IsClassicalScreenedNeumannSolution D lam (fun _ ↦ c₀) (fun _ ↦ c₀ / lam) ∧
      MemSpatialC2Holder θ D.interiorSet (fun _ ↦ c₀ / lam) ∧
      spatialC2HolderNorm θ D.interiorSet (fun _ ↦ c₀ / lam) = |c₀| / lam ∧
      spatialHolderNorm θ D.interiorSet (fun _ ↦ c₀) = |c₀| := by
  refine ⟨?_, ?_, ?_, spatialHolderNorm_const hD.nonempty θ c₀⟩
  · rw [isClassicalScreenedNeumannSolution_iff]
    refine ⟨contDiff_const, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · rw [laplacian_const_eq_zero, neg_zero, zero_add, mul_div_cancel₀ _ hlam.ne']
    · rw [gradient_const_eq_zero, inner_zero_left]
  · exact MemSpatialC2Holder.of_contDiff hD.theta_pos hD.theta_lt_one hD.isBounded contDiff_const
  · rw [spatialC2HolderNorm_const hD.nonempty θ (c₀ / lam), abs_div, abs_of_pos hlam]

private lemma isClassicalParabolicNeumannSolution_of_time_only {n : ℕ} {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T) {g g' : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hg' : ∀ t, HasDerivAt g (g' t) t)
    (c₀ : ℝ) {f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ}
    (hf : ∀ x t, g' t + c₀ * g t = f (ofCoords x t)) :
    let u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ g p.time
    MemParabolicC21Holder δ D.interiorSet T u ∧
      MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
      IsClassicalParabolicNeumannSolution D T (fun _ ↦ 0) (fun _ ↦ c₀) f (fun _ ↦ g 0) u := by
  intro u
  have hu_smooth : ContDiff ℝ 3 (u ∘ coordsHomeomorph.symm) := by
    have hfun : u ∘ coordsHomeomorph.symm = fun z : EuclideanSpace ℝ (Fin n) × ℝ ↦ g z.2 := by
      ext z; simp [u, coordsHomeomorph_symm_apply]
    rw [hfun]; exact hg.comp contDiff_snd
  have hreg : MemParabolicC21Holder δ D.interiorSet T u :=
    MemParabolicC21Holder.of_contDiff hδ0 hδ1 hT hD.isBounded hu_smooth
  obtain ⟨_, _, _, hsp2, htdiff, hcont, _, _, _, _⟩ := memParabolicC21Holder_iff.mp hreg
  refine ⟨hreg, hreg.memParabolicInteriorC21Holder, ?_⟩
  rw [isClassicalParabolicNeumannSolution_iff]
  refine ⟨hT, hcont, fun t ht ↦ hsp2 t ⟨ht.1.le, ht.2⟩,
    fun x hx t ht ↦ htdiff x (subset_closure hx) t ht, fun x _ t _ ↦ ?_, fun x _ t _ ↦ ?_,
    fun x _ ↦ by simp [u]⟩
  · have hdt : parabolicTimeDeriv u (ofCoords x t) = g' t := by
      rw [parabolicTimeDeriv_apply, space_ofCoords, time_ofCoords]
      have hfn : (fun s : ℝ ↦ u (ofCoords x s)) = g := by funext s; simp [u]
      rw [hfn, (hg' t).deriv]
    have hconst : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (ofCoords y t)) = fun _ ↦ g t := by
      funext y; simp [u]
    rw [parabolicNeumannOp_apply, space_ofCoords, time_ofCoords, hdt, hconst,
      laplacian_const_eq_zero, inner_zero_left]
    simpa [u] using hf x t
  · have hconst : (fun y : EuclideanSpace ℝ (Fin n) ↦ u (ofCoords y t)) = fun _ ↦ g t := by
      funext y; simp [u]
    rw [hconst, gradient_const_eq_zero, inner_zero_left]

/-- Under standard Lean axioms, parabolic base-case witness on any smooth $C^{2,\theta}$ Neumann
domain $D$: for
$\delta \in (0, 1)$, $T > 0$, and $a_0, c_0 \in \mathbb{R}$, $u(x, t) = a_0 e^{-c_0 t}$ belongs to
$C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ and $C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times
(0, T))$ and solves $\partial_t u - \Delta_x u + c_0 u = 0$ with homogeneous Neumann trace and
initial datum $u_0 \equiv a_0$. -/
theorem isClassicalParabolicNeumannSolution_exp_decay {n : ℕ} {θ δ T : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) (a₀ c₀ : ℝ) :
    let u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ :=
      fun p ↦ a₀ * Real.exp (-c₀ * p.time)
    MemParabolicC21Holder δ D.interiorSet T u ∧
      MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
      IsClassicalParabolicNeumannSolution D T (fun _ ↦ 0) (fun _ ↦ c₀) (fun _ ↦ 0)
        (fun _ ↦ a₀) u := by
  have h := isClassicalParabolicNeumannSolution_of_time_only hD hδ0 hδ1 hT
    (g := fun t ↦ a₀ * Real.exp (-c₀ * t)) (g' := fun t ↦ a₀ * (Real.exp (-c₀ * t) * (-c₀)))
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
    (fun t ↦ ((Real.hasDerivAt_exp (-c₀ * t)).comp t
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (-c₀))).const_mul a₀)
    c₀ (f := fun _ ↦ 0) (fun _ _ ↦ by ring)
  simpa using h

/-- Under standard Lean axioms, parabolic base-case witness on any smooth $C^{2,\theta}$ Neumann
domain $D$: for
$\delta \in (0, 1)$ and $T > 0$, $u(x, t) = t$ belongs to
$C^{2+\delta, 1+\delta/2}(\overline{Q_T})$ and $C^{2+\delta, 1+\delta/2}(\overline{\Omega} \times
(0, T))$ and solves $\partial_t u - \Delta_x u = 1$ with homogeneous Neumann trace and zero
initial datum. -/
theorem isClassicalParabolicNeumannSolution_time_linear {n : ℕ} {θ δ T : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T) :
    let u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ := fun p ↦ p.time
    MemParabolicC21Holder δ D.interiorSet T u ∧
      MemParabolicInteriorC21Holder δ D.interiorSet T u ∧
      IsClassicalParabolicNeumannSolution D T (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1)
        (fun _ ↦ 0) u := by
  simpa using isClassicalParabolicNeumannSolution_of_time_only hD hδ0 hδ1 hT
    (g := fun t ↦ t) (g' := fun _ ↦ 1) contDiff_id hasDerivAt_id 0 (f := fun _ ↦ 1)
    (fun _ _ ↦ by ring)

/-- Under standard Lean axioms, compatible approximation witness (constant data): on any smooth
$C^{2,\theta}$
Neumann domain $D$ with $0 < \delta < \theta$, every nonnegative constant datum $u_0 \equiv c_0$
admits a constant Neumann-compatible $C^{2,\delta}(\overline{\Omega})$ approximating sequence with
constant $C_{\mathrm{app}} = 1$. -/
theorem exists_neumannCompatibleApprox_const {n : ℕ} {θ δ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain θ D) (hδ0 : 0 < δ) (hδθ : δ < θ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ c₀
    ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m : ℕ, MemSpatialC2Holder δ D.interiorSet (u₀_seq m)) ∧
      (∀ m : ℕ, ∀ x ∈ D.boundarySet, ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
        0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ spatialC0Norm D.interiorSet u₀) ∧
      (∀ m : ℕ, spatialHolderNorm δ D.interiorSet (u₀_seq m) ≤
        1 * spatialHolderNorm θ D.interiorSet u₀) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ x ∈ closure D.interiorSet, |u₀_seq m x - u₀ x| < ε := by
  intro u₀
  refine ⟨fun _ ↦ u₀,
    fun _ ↦ MemSpatialC2Holder.of_contDiff hδ0 (hδθ.trans hD.theta_lt_one) hD.isBounded
      contDiff_const,
    fun _ x _ ↦ by rw [gradient_const_eq_zero, inner_zero_left],
    fun _ x _ ↦ ⟨hc₀, by
      rw [spatialC0Norm_apply, spatialC0ENorm_const_eq hD.nonempty c₀,
        ENNReal.toReal_ofReal (abs_nonneg c₀), abs_of_nonneg hc₀]⟩,
    fun _ ↦ by
      rw [spatialHolderNorm_const hD.nonempty δ c₀, spatialHolderNorm_const hD.nonempty θ c₀,
        one_mul],
    fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [u₀] using hε⟩⟩

/-- Under standard Lean axioms, compatible approximation witness (non-constant radial quartic
datum): on
`unitBallNeumannDomain n` ($n \ge 2$, $0 < \delta < \theta < 1$), `unitBallNeumannDomain n` is a
smooth $C^{2,\theta}$ Neumann domain and `radialQuarticProfile` admits a Neumann-compatible
$C^{2,\delta}(\overline{B(0, 1)})$ approximating sequence with explicit constant
$C_{\mathrm{app}} = 2$. -/
theorem exists_neumannCompatibleApprox_radialQuartic {n : ℕ} {θ δ : ℝ} (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδθ : δ < θ) (hθ1 : θ < 1) :
    let D := unitBallNeumannDomain n
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := radialQuarticProfile
    IsSmoothNeumannDomain θ D ∧
      ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
        (∀ m : ℕ, MemSpatialC2Holder δ D.interiorSet (u₀_seq m)) ∧
        (∀ m : ℕ, ∀ x ∈ D.boundarySet, ⟪gradient (u₀_seq m) x, D.outwardNormal x⟫_ℝ = 0) ∧
        (∀ m : ℕ, ∀ x ∈ closure D.interiorSet,
          0 ≤ u₀_seq m x ∧ u₀_seq m x ≤ spatialC0Norm D.interiorSet u₀) ∧
        (∀ m : ℕ, spatialHolderNorm δ D.interiorSet (u₀_seq m) ≤
          2 * spatialHolderNorm θ D.interiorSet u₀) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          ∀ x ∈ closure D.interiorSet, |u₀_seq m x - u₀ x| < ε := by
  intro D u₀
  have hθ0 : 0 < θ := hδ0.trans hδθ
  have hmemθ : MemSpatialHolder θ D.interiorSet u₀ :=
    memSpatialHolder_radialQuarticProfile n hθ0 hθ1
  have hc0_lt : spatialC0ENorm D.interiorSet u₀ < ⊤ := by
    have hlt := (memSpatialHolder_iff.mp hmemθ).2.2.2
    rw [spatialHolderENorm_apply] at hlt
    exact le_self_add.trans_lt hlt
  have hsol := isClassicalScreenedNeumannSolution_radialQuarticProfile n 0
  refine ⟨isSmoothNeumannDomain_unitBallNeumannDomain hn hθ0 hθ1, fun _ ↦ u₀,
    fun _ ↦ memSpatialC2Holder_radialQuarticProfile n hδ0 (hδθ.trans hθ1),
    fun _ x hx ↦ (isClassicalScreenedNeumannSolution_iff.mp hsol).2.2 x hx,
    fun _ x hx ↦ ⟨radialQuarticProfile_nonneg x,
      (le_abs_self (u₀ x)).trans (abs_le_spatialC0Norm_of_lt_top hc0_lt hx)⟩,
    fun _ ↦ by
      simpa only [D, unitBallNeumannDomain_interiorSet] using
        spatialHolderNorm_mono_unitBall hδ0 hδθ.le hθ1
          (by simpa only [D, unitBallNeumannDomain_interiorSet] using hmemθ),
    fun ε hε ↦ ⟨0, fun _ _ _ _ ↦ by simpa [u₀] using hε⟩⟩

/-- Sharpness (under standard Lean axioms) of Neumann boundary compatibility for global parabolic
$C^{2+\delta,
1+\delta/2}(\overline{Q_T})$ regularity: on `unitBallNeumannDomain n` ($n \ge 2$, $\delta \in
(0, 1)$, $T > 0$), the smooth initial datum $u_0(x) = x_0$ belongs to
$C^{2,\delta}(\overline{B(0, 1)})$ and has outward normal derivative $1 \neq 0$ at $e_0 \in
S^{n-1}$, and for any coefficients $(b, c)$ and forcing $f$ there is no classical parabolic Neumann
solution $u \in C^{2+\delta, 1+\delta/2}(\overline{B(0, 1)} \times [0, T])$ with
$u(\cdot, 0) = u_0$. -/
theorem not_exists_parabolicC21_of_nonzero_normalDeriv_init {n : ℕ} {δ T : ℝ} (hn : 2 ≤ n)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) :
    let i₀ : Fin n := ⟨0, by omega⟩
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x i₀
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    MemSpatialC2Holder δ (unitBallNeumannDomain n).interiorSet u₀ ∧
      ⟪gradient u₀ e₀, (unitBallNeumannDomain n).outwardNormal e₀⟫_ℝ = 1 ∧
      ∀ (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
        (c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ),
        ¬ ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          MemParabolicC21Holder δ (unitBallNeumannDomain n).interiorSet T u ∧
            IsClassicalParabolicNeumannSolution (unitBallNeumannDomain n) T b c f u₀ u := by
  intro i₀ u₀ e₀
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_bd : e₀ ∈ (unitBallNeumannDomain n).boundarySet := by
    rw [unitBallNeumannDomain_boundarySet, mem_sphere_zero_iff_norm]; exact he₀_norm
  have he₀_cl : e₀ ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    frontier_subset_closure
      (by rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact he₀_norm)
  have hν_e₀ : (unitBallNeumannDomain n).outwardNormal e₀ = e₀ := by
    rw [unitBallNeumannDomain_outwardNormal]; simp [he₀_norm]
  have hu₀_c2 : MemSpatialC2Holder δ (unitBallNeumannDomain n).interiorSet u₀ := by
    rw [unitBallNeumannDomain_interiorSet]
    exact MemSpatialC2Holder.of_contDiff hδ0 hδ1 isBounded_ball
      (EuclideanSpace.proj i₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
  have hnormal_one : ⟪gradient u₀ e₀, (unitBallNeumannDomain n).outwardNormal e₀⟫_ℝ = 1 := by
    rw [gradient_coord_eq_single, hν_e₀, real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  refine ⟨hu₀_c2, hnormal_one, fun b c f ⟨u, hu_reg, hu_sol⟩ ↦ ?_⟩
  obtain ⟨_, _, _, hsp2, _, _, hcont_g, _, _, _⟩ := memParabolicC21Holder_iff.mp hu_reg
  obtain ⟨_, _, _, _, _, hbc, hic⟩ := isClassicalParabolicNeumannSolution_iff.mp hu_sol
  let v : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ u (ofCoords y 0)
  have hv2 : ContDiff ℝ 2 v := hsp2 0 ⟨le_rfl, hT.le⟩
  have hgrad_v_eq : EqOn (gradient v) (fun _ ↦ e₀) (ball 0 1) := by
    intro x hx
    have hev : v =ᶠ[𝓝 x] u₀ := Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨ball 0 1, isOpen_ball.mem_nhds hx, fun y hy ↦
        hic y (by rw [unitBallNeumannDomain_interiorSet]; exact subset_closure hy)⟩
    have hfderiv : fderiv ℝ v x = fderiv ℝ u₀ x := hev.fderiv_eq
    ext j
    rw [gradient_apply_eq_fderiv, hfderiv, ← gradient_apply_eq_fderiv, gradient_coord_eq_single]
  have hgrad_v_cl : EqOn (gradient v) (fun _ ↦ e₀) (closure (ball 0 1)) :=
    hgrad_v_eq.of_subset_closure (contDiff_gradient (k := 1) hv2).continuous.continuousOn
      continuousOn_const subset_closure Subset.rfl
  have hval_zero : parabolicSpatialGrad u (ofCoords e₀ 0) i₀ = 1 := by
    rw [parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords]
    change gradient v e₀ i₀ = 1
    rw [hgrad_v_cl he₀_cl]
    simp [e₀]
  let φ : ℝ → ℝ := fun t ↦ parabolicSpatialGrad u (ofCoords e₀ t) i₀
  have hφ_cont : ContinuousOn φ (Icc 0 T) := by
    have hcg := hcont_g i₀
    rw [unitBallNeumannDomain_interiorSet] at hcg
    exact hcg.comp (continuous_ofCoords.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun t ht ↦ (mem_closure_parabolicCylinder_iff hT).mpr
        ⟨by simpa [space_ofCoords] using he₀_cl, by simpa [time_ofCoords] using ht⟩
  have hφ_zero_Ioo : EqOn φ (fun _ ↦ 0) (Ioo 0 T) := by
    intro t ht
    have hnb := hbc e₀ he₀_bd t ⟨ht.1, ht.2.le⟩
    rw [hν_e₀, EuclideanSpace.inner_single_right] at hnb
    simpa [φ, parabolicSpatialGrad_apply, space_ofCoords, time_ofCoords] using hnb
  have hφ_zero_Icc : EqOn φ (fun _ ↦ 0) (Icc 0 T) := by
    have hcl := hφ_zero_Ioo.of_subset_closure (by rw [closure_Ioo hT.ne]; exact hφ_cont)
      continuousOn_const subset_closure Subset.rfl
    rwa [closure_Ioo hT.ne] at hcl
  have hzero : φ 0 = 0 := hφ_zero_Icc ⟨le_rfl, hT.le⟩
  dsimp only [φ] at hzero
  linarith

/-- Sharpness (under standard Lean axioms) of nonnegativity in Neumann-compatible approximation: if
$u_0(x_0) < 0$ at
some $x_0 \in \overline{\Omega}$, no sequence of nonnegative functions on $\overline{\Omega}$ can
converge uniformly to $u_0$ on $\overline{\Omega}$. -/
theorem not_exists_nonneg_approx_of_neg_init {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u₀ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ closure Ω) (hneg : u₀ x₀ < 0) :
    ¬ ∃ u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ,
      (∀ m : ℕ, ∀ x ∈ closure Ω, 0 ≤ u₀_seq m x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
        ∀ x ∈ closure Ω, |u₀_seq m x - u₀ x| < ε := by
  rintro ⟨u₀_seq, hnn, hconv⟩
  obtain ⟨N, hN⟩ := hconv (-u₀ x₀) (neg_pos.mpr hneg)
  have hlt := hN N le_rfl x₀ hx₀
  have hpos : 0 ≤ u₀_seq N x₀ - u₀ x₀ := by linarith [hnn N x₀ hx₀]
  rw [abs_of_nonneg hpos] at hlt
  linarith [hnn N x₀ hx₀]

/-- Sharpness (under standard Lean axioms) of the exponent ordering $\delta < \theta$ in
Neumann-compatible Hölder
approximation: on $B(0, 1) \subset \mathbb{R}^n$ ($n \ge 1$) with $0 < \theta < \delta < 1$, the
nonnegative function $u_0(x) = \|x\|^\theta$ belongs to $C^\theta(\overline{B(0, 1)})$, yet no
sequence $u_{0m} \in C^\delta(\overline{B(0, 1)})$ with uniformly bounded
$\|u_{0m}\|_{C^\delta(\overline{B(0, 1)})} \le M$ can converge uniformly to $u_0$ on
$\overline{B(0, 1)}$. -/
theorem not_exists_holder_approx_of_lt_exponent {n : ℕ} {θ δ : ℝ} (hn : 1 ≤ n)
    (hθ0 : 0 < θ) (hθδ : θ < δ) (hδ1 : δ < 1) :
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ θ
    (∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u₀ x) ∧
      MemSpatialHolder θ (ball 0 1) u₀ ∧
      ¬ ∃ (M : ℝ) (u₀_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
        (∀ m : ℕ, MemSpatialHolder δ (ball 0 1) (u₀_seq m)) ∧
        (∀ m : ℕ, spatialHolderNorm δ (ball 0 1) (u₀_seq m) ≤ M) ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
          ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
            |u₀_seq m x - u₀ x| < ε := by
  intro u₀
  have hθ1 : θ < 1 := hθδ.trans hδ1
  have hu₀_nn : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ u₀ x := fun x ↦
    Real.rpow_nonneg (norm_nonneg x) θ
  have hu₀_mem : MemSpatialHolder θ (ball 0 1) u₀ := by
    rw [memSpatialHolder_iff]
    refine ⟨hθ0, hθ1, (continuous_norm.rpow_const fun _ ↦ Or.inr hθ0.le).continuousOn, ?_⟩
    rw [spatialHolderENorm_apply]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · rw [spatialC0ENorm_apply]
      refine lt_of_le_of_lt (iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
        (ENNReal.ofReal_lt_top (r := 1))
      have hx_le : ‖x‖ ≤ 1 := by
        simpa [mem_closedBall_zero_iff] using closure_ball_subset_closedBall hx
      rw [abs_of_nonneg (hu₀_nn x)]
      exact Real.rpow_le_one (norm_nonneg x) hx_le hθ0.le
    · refine lt_of_le_of_lt (iSup₂_le fun x _ ↦ iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_)
        (ENNReal.ofReal_lt_top (r := 1))
      have hpos : 0 < ‖x - y‖ ^ θ :=
        Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr (Ne.symm hy.2)) θ
      rw [div_le_iff₀ hpos, one_mul]
      have h1 : ‖x‖ ^ θ ≤ ‖y‖ ^ θ + ‖x - y‖ ^ θ :=
        (Real.rpow_le_rpow (norm_nonneg x) (norm_le_insert' x y) hθ0.le).trans
          (rpow_add_le_add_rpow_of_le_one (norm_nonneg y) (norm_nonneg (x - y)) hθ0 hθ1.le)
      have h2 : ‖y‖ ^ θ ≤ ‖x‖ ^ θ + ‖x - y‖ ^ θ := by
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          simpa [norm_sub_rev] using norm_le_insert' y x
        exact (Real.rpow_le_rpow (norm_nonneg y) htri hθ0.le).trans
          (rpow_add_le_add_rpow_of_le_one (norm_nonneg x) (norm_nonneg (x - y)) hθ0 hθ1.le)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  refine ⟨hu₀_nn, hu₀_mem, ?_⟩
  rintro ⟨M, u₀_seq, hmem, hbd, hconv⟩
  have hM_nn : 0 ≤ M := by
    have h0 : 0 ≤ spatialHolderNorm δ (ball 0 1) (u₀_seq 0) := by
      rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
    exact h0.trans (hbd 0)
  have hlim_hold : ∀ x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      ∀ y ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
        |u₀ x - u₀ y| ≤ M * ‖x - y‖ ^ δ := by
    intro x hx y hy
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hconv (ε / 2) (half_pos hε)
    have hxN := hN N le_rfl x hx
    have hyN := hN N le_rfl y hy
    have hdiff := abs_sub_le_spatialHolderNorm (hmem N) hx hy
    have hbdN : spatialHolderNorm δ (ball 0 1) (u₀_seq N) * ‖x - y‖ ^ δ ≤ M * ‖x - y‖ ^ δ :=
      mul_le_mul_of_nonneg_right (hbd N) (Real.rpow_nonneg (norm_nonneg _) δ)
    have htri : |u₀ x - u₀ y| ≤
        |u₀_seq N x - u₀ x| + |u₀_seq N x - u₀_seq N y| + |u₀_seq N y - u₀ y| := by
      calc |u₀ x - u₀ y|
        _ ≤ |u₀ x - u₀_seq N x| + |u₀_seq N x - u₀ y| := abs_sub_le _ _ _
        _ ≤ |u₀ x - u₀_seq N x| + (|u₀_seq N x - u₀_seq N y| + |u₀_seq N y - u₀ y|) :=
            add_le_add le_rfl (abs_sub_le _ _ _)
        _ = |u₀_seq N x - u₀ x| + |u₀_seq N x - u₀_seq N y| + |u₀_seq N y - u₀ y| := by
            rw [abs_sub_comm (u₀ x) (u₀_seq N x)]; ring
    linarith
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hδθ_pos : 0 < δ - θ := sub_pos.mpr hθδ
  set r : ℝ := min (1 / 2) (((M + 2)⁻¹) ^ (1 / (δ - θ)))
  have hr_pos : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.mpr (by linarith)) _)
  have hr_lt : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_mem : r • e₀ ∈ closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    subset_closure (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
      exact hr_lt)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ closure (ball 0 1) :=
    subset_closure (mem_ball_self zero_lt_one)
  have hbound := hlim_hold (r • e₀) hr_mem 0 h0_mem
  have hnorm_re : ‖r • e₀‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, he₀_norm, mul_one]
  simp only [u₀, sub_zero, norm_zero, Real.zero_rpow hθ0.ne', hnorm_re,
    abs_of_nonneg (Real.rpow_nonneg hr_pos.le θ)] at hbound
  have hr_split : r ^ δ = r ^ θ * r ^ (δ - θ) := by
    rw [← Real.rpow_add hr_pos, add_sub_cancel]
  rw [hr_split, ← mul_assoc, mul_comm M, mul_assoc] at hbound
  have h1_le : 1 ≤ M * r ^ (δ - θ) := by
    have hpos_θ : 0 < r ^ θ := Real.rpow_pos_of_pos hr_pos θ
    have hmul : r ^ θ * 1 ≤ r ^ θ * (M * r ^ (δ - θ)) := by linarith
    exact le_of_mul_le_mul_left hmul hpos_θ
  have hr_pow_le : r ^ (δ - θ) ≤ (M + 2)⁻¹ := by
    calc r ^ (δ - θ)
      _ ≤ (((M + 2)⁻¹) ^ (1 / (δ - θ))) ^ (δ - θ) :=
          Real.rpow_le_rpow hr_pos.le (min_le_right _ _) hδθ_pos.le
      _ = (M + 2)⁻¹ := by
          rw [← Real.rpow_mul (inv_nonneg.mpr (by linarith)), one_div_mul_cancel hδθ_pos.ne',
            Real.rpow_one]
  have hlt1 : M * r ^ (δ - θ) < 1 := by
    calc M * r ^ (δ - θ)
      _ ≤ M * (M + 2)⁻¹ := mul_le_mul_of_nonneg_left hr_pow_le hM_nn
      _ = M / (M + 2) := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Standalone (under standard Lean axioms) positive witness for `MemParabolicHolder`:
`radialParabolicProfile`
belongs to $C^{\delta, \delta/2}(\overline{B(0, 1)} \times [0, T])$ for all $\delta \in (0, 1)$
and $T > 0$. -/
theorem memParabolicHolder_radialParabolicProfile (n : ℕ) {δ T : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T) :
    MemParabolicHolder δ (unitBallNeumannDomain n).interiorSet T radialParabolicProfile :=
  (memParabolicC21Holder_radialParabolicProfile n hδ0 hδ1 hT).memParabolicHolder

/-- Standalone (under standard Lean axioms) negative (non-tautology) witness for
`MemParabolicHolder`: the unbounded
spatial coordinate projection does not belong to $C^{\delta, \delta/2}(\mathbb{R}^n \times [0, 1])$
for any $n \ge 1$ and $\delta \in \mathbb{R}$. -/
theorem not_memParabolicHolder_univ_coord {n : ℕ} (hn : 1 ≤ n) (δ : ℝ) :
    ¬ MemParabolicHolder δ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
        (fun p ↦ p.space ⟨0, hn⟩) := by
  intro hmem
  set R : ℝ := parabolicHolderNorm δ (univ : Set (EuclideanSpace ℝ (Fin n))) 1
    (fun p ↦ p.space ⟨0, hn⟩) + 1
  have hp : ofCoords (R • EuclideanSpace.single ⟨0, hn⟩ 1) 0 ∈
      closure (parabolicCylinder (univ : Set (EuclideanSpace ℝ (Fin n))) 1) := by
    rw [mem_closure_parabolicCylinder_iff zero_lt_one, space_ofCoords, time_ofCoords]
    exact ⟨subset_closure (mem_univ _), ⟨le_rfl, zero_le_one⟩⟩
  have hle := abs_le_parabolicHolderNorm hmem hp
  simp only [space_ofCoords, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply, ↓reduceIte, mul_one] at hle
  have hR_pos : 0 < R := by
    dsimp only [R]; rw [parabolicHolderNorm_apply]; positivity
  rw [abs_of_pos hR_pos] at hle
  dsimp only [R] at hle
  linarith

/-- Sharpness (under standard Lean axioms) of initial continuity `ContinuousOn u₀ (closure
D.interiorSet)` in
`parabolic_neumann_interior_smoothing`: on `unitBallNeumannDomain n` ($n \ge 1$, $T > 0$), the
discontinuous indicator datum $u_0 = \mathbf{1}_{\{0\}}$ fails to be continuous on
$\overline{B(0, 1)}$ and admits no classical parabolic Neumann solution for any coefficients
$(b, c)$ and forcing $f$. -/
theorem not_exists_classicalParabolicNeumann_of_discontinuous_init {n : ℕ} {T : ℝ} (hn : 1 ≤ n)
    (hT : 0 < T) :
    let u₀ : EuclideanSpace ℝ (Fin n) → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
    ¬ ContinuousOn u₀ (closure (unitBallNeumannDomain n).interiorSet) ∧
      ∀ (b : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → EuclideanSpace ℝ (Fin n))
        (c f : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ),
        ¬ ∃ u : ParabolicSpaceTime (EuclideanSpace ℝ (Fin n)) → ℝ,
          IsClassicalParabolicNeumannSolution (unitBallNeumannDomain n) T b c f u₀ u := by
  intro u₀
  have hnot_cont : ¬ ContinuousOn u₀ (closure (unitBallNeumannDomain n).interiorSet) := by
    intro hcont
    rw [unitBallNeumannDomain_interiorSet] at hcont
    let i₀ : Fin n := ⟨0, hn⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ 1
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      subset_closure (mem_ball_self zero_lt_one)
    have hcont_at : ContinuousWithinAt u₀ (closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) 0 :=
      hcont 0 h0_mem
    have hnhds : closure (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ∈
        𝓝 (0 : EuclideanSpace ℝ (Fin n)) :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) subset_closure
    have hca : ContinuousAt u₀ 0 := hcont_at.continuousAt hnhds
    have hseq : Filter.Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1)) • e₀)
        Filter.atTop (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const e₀
    have hval : Filter.Tendsto (fun k : ℕ ↦ u₀ ((1 / ((k : ℝ) + 1)) • e₀))
        Filter.atTop (𝓝 (u₀ 0)) := hca.tendsto.comp hseq
    have hzero_seq : (fun k : ℕ ↦ u₀ ((1 / ((k : ℝ) + 1)) • e₀)) = fun _ ↦ 0 := by
      funext k
      apply Set.indicator_of_notMem
      intro heq
      have hcoord : ((1 / ((k : ℝ) + 1)) • e₀) i₀ = 0 := by
        rw [Set.mem_singleton_iff.mp heq]; rfl
      simp only [e₀, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
        ↓reduceIte, mul_one] at hcoord
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hlim0 : Filter.Tendsto (fun k : ℕ ↦ u₀ ((1 / ((k : ℝ) + 1)) • e₀))
        Filter.atTop (𝓝 (0 : ℝ)) := by
      rw [hzero_seq]
      exact tendsto_const_nhds
    have heq := tendsto_nhds_unique hval hlim0
    simp [u₀] at heq
  refine ⟨hnot_cont, fun b c f ⟨u, hu⟩ ↦ hnot_cont ?_⟩
  obtain ⟨_, hcont, _, _, _, _, hic⟩ := isClassicalParabolicNeumannSolution_iff.mp hu
  have htrace : ContinuousOn (fun x ↦ u (ofCoords x 0))
      (closure (unitBallNeumannDomain n).interiorSet) :=
    hcont.comp (continuous_ofCoords.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun x hx ↦ (mem_closure_parabolicCylinder_iff hT).mpr
        (by rw [space_ofCoords, time_ofCoords]; exact ⟨hx, ⟨le_rfl, hT.le⟩⟩))
  exact htrace.congr fun x hx ↦ (hic x hx).symm

end BaseCaseWitnessesAndSharpness

end TauCeti.PDE
