module

public import PaperLib.Analysis.EllipticPDE.Schauder
public import PaperLib.Analysis.Holder.Equiv

import PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.DampedHeat
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# Global Coercive Elliptic Schauder Isomorphism and Sharpness

Building on the global surjectivity of the screened Poisson operator in
`PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.DampedHeat`, the coercive global
elliptic Schauder estimates in `PaperLib.Analysis.EllipticPDE.Schauder`, and the Banach method of
continuity, this module establishes global coercive variable-coefficient elliptic Schauder
invertibility and sharpness on `ℝ^{n+1}` (`n : ℕ`, `0 < α < 1`):

1. **Global coercive variable-coefficient elliptic Schauder isomorphism**: convex homotopy from
   `Δ - γ₀` to any uniformly elliptic operator `L_{a,b,c}` with `c(x) ≤ -γ₀ < 0`, combined with
   the uniform coercive `C2HolderSpace` Schauder estimate and Banach method of continuity, yields
   the continuous linear equivalence `c2HolderEllipticOperatorCLE` (and its `CkHolderSpace 2`
   counterpart `ck2HolderEllipticOperatorCLE`), uniform coercive inverse norm bounds, locally
   Lipschitz dependence `‖L⁻¹ - (L')⁻¹‖ ≤ C_coer² (...)` via the resolvent identity, openness of
   the coercive uniformly elliptic cone, and continuity of `(a, b, c) ↦ L_{a,b,c}⁻¹`.
2. **Sharpness at `γ₀ = 0` versus explicit coercive inverse evaluation**: at `γ₀ = 0`, the pure
   Laplacian `Δ` on `C2HolderSpace` fails both injectivity (`Δ(1) = 0`) and surjectivity
   (`1 ∉ range Δ`, proved via boundedness and quadratic penalization `v(x) - ‖x‖² / (4(n + 1))`),
   whereas for every `γ₀ > 0`, `(Δ - γ₀)⁻¹(1) = -γ₀⁻¹` and `‖(Δ - γ₀)⁻¹‖ ≥ γ₀⁻¹`.

## Main declarations

* `TauCeti.PDE.surjective_c2HolderEllipticOperatorL`,
  `TauCeti.PDE.bijective_c2HolderEllipticOperatorL`,
  `TauCeti.PDE.isInvertible_c2HolderEllipticOperatorL`,
  `TauCeti.PDE.c2HolderEllipticOperatorCLE`,
  `TauCeti.PDE.ck2HolderEllipticOperatorCLE`,
  `TauCeti.PDE.existsUnique_c2HolderEllipticOperatorL`: global coercive variable-coefficient
  elliptic Banach space isomorphisms and unique solvability.
* `TauCeti.PDE.exists_norm_c2HolderEllipticOperatorCLE_symm_le`,
  `TauCeti.PDE.exists_norm_c2HolderEllipticOperatorCLE_symm_sub_le`,
  `TauCeti.PDE.continuousOn_inverse_c2HolderEllipticOperatorL`: uniform coercive inverse norm
  bound, Lipschitz resolvent stability, and operator-norm continuity of the inverse.
* `TauCeti.PDE.not_injective_c2HolderEllipticOperatorL_laplacian`,
  `TauCeti.PDE.const_one_notMem_range_c2HolderEllipticOperatorL_laplacian`,
  `TauCeti.PDE.not_surjective_c2HolderEllipticOperatorL_laplacian`,
  `TauCeti.PDE.c2HolderEllipticOperatorCLE_screenedPoisson_symm_const_one`,
  `TauCeti.PDE.inv_le_norm_c2HolderEllipticOperatorCLE_screenedPoisson_symm`: breakdown of
  injectivity and surjectivity at `γ₀ = 0` and explicit coercive inverse evaluation for `γ₀ > 0`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Matrix Metric Set
open scoped NNReal

/-! ### Global Coercive Variable-Coefficient Elliptic Schauder Isomorphism -/

section CoerciveIsomorphism

variable {n : ℕ} {α : ℝ≥0}

/-- Global surjectivity of the coercive variable-coefficient elliptic operator
`c2HolderEllipticOperatorL` on `C2HolderSpace α (ℝ^{n+1}) ℝ` (`0 < α < 1`), proved via convex
homotopy from the screened Poisson operator `Δ - γ₀` and the Banach method of continuity. -/
theorem surjective_c2HolderEllipticOperatorL
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    Function.Surjective (c2HolderEllipticOperatorL hα1.le a b c) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set a₀ : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
  set b₀ : Fin (n + 1) → HolderSpace α E ℝ := 0
  set c₀ : HolderSpace α E ℝ := HolderSpace.const (-γ₀)
  set L₀ := c2HolderEllipticOperatorL hα1.le a₀ b₀ c₀
  set L₁ := c2HolderEllipticOperatorL hα1.le a b c
  set M₀ : ℝ := max (∑ i, ∑ j, ‖a i j‖) (max (∑ i, ‖b i‖) ‖c‖)
  set M_coeff : ℝ := max 1 (max γ₀ M₀)
  have hM_nonneg : 0 ≤ M_coeff := zero_le_one.trans (le_max_left _ _)
  set lam_min : ℝ := min 1 lam
  set Lam_max : ℝ := max 1 Lam
  have hlam_pos : 0 < lam_min := lt_min zero_lt_one hEll.pos
  obtain ⟨C_coer, hC_pos, hC⟩ :=
    exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL (n := n) hα hα1 lam_min Lam_max
      hM_nonneg hγ₀
  refine (ContinuousLinearMap.surjective_iff_of_forall_norm_le_lineMap (L₀ := L₀) (L₁ := L₁)
    (C := C_coer) ?_).mp (surjective_c2HolderEllipticOperatorL_screenedPoisson hα hα1 hγ₀)
  intro s hs u
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  set as := (1 - s) • a₀ + s • a
  set bs := (1 - s) • b₀ + s • b
  set cs := (1 - s) • c₀ + s • c
  have hline : AffineMap.lineMap L₀ L₁ s = c2HolderEllipticOperatorL hα1.le as bs cs := by
    have hsm₀ : (1 - s) • L₀ =
        c2HolderEllipticOperatorL hα1.le ((1 - s) • a₀) ((1 - s) • b₀) ((1 - s) • c₀) :=
      (c2HolderEllipticOperatorL_smul hα1.le (1 - s) a₀ b₀ c₀).symm
    have hsm₁ : s • L₁ = c2HolderEllipticOperatorL hα1.le (s • a) (s • b) (s • c) :=
      (c2HolderEllipticOperatorL_smul hα1.le s a b c).symm
    have hadd := (c2HolderEllipticOperatorL_add hα1.le
      ((1 - s) • a₀) (s • a) ((1 - s) • b₀) (s • b) ((1 - s) • c₀) (s • c)).symm
    rw [AffineMap.lineMap_apply_module, hsm₀, hsm₁, hadd]
  rw [hline]
  have hEll₀ : UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ a₀ i j x)
      lam_min Lam_max := by
    refine (uniformlyEllipticOn_const_one univ hlam_pos (min_le_left _ _)
      (le_max_left _ _)).congr fun x _ ↦ ?_
    ext i j; simp [a₀]
  have hEll₁ : UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ a i j x)
      lam_min Lam_max :=
    hEll.mono_constants hlam_pos (min_le_right _ _) (le_max_right _ _)
  have hEll_s : UniformlyEllipticOn univ (fun x : E ↦ Matrix.of fun i j ↦ as i j x)
      lam_min Lam_max := by
    refine (hEll₁.smul_add_one_sub_smul hEll₀ (χ := fun _ ↦ s) (fun _ ↦ hs)
      (fun x hx ↦ False.elim (hx (mem_univ x)))).congr fun x _ ↦ ?_
    ext i j
    simp only [as, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Pi.add_apply,
      Pi.smul_apply, HolderSpace.add_apply, HolderSpace.smul_apply, smul_eq_mul]
    ring
  have ha_le : ∀ i j, ‖as i j‖ ≤ M_coeff := fun i j ↦ by
    have h0 : ‖a₀ i j‖ ≤ 1 := by
      rw [HolderSpace.norm_const, Matrix.one_apply]
      split_ifs <;> norm_num
    have h1 : ‖a i j‖ ≤ M₀ := by
      have hj : ‖a i j‖ ≤ ∑ j', ‖a i j'‖ :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have hi : ∑ j', ‖a i j'‖ ≤ ∑ i', ∑ j', ‖a i' j'‖ :=
        Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
          (Finset.mem_univ i)
      exact (hj.trans hi).trans (le_max_left _ _)
    calc ‖as i j‖ ≤ ‖(1 - s) • a₀ i j‖ + ‖s • a i j‖ := norm_add_le _ _
      _ = (1 - s) * ‖a₀ i j‖ + s * ‖a i j‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * M_coeff + s * M_coeff := by
          gcongr
          · exact h0.trans (le_max_left _ _)
          · exact h1.trans ((le_max_right _ _).trans (le_max_right _ _))
      _ = M_coeff := by ring
  have hb_le : ∀ i, ‖bs i‖ ≤ M_coeff := fun i ↦ by
    have h1 : ‖b i‖ ≤ M₀ :=
      (Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ i)).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    have hbs : bs i = s • b i := by simp [bs, b₀]
    rw [hbs, norm_smul, Real.norm_of_nonneg hs0]
    calc s * ‖b i‖ ≤ 1 * M_coeff :=
          mul_le_mul hs.2 (h1.trans ((le_max_right _ _).trans (le_max_right _ _)))
            (norm_nonneg _) zero_le_one
      _ = M_coeff := one_mul _
  have hc_le : ‖cs‖ ≤ M_coeff := by
    have h0 : ‖c₀‖ ≤ M_coeff := by
      rw [HolderSpace.norm_const, norm_neg, Real.norm_of_nonneg hγ₀.le]
      exact (le_max_left _ _).trans (le_max_right _ _)
    have h1 : ‖c‖ ≤ M_coeff :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    calc ‖cs‖ ≤ ‖(1 - s) • c₀‖ + ‖s • c‖ := norm_add_le _ _
      _ = (1 - s) * ‖c₀‖ + s * ‖c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hs1, Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * M_coeff + s * M_coeff := by gcongr
      _ = M_coeff := by ring
  have hc_s_neg : ∀ x, cs x ≤ -γ₀ := fun x ↦ by
    simp only [cs, c₀, HolderSpace.add_apply, HolderSpace.smul_apply, HolderSpace.const_apply,
      smul_eq_mul]
    nlinarith [hc_neg x]
  exact hC as bs cs hEll_s ha_le hb_le hc_le hc_s_neg u

/-- Global bijectivity of `c2HolderEllipticOperatorL` on `C2HolderSpace α (ℝ^{n+1}) ℝ` under
uniform ellipticity and strict coercivity `c(x) ≤ -γ₀ < 0`. -/
theorem bijective_c2HolderEllipticOperatorL
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    Function.Bijective (c2HolderEllipticOperatorL hα1.le a b c) :=
  ⟨(injective_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg).1,
    surjective_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg⟩

/-- Under uniform ellipticity and `c(x) ≤ -γ₀ < 0`, `c2HolderEllipticOperatorL` is invertible as a
continuous linear map (`ContinuousLinearMap.IsInvertible`). -/
theorem isInvertible_c2HolderEllipticOperatorL
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    (c2HolderEllipticOperatorL hα1.le a b c).IsInvertible := by
  obtain ⟨_, C_coer, _, hlip⟩ := injective_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg
  exact ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le
    (surjective_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg)
    fun u ↦ by simpa using hlip u 0

/-- Global coercive variable-coefficient elliptic Schauder isomorphism on `C2HolderSpace`:
bundles `c2HolderEllipticOperatorL` as a Banach space isomorphism
`C2HolderSpace α (ℝ^{n+1}) ℝ ≃L[ℝ] HolderSpace α (ℝ^{n+1}) ℝ` when `0 < α < 1`, `a` is uniformly
elliptic, and `c(x) ≤ -γ₀ < 0`. -/
def c2HolderEllipticOperatorCLE
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ ≃L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (c2HolderEllipticOperatorL hα1.le a b c)
    (c2HolderEllipticOperatorL hα1.le a b c).inverse
    (fun u ↦ (isInvertible_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg).inverse_apply_self u)
    (fun f ↦ (isInvertible_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg).self_apply_inverse f)

/-- The underlying continuous linear map of `c2HolderEllipticOperatorCLE` is
`c2HolderEllipticOperatorL`. -/
theorem c2HolderEllipticOperatorCLE_def
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).toContinuousLinearMap =
      c2HolderEllipticOperatorL hα1.le a b c := by
  rfl

/-- Applying `c2HolderEllipticOperatorCLE` evaluates `c2HolderEllipticOperatorL`. -/
@[simp, grind =]
theorem c2HolderEllipticOperatorCLE_apply
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg u =
      c2HolderEllipticOperatorL hα1.le a b c u := by
  rfl

/-- Applying `(c2HolderEllipticOperatorCLE ...).symm` evaluates
`(c2HolderEllipticOperatorL ...).inverse`. -/
@[simp, grind =]
theorem c2HolderEllipticOperatorCLE_symm_apply
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm f =
      (c2HolderEllipticOperatorL hα1.le a b c).inverse f := by
  rfl

/-- The underlying continuous linear map of `(c2HolderEllipticOperatorCLE ...).symm` is
`(c2HolderEllipticOperatorL ...).inverse`. -/
@[simp]
theorem c2HolderEllipticOperatorCLE_symm_toContinuousLinearMap
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm.toContinuousLinearMap =
      (c2HolderEllipticOperatorL hα1.le a b c).inverse := by
  rfl

/-- Inverse characterization for `c2HolderEllipticOperatorCLE`: `(L_{a,b,c})⁻¹ f = u` holds if and
only if `L_{a,b,c} u = f`. -/
theorem c2HolderEllipticOperatorCLE_symm_eq_iff
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (u : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm f = u ↔
      c2HolderEllipticOperatorL hα1.le a b c u = f := by
  rw [(c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm_apply_eq,
    c2HolderEllipticOperatorCLE_apply, eq_comm]

/-- Unique solvability of the global coercive elliptic equation `L_{a,b,c} u = f` in
`C2HolderSpace α (ℝ^{n+1}) ℝ` for every `f ∈ HolderSpace α (ℝ^{n+1}) ℝ`. -/
theorem existsUnique_c2HolderEllipticOperatorL
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ∃! u : C2HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ,
      c2HolderEllipticOperatorL hα1.le a b c u = f :=
  (bijective_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg).existsUnique f

/-- Global coercive variable-coefficient elliptic Schauder isomorphism on the `ℓ¹`-sum jet space
`CkHolderSpace 2 α (ℝ^{n+1}) ℝ`, obtained by composing `CkHolderSpace.equivC2HolderSpaceCLE` with
`c2HolderEllipticOperatorCLE`. -/
def ck2HolderEllipticOperatorCLE
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ ≃L[ℝ]
      HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ :=
  CkHolderSpace.equivC2HolderSpaceCLE.trans
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg)

/-- Definitional unfolding of `ck2HolderEllipticOperatorCLE` as
`CkHolderSpace.equivC2HolderSpaceCLE.trans c2HolderEllipticOperatorCLE`. -/
theorem ck2HolderEllipticOperatorCLE_def
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀) :
    ck2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg =
      CkHolderSpace.equivC2HolderSpaceCLE.trans
        (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg) := by
  rfl

/-- Applying `ck2HolderEllipticOperatorCLE` evaluates `c2HolderEllipticOperatorL` after converting
to `C2HolderSpace`. -/
@[simp, grind =]
theorem ck2HolderEllipticOperatorCLE_apply
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (g : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    ck2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg g =
      c2HolderEllipticOperatorL hα1.le a b c (CkHolderSpace.equivC2HolderSpaceCLE g) := by
  rfl

/-- Applying `(ck2HolderEllipticOperatorCLE ...).symm` converts the `C2HolderSpace` inverse back to
`CkHolderSpace 2`. -/
@[simp, grind =]
theorem ck2HolderEllipticOperatorCLE_symm_apply
    (hα : 0 < α) (hα1 : α < 1) {lam Lam γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (a : Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
    (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
    (hc_neg : ∀ x, c x ≤ -γ₀)
    (f : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) :
    (ck2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm f =
      CkHolderSpace.equivC2HolderSpaceCLE.symm
        ((c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm f) := by
  rfl

/-- Uniform coercive inverse operator-norm bound: across all admissible coefficient tuples
`(a, b, c)` bounded in `HolderSpace` norm by `M_coeff ≥ 0` with ellipticity `(lam, Lam)` and
coercivity `c(x) ≤ -γ₀ < 0`, the inverse `(c2HolderEllipticOperatorCLE ...)⁻¹` has operator norm at
most `C_coer` (and `(ck2HolderEllipticOperatorCLE ...)⁻¹` at most `3 * C_coer`). -/
theorem exists_norm_c2HolderEllipticOperatorCLE_symm_le
    (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {M_coeff γ₀ : ℝ}
    (hM : 0 ≤ M_coeff) (hγ₀ : 0 < γ₀) :
    ∃ C_coer : ℝ, 0 < C_coer ∧
      ∀ (a : Fin (n + 1) → Fin (n + 1) →
          HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (b : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (c : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam),
        (∀ i j, ‖a i j‖ ≤ M_coeff) →
        (∀ i, ‖b i‖ ≤ M_coeff) →
        ‖c‖ ≤ M_coeff →
        ∀ (hc_neg : ∀ x, c x ≤ -γ₀),
          ‖(c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm.toContinuousLinearMap‖ ≤
            C_coer ∧
          ‖(ck2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm.toContinuousLinearMap‖ ≤
            3 * C_coer := by
  obtain ⟨C_coer, hC_pos, hC⟩ :=
    exists_norm_c2HolderSpace_le_c2HolderEllipticOperatorL (n := n) hα hα1 lam Lam hM hγ₀
  refine ⟨C_coer, hC_pos, fun a b c hEll ha hb hc hc_neg ↦ ?_⟩
  set e := c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg
  have hsymm : ‖e.symm.toContinuousLinearMap‖ ≤ C_coer :=
    ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun f ↦ by
      have h1 := hC a b c hEll ha hb hc hc_neg (e.symm f)
      have heq : c2HolderEllipticOperatorL hα1.le a b c (e.symm f) = f := by
        simpa only [e, c2HolderEllipticOperatorCLE_apply] using e.apply_symm_apply f
      simpa only [ContinuousLinearEquiv.coe_coe, heq] using h1
  refine ⟨hsymm, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
  rw [ContinuousLinearEquiv.coe_coe, ck2HolderEllipticOperatorCLE_symm_apply]
  calc ‖CkHolderSpace.equivC2HolderSpaceCLE.symm (e.symm f)‖
      ≤ 3 * ‖e.symm f‖ := CkHolderSpace.norm_equivC2HolderSpaceCLE_symm_le _
    _ ≤ 3 * (C_coer * ‖f‖) :=
        mul_le_mul_of_nonneg_left (e.symm.toContinuousLinearMap.le_of_opNorm_le hsymm f)
          (by norm_num)
    _ = 3 * C_coer * ‖f‖ := by ring

/-- Locally Lipschitz dependence of the coercive elliptic inverse in operator norm: for any two
admissible coercive elliptic coefficient tuples `(a, b, c)` and `(a', b', c')` bounded in
`HolderSpace` norm by `M_coeff ≥ 0`, the resolvent identity bounds `‖L_{a,b,c}⁻¹ - L_{a',b',c'}⁻¹‖`
by `C_coer ^ 2 * (∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖)`. -/
theorem exists_norm_c2HolderEllipticOperatorCLE_symm_sub_le
    (hα : 0 < α) (hα1 : α < 1) (lam Lam : ℝ) {M_coeff γ₀ : ℝ}
    (hM : 0 ≤ M_coeff) (hγ₀ : 0 < γ₀) :
    ∃ C_coer : ℝ, 0 < C_coer ∧
      ∀ (a a' : Fin (n + 1) → Fin (n + 1) →
          HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (b b' : Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (c c' : HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ)
        (hEll : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a i j x) lam Lam)
        (hEll' : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a' i j x) lam Lam),
        (∀ i j, ‖a i j‖ ≤ M_coeff) → (∀ i, ‖b i‖ ≤ M_coeff) → ‖c‖ ≤ M_coeff →
        (∀ i j, ‖a' i j‖ ≤ M_coeff) → (∀ i, ‖b' i‖ ≤ M_coeff) → ‖c'‖ ≤ M_coeff →
        ∀ (hc_neg : ∀ x, c x ≤ -γ₀) (hc'_neg : ∀ x, c' x ≤ -γ₀),
          ‖(c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg).symm.toContinuousLinearMap -
            (c2HolderEllipticOperatorCLE hα hα1 hγ₀ a' b' c' hEll'
              hc'_neg).symm.toContinuousLinearMap‖ ≤
            C_coer ^ 2 * (∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖) := by
  obtain ⟨C_coer, hC_pos, hC⟩ :=
    exists_norm_c2HolderEllipticOperatorCLE_symm_le (n := n) hα hα1 lam Lam hM hγ₀
  refine ⟨C_coer, hC_pos,
    fun a a' b b' c c' hEll hEll' ha hb hc ha' hb' hc' hc_neg hc'_neg ↦ ?_⟩
  set e := c2HolderEllipticOperatorCLE hα hα1 hγ₀ a b c hEll hc_neg
  set e' := c2HolderEllipticOperatorCLE hα hα1 hγ₀ a' b' c' hEll' hc'_neg
  have he_le : ‖e.symm.toContinuousLinearMap‖ ≤ C_coer := (hC a b c hEll ha hb hc hc_neg).1
  have he'_le : ‖e'.symm.toContinuousLinearMap‖ ≤ C_coer :=
    (hC a' b' c' hEll' ha' hb' hc' hc'_neg).1
  have hid : e.symm.toContinuousLinearMap - e'.symm.toContinuousLinearMap =
      e.symm.toContinuousLinearMap.comp
        ((e'.toContinuousLinearMap - e.toContinuousLinearMap).comp
          e'.symm.toContinuousLinearMap) := by
    ext f
    simp
  rw [hid]
  have hdiff : ‖e'.toContinuousLinearMap - e.toContinuousLinearMap‖ ≤
      ∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖ := by
    rw [c2HolderEllipticOperatorCLE_def, c2HolderEllipticOperatorCLE_def, norm_sub_rev]
    exact norm_c2HolderEllipticOperatorL_sub_le hα1.le a a' b b' c c'
  calc ‖e.symm.toContinuousLinearMap.comp
          ((e'.toContinuousLinearMap - e.toContinuousLinearMap).comp
            e'.symm.toContinuousLinearMap)‖
      ≤ ‖e.symm.toContinuousLinearMap‖ *
          ‖(e'.toContinuousLinearMap - e.toContinuousLinearMap).comp
            e'.symm.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ *
          (‖e'.toContinuousLinearMap - e.toContinuousLinearMap‖ *
            ‖e'.symm.toContinuousLinearMap‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ C_coer * ((∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖) *
          C_coer) := by
        gcongr
    _ = C_coer ^ 2 * (∑ i, ∑ j, ‖a i j - a' i j‖ + 3 * ∑ i, ‖b i - b' i‖ + 3 * ‖c - c'‖) := by
        ring

/-- Operator-norm continuity of `θ ↦ c2HolderEllipticOperatorL hα (a θ) (b θ) (c θ)` across any
continuous family of `HolderSpace` coefficients on a topological space `Θ`. -/
theorem continuousOn_c2HolderEllipticOperatorL {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}
    (hα : α ≤ 1)
    {a : Θ → Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Θ → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : Θ → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (ha : ∀ i j, ContinuousOn (fun θ ↦ a θ i j) S)
    (hb : ∀ i, ContinuousOn (fun θ ↦ b θ i) S)
    (hc : ContinuousOn c S) :
    ContinuousOn (fun θ ↦ c2HolderEllipticOperatorL hα (a θ) (b θ) (c θ)) S := by
  intro θ₀ hθ₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun θ ↦ norm_c2HolderEllipticOperatorL_sub_le hα _ _ _ _ _ _) ?_
  have hcont : ContinuousOn
      (fun θ ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), ‖a θ i j - a θ₀ i j‖ +
        3 * ∑ i : Fin (n + 1), ‖b θ i - b θ₀ i‖ + 3 * ‖c θ - c θ₀‖) S := by
    fun_prop
  simpa using (hcont θ₀ hθ₀).tendsto

/-- Operator-norm continuity of the inverse family
`θ ↦ (c2HolderEllipticOperatorL hα1.le (a θ) (b θ) (c θ)).inverse` across any continuous family of
coercive uniformly elliptic Hölder coefficient tuples on `S ⊆ Θ`. -/
theorem continuousOn_inverse_c2HolderEllipticOperatorL {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ}
    (hα : 0 < α) (hα1 : α < 1)
    {a : Θ → Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {b : Θ → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    {c : Θ → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ}
    (ha : ∀ i j, ContinuousOn (fun θ ↦ a θ i j) S)
    (hb : ∀ i, ContinuousOn (fun θ ↦ b θ i) S)
    (hc : ContinuousOn c S)
    (hadm : ∀ θ ∈ S, ∃ lam Lam γ₀ : ℝ, 0 < γ₀ ∧
      UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ a θ i j x) lam Lam ∧
      ∀ x, c θ x ≤ -γ₀) :
    ContinuousOn (fun θ ↦ (c2HolderEllipticOperatorL hα1.le (a θ) (b θ) (c θ)).inverse) S := by
  intro θ hθ
  obtain ⟨lam, Lam, γ₀, hγ₀, hEll, hc_neg⟩ := hadm θ hθ
  have hinv : (c2HolderEllipticOperatorL hα1.le (a θ) (b θ) (c θ)).IsInvertible :=
    isInvertible_c2HolderEllipticOperatorL hα hα1 hγ₀ hEll hc_neg
  exact ContinuousAt.comp_continuousWithinAt
    (g := ContinuousLinearMap.inverse)
    (f := fun θ' ↦ c2HolderEllipticOperatorL hα1.le (a θ') (b θ') (c θ'))
    (hinv.contDiffAt_map_inverse (n := 0)).continuousAt
    (continuousOn_c2HolderEllipticOperatorL hα1.le ha hb hc θ hθ)

/-- The cone of coercive uniformly elliptic Hölder coefficient tuples `(a, b, c)` (admitting
`lam, Lam, γ₀` with `0 < γ₀`, `UniformlyEllipticOn univ a lam Lam`, and `∀ x, c x ≤ -γ₀`) is open
in the product norm topology on `(Fin (n+1) → Fin (n+1) → C_b^{0,α}) × (Fin (n+1) → C_b^{0,α}) ×
C_b^{0,α}`. -/
theorem isOpen_setOf_coerciveUniformlyElliptic_coeff :
    IsOpen {abc :
        (Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) ×
          (Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) ×
            HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ |
      ∃ lam Lam γ₀ : ℝ, 0 < γ₀ ∧
        UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ abc.1 i j x) lam Lam ∧
        ∀ x, abc.2.2 x ≤ -γ₀} := by
  rw [Metric.isOpen_iff]
  rintro abc ⟨lam, Lam, γ₀, hγ₀, hEll, hc_neg⟩
  have hlam : 0 < lam := hEll.pos
  let δ_a : ℝ := (lam / 2) / ((n + 1 : ℝ) ^ 2 + 1)
  have hden : 0 < (n + 1 : ℝ) ^ 2 + 1 := by positivity
  have hδ_a : 0 < δ_a := div_pos (half_pos hlam) hden
  let r : ℝ := min δ_a (γ₀ / 2)
  have hr : 0 < r := lt_min hδ_a (half_pos hγ₀)
  refine ⟨r, hr, fun abc' habc' ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at habc'
  have hr_a : r ≤ δ_a := min_le_left _ _
  have hr_c : r ≤ γ₀ / 2 := min_le_right _ _
  have hpt_a : ∀ x i j, |abc'.1 i j x - abc.1 i j x| ≤ δ_a := fun x i j ↦ by
    have h1 : ‖abc'.1 i j - abc.1 i j‖ ≤ ‖abc'.1 - abc.1‖ :=
      (norm_le_pi_norm (abc'.1 i - abc.1 i) j).trans (norm_le_pi_norm (abc'.1 - abc.1) i)
    have h2 : ‖abc'.1 - abc.1‖ ≤ ‖abc' - abc‖ := le_max_left _ _
    have h3 : |abc'.1 i j x - abc.1 i j x| ≤ ‖abc'.1 i j - abc.1 i j‖ := by
      simpa only [Real.norm_eq_abs, HolderSpace.sub_apply] using
        (abc'.1 i j - abc.1 i j).norm_apply_le x
    exact ((h3.trans (h1.trans h2)).trans habc'.le).trans hr_a
  have hpt_c : ∀ x, |abc'.2.2 x - abc.2.2 x| ≤ γ₀ / 2 := fun x ↦ by
    have h1 : ‖abc'.2.2 - abc.2.2‖ ≤ ‖abc' - abc‖ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h2 : |abc'.2.2 x - abc.2.2 x| ≤ ‖abc'.2.2 - abc.2.2‖ := by
      simpa only [Real.norm_eq_abs, HolderSpace.sub_apply] using
        (abc'.2.2 - abc.2.2).norm_apply_le x
    exact ((h2.trans h1).trans habc'.le).trans hr_c
  let D : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    fun x ↦ Matrix.of fun i j ↦ abc'.1 i j x - abc.1 i j x
  have hD_upper : ∀ ⦃x⦄, x ∈ (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) →
      ∀ η ξ : EuclideanSpace ℝ (Fin (n + 1)),
        |η ⬝ᵥ (D x *ᵥ ξ)| ≤ (lam / 2) * ‖η‖ * ‖ξ‖ := by
    intro x _ η ξ
    have hsum : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |D x i j| ≤ lam / 2 := by
      calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), |D x i j|
          ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), δ_a :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpt_a x i j
        _ = (n + 1 : ℝ) ^ 2 * δ_a := by
            simp only [Finset.sum_const, Finset.card_fin, Nat.cast_add, Nat.cast_one,
              nsmul_eq_mul]; ring
        _ ≤ ((n + 1 : ℝ) ^ 2 + 1) * δ_a := mul_le_mul_of_nonneg_right (by linarith) hδ_a.le
        _ = lam / 2 := mul_div_cancel₀ (lam / 2) hden.ne'
    have hop : ‖matrixBilinearForm (D x)‖ ≤ lam / 2 :=
      (norm_matrixBilinearForm_le_sum_abs (D x)).trans hsum
    simpa only [matrixBilinearForm_apply, Real.norm_eq_abs] using
      (matrixBilinearForm (D x)).le_of_opNorm₂_le_of_le hop le_rfl le_rfl
  have hEll' : UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ abc'.1 i j x)
      (lam - lam / 2) (Lam + lam / 2) := by
    refine (hEll.add_bounded (half_pos hlam).le (half_lt_self hlam) hD_upper).congr fun x _ ↦ ?_
    ext i j; simp [D]
  refine ⟨lam - lam / 2, Lam + lam / 2, γ₀ / 2, half_pos hγ₀, hEll', fun x ↦ ?_⟩
  have hc1 := (abs_le.mp (hpt_c x)).2
  linarith [hc_neg x]

/-- Operator-norm continuity of `(a, b, c) ↦ (c2HolderEllipticOperatorL hα1.le a b c).inverse`
directly across the open cone of coercive uniformly elliptic Hölder coefficient tuples. -/
theorem continuousOn_inverse_c2HolderEllipticOperatorL_coeff (hα : 0 < α) (hα1 : α < 1) :
    ContinuousOn
      (fun abc :
          (Fin (n + 1) → Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) ×
            (Fin (n + 1) → HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ) ×
              HolderSpace α (EuclideanSpace ℝ (Fin (n + 1))) ℝ ↦
        (c2HolderEllipticOperatorL hα1.le abc.1 abc.2.1 abc.2.2).inverse)
      {abc | ∃ lam Lam γ₀ : ℝ, 0 < γ₀ ∧
        UniformlyEllipticOn univ (fun x ↦ Matrix.of fun i j ↦ abc.1 i j x) lam Lam ∧
        ∀ x, abc.2.2 x ≤ -γ₀} :=
  continuousOn_inverse_c2HolderEllipticOperatorL hα hα1
    (fun i j ↦ ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).continuousOn)
    (fun i ↦ ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).continuousOn)
    (continuous_snd.comp continuous_snd).continuousOn (fun _ h ↦ h)

end CoerciveIsomorphism

/-! ### Sharpness at `γ₀ = 0` and Explicit Coercive Inverse Evaluation -/

section Sharpness

variable {n : ℕ} {α : ℝ≥0}

/-- Nonzero constants annihilate the pure Laplacian (`γ₀ = 0`) on `C2HolderSpace`: in particular
`C2HolderSpace.const 1 ≠ 0` lies in the kernel, so `c2HolderEllipticOperatorL hα1.le 1 0 0` is not
injective. -/
theorem not_injective_c2HolderEllipticOperatorL_laplacian (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
    C2HolderSpace.const (α := α) (E := E) (1 : ℝ) ≠ 0 ∧
      c2HolderEllipticOperatorL hα1.le a 0 0 (C2HolderSpace.const 1) = 0 ∧
      ¬Function.Injective (c2HolderEllipticOperatorL hα1.le a 0 0) := by
  intro E a
  set u : C2HolderSpace α E ℝ := C2HolderSpace.const 1
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval : u 0 = 0 := by rw [h0, C2HolderSpace.zero_apply]
    simp [u] at hval
  have hLu : c2HolderEllipticOperatorL hα1.le a 0 0 u = 0 := by
    ext x
    have hf1 : fderiv ℝ (u : E → ℝ) = 0 := by
      rw [u.fderiv_eq_fderiv]
      simp [u]
    simp [c2HolderEllipticOperatorL_apply, hf1, u]
  refine ⟨hu_ne, hLu, fun hinj ↦ hu_ne (hinj ?_)⟩
  rw [hLu, map_zero]

/-- Failure of surjectivity of the pure Laplacian (`γ₀ = 0`) on `C2HolderSpace α (ℝ^{n+1}) ℝ`:
the constant forcing `HolderSpace.const 1` admits no bounded `C²` solution to `Δ v = 1` on
`ℝ^{n+1}`, because `w(x) := v(x) - ‖x‖ ^ 2 / (4 * (n + 1))` attains a global maximum `xStar` where
`0 ≥ Δ w(xStar) = 1 / 2`. -/
theorem const_one_notMem_range_c2HolderEllipticOperatorL_laplacian (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
    HolderSpace.const 1 ∉ Set.range (c2HolderEllipticOperatorL hα1.le a 0 0) := by
  intro E a ⟨v, hv⟩
  set M : ℝ := ‖v.toBoundedContinuousFunction‖
  have hMv : ∀ x : E, |v x| ≤ M := fun x ↦ by
    simpa [Real.norm_eq_abs] using v.toBoundedContinuousFunction.norm_coe_le_norm x
  set r : ℝ := -1 / (4 * (n + 1 : ℝ))
  set ψ : E → ℝ := fun x ↦ ‖x‖ ^ 2
  have hψ_cd : ContDiff ℝ 2 ψ := contDiff_norm_sq ℝ
  set w : E → ℝ := (v : E → ℝ) + r • ψ
  have hw_cd : ContDiff ℝ 2 w := v.contDiff_two.add (hψ_cd.const_smul r)
  set R : ℝ := max 1 (Real.sqrt ((2 * M + 1) * (4 * (n + 1 : ℝ))))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  obtain ⟨xStar, -, hxStarMax⟩ :=
    (isCompact_closedBall (0 : E) R).exists_isMaxOn ⟨0, mem_closedBall_self hR_pos.le⟩
      hw_cd.continuous.continuousOn
  have hw0_le : w 0 ≤ w xStar := isMaxOn_iff.mp hxStarMax 0 (mem_closedBall_self hR_pos.le)
  have hglobal : ∀ y : E, w y ≤ w xStar := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : E) R
    · exact isMaxOn_iff.mp hxStarMax y hy
    · rw [mem_closedBall, dist_zero_right, not_le] at hy
      have hM_nonneg : 0 ≤ M := norm_nonneg _
      have hsqrt_le : Real.sqrt ((2 * M + 1) * (4 * (n + 1 : ℝ))) ≤ R := le_max_right _ _
      have hsq_R : (2 * M + 1) * (4 * (n + 1 : ℝ)) ≤ R ^ 2 := by
        calc (2 * M + 1) * (4 * (n + 1 : ℝ))
            = (Real.sqrt ((2 * M + 1) * (4 * (n + 1 : ℝ)))) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
          _ ≤ R ^ 2 :=
            sq_le_sq' (by linarith [Real.sqrt_nonneg ((2 * M + 1) * (4 * (n + 1 : ℝ)))]) hsqrt_le
      have hy_sq : R ^ 2 < ‖y‖ ^ 2 := sq_lt_sq' (by linarith) hy
      have hquad : 2 * M + 1 < (1 / (4 * (n + 1 : ℝ))) * ‖y‖ ^ 2 := by
        have hpos : 0 < 4 * (n + 1 : ℝ) := by positivity
        rw [one_div_mul_eq_div, lt_div_iff₀ hpos]
        linarith
      have hwy : w y < w 0 := by
        simp only [w, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, r]
        have hvy := (abs_le.mp (hMv y)).2
        have hv0 := (abs_le.mp (hMv 0)).1
        have heq : -1 / (4 * (n + 1 : ℝ)) * ‖y‖ ^ 2 = -(1 / (4 * (n + 1 : ℝ)) * ‖y‖ ^ 2) := by
          ring
        linarith
      exact hwy.le.trans hw0_le
  have hLocMax : IsLocalMax w xStar := Filter.eventually_of_mem Filter.univ_mem fun y _ ↦ hglobal y
  have hLap_w : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j *
        fderiv ℝ (fderiv ℝ w) xStar (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
      fderiv ℝ w xStar 0 = 1 / 2 := by
    have hlin := sum_mul_fderiv_fderiv_add_fderiv_add_smul
      (A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      v.contDiff_two.contDiffAt hψ_cd.contDiffAt r 0 (x := xStar)
    rw [hlin]
    have hψ_lap := sum_mul_fderiv_fderiv_add_fderiv_norm_sq
      (A := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) (x := xStar) (v := 0)
    rw [hψ_lap]
    have hv_at : c2HolderEllipticOperatorL hα1.le a 0 0 v xStar = 1 := by
      rw [hv, HolderSpace.const_apply]
    simp only [c2HolderEllipticOperatorL_apply, a, HolderSpace.const_apply, Pi.zero_apply,
      HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hv_at
    simp only [ContinuousLinearMap.map_zero, add_zero, inner_zero_right, mul_zero,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hv_at ⊢
    rw [hv_at]
    simp only [r]
    have hne : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  exact not_isLocalMax_of_sum_mul_fderiv_fderiv_add_fderiv_pos
    (fun ξ ↦ by rw [toQuadraticForm'_one]; exact sq_nonneg _)
    hw_cd.contDiffAt (v := 0) (by rw [hLap_w]; norm_num) hLocMax

/-- At `γ₀ = 0`, the pure Laplacian `c2HolderEllipticOperatorL hα1.le 1 0 0` is neither injective
nor surjective on `C2HolderSpace α (ℝ^{n+1}) ℝ`. -/
theorem not_surjective_c2HolderEllipticOperatorL_laplacian (hα1 : α < 1) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let a : Fin (n + 1) → Fin (n + 1) → HolderSpace α E ℝ :=
      fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j)
    ¬Function.Surjective (c2HolderEllipticOperatorL hα1.le a 0 0) := by
  intro E a hsurj
  exact const_one_notMem_range_c2HolderEllipticOperatorL_laplacian (n := n) hα1 (hsurj _)

/-- Explicit coercive inverse evaluation for the screened Poisson isomorphism (`γ₀ > 0`):
`(Δ - γ₀)⁻¹ (HolderSpace.const 1) = C2HolderSpace.const (-γ₀⁻¹)`. -/
theorem c2HolderEllipticOperatorCLE_screenedPoisson_symm_const_one
    (hα : 0 < α) (hα1 : α < 1) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hEll : UniformlyEllipticOn univ
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Matrix.of fun i j ↦
        HolderSpace.const (α := α) ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j) x) 1 1)
    (hc_neg : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      HolderSpace.const (α := α) (-γ₀) x ≤ -γ₀) :
    (c2HolderEllipticOperatorCLE hα hα1 hγ₀
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
      0 (HolderSpace.const (-γ₀)) hEll hc_neg).symm (HolderSpace.const 1) =
        C2HolderSpace.const (-γ₀⁻¹) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  rw [c2HolderEllipticOperatorCLE_symm_eq_iff]
  ext x
  set u : C2HolderSpace α E ℝ := C2HolderSpace.const (-γ₀⁻¹)
  have hf1 : fderiv ℝ (u : E → ℝ) = 0 := by
    rw [u.fderiv_eq_fderiv]
    simp [u]
  simp only [c2HolderEllipticOperatorL_apply, hf1, Pi.zero_apply, _root_.zero_apply,
    fderiv_zero, mul_zero, Finset.sum_const_zero, zero_add, HolderSpace.const_apply, u,
    C2HolderSpace.const_apply]
  field_simp [hγ₀.ne']

/-- Quantitative blow-up lower bound on the inverse operator norm of `Δ - γ₀` as `γ₀ ↓ 0`:
for every `γ₀ > 0`, `γ₀⁻¹ ≤ ‖(Δ - γ₀)⁻¹‖`. -/
theorem inv_le_norm_c2HolderEllipticOperatorCLE_screenedPoisson_symm
    (hα : 0 < α) (hα1 : α < 1) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hEll : UniformlyEllipticOn univ
      (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ Matrix.of fun i j ↦
        HolderSpace.const (α := α) ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j) x) 1 1)
    (hc_neg : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      HolderSpace.const (α := α) (-γ₀) x ≤ -γ₀) :
    γ₀⁻¹ ≤ ‖(c2HolderEllipticOperatorCLE hα hα1 hγ₀
      (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
      0 (HolderSpace.const (-γ₀)) hEll hc_neg).symm.toContinuousLinearMap‖ := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  set e := c2HolderEllipticOperatorCLE hα hα1 hγ₀
    (fun i j ↦ HolderSpace.const ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j))
    0 (HolderSpace.const (-γ₀)) hEll hc_neg
  have heval : e.symm (HolderSpace.const 1) = C2HolderSpace.const (-γ₀⁻¹) :=
    c2HolderEllipticOperatorCLE_screenedPoisson_symm_const_one hα hα1 hγ₀ hEll hc_neg
  have hf_norm : ‖(HolderSpace.const 1 : HolderSpace α E ℝ)‖ = 1 := by
    rw [HolderSpace.norm_const, norm_one]
  have hu_ge : γ₀⁻¹ ≤ ‖(C2HolderSpace.const (-γ₀⁻¹) : C2HolderSpace α E ℝ)‖ := by
    set u : C2HolderSpace α E ℝ := C2HolderSpace.const (-γ₀⁻¹)
    have h0 := u.toBoundedContinuousFunction.norm_coe_le_norm (0 : E)
    rw [u.toBoundedContinuousFunction_apply, C2HolderSpace.const_apply, norm_neg,
      Real.norm_of_nonneg (inv_nonneg.mpr hγ₀.le)] at h0
    exact h0.trans u.norm_toBoundedContinuousFunction_le
  calc γ₀⁻¹ ≤ ‖(C2HolderSpace.const (-γ₀⁻¹) : C2HolderSpace α E ℝ)‖ := hu_ge
    _ = ‖e.symm.toContinuousLinearMap (HolderSpace.const 1)‖ := by
        rw [ContinuousLinearEquiv.coe_coe, heval]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖(HolderSpace.const 1 : HolderSpace α E ℝ)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖e.symm.toContinuousLinearMap‖ := by
        rw [hf_norm, mul_one]

end Sharpness

end TauCeti.PDE

end
