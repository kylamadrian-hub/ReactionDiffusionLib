module

public import PaperLib.Analysis.ParabolicEllipticSchauder.StraightenedCutoff
public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Connected.Basic

/-!
# Neumann-Flat Partition of Unity and Straightened Boundary Cutoffs

Constructs a scale-$r$ partition of unity adapted to a smooth $C^{2,\delta}$ Neumann domain $D$:
- an interior partition piece $\eta_0$ and interior cutoff $\zeta_0$ with $\zeta_0 = 1$ on
  $\mathrm{tsupport}(\eta_0)$ and $\mathrm{tsupport}(\zeta_0) \subset \Omega$;
- a finite family of boundary partition pieces $\{\eta_j\}_{j \in J_{\mathrm{bdry}}}$ built from
  scaled translates of `TauCeti.latticeBump n` so that
  $\eta_0 + \sum_{j \in J_{\mathrm{bdry}}} \eta_j = 1$ on $\overline{\Omega}$;
- straightened boundary charts $\Phi_j$ centered at $z_j \in \partial\Omega$ and Neumann-flat
  cutoffs $\zeta_j(x) = \chi^{\mathrm{rect}}_r(\Phi_j^{-1}(x))$ satisfying $\zeta_j = 1$ on
  $\mathrm{tsupport}(\eta_j)$, $\mathrm{tsupport}(\zeta_j) \subset \Phi_j(B(0, 2r))$,
  and $\langle \nabla \zeta_j, \nu \rangle = 0$ identically on $\partial\Omega$;
- uniform $r$-independent overlap bounds for pairs of points at distance $\le r$, and explicit
  $C^{0,\delta}$ / $C^{2,\delta}$ derivative estimates.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology Finset
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Hölder Interpolation and Scaled Lattice Bumps -/

section LatticeBounds

/-- Elementary $C^0$/Lipschitz-to-$C^\delta$ interpolation at scale $s > 0$. -/
theorem rpow_interp_bound {δ s A d val : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hs : 0 < s) (hA : 0 ≤ A) (hd : 0 ≤ d)
    (hlip : val ≤ A * s⁻¹ * d) (hsup : val ≤ 2 * A) :
    val ≤ 2 * A * s⁻¹ ^ δ * d ^ δ := by
  have hrpow_eq : (d / s) ^ δ = s⁻¹ ^ δ * d ^ δ := by
    rw [div_eq_mul_inv, Real.mul_rpow hd (inv_nonneg.mpr hs.le), mul_comm]
  rcases le_or_gt d s with hle | hgt
  · rcases eq_or_lt_of_le hd with rfl | hd_pos
    · rw [mul_zero] at hlip
      exact hlip.trans (by positivity)
    · have hfrac_pos : 0 < d / s := div_pos hd_pos hs
      have hfrac_le : d / s ≤ 1 := (div_le_one hs).mpr hle
      have hpow : d / s ≤ (d / s) ^ δ := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le hδ₁
      calc val ≤ A * s⁻¹ * d := hlip
        _ = A * (d / s) := by rw [div_eq_mul_inv]; ring
        _ ≤ A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow hA
        _ ≤ 2 * A * (d / s) ^ δ := by
            have hnn : 0 ≤ (d / s) ^ δ := Real.rpow_nonneg hfrac_pos.le _
            nlinarith
        _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring
  · have hge : 1 ≤ d / s := (one_le_div hs).mpr hgt.le
    have hpow : 1 ≤ (d / s) ^ δ := Real.one_le_rpow hge hδ₀.le
    calc val ≤ 2 * A := hsup
      _ = 2 * A * 1 := by ring
      _ ≤ 2 * A * (d / s) ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * A * s⁻¹ ^ δ * d ^ δ := by rw [hrpow_eq]; ring

private lemma exists_latticeBumpConst (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (latticeBump n) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (fderiv ℝ (latticeBump n)) x‖ ≤ B) ∧
      (∀ x : EuclideanSpace ℝ (Fin n),
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n))) x‖ ≤ B) := by
  have hcs : HasCompactSupport (latticeBump n) := hasCompactSupport_latticeBump
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have h1_cd : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have h2_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (latticeBump n))) := h1_cd.fderiv_right (by simp)
  have h3_cd : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n)))) :=
    h2_cd.fderiv_right (by simp)
  obtain ⟨B₁, hB₁⟩ := h1_cd.continuous.bounded_above_of_compact_support (hcs.fderiv ℝ)
  obtain ⟨B₂, hB₂⟩ := h2_cd.continuous.bounded_above_of_compact_support ((hcs.fderiv ℝ).fderiv ℝ)
  obtain ⟨B₃, hB₃⟩ := h3_cd.continuous.bounded_above_of_compact_support
    (((hcs.fderiv ℝ).fderiv ℝ).fderiv ℝ)
  refine ⟨max 1 (max B₁ (max B₂ B₃)), le_max_left _ _, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (hB₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₂ x).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (hB₃ x).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

/-- Uniform dimensional constant $\ge 1$ bounding the first three derivatives of `latticeBump n`. -/
def latticeBumpConst (n : ℕ) : ℝ :=
  Classical.choose (exists_latticeBumpConst n)

theorem one_le_latticeBumpConst (n : ℕ) : 1 ≤ latticeBumpConst n :=
  (Classical.choose_spec (exists_latticeBumpConst n)).1

theorem norm_fderiv_latticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (latticeBump n) x‖ ≤ latticeBumpConst n :=
  (Classical.choose_spec (exists_latticeBumpConst n)).2.1 x

theorem norm_fderiv_fderiv_latticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (latticeBump n)) x‖ ≤ latticeBumpConst n :=
  (Classical.choose_spec (exists_latticeBumpConst n)).2.2.1 x

theorem norm_fderiv3_latticeBump_le (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (latticeBump n))) x‖ ≤ latticeBumpConst n :=
  (Classical.choose_spec (exists_latticeBumpConst n)).2.2.2 x

variable {n : ℕ}

/-- Scaled lattice grid center $c_j = h \cdot j \in \mathbb{R}^n$. -/
def scaledLatticeCenter (h : ℝ) (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  h • latticePoint j

theorem scaledLatticeCenter_def (h : ℝ) (j : Fin n → ℤ) :
    scaledLatticeCenter h j = h • latticePoint j := by rw [scaledLatticeCenter]

@[simp]
theorem scaledLatticeCenter_zero (j : Fin n → ℤ) : scaledLatticeCenter 0 j = 0 := by
  simp [scaledLatticeCenter]

/-- Scaled lattice partition bump $\chi_{h,j}(x) = \chi(h^{-1} x - j)$. -/
def scaledLatticeBump (h : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  latticeBump n (h⁻¹ • x - latticePoint j)

theorem scaledLatticeBump_def (h : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledLatticeBump h j x = latticeBump n (h⁻¹ • x - latticePoint j) := by rw [scaledLatticeBump]

theorem contDiff_scaledLatticeBump (h : ℝ) (j : Fin n → ℤ) :
    ContDiff ℝ ∞ (scaledLatticeBump h j) :=
  contDiff_latticeBump.comp ((contDiff_id.const_smul h⁻¹).sub contDiff_const)

theorem scaledLatticeBump_nonneg (h : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ scaledLatticeBump h j x :=
  latticeBump_nonneg _

theorem scaledLatticeBump_le_one (h : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    scaledLatticeBump h j x ≤ 1 :=
  latticeBump_le_one _

theorem norm_sub_center_le_of_scaledLatticeBump_ne_zero {h : ℝ} (hh : 0 < h) {j : Fin n → ℤ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : scaledLatticeBump h j x ≠ 0) :
    ‖x - scaledLatticeCenter h j‖ ≤ h * Real.sqrt n := by
  have hmem := mem_closedBall_of_latticeBump_sub_ne_zero hx
  rw [mem_closedBall, dist_eq_norm] at hmem
  have hrew : x - scaledLatticeCenter h j = h • (h⁻¹ • x - latticePoint j) := by
    rw [scaledLatticeCenter, smul_sub, smul_inv_smul₀ hh.ne']
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left hmem hh.le

theorem norm_sub_center_le_of_mem_tsupport_scaledLatticeBump {h : ℝ} (hh : 0 < h)
    {j : Fin n → ℤ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ tsupport (scaledLatticeBump h j)) :
    ‖x - scaledLatticeCenter h j‖ ≤ h * Real.sqrt n := by
  have hsub : tsupport (scaledLatticeBump h j) ⊆ closedBall (scaledLatticeCenter h j)
      (h * Real.sqrt n) := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hy
  simpa [mem_closedBall, dist_eq_norm] using hsub hx

theorem hasCompactSupport_scaledLatticeBump {h : ℝ} (hh : 0 < h) (j : Fin n → ℤ) :
    HasCompactSupport (scaledLatticeBump h j) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (scaledLatticeCenter h j) (h * Real.sqrt n)) fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm]
      exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hx

theorem fderiv_scaledLatticeBump_eq (h : ℝ) (j : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (scaledLatticeBump h j) x =
      h⁻¹ • fderiv ℝ (latticeBump n) (h⁻¹ • x - latticePoint j) := by
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ h⁻¹ • y - latticePoint j)
      (h⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul h⁻¹).sub_const _
  have h2 : HasFDerivAt (latticeBump n)
      (fderiv ℝ (latticeBump n) (h⁻¹ • x - latticePoint j)) (h⁻¹ • x - latticePoint j) :=
    (hcd.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (scaledLatticeBump h j)
      ((fderiv ℝ (latticeBump n) (h⁻¹ • x - latticePoint j)).comp
        (h⁻¹ • ContinuousLinearMap.id ℝ _)) x := h2.comp x h1
  rw [hcomp.fderiv]
  ext v; simp

theorem fderiv_fderiv_scaledLatticeBump_eq (h : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x =
      (h⁻¹ ^ 2) • fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • x - latticePoint j) := by
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have hfeq : fderiv ℝ (scaledLatticeBump h j) =
      fun y ↦ h⁻¹ • fderiv ℝ (latticeBump n) (h⁻¹ • y - latticePoint j) :=
    funext fun y ↦ fderiv_scaledLatticeBump_eq h j y
  rw [hfeq]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ h⁻¹ • y - latticePoint j)
      (h⁻¹ • ContinuousLinearMap.id ℝ _) x :=
    ((hasFDerivAt_id x).const_smul h⁻¹).sub_const _
  have h2 : HasFDerivAt (fderiv ℝ (latticeBump n))
      (fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • x - latticePoint j))
      (h⁻¹ • x - latticePoint j) := (hcd1.differentiable (by simp) _).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ h⁻¹ • fderiv ℝ (latticeBump n) (h⁻¹ • y - latticePoint j))
      (h⁻¹ • ((fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • x - latticePoint j)).comp
        (h⁻¹ • ContinuousLinearMap.id ℝ _))) x := (h2.comp x h1).const_smul h⁻¹
  rw [hcomp.fderiv]
  ext u v; simp [sq, mul_assoc]

theorem norm_fderiv_scaledLatticeBump_le {h : ℝ} (hh : 0 < h) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (scaledLatticeBump h j) x‖ ≤ latticeBumpConst n * h⁻¹ := by
  rw [fderiv_scaledLatticeBump_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_latticeBump_le n _) (inv_nonneg.mpr hh.le)

theorem norm_fderiv_fderiv_scaledLatticeBump_le (h : ℝ) (j : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x‖ ≤ latticeBumpConst n * h⁻¹ ^ 2 := by
  rw [fderiv_fderiv_scaledLatticeBump_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg h⁻¹), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_fderiv_fderiv_latticeBump_le n _) (sq_nonneg _)

theorem norm_fderiv_fderiv_scaledLatticeBump_sub_le {h : ℝ} (hh : 0 < h) (j : Fin n → ℤ)
    (a b : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) a -
        fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) b‖ ≤
      latticeBumpConst n * h⁻¹ ^ 3 * ‖a - b‖ := by
  rw [fderiv_fderiv_scaledLatticeBump_eq, fderiv_fderiv_scaledLatticeBump_eq, ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h⁻¹)]
  have hcd : ContDiff ℝ ∞ (latticeBump n) := contDiff_latticeBump
  have hcd1 : ContDiff ℝ ∞ (fderiv ℝ (latticeBump n)) := hcd.fderiv_right (by simp)
  have hcd2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (latticeBump n))) := hcd1.fderiv_right (by simp)
  have hmv : ‖fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • a - latticePoint j) -
      fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • b - latticePoint j)‖ ≤
      latticeBumpConst n * ‖(h⁻¹ • a - latticePoint j) - (h⁻¹ • b - latticePoint j)‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hcd2.differentiable (by simp) x)
      (fun x _ ↦ norm_fderiv3_latticeBump_le n x) (mem_univ _) (mem_univ _)
  have hdiff : (h⁻¹ • a - latticePoint j) - (h⁻¹ • b - latticePoint j) = h⁻¹ • (a - b) := by
    rw [sub_sub_sub_cancel_right, smul_sub]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)] at hmv
  calc h⁻¹ ^ 2 * ‖fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • a - latticePoint j) -
        fderiv ℝ (fderiv ℝ (latticeBump n)) (h⁻¹ • b - latticePoint j)‖
      ≤ h⁻¹ ^ 2 * (latticeBumpConst n * (h⁻¹ * ‖a - b‖)) :=
        mul_le_mul_of_nonneg_left hmv (sq_nonneg _)
    _ = latticeBumpConst n * h⁻¹ ^ 3 * ‖a - b‖ := by ring

theorem abs_scaledLatticeBump_sub_le_rpow {δ h : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hh : 0 < h) (j : Fin n → ℤ) (a b : EuclideanSpace ℝ (Fin n)) :
    |scaledLatticeBump h j a - scaledLatticeBump h j b| ≤
      2 * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ := by
  have hB : 0 ≤ latticeBumpConst n := by linarith [one_le_latticeBumpConst n]
  have hlip : |scaledLatticeBump h j a - scaledLatticeBump h j b| ≤
      latticeBumpConst n * h⁻¹ * ‖a - b‖ := by
    have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ (scaledLatticeBump h j) x := fun x _ ↦
      (contDiff_scaledLatticeBump h j).differentiable (by simp) x
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le hd
      (fun x _ ↦ norm_fderiv_scaledLatticeBump_le hh j x) (mem_univ b) (mem_univ a)
  have hsup : |scaledLatticeBump h j a - scaledLatticeBump h j b| ≤ 2 * latticeBumpConst n := by
    have ha0 := scaledLatticeBump_nonneg h j a
    have ha1 := scaledLatticeBump_le_one h j a
    have hb0 := scaledLatticeBump_nonneg h j b
    have hb1 := scaledLatticeBump_le_one h j b
    have hB1 := one_le_latticeBumpConst n
    rw [abs_le]
    constructor <;> linarith
  exact rpow_interp_bound hδ₀ hδ₁ hh hB (norm_nonneg _) hlip hsup

/-! ### Integer Lattice Cubes and Uniform Finite Overlap -/

/-- Integer lattice cube of half-width $K \in \mathbb{N}$ centered at $\lfloor h^{-1} x \rfloor$. -/
def latticeCube (n : ℕ) (h : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (⌊h⁻¹ * x i⌋ - (K : ℤ)) (⌊h⁻¹ * x i⌋ + (K : ℤ))

theorem card_latticeCube (n : ℕ) (h : ℝ) (K : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (latticeCube n h K x).card = (2 * K + 1) ^ n := by
  simp only [latticeCube, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n,
      (Finset.Icc (⌊h⁻¹ * x i⌋ - (K : ℤ)) (⌊h⁻¹ * x i⌋ + (K : ℤ))).card = 2 * K + 1 := by
    intro i
    rw [Int.card_Icc]
    have hsub : ⌊h⁻¹ * x i⌋ + (K : ℤ) + 1 - (⌊h⁻¹ * x i⌋ - (K : ℤ)) = ((2 * K + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub, Int.toNat_natCast]
  simp [hcard]

theorem mem_latticeCube_of_norm_sub_le {h R : ℝ} {K : ℕ} (hh : 0 < h)
    {x : EuclideanSpace ℝ (Fin n)} {j : Fin n → ℤ}
    (hxj : ‖x - scaledLatticeCenter h j‖ ≤ R) (hK : R / h + 1 ≤ K) :
    j ∈ latticeCube n h K x := by
  rw [latticeCube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hcoord : |x i - h * (j i : ℝ)| ≤ R := by
    have h1 := PiLp.norm_apply_le (x - scaledLatticeCenter h j) i
    simpa [scaledLatticeCenter, Real.norm_eq_abs] using h1.trans hxj
  have hdiv : |h⁻¹ * x i - (j i : ℝ)| ≤ R / h := by
    have hrew : h⁻¹ * x i - (j i : ℝ) = h⁻¹ * (x i - h * (j i : ℝ)) := by
      field_simp
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hcoord (inv_nonneg.mpr hh.le)
  rw [abs_le] at hdiv
  have hfl := Int.floor_le (h⁻¹ * x i)
  have hlt := Int.lt_floor_add_one (h⁻¹ * x i)
  constructor
  · have h1 : ((⌊h⁻¹ * x i⌋ - (K : ℤ) : ℤ) : ℝ) ≤ (j i : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  · have h2 : (j i : ℝ) ≤ ((⌊h⁻¹ * x i⌋ + (K : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2

theorem scaledLatticeBump_eq_zero_of_not_mem_latticeCube {h : ℝ} (hh : 0 < h)
    {x y : EuclideanSpace ℝ (Fin n)} {j : Fin n → ℤ} {K : ℕ}
    (hxy : ‖y - x‖ ≤ h) (hK : 3 ≤ K) (hj : j ∉ latticeCube n h K x) :
    scaledLatticeBump h j y = 0 := by
  by_contra hne
  have hlt := abs_lt_one_of_latticeBump_ne_zero hne
  apply hj
  rw [latticeCube, Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hyi : |h⁻¹ * y i - (j i : ℝ)| < 1 := by
    simpa [PiLp.sub_apply, PiLp.smul_apply, latticePoint_apply, smul_eq_mul] using hlt i
  have hdiff : |h⁻¹ * y i - h⁻¹ * x i| ≤ 1 := by
    have h1 := PiLp.norm_apply_le (y - x) i
    have h2 : |y i - x i| ≤ h := by simpa [Real.norm_eq_abs] using h1.trans hxy
    have hrew : h⁻¹ * y i - h⁻¹ * x i = h⁻¹ * (y i - x i) := by ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hh)]
    calc h⁻¹ * |y i - x i| ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hh.le)
      _ = 1 := inv_mul_cancel₀ hh.ne'
  rw [abs_lt] at hyi
  rw [abs_le] at hdiff
  have hfl := Int.floor_le (h⁻¹ * x i)
  have hltf := Int.lt_floor_add_one (h⁻¹ * x i)
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  constructor
  · have h1 : ((⌊h⁻¹ * x i⌋ - (K : ℤ) : ℤ) : ℝ) ≤ (j i : ℝ) := by
      push_cast; linarith
    exact_mod_cast h1
  · have h2 : (j i : ℝ) ≤ ((⌊h⁻¹ * x i⌋ + (K : ℤ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2

/-- Any finite sum of scaled lattice bumps has $C^0$, $C^1$, $C^2$, and $C^{2,\delta}$ bounds
depending only on $n$, $h$, and $\delta$ (independent of the index set $S$). -/
theorem sum_scaledLatticeBump_bounds {δ h : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hh : 0 < h)
    (S : Finset (Fin n → ℤ)) :
    let g := fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ S, scaledLatticeBump h j x
    ContDiff ℝ ∞ g ∧
    (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
    (∀ x, ‖fderiv ℝ g x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹) ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) ∧
    (∀ a b, |g a - g b| ≤ 2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ) ∧
    (∀ a b, ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
      2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ * ‖a - b‖ ^ δ) := by
  intro g
  have hB : 0 ≤ latticeBumpConst n := by linarith [one_le_latticeBumpConst n]
  have hcd : ContDiff ℝ ∞ g := ContDiff.sum fun j _ ↦ contDiff_scaledLatticeBump h j
  have hnn : ∀ x, 0 ≤ g x := fun x ↦ Finset.sum_nonneg fun j _ ↦ scaledLatticeBump_nonneg h j x
  have hle1 : ∀ x, g x ≤ 1 := fun x ↦ by
    have hsum := hasSum_latticeBump_sub (h⁻¹ • x)
    exact (hsum.summable.sum_le_tsum S (fun j _ ↦ scaledLatticeBump_nonneg h j x)).trans_eq
      hsum.tsum_eq
  have hloc_zero : ∀ (x : EuclideanSpace ℝ (Fin n)) (j : Fin n → ℤ),
      j ∉ latticeCube n h 3 x →
      fderiv ℝ (scaledLatticeBump h j) x = 0 ∧
      fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x = 0 := by
    intro x j hj
    have hzero : ∀ y ∈ ball x h, scaledLatticeBump h j y = 0 := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm] at hy
      exact scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy.le le_rfl hj
    have hev : scaledLatticeBump h j =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨ball x h, ball_mem_nhds x hh, fun y hy ↦ hzero y hy⟩
    have hfd_ev : fderiv ℝ (scaledLatticeBump h j) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hev.eventuallyEq_nhds] with y hy
      rw [hy.fderiv_eq]; simp
    exact ⟨hev.fderiv_eq.trans (by simp), hfd_ev.fderiv_eq.trans (by simp)⟩
  have hfd_sum : ∀ x, fderiv ℝ g x = ∑ j ∈ S, fderiv ℝ (scaledLatticeBump h j) x := fun x ↦
    fderiv_fun_sum fun j _ ↦ (contDiff_scaledLatticeBump h j).differentiable (by simp) x
  have hfd2_sum : ∀ x, fderiv ℝ (fderiv ℝ g) x =
      ∑ j ∈ S, fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x := fun x ↦ by
    have hfeq : fderiv ℝ g = fun y ↦ ∑ j ∈ S, fderiv ℝ (scaledLatticeBump h j) y := funext hfd_sum
    rw [hfeq]
    refine fderiv_fun_sum fun j _ ↦ ?_
    have h1 : ContDiff ℝ ∞ (fderiv ℝ (scaledLatticeBump h j)) :=
      (contDiff_scaledLatticeBump h j).fderiv_right (by simp)
    exact h1.differentiable (by simp) x
  have hD1 : ∀ x, ‖fderiv ℝ g x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ := by
    intro x
    rw [hfd_sum x]
    have hfilter : ∑ j ∈ S, fderiv ℝ (scaledLatticeBump h j) x =
        ∑ j ∈ S ∩ latticeCube n h 3 x, fderiv ℝ (scaledLatticeBump h j) x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnot ↦ ?_
      have hjc : j ∉ latticeCube n h 3 x := fun hmem ↦ hjnot (Finset.mem_inter.mpr ⟨hjS, hmem⟩)
      exact (hloc_zero x j hjc).1
    rw [hfilter]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ S ∩ latticeCube n h 3 x, ‖fderiv ℝ (scaledLatticeBump h j) x‖
        ≤ ∑ _j ∈ S ∩ latticeCube n h 3 x, (latticeBumpConst n * h⁻¹) :=
          Finset.sum_le_sum fun j _ ↦ norm_fderiv_scaledLatticeBump_le hh j x
      _ = ((S ∩ latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹) := by
          simp
      _ ≤ ((latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹) := by
          gcongr; exact Finset.inter_subset_right
      _ = (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ := by
          rw [card_latticeCube]; norm_num; ring
  have hD2 : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2 := by
    intro x
    rw [hfd2_sum x]
    have hfilter : ∑ j ∈ S, fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x =
        ∑ j ∈ S ∩ latticeCube n h 3 x, fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnot ↦ ?_
      have hjc : j ∉ latticeCube n h 3 x := fun hmem ↦ hjnot (Finset.mem_inter.mpr ⟨hjS, hmem⟩)
      exact (hloc_zero x j hjc).2
    rw [hfilter]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ S ∩ latticeCube n h 3 x, ‖fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) x‖
        ≤ ∑ _j ∈ S ∩ latticeCube n h 3 x, (latticeBumpConst n * h⁻¹ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ norm_fderiv_fderiv_scaledLatticeBump_le h j x
      _ = ((S ∩ latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹ ^ 2) := by
          simp
      _ ≤ ((latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹ ^ 2) := by
          gcongr; exact Finset.inter_subset_right
      _ = (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2 := by
          rw [card_latticeCube]; norm_num; ring
  have hH0 : ∀ a b, |g a - g b| ≤
      2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ := by
    intro a b
    have hlip : |g a - g b| ≤ ((7 : ℝ) ^ n * latticeBumpConst n) * h⁻¹ * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ g x :=
        fun x _ ↦ hcd.differentiable (by simp) x
      simpa [Real.norm_eq_abs, mul_assoc] using
        convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun x _ ↦ hD1 x) (mem_univ b)
          (mem_univ a)
    have hsup : |g a - g b| ≤ 2 * ((7 : ℝ) ^ n * latticeBumpConst n) := by
      have h1 : (1 : ℝ) ≤ (7 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      have hB1 := one_le_latticeBumpConst n
      have hprod : (1 : ℝ) ≤ (7 : ℝ) ^ n * latticeBumpConst n := by nlinarith
      rw [abs_le]
      constructor <;> linarith [hnn a, hle1 a, hnn b, hle1 b]
    have hres := rpow_interp_bound hδ₀ hδ₁ hh (by positivity) (norm_nonneg _) hlip hsup
    linarith
  have hH2 : ∀ a b, ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
      2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ * ‖a - b‖ ^ δ := by
    intro a b
    have hD3 : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x‖ ≤
        (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 3 := by
      intro x
      have hfd3_sum : fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x =
          ∑ j ∈ S, fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) x := by
        have hfeq : fderiv ℝ (fderiv ℝ g) =
            fun y ↦ ∑ j ∈ S, fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) y := funext hfd2_sum
        rw [hfeq]
        refine fderiv_fun_sum fun j _ ↦ ?_
        have h1 : ContDiff ℝ ∞ (fderiv ℝ (scaledLatticeBump h j)) :=
          (contDiff_scaledLatticeBump h j).fderiv_right (by simp)
        have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) :=
          h1.fderiv_right (by simp)
        exact h2.differentiable (by simp) x
      have hfilter : ∑ j ∈ S, fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) x =
          ∑ j ∈ S ∩ latticeCube n h 3 x,
            fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) x := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left fun j hjS hjnot ↦ ?_
        have hjc : j ∉ latticeCube n h 3 x := fun hmem ↦ hjnot (Finset.mem_inter.mpr ⟨hjS, hmem⟩)
        have hzero : ∀ y ∈ ball x h, scaledLatticeBump h j y = 0 := fun y hy ↦ by
          rw [mem_ball, dist_eq_norm] at hy
          exact scaledLatticeBump_eq_zero_of_not_mem_latticeCube hh hy.le le_rfl hjc
        have hev : scaledLatticeBump h j =ᶠ[𝓝 x] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨ball x h, ball_mem_nhds x hh, fun y hy ↦ hzero y hy⟩
        have hfd1_ev : fderiv ℝ (scaledLatticeBump h j) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hev.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq]; simp
        have hfd2_ev : fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hfd1_ev.eventuallyEq_nhds] with y hy
          rw [hy.fderiv_eq]; simp
        exact hfd2_ev.fderiv_eq.trans (by simp)
      rw [hfd3_sum, hfilter]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ j, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) x‖ ≤
          latticeBumpConst n * h⁻¹ ^ 3 := by
        intro j
        have hlip_j : ∀ u v, ‖fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) u -
            fderiv ℝ (fderiv ℝ (scaledLatticeBump h j)) v‖ ≤
            (latticeBumpConst n * h⁻¹ ^ 3) * ‖u - v‖ :=
          norm_fderiv_fderiv_scaledLatticeBump_sub_le hh j
        let Lc : ℝ≥0 := ⟨latticeBumpConst n * h⁻¹ ^ 3, by positivity⟩
        have hLc : (Lc : ℝ) = latticeBumpConst n * h⁻¹ ^ 3 := rfl
        have hL : LipschitzWith Lc (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) :=
          LipschitzWith.of_dist_le_mul fun u v ↦ by
            rw [dist_eq_norm, dist_eq_norm, hLc]
            exact hlip_j u v
        exact (norm_fderiv_le_of_lipschitz ℝ hL).trans_eq hLc
      calc ∑ j ∈ S ∩ latticeCube n h 3 x,
            ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (scaledLatticeBump h j))) x‖
          ≤ ∑ _j ∈ S ∩ latticeCube n h 3 x, (latticeBumpConst n * h⁻¹ ^ 3) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = ((S ∩ latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹ ^ 3) := by simp
        _ ≤ ((latticeCube n h 3 x).card : ℝ) * (latticeBumpConst n * h⁻¹ ^ 3) := by
            gcongr; exact Finset.inter_subset_right
        _ = (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 3 := by
            rw [card_latticeCube]; norm_num; ring
    have hlip : ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
        ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ * ‖a - b‖ := by
      have hd : ∀ x ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
          DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x := fun x _ ↦ by
        have h1 : ContDiff ℝ ∞ (fderiv ℝ g) := hcd.fderiv_right (by simp)
        have h2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := h1.fderiv_right (by simp)
        exact h2.differentiable (by simp) x
      have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le hd (fun x _ ↦ hD3 x)
        (mem_univ b) (mem_univ a)
      calc ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖
          ≤ (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 3 * ‖a - b‖ := hmv
        _ = ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ * ‖a - b‖ := by ring
    have hsup : ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖ ≤
        2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) := by
      calc ‖fderiv ℝ (fderiv ℝ g) a - fderiv ℝ (fderiv ℝ g) b‖
          ≤ ‖fderiv ℝ (fderiv ℝ g) a‖ + ‖fderiv ℝ (fderiv ℝ g) b‖ := norm_sub_le _ _
        _ ≤ _ := by linarith [hD2 a, hD2 b]
    exact rpow_interp_bound hδ₀ hδ₁ hh (by positivity) (norm_nonneg _) hlip hsup
  exact ⟨hcd, hnn, hle1, hD1, hD2, hH0, hH2⟩

end LatticeBounds

/-! ### Global Neumann-Flat Partition of Unity Package -/

section PartitionPackage

variable {n : ℕ}

/-- A scale-$r$ Neumann-flat partition of unity on a smooth $C^{2,\delta}$ Neumann domain $D$,
pairing interior and boundary partition pieces $(\eta_0, \{\eta_j\})$ with larger cutoffs
$(\zeta_0, \{\zeta_j\})$ and straightened boundary charts $\{\Phi_j\}$. -/
structure NeumannPartition (δ : ℝ) (D : GaussGreenBundle n)
    (ρ₁ K₂ K_δ K₂_inv K_δ_inv r : ℝ) where
  /-- Finite index set $J_{\mathrm{bdry}} \subset \mathbb{Z}^n$ of active boundary charts. -/
  bdryIdx : Finset (Fin n → ℤ)
  /-- Boundary basepoint $z_j \in \partial\Omega$ associated with lattice index $j$. -/
  center : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)
  /-- Straightened boundary chart $\Phi_j$ centered at `center j`. -/
  chart : (j : Fin n → ℤ) →
    StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv (center j)
  /-- Interior partition piece $\eta_0$ supported away from $\partial\Omega$. -/
  eta0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Interior cutoff $\zeta_0$ equal to $1$ on $\mathrm{tsupport}(\eta_0)$ with support in
  $\Omega$. -/
  zeta0 : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Boundary partition piece $\eta_j$ associated with index $j$. -/
  eta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Neumann-flat boundary cutoff $\zeta_j$ equal to $1$ on $\mathrm{tsupport}(\eta_j)$. -/
  zeta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Uniform $r$-independent Hölder constant for $\eta_j$ (scaled by $r^{-\delta}$). -/
  etaHolderConst : ℝ
  /-- Uniform $r$-dependent $C^\delta$ constant for $\eta_0$. -/
  eta0HolderConst : ℝ
  /-- Uniform $r$-dependent $C^{2,\delta}$ constant for $\zeta_0$. -/
  zeta0Const : ℝ
  /-- Uniform $r$-dependent $C^{2,\delta}$ constant for every $\zeta_j$. -/
  zetaConst : ℝ
  /-- Uniform $r$-independent pair-overlap bound for pairs at distance $\le r$. -/
  overlapPair : ℕ
  etaHolderConst_nonneg : 0 ≤ etaHolderConst
  eta0HolderConst_nonneg : 0 ≤ eta0HolderConst
  zeta0Const_nonneg : 0 ≤ zeta0Const
  zetaConst_nonneg : 0 ≤ zetaConst
  center_mem : ∀ j, center j ∈ D.boundarySet
  contDiff_eta0 : ContDiff ℝ 2 eta0
  contDiff_zeta0 : ContDiff ℝ 2 zeta0
  contDiff_eta : ∀ j, ContDiff ℝ 2 (eta j)
  contDiff_zeta : ∀ j, ContDiff ℝ 2 (zeta j)
  eta0_nonneg : ∀ x, 0 ≤ eta0 x
  eta0_le_one : ∀ x, eta0 x ≤ 1
  zeta0_nonneg : ∀ x, 0 ≤ zeta0 x
  zeta0_le_one : ∀ x, zeta0 x ≤ 1
  eta_nonneg : ∀ j x, 0 ≤ eta j x
  eta_le_one : ∀ j x, eta j x ≤ 1
  zeta_nonneg : ∀ j x, 0 ≤ zeta j x
  zeta_le_one : ∀ j x, zeta j x ≤ 1
  sum_eta_eq_one : ∀ x ∈ closure D.interiorSet, eta0 x + ∑ j ∈ bdryIdx, eta j x = 1
  zeta0_eq_one_on_tsupport : ∀ x ∈ tsupport eta0, zeta0 x = 1
  tsupport_eta0_subset : tsupport eta0 ⊆ D.interiorSet
  tsupport_zeta0_subset : tsupport zeta0 ⊆ D.interiorSet
  zeta_eq_one_on_tsupport : ∀ j ∈ bdryIdx, ∀ x ∈ tsupport (eta j), zeta j x = 1
  tsupport_eta_inv_subset : ∀ j ∈ bdryIdx, ∀ x ∈ tsupport (eta j), ‖(chart j).invFun x‖ ≤ r / 2
  tsupport_zeta_inv_subset : ∀ j ∈ bdryIdx, ∀ x ∈ tsupport (zeta j),
    ‖(chart j).invFun x‖ ≤ Real.sqrt 2 * r
  tsupport_zeta_dist_center : ∀ j ∈ bdryIdx, ∀ x ∈ tsupport (zeta j), ‖x - center j‖ ≤ 3 * r
  zeta0_neumann : ∀ x ∈ D.boundarySet, ⟪gradient zeta0 x, D.outwardNormal x⟫_ℝ = 0
  zeta_neumann : ∀ j ∈ bdryIdx, ∀ x ∈ D.boundarySet,
    ⟪gradient (zeta j) x, D.outwardNormal x⟫_ℝ = 0
  hold_eta : ∀ j a b, |eta j a - eta j b| ≤ etaHolderConst * r⁻¹ ^ δ * ‖a - b‖ ^ δ
  hold_eta0 : ∀ a b, |eta0 a - eta0 b| ≤ eta0HolderConst * ‖a - b‖ ^ δ
  norm_fderiv_zeta0 : ∀ x, ‖fderiv ℝ zeta0 x‖ ≤ zeta0Const
  norm_fderiv2_zeta0 : ∀ x, ‖fderiv ℝ (fderiv ℝ zeta0) x‖ ≤ zeta0Const
  hold_fderiv2_zeta0 : ∀ a b,
    ‖fderiv ℝ (fderiv ℝ zeta0) a - fderiv ℝ (fderiv ℝ zeta0) b‖ ≤ zeta0Const * ‖a - b‖ ^ δ
  norm_fderiv_zeta : ∀ j x, ‖fderiv ℝ (zeta j) x‖ ≤ zetaConst
  norm_fderiv2_zeta : ∀ j x, ‖fderiv ℝ (fderiv ℝ (zeta j)) x‖ ≤ zetaConst
  hold_fderiv2_zeta : ∀ j a b,
    ‖fderiv ℝ (fderiv ℝ (zeta j)) a - fderiv ℝ (fderiv ℝ (zeta j)) b‖ ≤ zetaConst * ‖a - b‖ ^ δ
  overlap_pair : ∀ a b : EuclideanSpace ℝ (Fin n), ‖a - b‖ ≤ r →
    ∃ S : Finset (Fin n → ℤ), S ⊆ bdryIdx ∧ S.card ≤ overlapPair ∧
      ∀ j ∈ bdryIdx, (a ∈ tsupport (zeta j) ∨ b ∈ tsupport (zeta j)) → j ∈ S

private lemma isPreconnected_subset_open_of_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {U S : Set E} (hU : IsOpen U) (hS : IsPreconnected S)
    (hmeet : (S ∩ closure U).Nonempty) (hdisj : Disjoint S (frontier U)) :
    S ⊆ U := by
  obtain ⟨x₀, hx₀S, hx₀cl⟩ := hmeet
  have hx₀U : x₀ ∈ U := by
    by_contra hnot
    exact hdisj.le_bot ⟨hx₀S, ⟨hx₀cl, by rwa [hU.interior_eq]⟩⟩
  have hcov : S ⊆ U ∪ (closure U)ᶜ := by
    intro x hx
    by_cases hmem : x ∈ U
    · exact Or.inl hmem
    · refine Or.inr fun hcl ↦ hdisj.le_bot ⟨hx, ⟨hcl, by rwa [hU.interior_eq]⟩⟩
  exact hS.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
    (Set.disjoint_iff.mpr fun x ⟨hxU, hxcompl⟩ ↦ hxcompl (subset_closure hxU))
    hcov ⟨x₀, hx₀S, hx₀U⟩

private lemma boundarySet_nonempty {δ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain δ D) : D.boundarySet.Nonempty := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hD.two_le_dim
  obtain ⟨x₀, hx₀⟩ := hD.nonempty
  obtain ⟨R, hR⟩ := hD.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let y₀ : EuclideanSpace ℝ (Fin n) := (max R 0 + 1) • verticalBasisVec hn
  have hy₀_not : y₀ ∉ D.interiorSet := fun hmem ↦ by
    have hbd := hR hmem
    rw [mem_closedBall_zero_iff] at hbd
    have hvb : ‖verticalBasisVec hn‖ = 1 := by
      have hsq := norm_sq_euclideanSplitJoin hn (tangentialCoord (verticalBasisVec hn))
        (verticalCoord (verticalBasisVec hn))
      rw [euclideanSplitJoin_tangentialCoord_verticalCoord, tangentialCoord_verticalBasisVec,
        verticalCoord_verticalBasisVec, norm_zero] at hsq
      nlinarith [norm_nonneg (verticalBasisVec hn)]
    have hnorm : ‖y₀‖ = max R 0 + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hvb, mul_one]
    linarith [le_max_left R 0]
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, hD.boundarySet_eq] at hempty
  have hsub : (univ : Set (EuclideanSpace ℝ (Fin n))) ⊆ D.interiorSet :=
    isPreconnected_subset_open_of_disjoint_frontier hD.isOpen isPreconnected_univ
      ⟨x₀, mem_univ x₀, subset_closure hx₀⟩ (by rw [hempty]; exact disjoint_empty _)
  exact hy₀_not (hsub (mem_univ y₀))

/-- Every smooth $C^{2,\delta}$ Neumann domain admits a scale-$r$ Neumann-flat partition of unity
for every $0 < r \le \min(1, \rho_1 / 4)$, with `etaHolderConst` and `overlapPair` strictly
independent of $r$. -/
theorem exists_neumannPartition {δ : ℝ} {D : GaussGreenBundle n}
    (hD : IsSmoothNeumannDomain δ D)
    {ρ₁ K₂ K_δ K₂_inv K_δ_inv : ℝ} (hK₂i : 0 ≤ K₂_inv) (hKδi : 0 ≤ K_δ_inv)
    (hcharts : ∀ z₀ ∈ D.boundarySet,
      Nonempty (StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv z₀)) :
    ∃ (C_eta : ℝ) (N_pair : ℕ), 0 ≤ C_eta ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → 4 * r ≤ ρ₁ →
        ∃ P : NeumannPartition δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv r,
          P.etaHolderConst = C_eta ∧ P.overlapPair = N_pair := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hD.two_le_dim
  have hδ₀ : 0 < δ := hD.theta_pos
  have hδ₁ : δ ≤ 1 := hD.theta_lt_one.le
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsqrt_ge : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  let C_eta : ℝ := 2 * latticeBumpConst n * (32 * Real.sqrt n)
  let K_pair : ℕ := ⌈160 * Real.sqrt n⌉₊ + 1
  let N_pair : ℕ := (2 * K_pair + 1) ^ n
  have hC_eta_nn : 0 ≤ C_eta := by
    have := one_le_latticeBumpConst n; positivity
  refine ⟨C_eta, N_pair, hC_eta_nn, fun r hr hr₁ h4r ↦ ?_⟩
  let h : ℝ := r / (32 * Real.sqrt n)
  have hh : 0 < h := div_pos hr (by positivity)
  have hh_sqrt : h * Real.sqrt n = r / 32 := by
    dsimp only [h]; field_simp
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R_Ω : ℝ := max R₀ 0
  have hcl_sub : closure D.interiorSet ⊆ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_Ω :=
    closure_minimal (hR₀.trans (closedBall_subset_closedBall (le_max_left R₀ 0)))
      isClosed_closedBall
  let M_h : ℕ := ⌈(R_Ω + r) / h⌉₊ + 1
  let J_all : Finset (Fin n → ℤ) := latticeCube n h M_h 0
  let pCov : (Fin n → ℤ) → Prop :=
    fun j ↦ ∃ x ∈ closure D.interiorSet, ‖x - scaledLatticeCenter h j‖ ≤ r / 32
  let J_cover : Finset (Fin n → ℤ) := @Finset.filter _ pCov (Classical.decPred pCov) J_all
  let pBdry : (Fin n → ℤ) → Prop :=
    fun j ↦ ∃ z ∈ D.boundarySet, ‖z - scaledLatticeCenter h j‖ ≤ r / 8
  let J_bdry : Finset (Fin n → ℤ) := @Finset.filter _ pBdry (Classical.decPred pBdry) J_cover
  let J_int : Finset (Fin n → ℤ) :=
    @Finset.filter _ (fun j ↦ ¬ pBdry j) (Classical.decPred _) J_cover
  let nbhd : (Fin n → ℤ) → Finset (Fin n → ℤ) :=
    fun j ↦ Fintype.piFinset fun i ↦ Finset.Icc (j i - 1) (j i + 1)
  let J_int_plus : Finset (Fin n → ℤ) := J_int.biUnion nbhd
  obtain ⟨z_def, hz_def⟩ := boundarySet_nonempty hD
  let center : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) := fun j ↦
    @dite _ (pBdry j) (Classical.dec (pBdry j)) (fun hp ↦ Classical.choose hp) (fun _ ↦ z_def)
  have hcenter_mem : ∀ j, center j ∈ D.boundarySet := fun j ↦ by
    dsimp only [center]
    split_ifs with hp
    · exact (Classical.choose_spec hp).1
    · exact hz_def
  have hcenter_dist : ∀ j ∈ J_bdry, ‖center j - scaledLatticeCenter h j‖ ≤ r / 8 := fun j hj ↦ by
    have hp : pBdry j := (@Finset.mem_filter _ pBdry (Classical.decPred pBdry) J_cover j).mp hj |>.2
    dsimp only [center]
    split_ifs
    exact (Classical.choose_spec hp).2
  let chart : (j : Fin n → ℤ) →
      StraightenedBoundaryChart δ D ρ₁ K₂ K_δ K₂_inv K_δ_inv (center j) :=
    fun j ↦ Classical.choice (hcharts (center j) (hcenter_mem j))
  let eta0 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ j ∈ J_int, scaledLatticeBump h j x
  let zeta0 : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ∑ k ∈ J_int_plus, scaledLatticeBump h k x
  let eta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ := fun j x ↦ scaledLatticeBump h j x
  let zeta : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j x ↦ straightenedCutoff hn (chart j) r x
  obtain ⟨heta0_cd, heta0_nn, heta0_le1, _, _, heta0_H0, _⟩ :=
    sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh J_int
  obtain ⟨hzeta0_cd, hzeta0_nn, hzeta0_le1, hzeta0_D1, hzeta0_D2, _, hzeta0_H2⟩ :=
    sum_scaledLatticeBump_bounds hδ₀ hδ₁ hh J_int_plus
  let C_eta0 : ℝ := 2 * (7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ δ
  let C_zeta0 : ℝ := max ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹)
    (max ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2)
      (2 * ((7 : ℝ) ^ n * latticeBumpConst n * h⁻¹ ^ 2) * h⁻¹ ^ δ))
  let B_rect := max (radialBumpConst (n - 1)) (radialBumpConst 1)
  let C_zeta : ℝ := 64 * B_rect ^ 2 * r⁻¹ ^ 3 * (1 + K₂_inv + K_δ_inv)
  have hB_nn : 0 ≤ latticeBumpConst n := by linarith [one_le_latticeBumpConst n]
  have hBrect_nn : 0 ≤ B_rect := by
    linarith [one_le_radialBumpConst 1, le_max_right (radialBumpConst (n - 1)) (radialBumpConst 1)]
  have hsum_eq : ∀ x ∈ closure D.interiorSet, eta0 x + ∑ j ∈ J_bdry, eta j x = 1 := by
    intro x hx
    have hsplit : ∑ j ∈ J_int, scaledLatticeBump h j x + ∑ j ∈ J_bdry, scaledLatticeBump h j x =
        ∑ j ∈ J_cover, scaledLatticeBump h j x := by
      rw [add_comm]
      exact @Finset.sum_filter_add_sum_filter_not _ _ _ J_cover pBdry
        (Classical.decPred pBdry) (Classical.decPred _) (fun j ↦ scaledLatticeBump h j x)
    change ∑ j ∈ J_int, scaledLatticeBump h j x + ∑ j ∈ J_bdry, scaledLatticeBump h j x = 1
    rw [hsplit]
    have hsum1 := hasSum_latticeBump_sub (h⁻¹ • x)
    have hout : ∀ j ∉ J_cover, scaledLatticeBump h j x = 0 := fun j hj ↦ by
      by_contra hne
      apply hj
      refine (@Finset.mem_filter _ pCov (Classical.decPred pCov) J_all j).mpr ⟨?_, x, hx, ?_⟩
      · have hxc : ‖x - scaledLatticeCenter h j‖ ≤ r / 32 := by
          rw [← hh_sqrt]
          exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hne
        have hx0 : ‖x‖ ≤ R_Ω := by simpa [mem_closedBall_zero_iff] using hcl_sub hx
        have h0c : ‖(0 : EuclideanSpace ℝ (Fin n)) - scaledLatticeCenter h j‖ ≤ R_Ω + r := by
          rw [zero_sub, norm_neg]
          have htri : ‖scaledLatticeCenter h j‖ ≤ ‖x‖ + ‖x - scaledLatticeCenter h j‖ := by
            simpa [sub_sub_cancel] using norm_sub_le x (x - scaledLatticeCenter h j)
          linarith
        have hM_ge : (R_Ω + r) / h + 1 ≤ (M_h : ℝ) := by
          dsimp only [M_h]; push_cast; linarith [Nat.le_ceil ((R_Ω + r) / h)]
        exact mem_latticeCube_of_norm_sub_le hh h0c hM_ge
      · rw [← hh_sqrt]
        exact norm_sub_center_le_of_scaledLatticeBump_ne_zero hh hne
    exact (hasSum_sum_of_ne_finset_zero hout).unique hsum1
  have hzeta0_one : ∀ x ∈ tsupport eta0, zeta0 x = 1 := by
    have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | zeta0 x = 1} :=
      isClosed_eq hzeta0_cd.continuous continuous_const
    refine closure_minimal (fun x hx ↦ ?_) hclosed
    have hne : ∑ j ∈ J_int, scaledLatticeBump h j x ≠ 0 := hx
    obtain ⟨j₀, hj₀, hj₀_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hout : ∀ k ∉ J_int_plus, scaledLatticeBump h k x = 0 := fun k hk ↦ by
      by_contra hkne
      apply hk
      refine Finset.mem_biUnion.mpr ⟨j₀, hj₀, ?_⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have habs := abs_sub_le_one_of_latticeBump_mul_ne_zero (mul_ne_zero hj₀_ne hkne) i
      rw [abs_le] at habs
      omega
    exact (hasSum_sum_of_ne_finset_zero hout).unique (hasSum_latticeBump_sub (h⁻¹ • x))
  have hball_int : ∀ j ∈ J_int, closedBall (scaledLatticeCenter h j) (r / 8) ⊆ D.interiorSet := by
    intro j hj
    have hj' := (@Finset.mem_filter _ (fun j ↦ ¬ pBdry j) (Classical.decPred _) J_cover j).mp hj
    have hjcov : j ∈ J_cover := hj'.1
    have hnot : ¬ pBdry j := hj'.2
    obtain ⟨x₀, hx₀, hx₀_dist⟩ :=
      ((@Finset.mem_filter _ pCov (Classical.decPred pCov) J_all j).mp hjcov).2
    refine isPreconnected_subset_open_of_disjoint_frontier hD.isOpen
      (convex_closedBall _ _).isPreconnected ⟨x₀, ?_, hx₀⟩ ?_
    · rw [mem_closedBall, dist_eq_norm]; linarith
    · rw [Set.disjoint_left]
      intro z hz_ball hz_fr
      rw [← hD.boundarySet_eq] at hz_fr
      rw [mem_closedBall, dist_eq_norm] at hz_ball
      exact hnot ⟨z, hz_fr, hz_ball⟩
  have htsupp_zeta0_sub : tsupport zeta0 ⊆ D.interiorSet := by
    have hsub_u : tsupport zeta0 ⊆ ⋃ k ∈ J_int_plus, tsupport (scaledLatticeBump h k) := by
      refine closure_minimal (fun x hx ↦ ?_)
        (isClosed_biUnion_finset fun k _ ↦ isClosed_tsupport _)
      obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact Set.mem_biUnion hk (subset_tsupport _ hkne)
    intro x hx
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.mp (hsub_u hx)
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    have hxk_d : ‖x - scaledLatticeCenter h k‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_mem_tsupport_scaledLatticeBump hh hxk
    have hkc_d : ‖scaledLatticeCenter h k - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt, scaledLatticeCenter, scaledLatticeCenter, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_pos hh]
      refine mul_le_mul_of_nonneg_left ?_ hh.le
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      calc ∑ i : Fin n, ‖(latticePoint k - latticePoint j) i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi := Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hkj) i)
            have habs : |(k i : ℝ) - (j i : ℝ)| ≤ 1 := by
              rw [abs_le]
              constructor <;> exact_mod_cast (by omega : _)
            rw [PiLp.sub_apply, latticePoint_apply, latticePoint_apply, Real.norm_eq_abs]
            nlinarith [abs_nonneg ((k i : ℝ) - (j i : ℝ))]
        _ = (n : ℝ) := by simp
    have hxj : x ∈ closedBall (scaledLatticeCenter h j) (r / 8) := by
      rw [mem_closedBall, dist_eq_norm]
      have htri : ‖x - scaledLatticeCenter h j‖ ≤
          ‖x - scaledLatticeCenter h k‖ + ‖scaledLatticeCenter h k - scaledLatticeCenter h j‖ := by
        simpa [sub_add_sub_cancel] using
          norm_add_le (x - scaledLatticeCenter h k)
            (scaledLatticeCenter h k - scaledLatticeCenter h j)
      linarith
    exact hball_int j hj hxj
  have htsupp_eta0_sub : tsupport eta0 ⊆ D.interiorSet := by
    intro x hx
    have h1 := hzeta0_one x hx
    exact htsupp_zeta0_sub (subset_tsupport _ (by change zeta0 x ≠ 0; linarith))
  have hzeta0_neum : ∀ x ∈ D.boundarySet, ⟪gradient zeta0 x, D.outwardNormal x⟫_ℝ = 0 := by
    intro x hx
    have hnot : x ∉ tsupport zeta0 := fun hmem ↦ by
      have hint := htsupp_zeta0_sub hmem
      rw [hD.boundarySet_eq] at hx
      exact hx.2 (by rwa [hD.isOpen.interior_eq])
    have hev : zeta0 =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport zeta0).isOpen_compl.mem_nhds hnot] with y hy
      by_contra hne
      exact hy (subset_tsupport _ hne)
    rw [inner_gradient_eq_fderiv, hev.fderiv_eq]
    simp
  have htsupp_eta_inv : ∀ j ∈ J_bdry, ∀ x ∈ tsupport (eta j), ‖(chart j).invFun x‖ ≤ r / 2 := by
    intro j hj x hx
    have hxc : ‖x - scaledLatticeCenter h j‖ ≤ r / 32 := by
      rw [← hh_sqrt]; exact norm_sub_center_le_of_mem_tsupport_scaledLatticeBump hh hx
    have hzc : ‖center j - scaledLatticeCenter h j‖ ≤ r / 8 := hcenter_dist j hj
    have hxz : ‖x - center j‖ ≤ 5 * r / 32 := by
      have htri : ‖x - center j‖ ≤
          ‖x - scaledLatticeCenter h j‖ + ‖center j - scaledLatticeCenter h j‖ := by
        have hrew : x - center j =
            (x - scaledLatticeCenter h j) - (center j - scaledLatticeCenter h j) := by abel
        rw [hrew]; exact norm_sub_le _ _
      linarith
    have hinv := (chart j).lip_invFun x (center j)
    rw [(chart j).inv_center, sub_zero] at hinv
    linarith
  have hzeta_one : ∀ j ∈ J_bdry, ∀ x ∈ tsupport (eta j), zeta j x = 1 := fun j hj x hx ↦
    straightenedCutoff_eq_one_of_norm_inv_le hn hr (chart j) (htsupp_eta_inv j hj x hx)
  have htsupp_zeta_inv : ∀ j ∈ J_bdry, ∀ x ∈ tsupport (zeta j),
      ‖(chart j).invFun x‖ ≤ Real.sqrt 2 * r := by
    intro j _ x hx
    have hsub : tsupport (zeta j) ⊆ {y | ‖(chart j).invFun y‖ ≤ Real.sqrt 2 * r} := by
      refine closure_minimal (fun y hy ↦ ?_)
        (isClosed_le (chart j).contDiff_invFun.continuous.norm continuous_const)
      by_contra hgt
      have hgt' : Real.sqrt 2 * r < ‖(chart j).invFun y‖ :=
        not_le.mp (show ¬ ‖(chart j).invFun y‖ ≤ Real.sqrt 2 * r from hgt)
      exact hy (straightenedCutoff_eq_zero_of_sqrt_two_mul_le hn hr (chart j) hgt'.le)
    exact hsub hx
  have htsupp_zeta_dist : ∀ j ∈ J_bdry, ∀ x ∈ tsupport (zeta j), ‖x - center j‖ ≤ 3 * r := by
    intro j hj x hx
    have hinv := htsupp_zeta_inv j hj x hx
    have hlip := (chart j).lip_toFun ((chart j).invFun x) 0
    rw [(chart j).right_inv, (chart j).map_zero, sub_zero] at hlip
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hhold_eta : ∀ j a b, |eta j a - eta j b| ≤ C_eta * r⁻¹ ^ δ * ‖a - b‖ ^ δ := fun j a b ↦ by
    have hbase := abs_scaledLatticeBump_sub_le_rpow hδ₀ hδ₁ hh j a b
    have hh_inv : h⁻¹ = (32 * Real.sqrt n) * r⁻¹ := by
      dsimp only [h]; field_simp
    have hpow : h⁻¹ ^ δ ≤ (32 * Real.sqrt n) * r⁻¹ ^ δ := by
      rw [hh_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le)]
      have hge1 : 1 ≤ 32 * Real.sqrt n := by linarith
      have hle : (32 * Real.sqrt n) ^ δ ≤ 32 * Real.sqrt n := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge1 hδ₁
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (inv_nonneg.mpr hr.le) _)
    calc |eta j a - eta j b|
        ≤ 2 * latticeBumpConst n * h⁻¹ ^ δ * ‖a - b‖ ^ δ := hbase
      _ ≤ 2 * latticeBumpConst n * ((32 * Real.sqrt n) * r⁻¹ ^ δ) * ‖a - b‖ ^ δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
            (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C_eta * r⁻¹ ^ δ * ‖a - b‖ ^ δ := by dsimp only [C_eta]; ring
  have hoverlap : ∀ a b : EuclideanSpace ℝ (Fin n), ‖a - b‖ ≤ r →
      ∃ S : Finset (Fin n → ℤ), S ⊆ J_bdry ∧ S.card ≤ N_pair ∧
        ∀ j ∈ J_bdry, (a ∈ tsupport (zeta j) ∨ b ∈ tsupport (zeta j)) → j ∈ S := by
    intro a b hab
    refine ⟨J_bdry ∩ latticeCube n h K_pair a, Finset.inter_subset_left, ?_, fun j hj hmem ↦ ?_⟩
    · exact (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_latticeCube n h K_pair a)
    · refine Finset.mem_inter.mpr ⟨hj, ?_⟩
      have ha_c : ‖a - scaledLatticeCenter h j‖ ≤ 5 * r := by
        have hzc := hcenter_dist j hj
        rcases hmem with ha | hb
        · have haz := htsupp_zeta_dist j hj a ha
          have htri : ‖a - scaledLatticeCenter h j‖ ≤
              ‖a - center j‖ + ‖center j - scaledLatticeCenter h j‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (a - center j) (center j - scaledLatticeCenter h j)
          linarith
        · have hbz := htsupp_zeta_dist j hj b hb
          have htri1 : ‖a - center j‖ ≤ ‖a - b‖ + ‖b - center j‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - center j)
          have htri2 : ‖a - scaledLatticeCenter h j‖ ≤
              ‖a - center j‖ + ‖center j - scaledLatticeCenter h j‖ := by
            simpa [sub_add_sub_cancel] using
              norm_add_le (a - center j) (center j - scaledLatticeCenter h j)
          linarith
      have hK_ge : (5 * r) / h + 1 ≤ (K_pair : ℝ) := by
        have hratio : (5 * r) / h = 160 * Real.sqrt n := by
          dsimp only [h]; field_simp; ring
        rw [hratio]
        dsimp only [K_pair]
        push_cast
        linarith [Nat.le_ceil (160 * Real.sqrt n)]
      exact mem_latticeCube_of_norm_sub_le hh ha_c hK_ge
  refine ⟨{
    bdryIdx := J_bdry
    center := center
    chart := chart
    eta0 := eta0
    zeta0 := zeta0
    eta := eta
    zeta := zeta
    etaHolderConst := C_eta
    eta0HolderConst := C_eta0
    zeta0Const := C_zeta0
    zetaConst := C_zeta
    overlapPair := N_pair
    etaHolderConst_nonneg := hC_eta_nn
    eta0HolderConst_nonneg := by dsimp only [C_eta0]; positivity
    zeta0Const_nonneg := le_trans (by positivity) (le_max_left _ _)
    zetaConst_nonneg := by dsimp only [C_zeta]; positivity
    center_mem := hcenter_mem
    contDiff_eta0 := heta0_cd.of_le (by simp)
    contDiff_zeta0 := hzeta0_cd.of_le (by simp)
    contDiff_eta := fun j ↦ (contDiff_scaledLatticeBump h j).of_le (by simp)
    contDiff_zeta := fun j ↦ contDiff_straightenedCutoff hn (chart j) r
    eta0_nonneg := heta0_nn
    eta0_le_one := heta0_le1
    zeta0_nonneg := hzeta0_nn
    zeta0_le_one := hzeta0_le1
    eta_nonneg := fun j x ↦ scaledLatticeBump_nonneg h j x
    eta_le_one := fun j x ↦ scaledLatticeBump_le_one h j x
    zeta_nonneg := fun j x ↦ straightenedCutoff_nonneg hn (chart j) r x
    zeta_le_one := fun j x ↦ straightenedCutoff_le_one hn (chart j) r x
    sum_eta_eq_one := hsum_eq
    zeta0_eq_one_on_tsupport := hzeta0_one
    tsupport_eta0_subset := htsupp_eta0_sub
    tsupport_zeta0_subset := htsupp_zeta0_sub
    zeta_eq_one_on_tsupport := hzeta_one
    tsupport_eta_inv_subset := htsupp_eta_inv
    tsupport_zeta_inv_subset := htsupp_zeta_inv
    tsupport_zeta_dist_center := htsupp_zeta_dist
    zeta0_neumann := hzeta0_neum
    zeta_neumann := fun j _ x hx ↦
      straightenedCutoff_neumann hn hr (by linarith) (chart j) hx
    hold_eta := hhold_eta
    hold_eta0 := heta0_H0
    norm_fderiv_zeta0 := fun x ↦ (hzeta0_D1 x).trans (le_max_left _ _)
    norm_fderiv2_zeta0 := fun x ↦ (hzeta0_D2 x).trans ((le_max_left _ _).trans (le_max_right _ _))
    hold_fderiv2_zeta0 := fun a b ↦ (hzeta0_H2 a b).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (norm_nonneg _) _))
    norm_fderiv_zeta := fun j x ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j)).1 x
    norm_fderiv2_zeta := fun j x ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j)).2.1 x
    hold_fderiv2_zeta := fun j a b ↦
      (straightenedCutoff_c2_bounds hn hδ₀ hδ₁ hr hr₁ hK₂i hKδi (chart j)).2.2 a b
    overlap_pair := hoverlap
  }, rfl, rfl⟩

end PartitionPackage

end TauCeti.PDE
