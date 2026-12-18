module

public import PaperLib.Analysis.ParabolicEllipticSchauder.EllipticIsomorphism.Basic
public import PaperLib.Analysis.ParabolicEllipticSchauder.LocalGradientHolder
public import PaperLib.Analysis.ParabolicEllipticSchauder.NeumannWeak
public import PaperLib.Analysis.ParabolicEllipticSchauder.ReflectedCoeffs
public import PaperLib.Analysis.ParabolicEllipticSchauder.WholeSpaceUniqueness
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.Holder.Normed
public import TauCeti.Analysis.Holder.Two
public import TauCeti.Analysis.Normed.Operator.Holder
public import TauCeti.Analysis.PDE.EnergyForm.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Restriction

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Radial Smooth Cutoffs, Weak Solution Bounds, and Interior $C^{2,\theta}$ Lift

This module provides:

1. **Even radial smooth cutoffs** (`exists_radialSmoothCutoff`): constructed via
   `φ₁(‖y‖²)` so that they are $C^\infty$, supported in `closedBall 0 b`, equal to `1` on
   `closedBall 0 a`, invariant under vertical reflection `scrVertRefl`, and have vanishing
   normal derivative on `{y_m = 0}` (reused in both interior and boundary lifts).
2. **Global Hölder packaging helpers** (`holderWith_of_lipschitzWith_of_bound`,
   `holderWith_of_contDiff_hasCompactSupport`, `holderSpace_mul_of_eq_zero`) turning
   cutoffs multiplied by locally Hölder functions into elements of `HolderSpace` with
   explicit linear norm bounds.
3. **Uniqueness and a priori bounds for weak screened Neumann solutions**
   (`eq_of_isWeakScreenedNeumannSolution`,
   `norm_and_ae_abs_le_of_isWeakScreenedNeumannSolution`).
4. **Interior $C^{2,\theta}$ Schauder lift** (`exists_interior_c2Holder_lift`): on any
   interior ball `ball x₀ r` with `closedBall x₀ (4 * r) ⊆ D.interiorSet`, every weak
   screened Neumann solution agrees a.e. on `ball x₀ r` with a global `C2HolderSpace`
   function whose norm is controlled linearly by `spatialHolderNorm θ D.interiorSet g`.

## Main declarations

* `TauCeti.PDE.exists_radialSmoothCutoff`
* `TauCeti.PDE.holderWith_of_lipschitzWith_of_bound`
* `TauCeti.PDE.holderWith_of_contDiff_hasCompactSupport`
* `TauCeti.PDE.holderSpace_mul_of_eq_zero`
* `TauCeti.PDE.eq_of_isWeakScreenedNeumannSolution`
* `TauCeti.PDE.norm_and_ae_abs_le_of_isWeakScreenedNeumannSolution`
* `TauCeti.PDE.exists_interior_c2Holder_lift`
-/

public section

noncomputable section

open MeasureTheory Metric Set Topology TopologicalSpace Filter TauCeti
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped BoundedContinuousFunction

namespace TauCeti.PDE

/-! ### Even Radial Smooth Cutoffs and Global Hölder Packaging -/

section RadialCutoff

/-- Construct a smooth radial cutoff `η : ℝ^{m+1} → ℝ` equal to `1` on `closedBall 0 a`,
vanishing for `‖y‖ ≥ b`, invariant under `scrVertRefl`, and with vanishing `eLast` derivative
on the hyperplane `{verticalCoord y = 0}`. -/
theorem exists_radialSmoothCutoff {m : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ ∞ η ∧
      (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) a, η y = 1) ∧
      (∀ y, b ≤ ‖y‖ → η y = 0) ∧
      tsupport η ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) b ∧
      HasCompactSupport η ∧
      (∀ y, η (scrVertRefl m y) = η y) ∧
      (∀ y, verticalCoord y = 0 → fderiv ℝ η y (eLast m) = 0) := by
  let φ₁ : ContDiffBump (0 : ℝ) :=
    { rIn := a ^ 2
      rOut := b ^ 2
      rIn_pos := sq_pos_of_pos ha
      rIn_lt_rOut := sq_lt_sq' (by linarith) hab }
  let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ φ₁ (‖y‖ ^ 2)
  have hnsq_eq : (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2) =
      fun y ↦ ⟪y, y⟫_ℝ := by
    funext y
    exact (real_inner_self_eq_norm_sq y).symm
  have hnsq_cd : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2) := by
    rw [hnsq_eq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  have hη_cd : ContDiff ℝ ∞ η := φ₁.contDiff.comp hnsq_cd
  have hη_bd : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := fun y ↦ ⟨φ₁.nonneg, φ₁.le_one⟩
  have hη_one : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) a, η y = 1 := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy
    refine φ₁.one_of_mem_closedBall ?_
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [norm_nonneg y]) hy
  have hη_zero : ∀ y, b ≤ ‖y‖ → η y = 0 := by
    intro y hy
    refine φ₁.zero_of_le_dist ?_
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith) hy
  have hsupp_sub : Function.support η ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) b := by
    intro y hy
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    exact hy (hη_zero y hlt.le)
  have htsupp : tsupport η ⊆ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) b :=
    closure_minimal hsupp_sub isClosed_closedBall
  have hkcpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b) hsupp_sub
  have heven : ∀ y, η (scrVertRefl m y) = η y := fun y ↦ by
    simp only [η, (scrVertRefl m).norm_map]
  have hnd : ∀ y, verticalCoord y = 0 → fderiv ℝ η y (eLast m) = 0 := by
    intro y hy
    have hcomp : η ∘ scrVertRefl m = η := funext heven
    have hdiff : DifferentiableAt ℝ η y := hη_cd.differentiable (by simp) y
    have hfix : scrVertRefl m y = y := vertReflect_eq_self_of_verticalCoord_zero hy
    have hchain : HasFDerivAt (η ∘ scrVertRefl m)
        ((fderiv ℝ η y).comp (scrVertRefl m).toContinuousLinearMap) y := by
      have hd1 : HasFDerivAt η (fderiv ℝ η y) (scrVertRefl m y) := by
        rw [hfix]; exact hdiff.hasFDerivAt
      exact hd1.comp y (scrVertRefl m).toContinuousLinearMap.hasFDerivAt
    have hclm : (fderiv ℝ η y).comp (scrVertRefl m).toContinuousLinearMap = fderiv ℝ η y := by
      rw [← hchain.fderiv, hcomp]
    have heval := congrArg (fun L ↦ L (eLast m)) hclm
    change fderiv ℝ η y (scrVertRefl m (eLast m)) = fderiv ℝ η y (eLast m) at heval
    rw [vertReflect_eLast, map_neg] at heval
    linarith
  exact ⟨η, hη_cd, hη_bd, hη_one, hη_zero, htsupp, hkcpt, heven, hnd⟩

/-- A globally bounded and globally Lipschitz map is globally `α`-Hölder for every `α ≤ 1`. -/
theorem holderWith_of_lipschitzWith_of_bound {X Y : Type*}
    [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {L α : ℝ≥0} {M : ℝ} {f : X → Y}
    (hα : α ≤ 1) (hM_nn : 0 ≤ M) (hLip : LipschitzWith L f) (hM : ∀ x, ‖f x‖ ≤ M) :
    HolderWith (max L (2 * M.toNNReal)) α f := by
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hle : dist x y ≤ 1
  · have h1 : dist (f x) (f y) ≤ (L : ℝ) * dist x y := hLip.dist_le_mul x y
    have hpow : dist x y ≤ dist x y ^ (α : ℝ) := by
      by_cases h0 : dist x y = 0
      · rw [h0]
        exact Real.rpow_nonneg le_rfl _
      · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
        calc dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ dist x y ^ (α : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hpos hle (by exact_mod_cast hα)
    calc dist (f x) (f y)
        ≤ (L : ℝ) * dist x y := h1
      _ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow L.coe_nonneg
      _ ≤ ((max L (2 * M.toNNReal) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          gcongr
          exact_mod_cast le_max_left L (2 * M.toNNReal)
  · push Not at hle
    have hpow : (1 : ℝ) ≤ dist x y ^ (α : ℝ) := Real.one_le_rpow hle.le α.coe_nonneg
    have htri : dist (f x) (f y) ≤ 2 * M := by
      rw [dist_eq_norm]
      calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
        _ ≤ M + M := add_le_add (hM x) (hM y)
        _ = 2 * M := by ring
    have h2M : (2 * M : ℝ) ≤ ((max L (2 * M.toNNReal) : ℝ≥0) : ℝ) := by
      have h1 : (2 * M.toNNReal : ℝ≥0) ≤ max L (2 * M.toNNReal) := le_max_right _ _
      have h2 : ((2 * M.toNNReal : ℝ≥0) : ℝ) = 2 * M := by
        simp [Real.coe_toNNReal M hM_nn]
      rw [← h2]
      exact_mod_cast h1
    calc dist (f x) (f y)
        ≤ 2 * M := htri
      _ = (2 * M) * 1 := (mul_one _).symm
      _ ≤ ((max L (2 * M.toNNReal) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul h2M hpow zero_le_one (NNReal.coe_nonneg _)

/-- Every compactly supported $C^1$ scalar function is bounded and globally `α`-Hölder
for every `α ≤ 1`. -/
theorem holderWith_of_contDiff_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0} (hα : α ≤ 1)
    {c : E → ℝ} (hc : ContDiff ℝ 1 c) (hc_cpt : HasCompactSupport c) :
    ∃ (Mc : ℝ) (Kc : ℝ≥0), 0 ≤ Mc ∧ (∀ x, |c x| ≤ Mc) ∧ HolderWith Kc α c := by
  obtain ⟨L, hL⟩ := hc.lipschitzWith_of_hasCompactSupport hc_cpt one_ne_zero
  obtain ⟨M, hM⟩ := hc_cpt.exists_bound_of_continuous hc.continuous
  let Mc : ℝ := max 0 M
  have hMc_nn : 0 ≤ Mc := le_max_left _ _
  have hMc : ∀ x, |c x| ≤ Mc := fun x ↦
    (Real.norm_eq_abs (c x) ▸ hM x).trans (le_max_right _ _)
  have hMc_norm : ∀ x, ‖c x‖ ≤ Mc := fun x ↦ by
    simpa only [Real.norm_eq_abs] using hMc x
  exact ⟨Mc, max L (2 * Mc.toNNReal), hMc_nn, hMc,
    holderWith_of_lipschitzWith_of_bound hα hMc_nn hL hMc_norm⟩

/-- Package the product `c * f` of a globally Hölder cutoff `c` vanishing off `s` and a
bounded Hölder function `f` on `s` into `HolderSpace α X ℝ` with explicit linear norm
bound `(Mc + Kc) * Mf + Mc * Kf`. -/
theorem holderSpace_mul_of_eq_zero {X : Type*} [MetricSpace X] {α : ℝ≥0} (hα0 : 0 < α)
    {s : Set X} {c f : X → ℝ} {Mc Mf : ℝ} {Kc Kf : ℝ≥0}
    (hMc : 0 ≤ Mc) (hMf : 0 ≤ Mf)
    (hc_bd : ∀ x, |c x| ≤ Mc) (hc_hold : HolderWith Kc α c) (hc0 : ∀ x ∉ s, c x = 0)
    (hf_bd : ∀ x ∈ s, |f x| ≤ Mf) (hf_hold : HolderOnWith Kf α f s) :
    ∃ h : HolderSpace α X ℝ,
      (∀ x, h x = c x * f x) ∧
      ‖h‖ ≤ (Mc + (Kc : ℝ)) * Mf + Mc * (Kf : ℝ) := by
  have hhold : HolderWith (Mc.toNNReal * Kf + Mf.toNNReal * Kc) α (fun x ↦ c x * f x) := by
    simpa only [smul_eq_mul] using HolderWith.smul_of_eq_zero hc_hold hf_hold
      (Mc := Mc.toNNReal) (Mf := Mf.toNNReal)
      (fun x ↦ by rw [Real.norm_eq_abs, Real.coe_toNNReal _ hMc]; exact hc_bd x)
      (fun x hx ↦ by rw [Real.norm_eq_abs, Real.coe_toNNReal _ hMf]; exact hf_bd x hx)
      hc0
  have hcont : Continuous (fun x ↦ c x * f x) := hhold.continuous hα0
  have hsup : ∀ x, ‖c x * f x‖ ≤ Mc * Mf := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ s
    · exact mul_le_mul (hc_bd x) (hf_bd x hx) (abs_nonneg _) hMc
    · rw [hc0 x hx, abs_zero, zero_mul]
      exact mul_nonneg hMc hMf
  let h : HolderSpace α X ℝ :=
    HolderSpace.ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ c x * f x) hcont (Mc * Mf) hsup)
      hhold.memHolder
  have hh_eq : ∀ x, h x = c x * f x :=
    fun x ↦ HolderSpace.ofBoundedContinuousFunction_apply _ _ x
  refine ⟨h, hh_eq, ?_⟩
  have hnorm : ‖h‖ ≤ Mc * Mf + ((Mc.toNNReal * Kf + Mf.toNNReal * Kc : ℝ≥0) : ℝ) :=
    HolderSpace.norm_le_of_norm_le_of_holderWith (mul_nonneg hMc hMf)
      (fun x ↦ by rw [hh_eq x]; exact hsup x)
      (fun x y ↦ by rw [hh_eq x, hh_eq y]; exact hhold x y)
  refine hnorm.trans ?_
  simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hMc, Real.coe_toNNReal _ hMf]
  linarith

/-- On a ball `ball x₀ R`, a $C^1$ map with derivative bounded by `M` is `α`-Hölder with
explicit linear constant `M * (max (2 * R) 1) ^ (1 - α)` for `0 ≤ α ≤ 1`. -/
theorem holderOnWith_of_norm_fderiv_le_on_ball {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x₀ : E} {R M α : ℝ} (_hR : 0 < R) (hM : 0 ≤ M) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {f : E → F} (hf : ContDiffOn ℝ 1 f (ball x₀ R))
    (hfd : ∀ y ∈ ball x₀ R, ‖fderiv ℝ f y‖ ≤ M) :
    HolderOnWith (M * (max (2 * R) 1) ^ (1 - α)).toNNReal α.toNNReal f (ball x₀ R) := by
  let D₀ : ℝ := max (2 * R) 1
  have hD₀_ge1 : 1 ≤ D₀ := le_max_right _ _
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hC_nn : 0 ≤ M * D₀ ^ (1 - α) := mul_nonneg hM (Real.rpow_nonneg (by linarith) _)
  refine holderOnWith_of_norm_sub_le hC_nn fun x hx y hy ↦ ?_
  have hlip : ‖f x - f y‖ ≤ M * ‖x - y‖ := by
    have hdiff : ∀ z ∈ ball x₀ R, DifferentiableWithinAt ℝ f (ball x₀ R) z := fun z hz ↦
      (hf.differentiableOn one_ne_zero z hz)
    have hfd' : ∀ z ∈ ball x₀ R, ‖fderivWithin ℝ f (ball x₀ R) z‖ ≤ M :=
      fun z hz ↦ by rw [fderivWithin_of_isOpen isOpen_ball hz]; exact hfd z hz
    exact (convex_ball x₀ R).norm_image_sub_le_of_norm_fderivWithin_le hdiff hfd' hy hx
  rw [Real.coe_toNNReal α hα0]
  by_cases hxy : ‖x - y‖ = 0
  · rw [hxy, mul_zero] at hlip
    exact hlip.trans (mul_nonneg hC_nn (Real.rpow_nonneg (norm_nonneg _) _))
  · have hxy_pos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hxy_le : ‖x - y‖ ≤ D₀ := by
      have hx' : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      have hy' : ‖y - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hy
      have htri : ‖x - y‖ ≤ 2 * R := by
        calc ‖x - y‖ = ‖(x - x₀) - (y - x₀)‖ := by congr 1; abel
          _ ≤ ‖x - x₀‖ + ‖y - x₀‖ := norm_sub_le _ _
          _ ≤ 2 * R := by linarith
      exact htri.trans (le_max_left _ _)
    have hsplit : ‖x - y‖ = ‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α := by
      rw [← Real.rpow_add hxy_pos, sub_add_cancel, Real.rpow_one]
    calc ‖f x - f y‖ ≤ M * ‖x - y‖ := hlip
      _ = M * (‖x - y‖ ^ (1 - α) * ‖x - y‖ ^ α) := by rw [← hsplit]
      _ ≤ M * (D₀ ^ (1 - α) * ‖x - y‖ ^ α) := by gcongr
      _ = M * D₀ ^ (1 - α) * ‖x - y‖ ^ α := by ring

end RadialCutoff

/-! ### Uniqueness and A Priori Bounds for Weak Screened Neumann Solutions -/

section WeakSolutionBounds

/-- Uniqueness of weak screened Neumann solutions in $H^1(\Omega)$ for $\lambda > 0$. -/
theorem eq_of_isWeakScreenedNeumannSolution {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {lam : ℝ} (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {u₁ u₂ : W1p volume Ω 2}
    (hu₁ : IsWeakScreenedNeumannSolution lam g u₁)
    (hu₂ : IsWeakScreenedNeumannSolution lam g u₂) :
    u₁ = u₂ := by
  let w : W1p volume Ω 2 := u₁ - u₂
  let I1 : Matrix (Fin n) (Fin n) ℝ := 1
  have hw_eq : energyFormH1 (fun _ ↦ I1) 0 (fun _ ↦ lam) w w = 0 := by
    have hL : energyFormH1 (fun _ ↦ I1) (fun _ ↦ 0) (fun _ ↦ lam) u₁ w =
        energyFormH1 (fun _ ↦ I1) (fun _ ↦ 0) (fun _ ↦ lam) u₂ w :=
      (isWeakScreenedNeumannSolution_iff.mp hu₁ w).trans
        (isWeakScreenedNeumannSolution_iff.mp hu₂ w).symm
    have hsub := energyFormH1L_apply (mu := volume) (Omega := Ω)
      (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam) (memLp_top_const _)
    have h0 : energyFormH1L (mu := volume) (Omega := Ω)
        (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam)
        (memLp_top_const _) w w = 0 := by
      have hlin : energyFormH1L (mu := volume) (Omega := Ω)
          (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam)
          (memLp_top_const _) (u₁ - u₂) =
          energyFormH1L (mu := volume) (Omega := Ω)
            (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam) (memLp_top_const _) u₁ -
          energyFormH1L (mu := volume) (Omega := Ω)
            (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam) (memLp_top_const _) u₂ :=
        map_sub _ u₁ u₂
      change energyFormH1L (mu := volume) (Omega := Ω)
        (a := fun _ ↦ I1) (b := fun _ ↦ 0) (c := fun _ ↦ lam)
        (memLp_top_const _) (u₁ - u₂) w = 0
      rw [hlin, sub_apply, hsub, hsub, hL, sub_self]
    rwa [hsub] at h0
  have h1 : Integrable (fun x ↦ ‖W1p.gradient w x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (Lp.memLp (W1p.gradient w)).integrable_norm_pow two_ne_zero
  have h2 : Integrable (fun x ↦ lam * (W1p.value w x) ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hv : Integrable (fun x ↦ (W1p.value w x) ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have h := (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.value w)).aestronglyMeasurable).1 (Lp.memLp (W1p.value w))
      exact h.congr (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
    exact hv.const_mul lam
  have hself : energyFormH1 (fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ)) 0 (fun _ ↦ lam) w w =
      ‖W1p.gradient w‖ ^ 2 + lam * ‖W1p.value w‖ ^ 2 := by
    rw [energyFormH1_def]
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          energyIntegrand (1 : Matrix (Fin n) (Fin n) ℝ) 0 lam (jetField w x) (jetField w x)
        = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            (‖W1p.gradient w x‖ ^ 2 + lam * (W1p.value w x) ^ 2) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          simpa [jetField_apply] using energyIntegrand_one_zero_mass_self lam (jetField w x)
      _ = (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient w x‖ ^ 2) +
            lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), (W1p.value w x) ^ 2 := by
          rw [integral_add h1 h2, integral_const_mul]
      _ = ‖W1p.gradient w‖ ^ 2 + lam * ‖W1p.value w‖ ^ 2 := by
          rw [W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
            W1p.integral_value_sq_eq_norm_value_sq]
  have hcoer : min 1 lam * ‖w‖ ^ 2 ≤ 0 := by
    have hsq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
    have hg1 : min 1 lam * ‖W1p.gradient w‖ ^ 2 ≤ 1 * ‖W1p.gradient w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left 1 lam) (sq_nonneg _)
    have hg2 : min 1 lam * ‖W1p.value w‖ ^ 2 ≤ lam * ‖W1p.value w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right 1 lam) (sq_nonneg _)
    rw [hsq]
    nlinarith
  have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have hwnorm : ‖w‖ = 0 := by
    have hsq0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hwnorm)

/-- Every weak screened Neumann solution $u \in H^1(\Omega)$ satisfies the global $H^1$ and
a.e. $L^\infty$ bounds linear in `spatialHolderNorm θ D.interiorSet g`. -/
theorem norm_and_ae_abs_le_of_isWeakScreenedNeumannSolution {n : ℕ} {θ lam : ℝ}
    {D : GaussGreenBundle n} (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : MemSpatialHolder θ D.interiorSet g)
    {u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2}
    (hu : IsWeakScreenedNeumannSolution lam g u) :
    ‖u‖ ≤ (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal *
        spatialHolderNorm θ D.interiorSet g ∧
      ∀ᵐ x ∂volume.restrict D.interiorSet,
        |W1p.value u x| ≤ spatialHolderNorm θ D.interiorSet g / lam := by
  obtain ⟨u₀, hu₀, hnorm, hlinf⟩ := exists_isWeakScreenedNeumannSolution hD hlam hg
  have heq : u = u₀ := eq_of_isWeakScreenedNeumannSolution hlam hu hu₀
  subst heq
  exact ⟨hnorm, hlinf⟩

end WeakSolutionBounds

/-! ### Interior Cutoff Weak Identity and $C^{2,\theta}$ Lift -/

section InteriorLift

/-- Given a $C^1$ representative `u_rep` of a weak solution of `-Δ u + λ u = g` on
`ball x₀ (2 * r)` and a smooth cutoff `η` supported in `closedBall x₀ (3 / 2 * r)`, the
localized function `w₀ := η * u_rep` is globally $C^1$, compactly supported, and solves
`∫ (⟨∇ φ, ∇ w₀⟩ + w₀ φ) = ∫ H φ` against every `φ ∈ 𝓓(⊤, ℝ)`. -/
private lemma interior_cutoff_weak_pde {m : ℕ} {lam r : ℝ} (hr : 0 < r)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {g u_rep η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {uB₂ : W1p volume ⟨ball x₀ (4 * r), isOpen_ball⟩ 2}
    (hg_cont : ContinuousOn g (ball x₀ (2 * r)))
    (hweakB₂ : ∀ φ : 𝓓(⟨ball x₀ (4 * r), isOpen_ball⟩, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0 uB₂
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ (4 * r), isOpen_ball⟩ 2 φ) =
      ∫ y in ball x₀ (4 * r),
        (g y - lam * W1p.value uB₂ y) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y)
    (hu_cd1 : ContDiffOn ℝ 1 u_rep (ball x₀ (2 * r)))
    (hu_val : W1p.value uB₂ =ᵐ[volume.restrict (ball x₀ (2 * r))] u_rep)
    (hu_grad : W1p.gradient uB₂ =ᵐ[volume.restrict (ball x₀ (2 * r))]
      fun y ↦ ∇ u_rep y)
    (hη_cd : ContDiff ℝ ∞ η)
    (hη_tsupp : tsupport η ⊆ closedBall x₀ (3 / 2 * r)) :
    let w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ η x * u_rep x
    let H : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦
      η x * g x + (1 - lam) * η x * u_rep x -
        2 * (∑ i : Fin (m + 1),
          fderiv ℝ η x (EuclideanSpace.single i 1) *
            fderiv ℝ u_rep x (EuclideanSpace.single i 1)) -
        (∑ i : Fin (m + 1),
          fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)) * u_rep x
    ContDiff ℝ 1 w₀ ∧
      HasCompactSupport w₀ ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
              (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ w₀ x) +
            w₀ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
          ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            H x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  intro w₀ H
  have hsub1 : closedBall x₀ (3 / 2 * r) ⊆ ball x₀ (2 * r) :=
    closedBall_subset_ball (by linarith)
  have hsub2 : ball x₀ (2 * r) ⊆ ball x₀ (4 * r) :=
    ball_subset_ball (by linarith)
  have hη_zero_out : ∀ x, x ∉ closedBall x₀ (3 / 2 * r) → η x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport (fun hm ↦ hx (hη_tsupp hm))
  have hint_of_ball : ∀ F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContinuousOn F (ball x₀ (2 * r)) →
      (∀ x ∉ closedBall x₀ (3 / 2 * r), F x = 0) →
      Integrable F volume := by
    intro F hFc hF0
    have hcont : Continuous F := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ ball x₀ (2 * r)
      · exact hFc.continuousAt (isOpen_ball.mem_nhds hx)
      · have hnot : x ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hx (hsub1 hm)
        have hev : F =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
          exact hF0 z hz
        exact continuousAt_const.congr hev.symm
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
        fun x hx ↦ by
          by_contra hnot
          exact hx (hF0 x hnot))
  have hηi_0 : ∀ i : Fin (m + 1), ∀ x ∉ closedBall x₀ (3 / 2 * r),
      fderiv ℝ η x (EuclideanSpace.single i 1) = 0 := fun i x hx ↦ by
    have hev : η =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
      exact hη_zero_out z hz
    simp [hev.fderiv_eq]
  have hηii_0 : ∀ i : Fin (m + 1), ∀ x ∉ closedBall x₀ (3 / 2 * r),
      fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 :=
    fun i x hx ↦ by
      have hev : fderiv ℝ η =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        have hev2 : η =ᶠ[𝓝 z] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
          exact hη_zero_out w hw
        simp [hev2.fderiv_eq]
      simp [hev.fderiv_eq]
  have hw₀_cd1 : ContDiff ℝ 1 w₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball x₀ (2 * r)
    · exact (hη_cd.of_le (by simp)).contDiffAt.mul (hu_cd1.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hnotin : x ∈ (closedBall x₀ (3 / 2 * r))ᶜ := fun hm ↦ hx (hsub1 hm)
      have hev : w₀ =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnotin] with y hy
        simp [w₀, hη_zero_out y hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw₀_cpt : HasCompactSupport w₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
      (fun x hx ↦ by
        by_contra hnot
        exact hx (by simp [w₀, hη_zero_out x hnot]))
  refine ⟨hw₀_cd1, hw₀_cpt, fun φ ↦ ?_⟩
  let φf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := φ
  have hφ_cd : ContDiff ℝ ∞ φf := φ.contDiff
  let ψf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ η x * φf x
  have hψ_cd : ContDiff ℝ ∞ ψf := hη_cd.mul hφ_cd
  have hψ_tsupp : tsupport ψf ⊆ closedBall x₀ (3 / 2 * r) :=
    (tsupport_mul_subset_left (f := η) (g := φf)).trans hη_tsupp
  have hψ_cpt : HasCompactSupport ψf :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
      (subset_tsupport ψf |>.trans hψ_tsupp)
  let B₂ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ (4 * r), isOpen_ball⟩
  let ψ : 𝓓(B₂, ℝ) :=
    TestFunction.mk ψf hψ_cd hψ_cpt (hψ_tsupp.trans (hsub1.trans hsub2))
  have hψ_coe : (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = ψf := rfl
  have hB₂_eq := hweakB₂ ψ
  rw [hψ_coe, energyFormH1_def] at hB₂_eq
  -- Rewrite LHS of `hB₂_eq` to a whole-space integral.
  have hLHS_B₂ : ∫ y in ball x₀ (4 * r),
      energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0
        (jetField uB₂ y) (jetField (W1p.ofTestFunctionₗ volume B₂ 2 ψ) y) =
      ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
        matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ ψf y) (∇ u_rep y) := by
    have hstep1 : ∫ y in ball x₀ (4 * r),
        energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0
          (jetField uB₂ y) (jetField (W1p.ofTestFunctionₗ volume B₂ 2 ψ) y) =
        ∫ y in ball x₀ (2 * r),
          matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ ψf y) (∇ u_rep y) := by
      have hae_gradB₂ : W1p.gradient (W1p.ofTestFunctionₗ volume B₂ 2 ψ) =ᵐ[
          volume.restrict (ball x₀ (4 * r))] ∇ ψf := by
        rw [W1p.gradient_ofTestFunctionₗ]
        exact (gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B₂) 2 ψ).mono
          fun x hx ↦ by simpa [hψ_coe] using hx
      have hae_out : ∀ y ∈ ball x₀ (4 * r) \ ball x₀ (2 * r), ∇ ψf y = 0 := by
        intro y hy
        have hnot : y ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hy.2 (hsub1 hm)
        have hev : ψf =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
          simp [ψf, hη_zero_out z hz]
        simp [gradient, hev.fderiv_eq]
      have hcongr1 : ∫ y in ball x₀ (4 * r),
          energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) 0 0
            (jetField uB₂ y) (jetField (W1p.ofTestFunctionₗ volume B₂ 2 ψ) y) =
          ∫ y in ball x₀ (4 * r),
            matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
              (∇ ψf y) (W1p.gradient uB₂ y) := by
        refine integral_congr_ae ?_
        filter_upwards [hae_gradB₂] with y hy
        simp only [jetField_apply]
        rw [hy]
        simp
      rw [hcongr1]
      have hset : ∫ y in ball x₀ (4 * r),
          matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ ψf y) (W1p.gradient uB₂ y) =
          ∫ y in ball x₀ (2 * r),
            matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
              (∇ ψf y) (W1p.gradient uB₂ y) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_ball.nullMeasurableSet hsub2 ?_
        exact Eventually.of_forall fun y hy ↦ by simp [hae_out y hy]
      rw [hset]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad] with y hy
      rw [hy]
    rw [hstep1, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r)
    · simp [hy]
    · simp only [indicator_of_notMem hy]
      have hnot : y ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hy (hsub1 hm)
      have hev : ψf =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        simp [ψf, hη_zero_out z hz]
      have hgrad0 : ∇ ψf y = 0 := by
        simp [gradient, hev.fderiv_eq]
      simp [hgrad0]
  -- Rewrite RHS of `hB₂_eq` to a whole-space integral.
  have hRHS_B₂ : ∫ y in ball x₀ (4 * r), (g y - lam * W1p.value uB₂ y) * ψf y =
      ∫ y : EuclideanSpace ℝ (Fin (m + 1)), (η y * g y - lam * η y * u_rep y) * φf y := by
    have hset : ∫ y in ball x₀ (4 * r), (g y - lam * W1p.value uB₂ y) * ψf y =
        ∫ y in ball x₀ (2 * r), (g y - lam * u_rep y) * ψf y := by
      have h1 : ∫ y in ball x₀ (4 * r), (g y - lam * W1p.value uB₂ y) * ψf y =
          ∫ y in ball x₀ (2 * r), (g y - lam * W1p.value uB₂ y) * ψf y := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          measurableSet_ball.nullMeasurableSet hsub2 ?_
        exact Eventually.of_forall fun y hy ↦ by
          have hnot : y ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hy.2 (hsub1 hm)
          simp [ψf, hη_zero_out y hnot]
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hu_val] with y hy
      rw [hy]
    rw [hset, ← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball x₀ (2 * r)
    · simp only [indicator_of_mem hy, ψf]
      ring
    · have hnot : y ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hy (hsub1 hm)
      simp [indicator_of_notMem hy, hη_zero_out y hnot]
  have hpsi_eq : ∫ y : EuclideanSpace ℝ (Fin (m + 1)),
      matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (∇ ψf y) (∇ u_rep y) =
      ∫ y : EuclideanSpace ℝ (Fin (m + 1)), (η y * g y - lam * η y * u_rep y) * φf y := by
    rw [← hLHS_B₂, ← hRHS_B₂]
    exact hB₂_eq
  -- Integrability of the coordinate pieces.
  have hint_t1_all : ∀ i : Fin (m + 1), Integrable
      (fun x ↦ fderiv ℝ φf x (EuclideanSpace.single i 1) *
        fderiv ℝ η x (EuclideanSpace.single i 1) * u_rep x) volume := fun i ↦ by
    let ei := EuclideanSpace.single i (1 : ℝ)
    refine hint_of_ball _ ?_ (fun x hx ↦ by simp [hηi_0 i x hx])
    exact ((((hφ_cd.fderiv_right (m := 1) (by simp)).continuous.clm_apply continuous_const).mul
      ((ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp
        (hη_cd.fderiv_right (m := 1) (by simp)).continuous)).continuousOn).mul hu_cd1.continuousOn
  have hint_t3_all : ∀ i : Fin (m + 1), Integrable
      (fun x ↦ fderiv ℝ η x (EuclideanSpace.single i 1) *
        fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) volume := fun i ↦ by
    let ei := EuclideanSpace.single i (1 : ℝ)
    refine hint_of_ball _ ?_ (fun x hx ↦ by simp [hηi_0 i x hx])
    have hdu : ContinuousOn (fun y ↦ fderiv ℝ u_rep y ei) (ball x₀ (2 * r)) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp_continuousOn
        (hu_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    exact ((((ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp
      (hη_cd.fderiv_right (m := 1) (by simp)).continuous).continuousOn).mul hdu).mul
      hφ_cd.continuous.continuousOn
  have hint_t2_all : ∀ i : Fin (m + 1), Integrable
      (fun x ↦ fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) * u_rep x * φf x) volume := fun i ↦ by
    let ei := EuclideanSpace.single i (1 : ℝ)
    refine hint_of_ball _ ?_ (fun x hx ↦ by simp [hηii_0 i x hx])
    have hηii : Continuous (fun x ↦ fderiv ℝ (fderiv ℝ η) x ei ei) :=
      ((ContinuousLinearMap.apply ℝ ℝ ei).continuous.comp
        ((ContinuousLinearMap.apply ℝ
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) ei).continuous.comp
          ((hη_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)).continuous))
    exact (hηii.continuousOn.mul hu_cd1.continuousOn).mul hφ_cd.continuous.continuousOn
  -- Per-coordinate IBP for `∫ ∂_i φf * ∂_i η * u_rep`.
  have hibp_coord : ∀ i : Fin (m + 1),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          (fderiv ℝ φf x (EuclideanSpace.single i 1) *
            fderiv ℝ η x (EuclideanSpace.single i 1) * u_rep x) =
        -(∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            fderiv ℝ η x (EuclideanSpace.single i 1) *
              fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) -
        (∫ x : EuclideanSpace ℝ (Fin (m + 1)),
            fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) * u_rep x * φf x) := by
    intro i
    let ei : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i 1
    let g_i : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ φf x * fderiv ℝ η x ei
    have hηi_cd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ η x ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hη_cd.fderiv_right (m := 1) (by simp))
    have hgi_cd : ContDiff ℝ 1 g_i := (hφ_cd.of_le (by simp)).mul hηi_cd
    have hgi_tsupp : tsupport g_i ⊆ closedBall x₀ (3 / 2 * r) :=
      closure_minimal (fun x hx ↦ by
        by_contra hnot; exact hx (by simp [g_i, ei, hηi_0 i x hnot])) isClosed_closedBall
    have hgi_cpt : HasCompactSupport g_i :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
        ((subset_tsupport g_i).trans hgi_tsupp)
    obtain ⟨Lgi, hLgi⟩ := hgi_cd.lipschitzWith_of_hasCompactSupport hgi_cpt one_ne_zero
    have hibp := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume) isOpen_ball
      hu_cd1 hLgi hgi_cpt (hgi_tsupp.trans hsub1) ei
    have hld_gi : ∀ x, lineDeriv ℝ g_i x ei =
        fderiv ℝ φf x ei * fderiv ℝ η x ei +
          φf x * fderiv ℝ (fderiv ℝ η) x ei ei := fun x ↦ by
      have hdφ := (hφ_cd.differentiable (by simp) x).hasFDerivAt
      have hdη1 :=
        ((hη_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x).hasFDerivAt
      have hdηi : HasFDerivAt (fun y ↦ fderiv ℝ η y ei)
          ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ η) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ ei).hasFDerivAt.comp x hdη1
      have hdg : HasFDerivAt g_i
          (φf x • ((ContinuousLinearMap.apply ℝ ℝ ei).comp (fderiv ℝ (fderiv ℝ η) x)) +
            fderiv ℝ η x ei • fderiv ℝ φf x) x := hdφ.mul hdηi
      rw [hdg.differentiableAt.lineDeriv_eq_fderiv, hdg.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, smul_eq_mul]
      ring
    have hsplit_lhs : ∫ x, lineDeriv ℝ g_i x ei * u_rep x =
        (∫ x, fderiv ℝ φf x ei * fderiv ℝ η x ei * u_rep x) +
          ∫ x, fderiv ℝ (fderiv ℝ η) x ei ei * u_rep x * φf x := by
      have hfun : (fun x ↦ lineDeriv ℝ g_i x ei * u_rep x) =
          fun x ↦ fderiv ℝ φf x ei * fderiv ℝ η x ei * u_rep x +
            fderiv ℝ (fderiv ℝ η) x ei ei * u_rep x * φf x := by
        funext x; rw [hld_gi x]; ring
      rw [hfun, integral_add (hint_t1_all i) (hint_t2_all i)]
    have hsplit_rhs : ∫ x, g_i x * fderiv ℝ u_rep x ei =
        ∫ x, fderiv ℝ η x ei * fderiv ℝ u_rep x ei * φf x := by
      congr 1; funext x; dsimp only [g_i]; ring
    linarith [hibp, hsplit_lhs, hsplit_rhs]
  -- Pointwise difference between `⟨∇ φ, ∇ w₀⟩` and `⟨∇ ψ, ∇ u_rep⟩`.
  have hpt_grad : ∀ x,
      matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (∇ φf x) (∇ w₀ x) -
        matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (∇ ψf x) (∇ u_rep x) =
      (∑ i : Fin (m + 1),
        fderiv ℝ φf x (EuclideanSpace.single i 1) *
          fderiv ℝ η x (EuclideanSpace.single i 1) * u_rep x) -
      (∑ i : Fin (m + 1),
        fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) := by
    intro x
    by_cases hx : x ∈ ball x₀ (2 * r)
    · have hdη := (hη_cd.differentiable (by simp) x).hasFDerivAt
      have hdφ := (hφ_cd.differentiable (by simp) x).hasFDerivAt
      have hdu := ((hu_cd1.differentiableOn one_ne_zero x hx).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt
      have hdw₀ : fderiv ℝ w₀ x =
          u_rep x • fderiv ℝ η x + η x • fderiv ℝ u_rep x := by
        have h : HasFDerivAt w₀ (η x • fderiv ℝ u_rep x + u_rep x • fderiv ℝ η x) x :=
          hdη.mul hdu
        rw [h.fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      have hdψ : fderiv ℝ ψf x = φf x • fderiv ℝ η x + η x • fderiv ℝ φf x := by
        have h : HasFDerivAt ψf
            (η x • fderiv ℝ φf x + φf x • fderiv ℝ η x) x := hdη.mul hdφ
        rw [h.fderiv]; ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring
      simp only [matrixBilinearForm_one_apply, dotProduct, gradient_apply_eq_fderiv, hdw₀, hdψ,
        add_apply, smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · have hnot : x ∉ closedBall x₀ (3 / 2 * r) := fun hm ↦ hx (hsub1 hm)
      have hev_η : η =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hnot] with z hz
        exact hη_zero_out z hz
      have hev_w₀ : w₀ =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
        hev_η.mono fun z hz ↦ by simp [w₀, hz]
      have hev_ψ : ψf =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
        hev_η.mono fun z hz ↦ by simp [ψf, hz]
      have hg_w₀ : ∇ w₀ x = 0 := by simp [gradient, hev_w₀.fderiv_eq]
      have hg_ψ : ∇ ψf x = 0 := by simp [gradient, hev_ψ.fderiv_eq]
      have hf_η : fderiv ℝ η x = 0 := by simp [hev_η.fderiv_eq]
      simp [hg_w₀, hg_ψ, hf_η]
  -- Integrability of the remaining global terms.
  have hint_bil_w₀ : Integrable
      (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ φf x) (∇ w₀ x)) volume := by
    refine hint_of_ball _ ?_ (fun x hx ↦ ?_)
    · have hfun : (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ φf x) (∇ w₀ x)) = fun x ↦ ⟪∇ φf x, ∇ w₀ x⟫_ℝ := by
        funext x
        rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm]
      rw [hfun]
      exact ((contDiff_gradient (k := 0) (hφ_cd.of_le (by simp))).continuous.inner
        (contDiff_gradient (k := 0) hw₀_cd1).continuous).continuousOn
    · have hev : w₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        simp [w₀, hη_zero_out z hz]
      simp [gradient, hev.fderiv_eq]
  have hint_w₀φ : Integrable (fun x ↦ w₀ x * φf x) volume :=
    (hw₀_cd1.continuous.mul hφ_cd.continuous).integrable_of_hasCompactSupport hw₀_cpt.mul_right
  have hint_bil_ψ : Integrable
      (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ ψf x) (∇ u_rep x)) volume := by
    refine hint_of_ball _ ?_ (fun x hx ↦ ?_)
    · have hfun : (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ ψf x) (∇ u_rep x)) = fun x ↦ ⟪∇ ψf x, ∇ u_rep x⟫_ℝ := by
        funext x
        rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm]
      rw [hfun]
      have hdu : ContinuousOn (∇ u_rep) (ball x₀ (2 * r)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
          (hu_cd1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
      exact (contDiff_gradient (k := 0) (hψ_cd.of_le (by simp))).continuous.continuousOn.inner hdu
    · have hev : ψf =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        simp [ψf, hη_zero_out z hz]
      simp [gradient, hev.fderiv_eq]
  have hint_g_term : Integrable (fun x ↦ (η x * g x - lam * η x * u_rep x) * φf x) volume := by
    refine hint_of_ball _ ?_ (fun x hx ↦ by simp [hη_zero_out x hx])
    exact (((hη_cd.continuous.continuousOn.mul hg_cont).sub
      ((continuousOn_const.mul hη_cd.continuous.continuousOn).mul hu_cd1.continuousOn)).mul
      hφ_cd.continuous.continuousOn)
  -- Assemble all integrals cleanly.
  have hdiff_int : (∫ x, matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ φf x) (∇ w₀ x)) -
      (∫ x, matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ ψf x) (∇ u_rep x)) =
      (∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ φf x (EuclideanSpace.single i 1) *
          fderiv ℝ η x (EuclideanSpace.single i 1) * u_rep x) -
      (∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) := by
    rw [← integral_sub hint_bil_w₀ hint_bil_ψ,
      ← integral_finsetSum _ fun i _ ↦ hint_t1_all i,
      ← integral_finsetSum _ fun i _ ↦ hint_t3_all i,
      ← integral_sub (integrable_finsetSum _ fun i _ ↦ hint_t1_all i)
        (integrable_finsetSum _ fun i _ ↦ hint_t3_all i)]
    congr 1; funext x; exact hpt_grad x
  have hsum_ibp : (∑ i : Fin (m + 1),
      ∫ x, fderiv ℝ φf x (EuclideanSpace.single i 1) *
        fderiv ℝ η x (EuclideanSpace.single i 1) * u_rep x) =
      -(∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) -
      (∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) * u_rep x * φf x) := by
    have h1 := Finset.sum_congr (s₁ := Finset.univ) rfl
      fun i (_ : i ∈ Finset.univ) ↦ hibp_coord i
    rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hLHS_split : ∫ x, (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ φf x) (∇ w₀ x) + w₀ x * φf x) =
      (∫ x, matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        (∇ φf x) (∇ w₀ x)) + ∫ x, w₀ x * φf x :=
    integral_add hint_bil_w₀ hint_w₀φ
  have hRHS_split : ∫ x, H x * φf x =
      (∫ x, (η x * g x - lam * η x * u_rep x) * φf x) +
      (∫ x, w₀ x * φf x) -
      2 * (∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) -
      (∑ i : Fin (m + 1),
        ∫ x, fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) * u_rep x * φf x) := by
    have hfun : (fun x ↦ H x * φf x) =
        fun x ↦ ((η x * g x - lam * η x * u_rep x) * φf x + w₀ x * φf x) -
          2 * (∑ i : Fin (m + 1),
            fderiv ℝ η x (EuclideanSpace.single i 1) *
              fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) -
          (∑ i : Fin (m + 1),
            fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single i 1) * u_rep x * φf x) := by
      funext x; dsimp only [H, w₀]; simp only [sub_mul, add_mul, mul_assoc, Finset.sum_mul]; ring
    have hint_s3 := integrable_finsetSum Finset.univ fun i _ ↦ hint_t3_all i
    have hint_s2 := integrable_finsetSum Finset.univ fun i _ ↦ hint_t2_all i
    have hint_gw : Integrable
        (fun x ↦ (η x * g x - lam * η x * u_rep x) * φf x + w₀ x * φf x) volume :=
      hint_g_term.add hint_w₀φ
    have hint_2s3 : Integrable (fun x ↦ 2 * ∑ i : Fin (m + 1),
        fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) volume := hint_s3.const_mul 2
    have hint_gw2 : Integrable (fun x ↦
        ((η x * g x - lam * η x * u_rep x) * φf x + w₀ x * φf x) -
          2 * ∑ i : Fin (m + 1), fderiv ℝ η x (EuclideanSpace.single i 1) *
            fderiv ℝ u_rep x (EuclideanSpace.single i 1) * φf x) volume := hint_gw.sub hint_2s3
    rw [hfun, integral_sub hint_gw2 hint_s2, integral_sub hint_gw hint_2s3,
      integral_add hint_g_term hint_w₀φ, integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hint_t3_all i,
      integral_finsetSum _ fun i _ ↦ hint_t2_all i]
  rw [hLHS_split, hRHS_split]
  linarith [hdiff_int, hsum_ibp, hpsi_eq]

private lemma weak_pde_on_interior_ball {m : ℕ} {θ lam r : ℝ}
    {D : GaussGreenBundle (m + 1)} (hD : IsSmoothNeumannDomain θ D)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hball : closedBall x₀ (4 * r) ⊆ D.interiorSet)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : MemSpatialHolder θ D.interiorSet g)
    {u : W1p volume (⟨D.interiorSet, hD.isOpen⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) 2}
    (hu : IsWeakScreenedNeumannSolution lam g u) :
    let B₂ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ (4 * r), isOpen_ball⟩
    let hB₂_le : B₂ ≤ (⟨D.interiorSet, hD.isOpen⟩ :
        Opens (EuclideanSpace ℝ (Fin (m + 1)))) :=
      ball_subset_closedBall.trans hball
    ∀ φ : 𝓓(B₂, ℝ),
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0
          (W1p.restrictL hB₂_le u) (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
        ∫ y in ball x₀ (4 * r),
          (g y - lam * W1p.value (W1p.restrictL hB₂_le u) y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
  intro B₂ hB₂_le φ
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨D.interiorSet, hD.isOpen⟩
  let uB₂ : W1p volume B₂ 2 := W1p.restrictL hB₂_le u
  have hsub_dom : ball x₀ (4 * r) ⊆ D.interiorSet := ball_subset_closedBall.trans hball
  let φ0 : W1p0 volume B₂ 2 := ⟨W1p.ofTestFunctionₗ volume B₂ 2 φ,
    W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let φΩ : W1p0 volume Ω 2 := W1p0.extendByZeroL hB₂_le φ0
  have hres := energyFormH1_restrictL (mu := volume)
    (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 (fun _ ↦ lam) hB₂_le u φ0
  have hweak := isWeakScreenedNeumannSolution_iff.mp hu (φΩ : W1p volume Ω 2)
  have hval_ext : W1p.value (φΩ : W1p volume Ω 2) =ᵐ[volume.restrict D.interiorSet]
      (ball x₀ (4 * r)).indicator (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    have h1 := coeFn_extendByZeroLpₗᵢ ℝ (isOpen_ball (x := x₀) (ε := 4 * r)).nullMeasurableSet
      hsub_dom (W1p.value (φ0 : W1p volume B₂ 2))
    have h2 := W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₂) (p := 2) φ
    have h2' : (ball x₀ (4 * r)).indicator (W1p.value (φ0 : W1p volume B₂ 2)) =ᵐ[
        volume.restrict D.interiorSet]
        (ball x₀ (4 * r)).indicator (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hD.isOpen.measurableSet]
      have h2'' := (ae_restrict_iff' isOpen_ball.measurableSet).mp h2
      filter_upwards [h2''] with x hx _
      by_cases hxb : x ∈ ball x₀ (4 * r)
      · simp only [indicator_of_mem hxb]; exact hx hxb
      · simp [indicator_of_notMem hxb]
    filter_upwards [h1, h2'] with x hx1 hx2
    rw [W1p0.value_extendByZeroL]
    exact hx1.trans hx2
  have hrhs_eq : ∫ x in D.interiorSet, g x * W1p.value (φΩ : W1p volume Ω 2) x =
      ∫ y in ball x₀ (4 * r), g y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
    have h1 : ∫ x in D.interiorSet, g x * W1p.value (φΩ : W1p volume Ω 2) x =
        ∫ x in D.interiorSet, (ball x₀ (4 * r)).indicator
          (fun y ↦ g y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) x := by
      refine integral_congr_ae ?_
      filter_upwards [hval_ext] with x hx
      by_cases hxb : x ∈ ball x₀ (4 * r)
      · simp [hx, indicator_of_mem hxb]
      · simp [hx, indicator_of_notMem hxb]
    rw [h1, integral_indicator isOpen_ball.measurableSet,
      Measure.restrict_restrict isOpen_ball.measurableSet, inter_eq_left.mpr hsub_dom]
  have hInt_lφ : Integrable (fun y ↦ lam * W1p.value uB₂ y *
      (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) (volume.restrict (ball x₀ (4 * r))) := by
    have hInt2 : Integrable (fun y ↦ lam * W1p.value uB₂ y *
        W1p.value (W1p.ofTestFunctionₗ volume B₂ 2 φ) y)
        (volume.restrict (ball x₀ (4 * r))) :=
      ((Lp.memLp (W1p.value uB₂)).const_mul lam).integrable_mul
        (Lp.memLp (W1p.value (W1p.ofTestFunctionₗ volume B₂ 2 φ)))
    refine hInt2.congr ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₂) (p := 2) φ]
      with y hy
    rw [hy]
  have hsplit : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      0 (fun _ ↦ lam) uB₂ (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) 0 0 uB₂
        (W1p.ofTestFunctionₗ volume B₂ 2 φ) +
      ∫ y in ball x₀ (4 * r),
        lam * W1p.value uB₂ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
    let v := W1p.ofTestFunctionₗ volume B₂ 2 φ
    rw [energyFormH1_def, energyFormH1_def]
    simp only [Pi.zero_apply]
    have hInt1 : Integrable (fun y ↦ (W1p.gradient v y).ofLp ⬝ᵥ (W1p.gradient uB₂ y).ofLp)
        (volume.restrict (ball x₀ (4 * r))) := by
      refine (L2.integrable_inner (W1p.gradient uB₂) (W1p.gradient v)).congr
        (Eventually.of_forall fun y ↦ ?_)
      simp [EuclideanSpace.inner_eq_star_dotProduct]
    have hL : (∫ y in (B₂ : Set _), energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        0 lam (jetField uB₂ y) (jetField v y)) = ∫ y in ball x₀ (4 * r),
        ((W1p.gradient v y).ofLp ⬝ᵥ (W1p.gradient uB₂ y).ofLp +
          lam * W1p.value uB₂ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := B₂) (p := 2) φ]
        with y hy
      have hv : W1p.value v y = φ y := hy
      simp [jetField_apply, hv]
    have hR : (∫ y in (B₂ : Set _), energyIntegrand (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
        0 0 (jetField uB₂ y) (jetField v y)) =
        ∫ y in ball x₀ (4 * r), (W1p.gradient v y).ofLp ⬝ᵥ (W1p.gradient uB₂ y).ofLp :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by simp [jetField_apply])
    exact (hL.trans (integral_add hInt1 hInt_lφ)).trans (by rw [hR])
  have hInt_gφ : Integrable (fun y ↦ g y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y)
      (volume.restrict (ball x₀ (4 * r))) := by
    have hg_contB : ContinuousOn g (closedBall x₀ (4 * r)) :=
      (memSpatialHolder_iff.mp hg).2.2.1.mono (hball.trans subset_closure)
    exact (hg_contB.mul φ.contDiff.continuous.continuousOn).integrableOn_compact
      (isCompact_closedBall x₀ (4 * r)) |>.mono_set ball_subset_closedBall
  have hcomb : ∫ y in ball x₀ (4 * r),
      (g y - lam * W1p.value uB₂ y) * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
      (∫ y in ball x₀ (4 * r), g y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) -
      ∫ y in ball x₀ (4 * r),
        lam * W1p.value uB₂ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
    rw [← integral_sub hInt_gφ hInt_lφ]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hmain : energyFormH1 (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      0 (fun _ ↦ lam) uB₂ (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
      ∫ y in ball x₀ (4 * r), g y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y :=
    hres.trans (hweak.trans hrhs_eq)
  dsimp only [uB₂] at hmain hsplit hcomb
  linarith [hmain, hsplit, hcomb]

private lemma uniformlyEllipticOn_one {m : ℕ} (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    UniformlyEllipticOn s
      (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      1 1 :=
  uniformlyEllipticOn_iff.mpr ⟨zero_lt_one, le_rfl, fun _ _ ↦
    ⟨fun ξ ↦ by
        simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
          Matrix.toLinearMap₂'_apply', Matrix.one_mulVec, one_mul]
        have h := real_inner_self_eq_norm_sq ξ
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        exact h.ge,
     fun ξ η ↦ by
        simp only [Matrix.one_mulVec, one_mul]
        rw [dotProduct_comm, ← star_trivial ξ.ofLp,
          ← EuclideanSpace.inner_eq_star_dotProduct]
        exact abs_real_inner_le_norm ξ η⟩⟩

private lemma interior_c2_eq_cutoff {m : ℕ} {θnn : ℝ≥0} {R₀ : ℝ}
    (w : C2HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (H_hs : HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ)
    (w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (hw₀_cd1 : ContDiff ℝ 1 w₀) (hw₀_cpt : HasCompactSupport w₀)
    (hH_supp : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ → H_hs x = 0)
    (hw_pde : ∀ x,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
            fderiv ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        1 * w x = -H_hs x)
    (hw₀_weak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ w₀ x) +
          w₀ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          H_hs x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) :
    ∀ x, w x = w₀ x := by
  have hEll_1 := uniformlyEllipticOn_one (m := m) univ
  have hw_int : Integrable (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) volume := by
    have hH_bd : ∀ x, |H_hs x| ≤ ‖H_hs‖ := fun x ↦ by
      simpa only [Real.norm_eq_abs] using H_hs.norm_apply_le x
    have hw_bd : ∃ M₀ : ℝ, ∀ x, |w x| ≤ M₀ := ⟨‖w‖, fun x ↦ by
      have h := (w.toBoundedContinuousFunction.norm_coe_le_norm x).trans
        w.norm_toBoundedContinuousFunction_le
      simpa only [Real.norm_eq_abs, C2HolderSpace.toBoundedContinuousFunction_apply] using h⟩
    exact integrable_of_nondivergence_compactForcing hEll_1 zero_lt_one (norm_nonneg H_hs)
      w.contDiff_two hw_bd hH_supp hH_bd hw_pde
  let e_diff : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ w x - w₀ x
  have he_cd1 : ContDiff ℝ 1 e_diff := (w.contDiff_two.of_le one_le_two).sub hw₀_cd1
  have he_int : Integrable e_diff volume :=
    hw_int.sub (hw₀_cd1.continuous.integrable_of_hasCompactSupport hw₀_cpt)
  have he_grad_bd : ∃ M₁ : ℝ, ∀ x, ‖fderiv ℝ e_diff x‖ ≤ M₁ := by
    obtain ⟨Mw₀, hMw₀⟩ := (hw₀_cpt.fderiv ℝ).exists_bound_of_continuous
      (hw₀_cd1.continuous_fderiv one_ne_zero)
    refine ⟨‖w‖ + Mw₀, fun x ↦ ?_⟩
    have hfd : fderiv ℝ e_diff x =
        fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - fderiv ℝ w₀ x :=
      ((w.contDiff_two.differentiable (by norm_num) x).hasFDerivAt.sub
        (hw₀_cd1.differentiable one_ne_zero x).hasFDerivAt).fderiv
    rw [hfd]
    have h1 : ‖fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x‖ ≤ ‖w‖ := by
      rw [w.fderiv_eq x]
      exact (w.fderiv.norm_coe_le_norm x).trans w.norm_fderiv_le
    exact (norm_sub_le _ _).trans (add_le_add h1 (hMw₀ x))
  have he_weak : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ e_diff x) +
          ⟪(0 : EuclideanSpace ℝ (Fin (m + 1))), ∇ e_diff x⟫_ℝ *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x +
          1 * e_diff x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) = 0 := by
    intro φ
    let φf : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := φ
    let I1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1
    have hint_bil : ∀ (v : EuclideanSpace ℝ (Fin (m + 1)) → ℝ), ContDiff ℝ 1 v →
        Integrable (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ φf x) (∇ v x)) volume := fun v hv ↦ by
      have hfun : (fun x ↦ matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
          (∇ φf x) (∇ v x)) = fun x ↦ ⟪∇ φf x, ∇ v x⟫_ℝ := by
        funext x
        rw [matrixBilinearForm_one_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct_comm]
      rw [hfun]
      exact ((contDiff_gradient (k := 0) (φ.contDiff.of_le (by simp))).continuous.inner
        (contDiff_gradient (k := 0) hv).continuous).integrable_of_hasCompactSupport (by
          refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ ?_
          by_contra hnot
          have hev : φf =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport φf).isOpen_compl.mem_nhds hnot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hx (by simp [gradient, hev.fderiv_eq]))
    have hint_b := hint_bil (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (w.contDiff_two.of_le one_le_two)
    have hint_wφ : Integrable (fun x ↦ w x * φf x) volume :=
      (w.contDiff_two.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
        φ.hasCompactSupport.mul_left
    have hw_weak_φ : ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm I1 (∇ φf x) (∇ (w : _ → ℝ) x) + w x * φf x) =
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)), H_hs x * φf x := by
      have hibp_w := integral_matrixBilinearForm_eq_neg_nondivergence
        (A := fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ I1)
        (fun i j ↦ ⟨0, LipschitzWith.const _⟩)
        (Eventually.of_forall fun _ _ _ ↦ differentiableAt_const _)
        w.contDiff_two φ
      have hconst_d : ∀ (x : EuclideanSpace ℝ (Fin (m + 1))) (i j : Fin (m + 1)),
          fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦ I1 i j) x
            (EuclideanSpace.single i 1) = 0 := fun _ _ _ ↦ by simp
      have hbil_w : ∫ x, matrixBilinearForm I1 (∇ φf x) (∇ (w : _ → ℝ) x) =
          ∫ x, (H_hs x - w x) * φf x := by
        rw [hibp_w, ← integral_neg]
        congr 1; funext x
        simp_rw [hconst_d, zero_mul, Finset.sum_const_zero, add_zero]
        have hpx : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
              fderiv ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
            w x - H_hs x := by linarith [hw_pde x]
        dsimp only [I1]
        rw [hpx]
        change -((w x - H_hs x) * φf x) = (H_hs x - w x) * φf x
        ring
      have hint_Hφ : Integrable (fun x ↦ H_hs x * φf x) volume :=
        (H_hs.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          φ.hasCompactSupport.mul_left
      have hint_Hw : Integrable (fun x ↦ (H_hs x - w x) * φf x) volume :=
        (hint_Hφ.sub hint_wφ).congr (Eventually.of_forall fun x ↦ by
          dsimp only [Pi.sub_apply]; ring)
      rw [integral_add hint_b hint_wφ, hbil_w, ← integral_add hint_Hw hint_wφ]
      congr 1; funext x; ring
    have hint_w_sum : Integrable (fun x ↦
        matrixBilinearForm I1 (∇ φf x) (∇ (w : _ → ℝ) x) + w x * φf x) volume :=
      hint_b.add hint_wφ
    have hint_w₀_sum : Integrable
        (fun x ↦ matrixBilinearForm I1 (∇ φf x) (∇ w₀ x) + w₀ x * φf x) volume :=
      (hint_bil w₀ hw₀_cd1).add
        ((hw₀_cd1.continuous.mul φ.contDiff.continuous).integrable_of_hasCompactSupport
          hw₀_cpt.mul_right)
    have hpt_sub : ∀ x,
        matrixBilinearForm I1 (∇ φf x) (∇ e_diff x) +
          ⟪(0 : EuclideanSpace ℝ (Fin (m + 1))), ∇ e_diff x⟫_ℝ * φf x +
          1 * e_diff x * φf x =
        (matrixBilinearForm I1 (∇ φf x) (∇ (w : _ → ℝ) x) + w x * φf x) -
        (matrixBilinearForm I1 (∇ φf x) (∇ w₀ x) + w₀ x * φf x) := fun x ↦ by
      have hge : ∇ e_diff x = ∇ (w : _ → ℝ) x - ∇ w₀ x := by
        have hfd : fderiv ℝ e_diff x =
            fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x - fderiv ℝ w₀ x :=
          ((w.contDiff_two.differentiable (by norm_num) x).hasFDerivAt.sub
            (hw₀_cd1.differentiable one_ne_zero x).hasFDerivAt).fderiv
        simp only [gradient, hfd, map_sub]
      rw [hge, map_sub, inner_zero_left, zero_mul, add_zero, one_mul]
      dsimp only [e_diff]
      ring
    have hfun_eq : (fun x ↦ matrixBilinearForm I1 (∇ φf x) (∇ e_diff x) +
        ⟪(0 : EuclideanSpace ℝ (Fin (m + 1))), ∇ e_diff x⟫_ℝ * φf x +
        1 * e_diff x * φf x) =
        fun x ↦ (matrixBilinearForm I1 (∇ φf x) (∇ (w : _ → ℝ) x) + w x * φf x) -
        (matrixBilinearForm I1 (∇ φf x) (∇ w₀ x) + w₀ x * φf x) := funext hpt_sub
    rw [hfun_eq, integral_sub hint_w_sum hint_w₀_sum, hw_weak_φ, hw₀_weak φ, sub_self]
  have he_zero := eq_zero_of_weak_wholeSpace_coercive hEll_1 (fun _ _ ↦ continuous_const)
    aestronglyMeasurable_const le_rfl (Eventually.of_forall fun _ ↦ by simp)
    (by norm_num : (0 : ℝ) ^ 2 / (2 * 1) + 1 ≤ 1) he_cd1 he_int he_grad_bd he_weak
  exact fun x ↦ sub_eq_zero.mp (he_zero x)

/-- **Interior $C^{2,\theta}$ Schauder lift for weak screened Neumann solutions**: on any
interior ball `ball x₀ r` with `closedBall x₀ (4 * r) ⊆ D.interiorSet`, there exists a
uniform constant `C_loc ≥ 0` (independent of `g` and `u`) such that every weak screened
Neumann solution `u` for `g ∈ C^θ(closure Ω)` agrees a.e. on `ball x₀ r` with a global
`C2HolderSpace` function `w` with `‖w‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g`. -/
theorem exists_interior_c2Holder_lift {m : ℕ} {θ lam r : ℝ}
    {D : GaussGreenBundle (m + 1)}
    (hD : IsSmoothNeumannDomain θ D) (hlam : 0 < lam)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hr : 0 < r)
    (hball : closedBall x₀ (4 * r) ⊆ D.interiorSet) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ (g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
        MemSpatialHolder θ D.interiorSet g →
        ∀ u : W1p volume ⟨D.interiorSet, hD.isOpen⟩ 2,
          IsWeakScreenedNeumannSolution lam g u →
          ∃ w : C2HolderSpace θ.toNNReal (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
            ‖w‖ ≤ C_loc * spatialHolderNorm θ D.interiorSet g ∧
            W1p.value u =ᵐ[volume.restrict (ball x₀ r)]
              (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
  have hθ0 : 0 < θ := hD.theta_pos
  have hθ1 : θ < 1 := hD.theta_lt_one
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn < 1 := by
    change θ.toNNReal < 1
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hθ1
  have hr4 : 0 < 4 * r := by linarith
  have hsub1 : closedBall x₀ (3 / 2 * r) ⊆ ball x₀ (2 * r) :=
    closedBall_subset_ball (by linarith)
  have hsub_r : ball x₀ r ⊆ ball x₀ (2 * r) := ball_subset_ball (by linarith)
  have hsub2 : ball x₀ (2 * r) ⊆ ball x₀ (4 * r) := ball_subset_ball (by linarith)
  have hsub_dom : ball x₀ (4 * r) ⊆ D.interiorSet := ball_subset_closedBall.trans hball
  let Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨D.interiorSet, hD.isOpen⟩
  let B₂ : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨ball x₀ (4 * r), isOpen_ball⟩
  have hB₂_le : B₂ ≤ Ω := hsub_dom
  -- Stage 1: Uniform local $C^{1,\theta}$ gradient constant on `ball x₀ (4 * r)`.
  have hEll1 := uniformlyEllipticOn_one (m := m) (ball x₀ (4 * r))
  have hHold1 : HolderOnWith 0 θnn
      (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
        matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ))
      (ball x₀ (4 * r)) := by
    intro _ _ _ _; simp
  obtain ⟨C_grad, hC_grad_nn, hgrad_lift⟩ := exists_c1Holder_representative_of_weakPDE
    hθ0 hθ1 hr4 hEll1 hHold1 hlam.le (fun _ _ ↦ by rw [abs_of_pos hlam])
    (by intro _ _ _ _; simp : HolderOnWith 0 θnn (fun _ ↦ lam) (ball x₀ (4 * r)))
  -- Stage 2: Shifted smooth cutoff `η` equal to 1 on `closedBall x₀ r`, supported in `3/2 r`.
  obtain ⟨η₀, hη₀_cd, _, hη₀_one, hη₀_zero, hη₀_tsupp, _, _, _⟩ :=
    exists_radialSmoothCutoff (m := m) (a := r) (b := 3 / 2 * r) hr (by linarith)
  let η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ η₀ (x - x₀)
  have hη_cd : ContDiff ℝ ∞ η := hη₀_cd.comp (contDiff_id.sub contDiff_const)
  have hη_one : ∀ x ∈ closedBall x₀ r, η x = 1 := fun x hx ↦ by
    refine hη₀_one (x - x₀) ?_
    simpa [mem_closedBall, dist_eq_norm] using hx
  have hη_zero : ∀ x, x ∉ closedBall x₀ (3 / 2 * r) → η x = 0 := fun x hx ↦ by
    refine hη₀_zero (x - x₀) ?_
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    exact hx.le
  have hη_tsupp : tsupport η ⊆ closedBall x₀ (3 / 2 * r) :=
    closure_minimal (fun x hx ↦ by
      by_contra hnot; exact hx (hη_zero x hnot)) isClosed_closedBall
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
      ((subset_tsupport η).trans hη_tsupp)
  -- Uniform Hölder bounds on `η`, `∂_i η`, and `∂_i ∂_i η`.
  obtain ⟨Mη, Kη, hMη_nn, hMη_bd, hKη⟩ :=
    holderWith_of_contDiff_hasCompactSupport hθnn1.le (hη_cd.of_le (by simp)) hη_cpt
  have hηi_data : ∀ i : Fin (m + 1),
      ∃ (Mi : ℝ) (Ki : ℝ≥0), 0 ≤ Mi ∧
        (∀ x, |fderiv ℝ η x (EuclideanSpace.single i 1)| ≤ Mi) ∧
        HolderWith Ki θnn (fun x ↦ fderiv ℝ η x (EuclideanSpace.single i 1)) ∧
        (∀ x ∉ ball x₀ (2 * r), fderiv ℝ η x (EuclideanSpace.single i 1) = 0) := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ η x ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp (hη_cd.fderiv_right (m := 1) (by simp))
    have hzero : ∀ x ∉ closedBall x₀ (3 / 2 * r), fderiv ℝ η x ei = 0 := fun x hx ↦ by
      have hev : η =ᶠ[𝓝 x] 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
        exact hη_zero z hz
      simp [hev.fderiv_eq]
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ η x ei) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
        fun x hx ↦ by by_contra hnot; exact hx (hzero x hnot)
    obtain ⟨Mi, Ki, hMi_nn, hMi_bd, hKi⟩ :=
      holderWith_of_contDiff_hasCompactSupport hθnn1.le hcd hcpt
    exact ⟨Mi, Ki, hMi_nn, hMi_bd, hKi, fun x hx ↦ hzero x (fun hm ↦ hx (hsub1 hm))⟩
  choose Mηi Kηi hMηi_nn hMηi_bd hKηi hηi_zero using hηi_data
  have hηii_data : ∀ i : Fin (m + 1),
      ∃ (Mii : ℝ) (Kii : ℝ≥0), 0 ≤ Mii ∧
        (∀ x, |fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)| ≤ Mii) ∧
        HolderWith Kii θnn (fun x ↦ fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1)) ∧
        (∀ x ∉ ball x₀ (2 * r), fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) = 0) := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hcd : ContDiff ℝ 1 (fun x ↦ fderiv ℝ (fderiv ℝ η) x ei ei) :=
      (ContinuousLinearMap.apply ℝ ℝ ei).contDiff.comp
        ((ContinuousLinearMap.apply ℝ
          (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) ei).contDiff.comp
          ((hη_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := 1) (by simp)))
    have hzero : ∀ x ∉ closedBall x₀ (3 / 2 * r), fderiv ℝ (fderiv ℝ η) x ei ei = 0 :=
      fun x hx ↦ by
        have hev : fderiv ℝ η =ᶠ[𝓝 x] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
          have hev2 : η =ᶠ[𝓝 z] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
            exact hη_zero w hw
          simp [hev2.fderiv_eq]
        simp [hev.fderiv_eq]
    have hcpt : HasCompactSupport (fun x ↦ fderiv ℝ (fderiv ℝ η) x ei ei) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (3 / 2 * r))
        fun x hx ↦ by by_contra hnot; exact hx (hzero x hnot)
    obtain ⟨Mii, Kii, hMii_nn, hMii_bd, hKii⟩ :=
      holderWith_of_contDiff_hasCompactSupport hθnn1.le hcd hcpt
    exact ⟨Mii, Kii, hMii_nn, hMii_bd, hKii, fun x hx ↦ hzero x (fun hm ↦ hx (hsub1 hm))⟩
  choose Mηii Kηii hMηii_nn hMηii_bd hKηii hηii_zero using hηii_data
  -- Stage 3: Global elliptic isomorphism for `Δ w - w = -H` on `ℝ^{m+1}`.
  let a_id : Fin (m + 1) → Fin (m + 1) →
      HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
    fun i j ↦ HolderSpace.const (if i = j then (1 : ℝ) else 0)
  let b_zero : Fin (m + 1) → HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
    fun _ ↦ 0
  let c_neg1 : HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
    HolderSpace.const (-1 : ℝ)
  have hA_eq_one : (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ Matrix.of fun i j ↦ a_id i j x) =
      fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
    funext x; ext i j; simp [a_id, Matrix.one_apply]
  have hEll_univ : UniformlyEllipticOn univ
      (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ Matrix.of fun i j ↦ a_id i j x) 1 1 := by
    rw [hA_eq_one]
    exact uniformlyEllipticOn_one univ
  let e := c2HolderEllipticOperatorCLE hθnn0 hθnn1 zero_lt_one a_id b_zero c_neg1 hEll_univ
    (fun x ↦ by rw [HolderSpace.const_apply])
  -- Explicit uniform constant `C_loc`.
  let C_u : ℝ := (min 1 lam)⁻¹ * Real.sqrt (volume D.interiorSet).toReal
  let C_S : ℝ := C_grad * (C_u + lam⁻¹ + 2)
  let D_ball : ℝ := (max (2 * (2 * r)) 1) ^ (1 - θ)
  let C_uH : ℝ := C_S * D_ball
  let C_H : ℝ :=
    ((Mη + (Kη : ℝ)) + Mη) +
    |1 - lam| * ((Mη + (Kη : ℝ)) * lam⁻¹ + Mη * C_uH) +
    2 * (∑ i : Fin (m + 1), ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S)) +
    (∑ i : Fin (m + 1), ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH))
  have hC_u_nn : 0 ≤ C_u := mul_nonneg (inv_nonneg.mpr (le_min zero_le_one hlam.le))
    (Real.sqrt_nonneg _)
  have hC_S_nn : 0 ≤ C_S := mul_nonneg hC_grad_nn (by positivity)
  have hD_ball_nn : 0 ≤ D_ball := Real.rpow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hC_uH_nn : 0 ≤ C_uH := mul_nonneg hC_S_nn hD_ball_nn
  have hC_H_nn : 0 ≤ C_H := by
    have h1 : 0 ≤ (Mη + (Kη : ℝ)) + Mη := by positivity
    have h2 : 0 ≤ |1 - lam| * ((Mη + (Kη : ℝ)) * lam⁻¹ + Mη * C_uH) :=
      mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hlam.le))
        (mul_nonneg hMη_nn hC_uH_nn))
    have h3 : 0 ≤ 2 * (∑ i : Fin (m + 1), ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg (add_nonneg (hMηi_nn i) (Kηi i).coe_nonneg) hC_S_nn)
          (mul_nonneg (hMηi_nn i) hC_S_nn))
    have h4 : 0 ≤ ∑ i : Fin (m + 1),
        ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH) :=
      Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg (add_nonneg (hMηii_nn i) (Kηii i).coe_nonneg)
          (inv_nonneg.mpr hlam.le)) (mul_nonneg (hMηii_nn i) hC_uH_nn)
    linarith
  let C_loc : ℝ := ‖e.symm.toContinuousLinearMap‖ * C_H
  refine ⟨C_loc, mul_nonneg (norm_nonneg _) hC_H_nn, fun g hg u hu ↦ ?_⟩
  let Mg : ℝ := spatialHolderNorm θ D.interiorSet g
  have hMg_nn : 0 ≤ Mg := by
    dsimp only [Mg]; rw [spatialHolderNorm_apply]; exact ENNReal.toReal_nonneg
  obtain ⟨hu_norm, hu_linf⟩ := norm_and_ae_abs_le_of_isWeakScreenedNeumannSolution hD hlam hg hu
  let uB₂ : W1p volume B₂ 2 := W1p.restrictL hB₂_le u
  have huB₂_norm : ‖uB₂‖ ≤ C_u * Mg := (W1p.norm_restrictL_le hB₂_le u).trans hu_norm
  have huB₂_linf : ∀ᵐ y ∂volume.restrict (ball x₀ (4 * r)),
      |W1p.value uB₂ y| ≤ Mg / lam := by
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset hsub_dom hu_linf
    filter_upwards [W1p.value_restrictL_ae hB₂_le u, hsub_ae] with y h1 h2
    rwa [h1]
  have hweakB₂ := weak_pde_on_interior_ball hD hball hg hu
  -- Apply `exists_c1Holder_representative_of_weakPDE` on `ball x₀ (4 * r)`.
  have hg_bdB₂ : ∀ y ∈ ball x₀ (4 * r), |g y| ≤ Mg := fun y hy ↦
    abs_le_spatialHolderNorm hg (subset_closure (hsub_dom hy))
  have hg_holdB₂ : HolderOnWith Mg.toNNReal θnn g (ball x₀ (4 * r)) :=
    holderOnWith_of_norm_sub_le hMg_nn fun x hx y hy ↦ by
      rw [Real.norm_eq_abs, Real.coe_toNNReal θ hθ0.le]
      exact abs_sub_le_spatialHolderNorm hg (subset_closure (hsub_dom hx))
        (subset_closure (hsub_dom hy))
  obtain ⟨u_rep, hu_cd1, hu_val, hu_grad, hu_bd, hu_fderiv_bd, hu_fderiv_hold⟩ :=
    hgrad_lift (f₀ := g) (M_f := Mg) (M_u := Mg / lam) (Kf := Mg.toNNReal) (u := uB₂)
      hMg_nn (div_nonneg hMg_nn hlam.le) hg_bdB₂ hg_holdB₂ huB₂_linf hweakB₂
  have hr2_eq : 4 * r / 2 = 2 * r := by ring
  rw [hr2_eq] at hu_cd1 hu_val hu_grad hu_bd hu_fderiv_bd hu_fderiv_hold
  -- Clean linear bound `C_S * Mg` on `‖fderiv ℝ u_rep‖` and its Hölder seminorm.
  have hS_le : C_grad * (‖uB₂‖ + Mg / lam + Mg + (Mg.toNNReal : ℝ)) ≤ C_S * Mg := by
    rw [Real.coe_toNNReal Mg hMg_nn]
    have hsum : ‖uB₂‖ + Mg / lam + Mg + Mg ≤ (C_u + lam⁻¹ + 2) * Mg := by
      have : Mg / lam = lam⁻¹ * Mg := div_eq_inv_mul Mg lam
      linarith [huB₂_norm]
    calc C_grad * (‖uB₂‖ + Mg / lam + Mg + Mg)
        ≤ C_grad * ((C_u + lam⁻¹ + 2) * Mg) := mul_le_mul_of_nonneg_left hsum hC_grad_nn
      _ = C_S * Mg := by dsimp only [C_S]; ring
  have hu_fd_bd : ∀ y ∈ ball x₀ (2 * r), ‖fderiv ℝ u_rep y‖ ≤ C_S * Mg := fun y hy ↦
    (hu_fderiv_bd y hy).trans hS_le
  have hu_fd_hold : HolderOnWith (C_S * Mg).toNNReal θnn (fderiv ℝ u_rep) (ball x₀ (2 * r)) :=
    fun x hx y hy ↦ (hu_fderiv_hold x hx y hy).trans
      (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hS_le)) bot_le)
  have hu_hold : HolderOnWith (C_uH * Mg).toNNReal θnn u_rep (ball x₀ (2 * r)) := by
    have h := holderOnWith_of_norm_fderiv_le_on_ball (R := 2 * r) (M := C_S * Mg)
      (by linarith) (mul_nonneg hC_S_nn hMg_nn) hθ0.le hθ1.le hu_cd1 hu_fd_bd
    have hEq : (C_S * Mg * (max (2 * (2 * r)) 1) ^ (1 - θ)).toNNReal = (C_uH * Mg).toNNReal := by
      congr 1; dsimp only [C_uH, D_ball]; ring
    rwa [hEq] at h
  -- Cutoff weak PDE on `ℝ^{m+1}`.
  have hg_cont2 : ContinuousOn g (ball x₀ (2 * r)) :=
    (memSpatialHolder_iff.mp hg).2.2.1.mono ((hsub2.trans hsub_dom).trans subset_closure)
  obtain ⟨hw₀_cd1, hw₀_cpt, hw₀_weak⟩ := interior_cutoff_weak_pde hr hg_cont2 hweakB₂
    hu_cd1 hu_val hu_grad hη_cd hη_tsupp
  -- Package RHS `H` in `HolderSpace θnn E ℝ` with linear bound `C_H * Mg`.
  have hη_zero2 : ∀ x ∉ ball x₀ (2 * r), η x = 0 :=
    fun x hx ↦ hη_zero x fun hm ↦ hx (hsub1 hm)
  obtain ⟨H_g, hHg_eq, hHg_norm⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn hMg_nn
    hMη_bd hKη hη_zero2 (fun x hx ↦ hg_bdB₂ x (hsub2 hx)) (hg_holdB₂.mono hsub2)
  obtain ⟨H_u, hHu_eq, hHu_norm⟩ := holderSpace_mul_of_eq_zero hθnn0 hMη_nn
    (div_nonneg hMg_nn hlam.le) hMη_bd hKη hη_zero2 hu_bd hu_hold
  have hHi_ex : ∀ i : Fin (m + 1),
      ∃ Hi : HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
        (∀ x, Hi x = fderiv ℝ η x (EuclideanSpace.single i 1) *
          fderiv ℝ u_rep x (EuclideanSpace.single i 1)) ∧
        ‖Hi‖ ≤ ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S) * Mg := by
    intro i
    let ei := EuclideanSpace.single i (1 : ℝ)
    have hnorm_ei : ‖ei‖ = 1 := by simp [ei]
    have hdu_bd : ∀ x ∈ ball x₀ (2 * r), |fderiv ℝ u_rep x ei| ≤ C_S * Mg :=
      fun x hx ↦ by
        have h1 := (fderiv ℝ u_rep x).le_opNorm ei
        rw [hnorm_ei, mul_one, Real.norm_eq_abs] at h1
        exact h1.trans (hu_fd_bd x hx)
    have hdu_hold : HolderOnWith (C_S * Mg).toNNReal θnn
        (fun x ↦ fderiv ℝ u_rep x ei) (ball x₀ (2 * r)) := by
      have hL : ‖ContinuousLinearMap.apply ℝ ℝ ei‖₊ ≤ 1 := by
        rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
          simpa [hnorm_ei] using L.le_opNorm ei
      have hc := holderOnWith_clm_comp (ContinuousLinearMap.apply ℝ ℝ ei) hu_fd_hold
      exact fun x hx y hy ↦ (hc x hx y hy).trans (mul_le_mul_of_nonneg_right
        (ENNReal.coe_le_coe.mpr (mul_le_of_le_one_left bot_le hL)) bot_le)
    obtain ⟨Hi, hHi_eq, hHi_norm⟩ := holderSpace_mul_of_eq_zero hθnn0 (hMηi_nn i)
      (mul_nonneg hC_S_nn hMg_nn) (hMηi_bd i) (hKηi i) (hηi_zero i) hdu_bd hdu_hold
    refine ⟨Hi, hHi_eq, hHi_norm.trans ?_⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hC_S_nn hMg_nn)]; linarith
  choose H_i hHi_eq hHi_norm using hHi_ex
  have hHii_ex : ∀ i : Fin (m + 1),
      ∃ Hii : HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ,
        (∀ x, Hii x = fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single i 1) * u_rep x) ∧
        ‖Hii‖ ≤ ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH) * Mg := by
    intro i
    obtain ⟨Hii, hHii_eq, hHii_norm⟩ := holderSpace_mul_of_eq_zero hθnn0 (hMηii_nn i)
      (div_nonneg hMg_nn hlam.le) (hMηii_bd i) (hKηii i) (hηii_zero i) hu_bd hu_hold
    refine ⟨Hii, hHii_eq, hHii_norm.trans ?_⟩
    rw [Real.coe_toNNReal _ (mul_nonneg hC_uH_nn hMg_nn), div_eq_inv_mul]
    linarith [show (Mηii i + (Kηii i : ℝ)) * (lam⁻¹ * Mg) + Mηii i * (C_uH * Mg) =
        ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH) * Mg by ring]
  choose H_ii hHii_eq hHii_norm using hHii_ex
  let H_hs : HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ :=
    H_g + (1 - lam) • H_u - (2 : ℝ) • (∑ i : Fin (m + 1), H_i i) -
      ∑ i : Fin (m + 1), H_ii i
  have hH_apply : ∀ x, H_hs x =
      η x * g x + (1 - lam) * η x * u_rep x -
        2 * (∑ i : Fin (m + 1), fderiv ℝ η x (EuclideanSpace.single i 1) *
            fderiv ℝ u_rep x (EuclideanSpace.single i 1)) -
        (∑ i : Fin (m + 1), fderiv ℝ (fderiv ℝ η) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)) * u_rep x := fun x ↦ by
    simp only [H_hs, HolderSpace.sub_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
      HolderSpace.sum_apply, smul_eq_mul, hHg_eq, hHu_eq, hHi_eq, hHii_eq, Finset.sum_mul]
    ring
  have hH_norm : ‖H_hs‖ ≤ C_H * Mg := by
    have h1 : ‖H_g‖ ≤ ((Mη + (Kη : ℝ)) + Mη) * Mg :=
      hHg_norm.trans (by rw [Real.coe_toNNReal Mg hMg_nn]; linarith)
    have h2 : ‖(1 - lam) • H_u‖ ≤
        |1 - lam| * ((Mη + (Kη : ℝ)) * lam⁻¹ + Mη * C_uH) * Mg := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |1 - lam| * ‖H_u‖
          ≤ |1 - lam| * ((Mη + (Kη : ℝ)) * (Mg / lam) + Mη * ((C_uH * Mg).toNNReal : ℝ)) :=
            mul_le_mul_of_nonneg_left hHu_norm (abs_nonneg _)
        _ = |1 - lam| * ((Mη + (Kη : ℝ)) * lam⁻¹ + Mη * C_uH) * Mg := by
            rw [Real.coe_toNNReal _ (mul_nonneg hC_uH_nn hMg_nn), div_eq_inv_mul]; ring
    have h3 : ‖(2 : ℝ) • ∑ i : Fin (m + 1), H_i i‖ ≤
        2 * (∑ i : Fin (m + 1), ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S)) * Mg := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * ‖∑ i : Fin (m + 1), H_i i‖
          ≤ 2 * ∑ i : Fin (m + 1), ‖H_i i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
        _ ≤ 2 * ∑ i : Fin (m + 1), ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S) * Mg :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hHi_norm i) (by norm_num)
        _ = 2 * (∑ i : Fin (m + 1), ((Mηi i + (Kηi i : ℝ)) * C_S + Mηi i * C_S)) * Mg := by
            rw [← Finset.sum_mul]; ring
    have h4 : ‖∑ i : Fin (m + 1), H_ii i‖ ≤
        (∑ i : Fin (m + 1), ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH)) * Mg := by
      calc ‖∑ i : Fin (m + 1), H_ii i‖
          ≤ ∑ i : Fin (m + 1), ‖H_ii i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (m + 1), ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH) * Mg :=
            Finset.sum_le_sum fun i _ ↦ hHii_norm i
        _ = (∑ i : Fin (m + 1), ((Mηii i + (Kηii i : ℝ)) * lam⁻¹ + Mηii i * C_uH)) *
              Mg := by
            rw [← Finset.sum_mul]
    have htri : ‖H_hs‖ ≤ ‖H_g‖ + ‖(1 - lam) • H_u‖ +
        ‖(2 : ℝ) • ∑ i : Fin (m + 1), H_i i‖ + ‖∑ i : Fin (m + 1), H_ii i‖ := by
      linarith [norm_sub_le (H_g + (1 - lam) • H_u - (2 : ℝ) • ∑ i, H_i i) (∑ i, H_ii i),
        norm_sub_le (H_g + (1 - lam) • H_u) ((2 : ℝ) • ∑ i, H_i i),
        norm_add_le H_g ((1 - lam) • H_u)]
    dsimp only [C_H]; linarith
  -- Stage 4: Solve `Δ w - w = -H_hs` via `e.symm`, prove `w = w₀` by whole-space uniqueness.
  let w : C2HolderSpace θnn (EuclideanSpace ℝ (Fin (m + 1))) ℝ := e.symm (-H_hs)
  have hw_norm : ‖w‖ ≤ C_loc * Mg := by
    calc ‖w‖ = ‖e.symm.toContinuousLinearMap (-H_hs)‖ := rfl
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖-H_hs‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖e.symm.toContinuousLinearMap‖ * ‖H_hs‖ := by rw [norm_neg]
      _ ≤ ‖e.symm.toContinuousLinearMap‖ * (C_H * Mg) :=
          mul_le_mul_of_nonneg_left hH_norm (norm_nonneg _)
      _ = C_loc * Mg := by dsimp only [C_loc]; ring
  have hw_pde : ∀ x,
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j *
            fderiv ℝ (fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        1 * w x = -H_hs x := by
    intro x
    have happ := congrArg (fun f : HolderSpace θnn _ ℝ ↦ f x) (e.apply_symm_apply (-H_hs))
    rw [c2HolderEllipticOperatorCLE_apply, c2HolderEllipticOperatorL_apply,
      HolderSpace.neg_apply] at happ
    have h1 : ∀ i j : Fin (m + 1), a_id i j x =
        (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := fun i j ↦ by
      simp [a_id, Matrix.one_apply]
    have h2 : ∑ i : Fin (m + 1), b_zero i x *
        fderiv ℝ (w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x
          (EuclideanSpace.single i 1) = 0 := by
      simp [b_zero]
    have h3 : c_neg1 x = -1 := HolderSpace.const_apply (-1 : ℝ) x
    simp_rw [h1] at happ
    rw [h2, add_zero, h3] at happ; linarith
  let R₀ : ℝ := ‖x₀‖ + 2 * r
  have hH_supp : ∀ x, x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R₀ → H_hs x = 0 := by
    intro x hx
    have hnot2 : x ∉ ball x₀ (2 * r) := fun hmem ↦ hx <| by
      rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hmem
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < R₀ := by dsimp only [R₀]; linarith
    rw [hH_apply x, hη_zero2 x hnot2,
      Finset.sum_eq_zero fun i _ ↦ by rw [hηi_zero i x hnot2, zero_mul],
      Finset.sum_eq_zero fun i _ ↦ hηii_zero i x hnot2]
    ring
  let w₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ η x * u_rep x
  have hw₀_weak' : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
        (matrixBilinearForm (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
            (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) (∇ w₀ x) +
          w₀ x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x) =
        ∫ x : EuclideanSpace ℝ (Fin (m + 1)),
          H_hs x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := fun φ ↦
    (hw₀_weak φ).trans (by congr 1; funext x; rw [hH_apply x])
  have hw_eq := interior_c2_eq_cutoff w H_hs w₀ hw₀_cd1 hw₀_cpt hH_supp hw_pde hw₀_weak'
  refine ⟨w, hw_norm, ?_⟩
  have hval_r : W1p.value u =ᵐ[volume.restrict (ball x₀ r)] u_rep := by
    have h1 := ae_restrict_of_ae_restrict_of_subset (hsub_r.trans hsub2)
      (W1p.value_restrictL_ae hB₂_le u)
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub_r hu_val
    filter_upwards [h1, h2] with x hx1 hx2
    exact hx1.symm.trans hx2
  filter_upwards [hval_r, ae_restrict_mem isOpen_ball.measurableSet] with x hx hxr
  rw [hx, hw_eq x]; simp [w₀, hη_one x (ball_subset_closedBall hxr)]

end InteriorLift

end TauCeti.PDE

