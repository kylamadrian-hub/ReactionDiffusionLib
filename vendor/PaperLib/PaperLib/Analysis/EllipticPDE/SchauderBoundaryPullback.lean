module

public import PaperLib.Analysis.EllipticPDE.DomainGeometry
public import PaperLib.Analysis.EllipticPDE.NonDivergence
public import PaperLib.Analysis.EllipticPDE.DirichletHolderSpace
public import PaperLib.Analysis.EllipticPDE.HalfSpaceGeometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import TauCeti.Analysis.PDE.Ellipticity.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Boundary Chart Pullback and Local `C^{2,α}` Bootstrap

This module flattens a uniformly elliptic non-divergence operator `nonDivergenceOp a b c` in a
standardized `C^{2,α}` boundary chart `ch : C2AlphaChart (Nat.succ_pos m) Ω α`, rescales and cuts
off a classical solution vanishing on `frontier Ω` to reduce to the small-oscillation half-space
perturbation theorem (`TauCeti.PDE.exists_halfSpace_bootstrap_and_bound`), and pushes the resulting
`C^{2,α}` estimate back to physical coordinates.

## Main declarations

* `TauCeti.PDE.pullbackA`, `TauCeti.PDE.pullbackB`, `TauCeti.PDE.pullbackC`: flattened
  non-divergence operator coefficients in a boundary chart.
* `TauCeti.PDE.pullbackA_uniformlyElliptic`, `TauCeti.PDE.pullback_nonDivergenceOp_eq`,
  `TauCeti.PDE.exists_pullback_coeff_bounds`: ellipticity, operator identity, and `C^{0,α}` bounds.
* `TauCeti.PDE.pushforward_c2alpha_from_halfSpace`: pushes a half-space `DirichletC2AlphaSpace`
  bound back to `iteratedFDeriv ℝ 2 u` on `ch.subDomain (r / 2) ∩ Ω`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Metric Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### Smooth cutoff and Hölder algebra helpers -/

section Helpers

private lemma norm_single_one_pb {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma norm_fderiv_fderiv_eq_pb {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x,
    LinearIsometryEquiv.norm_map]

theorem holderOnWith_mul_real_pb {E : Type*} [NormedAddCommGroup E] {α : ℝ≥0}
    {S : Set E} {p q : E → ℝ} {Mp Hp Mq Hq : ℝ}
    (hMp : 0 ≤ Mp) (hHp : 0 ≤ Hp) (hMq : 0 ≤ Mq) (hHq : 0 ≤ Hq)
    (hp0 : ∀ x ∈ S, |p x| ≤ Mp) (hpH : HolderOnWith Hp.toNNReal α p S)
    (hq0 : ∀ x ∈ S, |q x| ≤ Mq) (hqH : HolderOnWith Hq.toNNReal α q S) :
    HolderOnWith (Mp * Hq + Hp * Mq).toNNReal α (fun x ↦ p x * q x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal _ (by positivity)]
  have hsplit : p x * q x - p y * q y = p x * (q x - q y) + (p x - p y) * q y := by ring
  rw [hsplit]
  have ht1 : |p x * (q x - q y)| ≤ Mp * Hq * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul]
    have h2 : |q x - q y| ≤ Hq * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hqH.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHq] at hd
      exact hd
    calc |p x| * |q x - q y| ≤ Mp * (Hq * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul (hp0 x hx) h2 (abs_nonneg _) hMp
      _ = Mp * Hq * ‖x - y‖ ^ (α : ℝ) := by ring
  have ht2 : |(p x - p y) * q y| ≤ Hp * Mq * ‖x - y‖ ^ (α : ℝ) := by
    rw [abs_mul]
    have h2 : |p x - p y| ≤ Hp * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hpH.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHp] at hd
      exact hd
    calc |p x - p y| * |q y| ≤ (Hp * ‖x - y‖ ^ (α : ℝ)) * Mq :=
          mul_le_mul h2 (hq0 y hy) (abs_nonneg _) (by positivity)
      _ = Hp * Mq * ‖x - y‖ ^ (α : ℝ) := by ring
  calc |p x * (q x - q y) + (p x - p y) * q y|
      ≤ |p x * (q x - q y)| + |(p x - p y) * q y| := abs_add_le _ _
    _ ≤ Mp * Hq * ‖x - y‖ ^ (α : ℝ) + Hp * Mq * ‖x - y‖ ^ (α : ℝ) := add_le_add ht1 ht2
    _ = (Mp * Hq + Hp * Mq) * ‖x - y‖ ^ (α : ℝ) := by ring

theorem holderOnWith_clm_apply_pb {E F G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {α : ℝ≥0} {S : Set E} {L : E → F →L[ℝ] G} {b : E → F} {ML HL Mb Hb : ℝ}
    (hML : 0 ≤ ML) (hHL : 0 ≤ HL) (hMb : 0 ≤ Mb) (hHb : 0 ≤ Hb)
    (hL0 : ∀ x ∈ S, ‖L x‖ ≤ ML) (hLH : HolderOnWith HL.toNNReal α L S)
    (hb0 : ∀ x ∈ S, ‖b x‖ ≤ Mb) (hbH : HolderOnWith Hb.toNNReal α b S) :
    HolderOnWith (ML * Hb + HL * Mb).toNNReal α (fun x ↦ L x (b x)) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsplit : L x (b x) - L y (b y) = L x (b x - b y) + (L x - L y) (b y) := by
    rw [map_sub, sub_apply]
    abel
  rw [hsplit]
  have ht1 : ‖L x (b x - b y)‖ ≤ ML * Hb * ‖x - y‖ ^ (α : ℝ) := by
    have h2 : ‖b x - b y‖ ≤ Hb * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hbH.dist_le hx hy
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hHb] at hd
      exact hd
    calc ‖L x (b x - b y)‖ ≤ ‖L x‖ * ‖b x - b y‖ := (L x).le_opNorm _
      _ ≤ ML * (Hb * ‖x - y‖ ^ (α : ℝ)) := mul_le_mul (hL0 x hx) h2 (norm_nonneg _) hML
      _ = ML * Hb * ‖x - y‖ ^ (α : ℝ) := by ring
  have ht2 : ‖(L x - L y) (b y)‖ ≤ HL * Mb * ‖x - y‖ ^ (α : ℝ) := by
    have h2 : ‖L x - L y‖ ≤ HL * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hLH.dist_le hx hy
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hHL] at hd
      exact hd
    calc ‖(L x - L y) (b y)‖ ≤ ‖L x - L y‖ * ‖b y‖ := (L x - L y).le_opNorm _
      _ ≤ (HL * ‖x - y‖ ^ (α : ℝ)) * Mb := mul_le_mul h2 (hb0 y hy) (norm_nonneg _) (by positivity)
      _ = HL * Mb * ‖x - y‖ ^ (α : ℝ) := by ring
  calc ‖L x (b x - b y) + (L x - L y) (b y)‖
      ≤ ‖L x (b x - b y)‖ + ‖(L x - L y) (b y)‖ := norm_add_le _ _
    _ ≤ ML * Hb * ‖x - y‖ ^ (α : ℝ) + HL * Mb * ‖x - y‖ ^ (α : ℝ) := add_le_add ht1 ht2
    _ = (ML * Hb + HL * Mb) * ‖x - y‖ ^ (α : ℝ) := by ring

private lemma holderOnWith_smul_vec_pb {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {S : Set E}
    {p : E → ℝ} {v : E → F} {Mp Hp Mv Hv : ℝ}
    (hMp : 0 ≤ Mp) (hHp : 0 ≤ Hp) (hMv : 0 ≤ Mv) (hHv : 0 ≤ Hv)
    (hp0 : ∀ x ∈ S, |p x| ≤ Mp) (hpH : HolderOnWith Hp.toNNReal α p S)
    (hv0 : ∀ x ∈ S, ‖v x‖ ≤ Mv) (hvH : HolderOnWith Hv.toNNReal α v S) :
    HolderOnWith (Mp * Hv + Hp * Mv).toNNReal α (fun x ↦ p x • v x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have hsplit : p x • v x - p y • v y = p x • (v x - v y) + (p x - p y) • v y := by
    rw [smul_sub, sub_smul]
    abel
  rw [hsplit]
  have ht1 : ‖p x • (v x - v y)‖ ≤ Mp * Hv * ‖x - y‖ ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : ‖v x - v y‖ ≤ Hv * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hvH.dist_le hx hy
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hHv] at hd
      exact hd
    calc |p x| * ‖v x - v y‖ ≤ Mp * (Hv * ‖x - y‖ ^ (α : ℝ)) :=
          mul_le_mul (hp0 x hx) h2 (norm_nonneg _) hMp
      _ = Mp * Hv * ‖x - y‖ ^ (α : ℝ) := by ring
  have ht2 : ‖(p x - p y) • v y‖ ≤ Hp * Mv * ‖x - y‖ ^ (α : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs]
    have h2 : |p x - p y| ≤ Hp * ‖x - y‖ ^ (α : ℝ) := by
      have hd := hpH.dist_le hx hy
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHp] at hd
      exact hd
    calc |p x - p y| * ‖v y‖ ≤ (Hp * ‖x - y‖ ^ (α : ℝ)) * Mv :=
          mul_le_mul h2 (hv0 y hy) (norm_nonneg _) (by positivity)
      _ = Hp * Mv * ‖x - y‖ ^ (α : ℝ) := by ring
  calc ‖p x • (v x - v y) + (p x - p y) • v y‖
      ≤ ‖p x • (v x - v y)‖ + ‖(p x - p y) • v y‖ := norm_add_le _ _
    _ ≤ Mp * Hv * ‖x - y‖ ^ (α : ℝ) + Hp * Mv * ‖x - y‖ ^ (α : ℝ) := add_le_add ht1 ht2
    _ = (Mp * Hv + Hp * Mv) * ‖x - y‖ ^ (α : ℝ) := by ring

theorem holderOnWith_finset_sum_pb {ι E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {α : ℝ≥0} {s : Finset ι} {S : Set E} {f : ι → E → F} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, HolderOnWith C.toNNReal α (f i) S) :
    HolderOnWith ((s.card : ℝ) * C).toNNReal α (fun x ↦ ∑ i ∈ s, f i x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity), ← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ s, (f i x - f i y)‖
      ≤ ∑ i ∈ s, ‖f i x - f i y‖ := norm_sum_le s _
    _ ≤ ∑ _i ∈ s, (C * ‖x - y‖ ^ (α : ℝ)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hd := (hf i hi).dist_le hx hy
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hC] at hd
        exact hd
    _ = (s.card : ℝ) * C * ‖x - y‖ ^ (α : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

theorem holderOnWith_sub_pb {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ≥0} {S : Set E} {f g : E → F} {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : HolderOnWith Cf.toNNReal α f S) (hg : HolderOnWith Cg.toNNReal α g S) :
    HolderOnWith (Cf + Cg).toNNReal α (fun x ↦ f x - g x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖f x - f y‖ ≤ Cf * ‖x - y‖ ^ (α : ℝ) := by
    have hd := hf.dist_le hx hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCf] at hd
  have h2 : ‖g x - g y‖ ≤ Cg * ‖x - y‖ ^ (α : ℝ) := by
    have hd := hg.dist_le hx hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCg] at hd
  have hsp : (f x - g x) - (f y - g y) = (f x - f y) - (g x - g y) := by abel
  rw [hsp]
  calc ‖(f x - f y) - (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_sub_le _ _
    _ ≤ Cf * ‖x - y‖ ^ (α : ℝ) + Cg * ‖x - y‖ ^ (α : ℝ) := add_le_add h1 h2
    _ = (Cf + Cg) * ‖x - y‖ ^ (α : ℝ) := by ring

theorem holderOnWith_add_pb {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {α : ℝ≥0} {S : Set E} {f g : E → F} {Cf Cg : ℝ} (hCf : 0 ≤ Cf) (hCg : 0 ≤ Cg)
    (hf : HolderOnWith Cf.toNNReal α f S) (hg : HolderOnWith Cg.toNNReal α g S) :
    HolderOnWith (Cf + Cg).toNNReal α (fun x ↦ f x + g x) S := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  have h1 : ‖f x - f y‖ ≤ Cf * ‖x - y‖ ^ (α : ℝ) := by
    have hd := hf.dist_le hx hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCf] at hd
  have h2 : ‖g x - g y‖ ≤ Cg * ‖x - y‖ ^ (α : ℝ) := by
    have hd := hg.dist_le hx hy
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hCg] at hd
  have hsp : (f x + g x) - (f y + g y) = (f x - f y) + (g x - g y) := by abel
  rw [hsp]
  calc ‖(f x - f y) + (g x - g y)‖ ≤ ‖f x - f y‖ + ‖g x - g y‖ := norm_add_le _ _
    _ ≤ Cf * ‖x - y‖ ^ (α : ℝ) + Cg * ‖x - y‖ ^ (α : ℝ) := add_le_add h1 h2
    _ = (Cf + Cg) * ‖x - y‖ ^ (α : ℝ) := by ring

/-- Smooth radial bump function supported in `closedBall 0 (3 / 4)` and equal to `1` on
`closedBall 0 (1 / 2)`. -/
@[expose] def unitBump (m : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin (m + 1))) :=
  ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩

@[simp]
theorem unitBump_rIn (m : ℕ) : (unitBump m).rIn = 1 / 2 := rfl

@[simp]
theorem unitBump_rOut (m : ℕ) : (unitBump m).rOut = 3 / 4 := rfl

theorem exists_unitBump_bounds (m : ℕ) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∀ z, |unitBump m z| ≤ B) ∧
      HolderOnWith B.toNNReal α (unitBump m) univ ∧
      (∀ z, ‖fderiv ℝ (unitBump m) z‖ ≤ B) ∧
      HolderOnWith B.toNNReal α (fderiv ℝ (unitBump m)) univ ∧
      (∀ z, ‖fderiv ℝ (fderiv ℝ (unitBump m)) z‖ ≤ B) ∧
      HolderOnWith B.toNNReal α (fderiv ℝ (fderiv ℝ (unitBump m))) univ := by
  let ζ := unitBump m
  have hcd3 : ContDiff ℝ 3 (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := ζ.contDiff
  have hts : tsupport (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = closedBall 0 (3 / 4) :=
    ζ.tsupport_eq
  have hcd1 : ContDiff ℝ 2 (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
    hcd3.fderiv_right (m := 2) (by norm_num)
  have hcd2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) :=
    hcd1.fderiv_right (m := 1) (by norm_num)
  have hc3 : Continuous
      (fderiv ℝ (fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)))) :=
    hcd2.continuous_fderiv one_ne_zero
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4))
    |>.exists_bound_of_continuousOn hcd1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4))
    |>.exists_bound_of_continuousOn hcd2.continuous.continuousOn
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4))
    |>.exists_bound_of_continuousOn hc3.continuousOn
  set M : ℝ := max 1 (max (max M₁ 0) (max (max M₂ 0) (max M₃ 0)))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM_nonneg : 0 ≤ M := by linarith
  have hM1_le : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM2_le : M₂ ≤ M := (le_max_left _ _).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM3_le : M₃ ≤ M := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb0 : ∀ z, |ζ z| ≤ M := fun z ↦ by
    rw [abs_of_nonneg ζ.nonneg]
    exact ζ.le_one.trans hM1
  have hb1 : ∀ z, ‖fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · exact (hM₁ z hz).trans hM1_le
    · have hnt : z ∉ tsupport (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by rwa [hts]
      rw [fderiv_of_notMem_tsupport ℝ hnt, norm_zero]
      exact hM_nonneg
  have hb2 : ∀ z, ‖fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) z‖ ≤ M := fun z ↦ by
    by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · exact (hM₂ z hz).trans hM2_le
    · have hnt : z ∉ tsupport (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := fun h ↦
        hz (hts ▸ tsupport_fderiv_subset ℝ h)
      rw [fderiv_of_notMem_tsupport ℝ hnt, norm_zero]
      exact hM_nonneg
  have hb3 : ∀ z, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) z‖ ≤ M :=
    fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
      · exact (hM₃ z hz).trans hM3_le
      · have hnt : z ∉ tsupport (fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) :=
          fun h ↦ by
            have h1 : z ∈ tsupport (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
              tsupport_fderiv_subset ℝ h
            have h2 : z ∈ tsupport (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
              tsupport_fderiv_subset ℝ h1
            exact hz (hts ▸ h2)
        rw [fderiv_of_notMem_tsupport ℝ hnt, norm_zero]
        exact hM_nonneg
  have hlip0 : LipschitzWith M.toNNReal (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (hcd3.differentiable (by norm_num)) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM_nonneg]
      exact hb1 z
  have hlip1 : LipschitzWith M.toNNReal (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) :=
    lipschitzWith_of_nnNorm_fderiv_le (hcd1.differentiable (by norm_num)) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM_nonneg]
      exact hb2 z
  have hlip2 : LipschitzWith M.toNNReal
      (fderiv ℝ (fderiv ℝ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ))) :=
    lipschitzWith_of_nnNorm_fderiv_le (hcd2.differentiable one_ne_zero) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hM_nonneg]
      exact hb3 z
  have hhol0 := (hlip0.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le (M := M.toNNReal)
    (fun z _ ↦ by rw [Real.norm_eq_abs, Real.coe_toNNReal _ hM_nonneg]; exact hb0 z) hα1
  have hhol1 := (hlip1.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le (M := M.toNNReal)
    (fun z _ ↦ by rw [Real.coe_toNNReal _ hM_nonneg]; exact hb1 z) hα1
  have hhol2 := (hlip2.lipschitzOnWith (s := univ)).holderOnWith_of_norm_le (M := M.toNNReal)
    (fun z _ ↦ by rw [Real.coe_toNNReal _ hM_nonneg]; exact hb2 z) hα1
  have h3M : M.toNNReal + 2 * M.toNNReal = (3 * M).toNNReal := by
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ hM_nonneg, Real.coe_toNNReal _ (by positivity)]
    ring
  rw [h3M] at hhol0 hhol1 hhol2
  refine ⟨3 * M, by linarith, fun z ↦ (hb0 z).trans (by linarith), hhol0,
    fun z ↦ (hb1 z).trans (by linarith), hhol1,
    fun z ↦ (hb2 z).trans (by linarith), hhol2⟩

theorem holderOnWith_extend_zero_of_support {m : ℕ} {α : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M H : ℝ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hg_zero : ∀ z ∈ HalfSpace m, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) →
      g z = 0)
    (hg_bdd : ∀ z ∈ HalfSpace m, |g z| ≤ M)
    (hg_hol : HolderOnWith H.toNNReal α g
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) ∩ HalfSpace m)) :
    HolderOnWith (H + M * (8 : ℝ) ^ (α : ℝ)).toNNReal α g (HalfSpace m) := by
  have hC : 0 ≤ H + M * (8 : ℝ) ^ (α : ℝ) := by positivity
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC]
  by_cases hxy : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) ∧
      y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8)
  · have hd := hg_hol.dist_le ⟨hxy.1, hx⟩ ⟨hxy.2, hy⟩
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hH] at hd
    refine hd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    linarith [mul_nonneg hM (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) (α : ℝ))]
  · by_cases hxc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
    · have hyb : y ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) := fun hyb ↦
        hxy ⟨closedBall_subset_ball (by norm_num) hxc, hyb⟩
      have hyc : y ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4) := fun hyc ↦
        hyb (closedBall_subset_ball (by norm_num) hyc)
      rw [hg_zero y hy hyc, sub_zero]
      have hdist : (1 / 8 : ℝ) ≤ ‖x - y‖ := by
        have hx_le : ‖x‖ ≤ 3 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hxc
        have hy_ge : 7 / 8 ≤ ‖y‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hyb
        have htri : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
        rw [norm_sub_rev] at htri
        linarith
      have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
        exact Real.one_le_rpow (by linarith) α.coe_nonneg
      calc |g x| ≤ M := hg_bdd x hx
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ((8 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h1 hM
        _ = (M * (8 : ℝ) ^ (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
        _ ≤ (H + M * (8 : ℝ) ^ (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
    · by_cases hyc : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 4)
      · have hxb : x ∉ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 8) := fun hxb ↦
          hxy ⟨hxb, closedBall_subset_ball (by norm_num) hyc⟩
        rw [hg_zero x hx hxc, zero_sub, abs_neg]
        have hdist : (1 / 8 : ℝ) ≤ ‖x - y‖ := by
          have hy_le : ‖y‖ ≤ 3 / 4 := by simpa [mem_closedBall, dist_eq_norm] using hyc
          have hx_ge : 7 / 8 ≤ ‖x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hxb
          have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
          linarith
        have h1 : (1 : ℝ) ≤ (8 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ) := by
          rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
          exact Real.one_le_rpow (by linarith) α.coe_nonneg
        calc |g y| ≤ M := hg_bdd y hy
          _ = M * 1 := (mul_one M).symm
          _ ≤ M * ((8 : ℝ) ^ (α : ℝ) * ‖x - y‖ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h1 hM
          _ = (M * (8 : ℝ) ^ (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) := by ring
          _ ≤ (H + M * (8 : ℝ) ^ (α : ℝ)) * ‖x - y‖ ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [hg_zero x hx hxc, hg_zero y hy hyc, sub_self, abs_zero]
        exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)

end Helpers

/-! ### Operator pullback in a `C^{2,α}` boundary chart -/

section ChartPullback

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

private def pullbackJac (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p i : Fin (m + 1)) : ℝ :=
  fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1) p

/-- Principal-symbol matrix of a non-divergence operator pulled back along a `C^{2,α}` boundary
chart `ch`. -/
def pullbackA (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun p q ↦
    ∑ i, ∑ j, a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j

/-- First-order drift vector of a non-divergence operator pulled back along a `C^{2,α}` boundary
chart `ch`. -/
def pullbackB (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (∑ i, ∑ j, a (ch.Ψ y) i j •
      fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y))

/-- Zeroth-order coefficient pulled back along a `C^{2,α}` boundary chart `ch`. -/
def pullbackC (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  c (ch.Ψ y)

@[simp]
theorem pullbackC_apply (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    pullbackC ch c y = c (ch.Ψ y) := by
  rfl

private lemma chart_dPhi_comp_dPsi (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ)) :
    (fderiv ℝ ch.Φ (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y) = ContinuousLinearMap.id ℝ _ := by
  have hev : id =ᶠ[𝓝 y] ch.Φ ∘ ch.Ψ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz ↦ (ch.hRight hz).symm
  have hΨ_at : HasFDerivAt ch.Ψ (fderiv ℝ ch.Ψ y) y :=
    ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt two_ne_zero).hasFDerivAt
  have hΦ_at : HasFDerivAt ch.Φ (fderiv ℝ ch.Φ (ch.Ψ y)) (ch.Ψ y) :=
    ((ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (ch.hΨ_maps hy))).differentiableAt
      two_ne_zero).hasFDerivAt
  exact ((hΦ_at.comp y hΨ_at).congr_of_eventuallyEq hev).unique (hasFDerivAt_id y)

private lemma chart_dPhi_comp_Psi_lipschitz (ch : C2AlphaChart (Nat.succ_pos m) Ω α) :
    LipschitzOnWith (ch.M ^ 2).toNNReal (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y)) (ball 0 (2 * ch.ρ)) := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hdiff : ∀ y ∈ ball 0 (2 * ch.ρ),
      HasFDerivAt (fun z ↦ fderiv ℝ ch.Φ (ch.Ψ z))
        ((fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y)) y := fun y hy ↦ by
    have hΦ2 := (ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (ch.hΨ_maps hy))).hasFDerivAt_fderiv le_rfl
    have hΨ1 := ((ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
      two_ne_zero).hasFDerivAt
    exact hΦ2.comp y hΨ1
  refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun y hy ↦ (hdiff y hy).differentiableAt)
    (fun y hy ↦ ?_) (convex_ball 0 (2 * ch.ρ))
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (sq_nonneg ch.M), (hdiff y hy).fderiv]
  calc ‖(fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)).comp (fderiv ℝ ch.Ψ y)‖
      ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ * ‖fderiv ℝ ch.Ψ y‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖iteratedFDeriv ℝ 2 ch.Φ (ch.Ψ y)‖ * ‖fderiv ℝ ch.Ψ y‖ := by
        rw [norm_fderiv_fderiv_eq_pb]
    _ ≤ ch.M * ch.M :=
        mul_le_mul (ch.hΦ_d2 _ (ch.hΨ_maps hy)) (ch.hΨ_d1 _ hy) (norm_nonneg _) hM0
    _ = ch.M ^ 2 := (sq ch.M).symm

private lemma chart_dPhi_lipschitz (ch : C2AlphaChart (Nat.succ_pos m) Ω α) :
    LipschitzOnWith (ch.M ^ 3).toNNReal (fderiv ℝ ch.Φ) ch.U := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hcomp := (chart_dPhi_comp_Psi_lipschitz ch).comp ch.hΦ_lip ch.hΦ_maps
  have hcongr : LipschitzOnWith ((ch.M ^ 2).toNNReal * ch.M.toNNReal) (fderiv ℝ ch.Φ) ch.U := by
    intro x hx y hy
    simpa only [Function.comp_apply, ch.hLeft hx, ch.hLeft hy] using hcomp hx hy
  refine hcongr.weaken ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (sq_nonneg _),
    Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (pow_nonneg hM0 3)]
  exact le_of_eq (by ring)

theorem pullbackA_uniformlyElliptic (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam Lam : ℝ} (hEll : UniformlyEllipticOn Ω a lam Lam) :
    UniformlyEllipticOn (ball 0 (2 * ch.ρ) ∩ HalfSpace m) (pullbackA ch a)
      (lam / ch.M ^ 2) (Lam * ch.M ^ 2) := by
  have hMpos : 0 < ch.M := by linarith [ch.hM]
  have hMsq : 0 < ch.M ^ 2 := sq_pos_of_pos hMpos
  have hMsq1 : 1 ≤ ch.M ^ 2 := by nlinarith [ch.hM]
  have hlam : 0 < lam := hEll.pos
  have hlamLam : lam ≤ Lam := hEll.le
  rw [uniformlyEllipticOn_iff]
  refine ⟨div_pos hlam hMsq, ?_, fun y hy ↦ ?_⟩
  · have h1 : lam / ch.M ^ 2 ≤ lam := div_le_self hlam.le hMsq1
    have h2 : lam ≤ Lam * ch.M ^ 2 := by nlinarith
    exact h1.trans h2
  · have hyΩ : ch.Ψ y ∈ Ω := (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
    let L := fderiv ℝ ch.Φ (ch.Ψ y)
    have hL_norm : ‖L‖ ≤ ch.M := ch.hΦ_d1 (ch.Ψ y) (ch.hΨ_maps hy.1)
    have hR_norm : ‖fderiv ℝ ch.Ψ y‖ ≤ ch.M := ch.hΨ_d1 y hy.1
    have hLR : L.comp (fderiv ℝ ch.Ψ y) = ContinuousLinearMap.id ℝ _ := chart_dPhi_comp_dPsi ch hy.1
    let adj : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) := fun ξ ↦
      WithLp.toLp 2 fun i ↦ ∑ p, pullbackJac ch y p i * ξ p
    have hadj_inner : ∀ w ξ, ⟪w, adj ξ⟫ = ⟪L w, ξ⟫ := fun w ξ ↦ by
      rw [PiLp.inner_apply, PiLp.inner_apply]
      have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hLw : L w = ∑ i, w i • L (EuclideanSpace.single i (1 : ℝ)) := by
        conv_lhs => rw [hw]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul L (w i) _
      rw [hLw]
      simp only [adj, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
        smul_eq_mul, RCLike.inner_apply, conj_trivial, pullbackJac]
      calc ∑ i, (∑ p, L (EuclideanSpace.single i 1) p * ξ p) * w i
          = ∑ i, ∑ p, w i * L (EuclideanSpace.single i 1) p * ξ p := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ p, ∑ i, w i * L (EuclideanSpace.single i 1) p * ξ p := Finset.sum_comm
        _ = ∑ p, ξ p * ∑ i, w i * L (EuclideanSpace.single i 1) p := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hadj_upper : ∀ ξ, ‖adj ξ‖ ≤ ch.M * ‖ξ‖ := fun ξ ↦ by
      by_cases h0 : ‖adj ξ‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖adj ξ‖ := (norm_nonneg _).lt_of_ne' h0
        have hsq : ‖adj ξ‖ * ‖adj ξ‖ ≤ ch.M * ‖ξ‖ * ‖adj ξ‖ := by
          calc ‖adj ξ‖ * ‖adj ξ‖ = ⟪adj ξ, adj ξ⟫ := (real_inner_self_eq_norm_mul_norm _).symm
            _ = ⟪L (adj ξ), ξ⟫ := hadj_inner (adj ξ) ξ
            _ ≤ ‖L (adj ξ)‖ * ‖ξ‖ := real_inner_le_norm _ _
            _ ≤ (‖L‖ * ‖adj ξ‖) * ‖ξ‖ :=
                mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)
            _ ≤ (ch.M * ‖adj ξ‖) * ‖ξ‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _)) (norm_nonneg _)
            _ = ch.M * ‖ξ‖ * ‖adj ξ‖ := by ring
        exact le_of_mul_le_mul_right hsq hpos
    have hadj_lower : ∀ ξ, ‖ξ‖ ≤ ch.M * ‖adj ξ‖ := fun ξ ↦ by
      by_cases h0 : ‖ξ‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖ξ‖ := (norm_nonneg _).lt_of_ne' h0
        let w := fderiv ℝ ch.Ψ y ξ
        have hLw : L w = ξ := by
          change (L.comp (fderiv ℝ ch.Ψ y)) ξ = ξ
          rw [hLR, ContinuousLinearMap.id_apply]
        have hsq : ‖ξ‖ * ‖ξ‖ ≤ ch.M * ‖adj ξ‖ * ‖ξ‖ := by
          calc ‖ξ‖ * ‖ξ‖ = ⟪ξ, ξ⟫ := (real_inner_self_eq_norm_mul_norm _).symm
            _ = ⟪L w, ξ⟫ := by rw [hLw]
            _ = ⟪w, adj ξ⟫ := (hadj_inner w ξ).symm
            _ ≤ ‖w‖ * ‖adj ξ‖ := real_inner_le_norm _ _
            _ ≤ (‖fderiv ℝ ch.Ψ y‖ * ‖ξ‖) * ‖adj ξ‖ :=
                mul_le_mul_of_nonneg_right ((fderiv ℝ ch.Ψ y).le_opNorm _) (norm_nonneg _)
            _ ≤ (ch.M * ‖ξ‖) * ‖adj ξ‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hR_norm (norm_nonneg _)) (norm_nonneg _)
            _ = ch.M * ‖adj ξ‖ * ‖ξ‖ := by ring
        exact le_of_mul_le_mul_right hsq hpos
    have hbilin : ∀ ζ ξ,
        ∑ p, ∑ q, pullbackA ch a y p q * ζ p * ξ q =
          ∑ i, ∑ j, a (ch.Ψ y) i j * (adj ζ) i * (adj ξ) j := fun ζ ξ ↦ by
      simp only [pullbackA, Matrix.of_apply, adj]
      calc ∑ p, ∑ q, (∑ i, ∑ j, a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j) *
            ζ p * ξ q
          = ∑ p, ∑ q, ∑ i, ∑ j,
              a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) * (pullbackJac ch y q j * ξ q) := by
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ p, ∑ i, ∑ q, ∑ j,
              a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) * (pullbackJac ch y q j * ξ q) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ q, ∑ j,
              a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) * (pullbackJac ch y q j * ξ q) :=
              Finset.sum_comm
        _ = ∑ i, ∑ p, ∑ j, ∑ q,
              a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) * (pullbackJac ch y q j * ξ q) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, ∑ p, ∑ q,
              a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) * (pullbackJac ch y q j * ξ q) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ i, ∑ j, a (ch.Ψ y) i j * (∑ p, pullbackJac ch y p i * ζ p) *
              (∑ q, pullbackJac ch y q j * ξ q) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              calc ∑ p, ∑ q, a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p) *
                    (pullbackJac ch y q j * ξ q)
                  = ∑ p, (a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p)) *
                      (∑ q, pullbackJac ch y q j * ξ q) :=
                    Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
                _ = (∑ p, a (ch.Ψ y) i j * (pullbackJac ch y p i * ζ p)) *
                      (∑ q, pullbackJac ch y q j * ξ q) := (Finset.sum_mul _ _ _).symm
                _ = a (ch.Ψ y) i j * (∑ p, pullbackJac ch y p i * ζ p) *
                      (∑ q, pullbackJac ch y q j * ξ q) := by rw [← Finset.mul_sum]
    refine ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩
    · have hqf : (pullbackA ch a y).toQuadraticForm' ξ =
          (a (ch.Ψ y)).toQuadraticForm' (adj ξ) := by
        simpa only [Matrix.toQuadraticForm'_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
          mul_assoc, mul_left_comm, mul_comm] using hbilin ξ ξ
      rw [hqf]
      have hlo := hEll.lower_bound hyΩ (adj ξ)
      have hnsq : ‖ξ‖ ^ 2 ≤ ch.M ^ 2 * ‖adj ξ‖ ^ 2 := by
        have h1 := hadj_lower ξ
        nlinarith [norm_nonneg ξ, norm_nonneg (adj ξ)]
      have hdiv : ‖ξ‖ ^ 2 / ch.M ^ 2 ≤ ‖adj ξ‖ ^ 2 := (div_le_iff₀ hMsq).mpr (by linarith)
      calc lam / ch.M ^ 2 * ‖ξ‖ ^ 2 = lam * (‖ξ‖ ^ 2 / ch.M ^ 2) := by ring
        _ ≤ lam * ‖adj ξ‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv hlam.le
        _ ≤ (a (ch.Ψ y)).toQuadraticForm' (adj ξ) := hlo
    · have hbl : |η.ofLp ⬝ᵥ (pullbackA ch a y).mulVec ξ.ofLp| =
          |(adj η).ofLp ⬝ᵥ (a (ch.Ψ y)).mulVec (adj ξ).ofLp| := by
        congr 1
        have hL1 : η.ofLp ⬝ᵥ (pullbackA ch a y).mulVec ξ.ofLp =
            ∑ p, ∑ q, pullbackA ch a y p q * η p * ξ q := by
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by ring
        have hL2 : (adj η).ofLp ⬝ᵥ (a (ch.Ψ y)).mulVec (adj ξ).ofLp =
            ∑ i, ∑ j, a (ch.Ψ y) i j * (adj η) i * (adj ξ) j := by
          simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hL1, hL2, hbilin]
      rw [hbl]
      calc |(adj η).ofLp ⬝ᵥ (a (ch.Ψ y)).mulVec (adj ξ).ofLp|
          ≤ Lam * ‖adj η‖ * ‖adj ξ‖ := hEll.upper_bound hyΩ (adj η) (adj ξ)
        _ ≤ Lam * (ch.M * ‖η‖) * (ch.M * ‖ξ‖) := by
            have hLam0 : 0 ≤ Lam := hlam.le.trans hlamLam
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hadj_upper η) hLam0) (hadj_upper ξ)
              (norm_nonneg _) (by positivity)
        _ = Lam * ch.M ^ 2 * ‖η‖ * ‖ξ‖ := by ring

theorem pullback_nonDivergenceOp_eq (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball 0 (2 * ch.ρ) ∩ HalfSpace m) :
    nonDivergenceOp (pullbackA ch a) (pullbackB ch a b) (pullbackC ch c) (u ∘ ch.Ψ) y =
      nonDivergenceOp a b c u (ch.Ψ y) := by
  set x := ch.Ψ y
  have hxU : x ∈ ch.U := ch.hΨ_maps hy.1
  have hxΩ : x ∈ Ω := (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have hΦx : ch.Φ x = y := ch.hRight hy.1
  have hu_at : ContDiffAt ℝ 2 u x := hu.contDiffAt (hΩ.mem_nhds hxΩ)
  have hΨ_at : ContDiffAt ℝ 2 ch.Ψ y := ch.hΨ_cd.contDiffAt (isOpen_ball.mem_nhds hy.1)
  have hΦ_at : ContDiffAt ℝ 2 ch.Φ x := ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds hxU)
  have huΨ_at : ContDiffAt ℝ 2 (u ∘ ch.Ψ) (ch.Φ x) := by
    rw [hΦx]
    exact hu_at.comp y hΨ_at
  have hu_ev : u =ᶠ[𝓝 x] (u ∘ ch.Ψ) ∘ ch.Φ :=
    Filter.eventually_of_mem (ch.hU.mem_nhds hxU) fun z hz ↦ by
      simp only [Function.comp_apply, ch.hLeft hz]
  have hd1_ev : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ ((u ∘ ch.Ψ) ∘ ch.Φ) :=
    Filter.eventually_of_mem (ch.hU.mem_nhds hxU) fun z hz ↦ by
      have hz_ev : u =ᶠ[𝓝 z] (u ∘ ch.Ψ) ∘ ch.Φ :=
        Filter.eventually_of_mem (ch.hU.mem_nhds hz) fun w hw ↦ by
          simp only [Function.comp_apply, ch.hLeft hw]
      exact hz_ev.fderiv_eq
  have hd1_eq : fderiv ℝ u x = (fderiv ℝ (u ∘ ch.Ψ) y).comp (fderiv ℝ ch.Φ x) := by
    rw [hu_ev.fderiv_eq, fderiv_comp x (huΨ_at.differentiableAt two_ne_zero)
      (hΦ_at.differentiableAt two_ne_zero), hΦx]
  have hd2_eq : ∀ i j,
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ p, ∑ q, pullbackJac ch y p i * pullbackJac ch y q j *
          fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
            (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) +
        fderiv ℝ (u ∘ ch.Ψ) y (fderiv ℝ (fderiv ℝ ch.Φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := fun i j ↦ by
    rw [hd1_ev.fderiv_eq, TauCeti.fderiv_fderiv_comp_apply huΨ_at hΦ_at, hΦx]
    congr 1
    have hvec : ∀ k : Fin (m + 1),
        fderiv ℝ ch.Φ x (EuclideanSpace.single k 1) =
          ∑ p, pullbackJac ch y p k • EuclideanSpace.single p (1 : ℝ) := fun k ↦ by
      ext r
      simp [pullbackJac, x, Finset.sum_apply, Pi.single_apply]
    rw [hvec i, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hvec j, map_smul, smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [nonDivergenceOp_apply, nonDivergenceOp_apply, pullbackB, pullbackC, map_add, map_sum]
  have hb_term : fderiv ℝ u x (b x) = fderiv ℝ (u ∘ ch.Ψ) y (fderiv ℝ ch.Φ x (b x)) := by
    rw [hd1_eq, ContinuousLinearMap.comp_apply]
  have hsum2 : ∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      (∑ p, ∑ q, pullbackA ch a y p q *
        fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
          (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) +
      ∑ i, fderiv ℝ (u ∘ ch.Ψ) y (∑ j, a x i j •
        fderiv ℝ (fderiv ℝ ch.Φ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    simp_rw [hd2_eq, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp only [pullbackA, Matrix.of_apply]
      calc ∑ i, ∑ j, a x i j *
            ∑ p, ∑ q, pullbackJac ch y p i * pullbackJac ch y q j *
              fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
          = ∑ i, ∑ j, ∑ p, ∑ q,
              (a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
                fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ ↦ by ring
        _ = ∑ i, ∑ p, ∑ j, ∑ q,
              (a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
                fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ i, ∑ j, ∑ q,
              (a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
                fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) :=
              Finset.sum_comm
        _ = ∑ p, ∑ i, ∑ q, ∑ j,
              (a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
                fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, ∑ i, ∑ j,
              (a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
                fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ p, ∑ q, (∑ i, ∑ j, a x i j * pullbackJac ch y p i * pullbackJac ch y q j) *
              fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
  rw [hsum2, hb_term]
  simp only [Function.comp_apply, x]
  ring

theorem exists_pullback_coeff_bounds (hα1 : α ≤ 1)
    (ch : C2AlphaChart (Nat.succ_pos m) Ω α) {M_coeff : ℝ} (hM : 0 ≤ M_coeff) :
    ∃ M_pb : ℝ, 1 ≤ M_pb ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ M_coeff) ∧
          HolderOnWith M_coeff.toNNReal α (fun x ↦ a x i j) Ω) →
        ((∀ x ∈ Ω, ‖b x‖ ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α b Ω) →
        ((∀ x ∈ Ω, |c x| ≤ M_coeff) ∧ HolderOnWith M_coeff.toNNReal α c Ω) →
        let S := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ) ∩ HalfSpace m
        (∀ p q, (∀ y ∈ S, |pullbackA ch a y p q| ≤ M_pb) ∧
          HolderOnWith M_pb.toNNReal α (fun y ↦ pullbackA ch a y p q) S) ∧
        ((∀ y ∈ S, ‖pullbackB ch a b y‖ ≤ M_pb) ∧
          HolderOnWith M_pb.toNNReal α (pullbackB ch a b) S) ∧
        ((∀ y ∈ S, |pullbackC ch c y| ≤ M_pb) ∧
          HolderOnWith M_pb.toNNReal α (pullbackC ch c) S) := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  let S := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * ch.ρ) ∩ HalfSpace m
  have hΨ_map : MapsTo ch.Ψ S Ω := fun y hy ↦
    (ch.mem_Ω_iff_pos hy.1).mpr (by simpa [mem_sdHalf] using hy.2)
  have hΨ_lipS : LipschitzOnWith ch.M.toNNReal ch.Ψ S := ch.hΨ_lip.mono inter_subset_left
  -- Lipschitz + sup ⇒ α-Hölder for `y ↦ fderiv ℝ ch.Φ (ch.Ψ y)` on `S`.
  have hdPhi_hol : HolderOnWith ((ch.M ^ 2 + 2 * ch.M).toNNReal) α
      (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y)) S := by
    have hlipS : LipschitzOnWith (ch.M ^ 2).toNNReal (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y)) S :=
      (chart_dPhi_comp_Psi_lipschitz ch).mono inter_subset_left
    have h0 := hlipS.holderOnWith_of_norm_le (M := ch.M.toNNReal)
      (fun y hy ↦ by rw [Real.coe_toNNReal _ hM0]; exact ch.hΦ_d1 _ (ch.hΨ_maps hy.1)) hα1
    refine h0.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hM0,
      Real.coe_toNNReal _ (by positivity)]
  set HJ : ℝ := ch.M ^ 2 + 2 * ch.M
  have hHJ : 0 ≤ HJ := by positivity
  have hJ_bdd : ∀ p i, ∀ y ∈ S, |pullbackJac ch y p i| ≤ ch.M := fun p i y hy ↦ by
    calc |pullbackJac ch y p i|
        = ‖fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1) p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ ch.Φ (ch.Ψ y) (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ p
      _ ≤ ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          (fderiv ℝ ch.Φ (ch.Ψ y)).le_opNorm _
      _ = ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ := by rw [norm_single_one_pb, mul_one]
      _ ≤ ch.M := ch.hΦ_d1 _ (ch.hΨ_maps hy.1)
  have hJ_hol : ∀ p i, HolderOnWith HJ.toNNReal α (fun y ↦ pullbackJac ch y p i) S := fun p i ↦ by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hHJ]
    have hd := hdPhi_hol.dist_le hx hy
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hHJ] at hd
    calc |pullbackJac ch x p i - pullbackJac ch y p i|
        = ‖((fderiv ℝ ch.Φ (ch.Ψ x) - fderiv ℝ ch.Φ (ch.Ψ y))
            (EuclideanSpace.single i 1)) p‖ := by simp [pullbackJac, Real.norm_eq_abs]
      _ ≤ ‖(fderiv ℝ ch.Φ (ch.Ψ x) - fderiv ℝ ch.Φ (ch.Ψ y)) (EuclideanSpace.single i 1)‖ :=
          PiLp.norm_apply_le _ p
      _ ≤ ‖fderiv ℝ ch.Φ (ch.Ψ x) - fderiv ℝ ch.Φ (ch.Ψ y)‖ *
            ‖EuclideanSpace.single i (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ ch.Φ (ch.Ψ x) - fderiv ℝ ch.Φ (ch.Ψ y)‖ := by rw [norm_single_one_pb, mul_one]
      _ ≤ HJ * ‖x - y‖ ^ (α : ℝ) := hd
  have hd2Phi_hol : HolderOnWith ((ch.K : ℝ) * ch.M ^ (α : ℝ)).toNNReal α
      (fun y ↦ fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)) S := by
    have h1 := (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two ch.Φ).mpr ch.hΦ_hol
    have hcomp := h1.comp hΨ_lipS.holderOnWith (fun y hy ↦ ch.hΨ_maps hy.1)
    have heq : (ch.K * (ch.M.toNNReal ^ (α : ℝ)) : ℝ≥0) =
        ((ch.K : ℝ) * ch.M ^ (α : ℝ)).toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ (by positivity)]
    simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def, heq]
      using hcomp
  set Hc : ℝ := M_coeff * ch.M ^ (α : ℝ)
  set H2Φ : ℝ := (ch.K : ℝ) * ch.M ^ (α : ℝ)
  have hHc : 0 ≤ Hc := by positivity
  have hH2Φ : 0 ≤ H2Φ := by positivity
  set M_a : ℝ := ((m + 1 : ℝ) ^ 2) * (M_coeff * ch.M ^ 2)
  set H_a : ℝ := ((m + 1 : ℝ) ^ 2) *
    ((M_coeff * ch.M) * HJ + (M_coeff * HJ + Hc * ch.M) * ch.M)
  set M_b : ℝ := ((m + 1 : ℝ) ^ 2) * (M_coeff * ch.M) + ch.M * M_coeff
  set H_b : ℝ := ((m + 1 : ℝ) ^ 2) * (M_coeff * H2Φ + Hc * ch.M) + (ch.M * Hc + HJ * M_coeff)
  set M_pb : ℝ := max 1 (max (max M_a H_a) (max (max M_b H_b) (max M_coeff Hc)))
  have hM_pb1 : 1 ≤ M_pb := le_max_left _ _
  refine ⟨M_pb, hM_pb1, fun {a b c} ha hb hc ↦ ?_⟩
  have haΨ_hol : ∀ i j, HolderOnWith Hc.toNNReal α (fun y ↦ a (ch.Ψ y) i j) S := fun i j ↦ by
    have hcomp := (ha i j).2.comp hΨ_lipS.holderOnWith hΨ_map
    have heq : M_coeff.toNNReal * ch.M.toNNReal ^ (α : ℝ) = Hc.toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ hHc]
    simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def, heq]
      using hcomp
  have hbΨ_hol : HolderOnWith Hc.toNNReal α (fun y ↦ b (ch.Ψ y)) S := by
    have hcomp := hb.2.comp hΨ_lipS.holderOnWith hΨ_map
    have heq : M_coeff.toNNReal * ch.M.toNNReal ^ (α : ℝ) = Hc.toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ hHc]
    simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def, heq]
      using hcomp
  have hcΨ_hol : HolderOnWith Hc.toNNReal α (fun y ↦ c (ch.Ψ y)) S := by
    have hcomp := hc.2.comp hΨ_lipS.holderOnWith hΨ_map
    have heq : M_coeff.toNNReal * ch.M.toNNReal ^ (α : ℝ) = Hc.toNNReal := by
      apply NNReal.coe_injective
      push_cast
      rw [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ hM0, Real.coe_toNNReal _ hHc]
    simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def, heq]
      using hcomp
  have hMa_le : M_a ≤ M_pb := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hHa_le : H_a ≤ M_pb := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hMb_le : M_b ≤ M_pb :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hHb_le : H_b ≤ M_pb :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hMc_le : M_coeff ≤ M_pb :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hHc_le : Hc ≤ M_pb :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨fun p q ↦ ⟨fun y hy ↦ ?_, ?_⟩, ⟨fun y hy ↦ ?_, ?_⟩,
    ⟨fun y hy ↦ ((hc.1 _ (hΨ_map hy)).trans hMc_le),
      hcΨ_hol.mono_const (Real.toNNReal_mono hHc_le)⟩⟩
  · -- Sup bound for `pullbackA`
    simp only [pullbackA, Matrix.of_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hinner : ∀ i : Fin (m + 1),
        |∑ j, a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j| ≤
          (m + 1 : ℝ) * (M_coeff * ch.M ^ 2) := fun i ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin (m + 1), |a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j|
          ≤ ∑ _j : Fin (m + 1), (M_coeff * ch.M ^ 2) := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul, abs_mul]
              have h1 := (ha i j).1 _ (hΨ_map hy)
              have h2 := hJ_bdd p i y hy
              have h3 := hJ_bdd q j y hy
              calc |a (ch.Ψ y) i j| * |pullbackJac ch y p i| * |pullbackJac ch y q j|
                  ≤ M_coeff * ch.M * ch.M :=
                    mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hM) h3
                      (abs_nonneg _) (by positivity)
                _ = M_coeff * ch.M ^ 2 := by ring
        _ = (m + 1 : ℝ) * (M_coeff * ch.M ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              push_cast; rfl
    calc ∑ i : Fin (m + 1), |∑ j, a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j|
        ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℝ) * (M_coeff * ch.M ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hinner i
      _ = M_a := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp only [M_a]; push_cast; ring
      _ ≤ M_pb := hMa_le
  · -- Hölder bound for `pullbackA`
    have hterm : ∀ i j, HolderOnWith
        ((M_coeff * ch.M) * HJ + (M_coeff * HJ + Hc * ch.M) * ch.M).toNNReal α
        (fun y ↦ a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j) S := fun i j ↦ by
      have h12 := holderOnWith_mul_real_pb hM hHc hM0 hHJ
        (fun y hy ↦ (ha i j).1 _ (hΨ_map hy)) (haΨ_hol i j) (hJ_bdd p i) (hJ_hol p i)
      have hb12 : ∀ y ∈ S, |a (ch.Ψ y) i j * pullbackJac ch y p i| ≤ M_coeff * ch.M := fun y hy ↦ by
        rw [abs_mul]
        exact mul_le_mul ((ha i j).1 _ (hΨ_map hy)) (hJ_bdd p i y hy) (abs_nonneg _) hM
      exact holderOnWith_mul_real_pb (by positivity) (by positivity) hM0 hHJ
        hb12 h12 (hJ_bdd q j) (hJ_hol q j)
    have hsum1 : ∀ i, HolderOnWith ((m + 1 : ℝ) *
        ((M_coeff * ch.M) * HJ + (M_coeff * HJ + Hc * ch.M) * ch.M)).toNNReal α
        (fun y ↦ ∑ j, a (ch.Ψ y) i j * pullbackJac ch y p i * pullbackJac ch y q j) S := fun i ↦ by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun j _ ↦ hterm i j
    have hsum2 := holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun i _ ↦ hsum1 i
    refine (hsum2.mono_const ?_)
    refine Real.toNNReal_mono ?_
    simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    have hEq : (m + 1 : ℝ) * ((m + 1 : ℝ) *
        ((M_coeff * ch.M) * HJ + (M_coeff * HJ + Hc * ch.M) * ch.M)) = H_a := by
      simp only [H_a]; ring
    rw [hEq]
    exact hHa_le
  · -- Sup bound for `pullbackB`
    rw [pullbackB]
    have ht1 : ‖∑ i, ∑ j, a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        ((m + 1 : ℝ) ^ 2) * (M_coeff * ch.M) := by
      refine (norm_sum_le _ _).trans ?_
      have hi : ∀ i : Fin (m + 1),
          ‖∑ j, a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
            (m + 1 : ℝ) * (M_coeff * ch.M) := fun i ↦ by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin (m + 1), ‖a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
            ≤ ∑ _j : Fin (m + 1), (M_coeff * ch.M) := Finset.sum_le_sum fun j _ ↦ by
                rw [norm_smul, Real.norm_eq_abs]
                have h2 : ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
                    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ch.M := by
                  calc ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
                        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
                      ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)‖ *
                          ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
                    _ ≤ (‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
                          1 := by
                        rw [norm_single_one_pb]
                        exact mul_le_mul_of_nonneg_right
                          (ContinuousLinearMap.le_opNorm _ _) zero_le_one
                    _ = ‖iteratedFDeriv ℝ 2 ch.Φ (ch.Ψ y)‖ := by
                        rw [norm_single_one_pb, mul_one, mul_one, norm_fderiv_fderiv_eq_pb]
                    _ ≤ ch.M := ch.hΦ_d2 _ (ch.hΨ_maps hy.1)
                exact mul_le_mul ((ha i j).1 _ (hΨ_map hy)) h2 (norm_nonneg _) hM
          _ = (m + 1 : ℝ) * (M_coeff * ch.M) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                push_cast; rfl
      calc ∑ i : Fin (m + 1), ‖∑ j, a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℝ) * (M_coeff * ch.M)) := Finset.sum_le_sum fun i _ ↦ hi i
        _ = ((m + 1 : ℝ) ^ 2) * (M_coeff * ch.M) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have ht2 : ‖fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y))‖ ≤ ch.M * M_coeff := by
      calc ‖fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y))‖
          ≤ ‖fderiv ℝ ch.Φ (ch.Ψ y)‖ * ‖b (ch.Ψ y)‖ := (fderiv ℝ ch.Φ (ch.Ψ y)).le_opNorm _
        _ ≤ ch.M * M_coeff :=
            mul_le_mul (ch.hΦ_d1 _ (ch.hΨ_maps hy.1)) (hb.1 _ (hΨ_map hy)) (norm_nonneg _) hM0
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans hMb_le)
  · -- Hölder bound for `pullbackB`
    have hD2_ij : ∀ i j,
        (∀ y ∈ S, ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ ch.M) ∧
        HolderOnWith H2Φ.toNNReal α (fun y ↦ fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := fun i j ↦ by
      refine ⟨fun y hy ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
      · calc ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
            ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)‖ *
                ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ * 1 * 1 := by
              rw [norm_single_one_pb]
              exact mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_single_one_pb])) zero_le_one
          _ = ‖iteratedFDeriv ℝ 2 ch.Φ (ch.Ψ y)‖ := by
              rw [mul_one, mul_one, norm_fderiv_fderiv_eq_pb]
          _ ≤ ch.M := ch.hΦ_d2 _ (ch.hΨ_maps hy.1)
      · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hH2Φ]
        have hd := hd2Phi_hol.dist_le hx hy
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hH2Φ] at hd
        calc ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ x) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1) -
              fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y) (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)‖
            = ‖((fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ x) - fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y))
                (EuclideanSpace.single i 1)) (EuclideanSpace.single j 1)‖ := by simp
          _ ≤ ‖(fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ x) - fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y))
                (EuclideanSpace.single i 1)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ x) - fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ * 1 * 1 := by
              rw [norm_single_one_pb]
              exact mul_le_mul_of_nonneg_right
                ((ContinuousLinearMap.le_opNorm _ _).trans (by rw [norm_single_one_pb])) zero_le_one
          _ = ‖fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ x) - fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)‖ := by
              rw [mul_one, mul_one]
          _ ≤ H2Φ * ‖x - y‖ ^ (α : ℝ) := hd
    have hterm : ∀ i j, HolderOnWith (M_coeff * H2Φ + Hc * ch.M).toNNReal α
        (fun y ↦ a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := fun i j ↦
      holderOnWith_smul_vec_pb hM hHc hM0 hH2Φ
        (fun y hy ↦ (ha i j).1 _ (hΨ_map hy)) (haΨ_hol i j) (hD2_ij i j).1 (hD2_ij i j).2
    have hsum1 : ∀ i, HolderOnWith ((m + 1 : ℝ) * (M_coeff * H2Φ + Hc * ch.M)).toNNReal α
        (fun y ↦ ∑ j, a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := fun i ↦ by
      simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun j _ ↦ hterm i j
    have hsum2 : HolderOnWith (((m + 1 : ℝ) ^ 2) * (M_coeff * H2Φ + Hc * ch.M)).toNNReal α
        (fun y ↦ ∑ i, ∑ j, a (ch.Ψ y) i j • fderiv ℝ (fderiv ℝ ch.Φ) (ch.Ψ y)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := by
      have h := holderOnWith_finset_sum_pb (s := Finset.univ) (by positivity) fun i _ ↦ hsum1 i
      refine h.mono_const (Real.toNNReal_mono ?_)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    have hdb : HolderOnWith (ch.M * Hc + HJ * M_coeff).toNNReal α
        (fun y ↦ fderiv ℝ ch.Φ (ch.Ψ y) (b (ch.Ψ y))) S :=
      holderOnWith_clm_apply_pb hM0 hHJ hM hHc
        (fun y hy ↦ ch.hΦ_d1 _ (ch.hΨ_maps hy.1)) hdPhi_hol
        (fun y hy ↦ hb.1 _ (hΨ_map hy)) hbΨ_hol
    exact (holderOnWith_add_pb (by positivity) (by positivity) hsum2 hdb).mono_const
      (Real.toNNReal_mono hHb_le)

end ChartPullback

/-! ### Rescaling, cutoff, half-space bootstrap, and pushforward -/

section ChartBootstrap

variable {m : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}

theorem pushforward_c2alpha_from_halfSpace (hα1 : α ≤ 1)
    (hΩ : IsOpen Ω) (ch : C2AlphaChart (Nat.succ_pos m) Ω α)
    {r : ℝ} (hr : 0 < r)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {u_hs : DirichletC2AlphaSpace α (isOpen_sdHalf m)}
    (hu_eq : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) ∩ HalfSpace m,
      u (ch.Ψ (r • z)) = u_hs z) :
    let C_push : ℝ :=
      r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M +
        (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
          2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
          (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
          r⁻¹ * (ch.K : ℝ))
    (∀ x ∈ ch.subDomain (r / 2) ∩ Ω,
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ C_push * ‖u_hs‖) ∧
    HolderOnWith (C_push * ‖u_hs‖).toNNReal α
      (iteratedFDeriv ℝ 2 u) (ch.subDomain (r / 2) ∩ Ω) := by
  have hM0 : 0 ≤ ch.M := by linarith [ch.hM]
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hnorm0 : 0 ≤ ‖u_hs‖ := norm_nonneg u_hs
  let S_x := ch.subDomain (r / 2) ∩ Ω
  let S_y := ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r / 2) ∩ HalfSpace m
  have hS_x_open : IsOpen S_x := (ch.isOpen_subDomain (r / 2)).inter hΩ
  have hS_y_open : IsOpen S_y := isOpen_ball.inter (isOpen_sdHalf m)
  have hΦ_maps_S : MapsTo ch.Φ S_x S_y := fun x hx ↦ by
    refine ⟨ch.mapsTo_Φ_subDomain (r / 2) hx.1, ?_⟩
    rw [mem_sdHalf]
    exact (ch.hmem x (ch.subDomain_subset (r / 2) hx.1)).mp hx.2
  have hS_x_sub : S_x ⊆ ch.U := fun _ hx ↦ ch.subDomain_subset (r / 2) hx.1
  have hscale_maps : MapsTo (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ r⁻¹ • y) S_y
      (ball 0 (1 / 2) ∩ HalfSpace m) := fun y hy ↦ by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr_inv]
      have hyb : ‖y‖ < r / 2 := by simpa [mem_ball_zero_iff] using hy.1
      calc r⁻¹ * ‖y‖ < r⁻¹ * (r / 2) := mul_lt_mul_of_pos_left hyb hr_inv
        _ = 1 / 2 := by field_simp [hr.ne']
    · rw [mem_sdHalf, PiLp.smul_apply, smul_eq_mul]
      exact mul_pos hr_inv (by simpa [mem_sdHalf] using hy.2)
  -- On `S_y`, `u ∘ ch.Ψ = u_hs ∘ (r⁻¹ • ·)`.
  have huΨ_eq : ∀ y ∈ S_y, (u ∘ ch.Ψ) y = (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • y) :=
    fun y hy ↦ by
      have hz := hscale_maps hy
      have hsm : r • (r⁻¹ • y) = y := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      simpa only [Function.comp_apply, hsm] using hu_eq (r⁻¹ • y) hz
  have huΨ_ev : ∀ y ∈ S_y, (u ∘ ch.Ψ) =ᶠ[𝓝 y]
      fun w ↦ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • w) := fun y hy ↦
    Filter.eventually_of_mem (hS_y_open.mem_nhds hy) huΨ_eq
  have huΨ_cd : ∀ y ∈ S_y, ContDiffAt ℝ 2 (u ∘ ch.Ψ) y := fun y hy ↦ by
    have hsm : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ r⁻¹ • w) y :=
      (contDiff_id.const_smul r⁻¹).contDiffAt
    have hhs : ContDiffAt ℝ 2 (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • y) :=
      u_hs.contDiffOn_two.contDiffAt ((isOpen_sdHalf m).mem_nhds (hscale_maps hy).2)
    exact (hhs.comp y hsm).congr_of_eventuallyEq (huΨ_ev y hy)
  -- First and second derivatives of `u ∘ ch.Ψ` on `S_y`.
  have huΨ_d1 : ∀ y ∈ S_y, fderiv ℝ (u ∘ ch.Ψ) y =
      r⁻¹ • fderiv ℝ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • y) :=
    fun y hy ↦ by
      rw [(huΨ_ev y hy).fderiv_eq]
      have hhs := (u_hs.contDiffOn_two.contDiffAt
        ((isOpen_sdHalf m).mem_nhds (hscale_maps hy).2)).differentiableAt two_ne_zero
      have hsm : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (m + 1)) ↦ r⁻¹ • w)
          (r⁻¹ • ContinuousLinearMap.id ℝ _) y :=
        (hasFDerivAt_id y).const_smul r⁻¹
      rw [fderiv_fun_comp y hhs hsm.differentiableAt, hsm.fderiv]
      ext v
      simp
  have huΨ_d1_norm : ∀ y ∈ S_y, ‖fderiv ℝ (u ∘ ch.Ψ) y‖ ≤ r⁻¹ * ‖u_hs‖ := fun y hy ↦ by
    rw [huΨ_d1 y hy, norm_smul, Real.norm_eq_abs, abs_of_pos hr_inv]
    exact mul_le_mul_of_nonneg_left (u_hs.norm_fderiv_le_norm (hscale_maps hy).2) hr_inv.le
  have huΨ_d2_eq : ∀ y ∈ S_y,
      iteratedFDeriv ℝ 2 (u ∘ ch.Ψ) y =
        iteratedFDeriv ℝ 2 (fun w ↦ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • w)) y :=
    fun y hy ↦ ((huΨ_ev y hy).iteratedFDeriv ℝ 2).eq_of_nhds
  have huΨ_d2_norm : ∀ y ∈ S_y, ‖fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) y‖ ≤ r⁻¹ ^ 2 * ‖u_hs‖ :=
    fun y hy ↦ by
      rw [norm_fderiv_fderiv_eq_pb, huΨ_d2_eq y hy,
        TauCeti.norm_iteratedFDeriv_comp_const_smul, Real.norm_eq_abs, abs_of_pos hr_inv]
      exact mul_le_mul_of_nonneg_left (u_hs.norm_iteratedFDeriv_two_le_norm (hscale_maps hy).2)
        (sq_nonneg _)
  have huΨ_d2_hol : HolderOnWith (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ‖u_hs‖).toNNReal α
      (fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ))) S_y := by
    rw [TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
    have hhs_hol : HolderOnWith ‖u_hs‖₊ α
        (iteratedFDeriv ℝ 2 (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (HalfSpace m) :=
      u_hs.holderOnWith_iteratedFDeriv_two.mono_const (by exact_mod_cast u_hs.norm_hess_le)
    have hsc := hhs_hol.iteratedFDeriv_comp_const_smul r⁻¹ (fun z hz ↦ (hscale_maps hz).2)
    have hcomp : HolderOnWith (‖r⁻¹‖₊ ^ 2 * (‖u_hs‖₊ * ‖r⁻¹‖₊ ^ (α : ℝ))) α
        (iteratedFDeriv ℝ 2 (u ∘ ch.Ψ)) S_y := by
      intro x hx y hy
      rw [huΨ_d2_eq x hx, huΨ_d2_eq y hy]
      exact hsc x hx y hy
    refine hcomp.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos hr_inv, Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by ring)
  -- `G x := fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x)` is bounded and α-Hölder on `S_x`.
  have hhs_d1_lip : LipschitzOnWith ‖u_hs‖₊
      (fderiv ℝ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) (HalfSpace m) :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (u_hs.hasFDerivAt_fderiv_of_mem hz).differentiableAt)
      (fun z hz ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_fderiv_fderiv_eq_pb]
        exact u_hs.norm_iteratedFDeriv_two_le_norm hz)
      (convex_sdHalf m)
  have hG_lip : LipschitzOnWith (r⁻¹ ^ 2 * ch.M * ‖u_hs‖).toNNReal
      (fun x ↦ fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x)) S_x := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, huΨ_d1 _ (hΦ_maps_S hx₁), huΨ_d1 _ (hΦ_maps_S hx₂),
      ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr_inv,
      Real.coe_toNNReal _ (by positivity)]
    have h1 := hhs_d1_lip.dist_le_mul _ (hscale_maps (hΦ_maps_S hx₁)).2
      _ (hscale_maps (hΦ_maps_S hx₂)).2
    rw [dist_eq_norm, dist_eq_norm, coe_nnNorm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr_inv] at h1
    have h2 := ch.hΦ_lip.dist_le_mul x₁ (hS_x_sub hx₁) x₂ (hS_x_sub hx₂)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM0] at h2
    calc r⁻¹ * ‖fderiv ℝ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • ch.Φ x₁) -
          fderiv ℝ (u_hs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (r⁻¹ • ch.Φ x₂)‖
        ≤ r⁻¹ * (‖u_hs‖ * (r⁻¹ * ‖ch.Φ x₁ - ch.Φ x₂‖)) := mul_le_mul_of_nonneg_left h1 hr_inv.le
      _ ≤ r⁻¹ * (‖u_hs‖ * (r⁻¹ * (ch.M * ‖x₁ - x₂‖))) := by gcongr
      _ = r⁻¹ ^ 2 * ch.M * ‖u_hs‖ * ‖x₁ - x₂‖ := by ring
  have hG_hol : HolderOnWith ((r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ‖u_hs‖).toNNReal α
      (fun x ↦ fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x)) S_x := by
    have h := hG_lip.holderOnWith_of_norm_le (M := (r⁻¹ * ‖u_hs‖).toNNReal)
      (fun x hx ↦ by
        rw [Real.coe_toNNReal _ (by positivity)]
        exact huΨ_d1_norm _ (hΦ_maps_S hx)) hα1
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by ring)
  -- `L x := fderiv ℝ ch.Φ x` is bounded by `ch.M` and α-Hölder on `S_x`.
  have hL_hol : HolderOnWith (ch.M ^ 3 + 2 * ch.M).toNNReal α (fderiv ℝ ch.Φ) S_x := by
    have h := ((chart_dPhi_lipschitz ch).mono hS_x_sub).holderOnWith_of_norm_le
      (M := ch.M.toNNReal)
      (fun x hx ↦ by rw [Real.coe_toNNReal _ hM0]; exact ch.hΦ_d1 x (hS_x_sub hx)) hα1
    refine h.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (pow_nonneg hM0 3), Real.coe_toNNReal _ hM0,
      Real.coe_toNNReal _ (by positivity)]
  -- `H1 x := fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x)` is α-Hölder on `S_x`.
  have hH1_hol : HolderOnWith (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ‖u_hs‖).toNNReal α
      (fun x ↦ fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x)) S_x := by
    have hcomp := huΨ_d2_hol.comp ((ch.hΦ_lip.mono hS_x_sub).holderOnWith) hΦ_maps_S
    have hcomp' : HolderOnWith
        ((r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ‖u_hs‖).toNNReal * ch.M.toNNReal ^ (α : ℝ)) α
        (fun x ↦ fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x)) S_x := by
      simpa only [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one, Function.comp_def] using hcomp
    refine hcomp'.mono_const ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ hM0,
      Real.coe_toNNReal _ (by positivity)]
    exact le_of_eq (by ring)
  -- Chain rule identity for `fderiv ℝ (fderiv ℝ u) x` on `S_x`.
  have hd2_u : ∀ x ∈ S_x, ∀ w₁ w₂,
      fderiv ℝ (fderiv ℝ u) x w₁ w₂ =
        fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁) (fderiv ℝ ch.Φ x w₂) +
          fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂) := fun x hx w₁ w₂ ↦ by
    have hd1_ev : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ ((u ∘ ch.Ψ) ∘ ch.Φ) :=
      Filter.eventually_of_mem (ch.hU.mem_nhds (hS_x_sub hx)) fun z hz ↦ by
        have hz_ev : u =ᶠ[𝓝 z] (u ∘ ch.Ψ) ∘ ch.Φ :=
          Filter.eventually_of_mem (ch.hU.mem_nhds hz) fun w hw ↦ by
            simp only [Function.comp_apply, ch.hLeft hw]
        exact hz_ev.fderiv_eq
    rw [hd1_ev.fderiv_eq]
    exact TauCeti.fderiv_fderiv_comp_apply (huΨ_cd _ (hΦ_maps_S hx))
      (ch.hΦ_cd.contDiffAt (ch.hU.mem_nhds (hS_x_sub hx))) w₁ w₂
  have hC_sup_le : r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M ≤
      r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M +
        (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
          2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
          (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
          r⁻¹ * (ch.K : ℝ)) := by
    have : 0 ≤ r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
        2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
        r⁻¹ * (ch.K : ℝ) := by positivity
    linarith
  have hC_hol_le : r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
        2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
        r⁻¹ * (ch.K : ℝ) ≤
      r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M +
        (r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
          2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
          (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M +
          r⁻¹ * (ch.K : ℝ)) := by
    have : 0 ≤ r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M := by positivity
    linarith
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · -- Sup bound on `iteratedFDeriv ℝ 2 u`
    rw [← norm_fderiv_fderiv_eq_pb]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_).trans
        (mul_le_mul_of_nonneg_right hC_sup_le hnorm0)
    rw [Real.norm_eq_abs, hd2_u x hx w₁ w₂]
    have h1 : |fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁)
        (fderiv ℝ ch.Φ x w₂)| ≤ r⁻¹ ^ 2 * ch.M ^ 2 * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ := by
      have ha1 := huΨ_d2_norm _ (hΦ_maps_S hx)
      have hL1 := ch.hΦ_d1 x (hS_x_sub hx)
      calc |fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁) (fderiv ℝ ch.Φ x w₂)|
          = ‖fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁) (fderiv ℝ ch.Φ x w₂)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁)‖ *
              ‖fderiv ℝ ch.Φ x w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x)‖ * ‖fderiv ℝ ch.Φ x w₁‖) *
              ‖fderiv ℝ ch.Φ x w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((r⁻¹ ^ 2 * ‖u_hs‖) * (ch.M * ‖w₁‖)) * (ch.M * ‖w₂‖) := by
            have hw1 : ‖fderiv ℝ ch.Φ x w₁‖ ≤ ch.M * ‖w₁‖ :=
              ((fderiv ℝ ch.Φ x).le_opNorm w₁).trans
                (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _))
            have hw2 : ‖fderiv ℝ ch.Φ x w₂‖ ≤ ch.M * ‖w₂‖ :=
              ((fderiv ℝ ch.Φ x).le_opNorm w₂).trans
                (mul_le_mul_of_nonneg_right hL1 (norm_nonneg _))
            exact mul_le_mul (mul_le_mul ha1 hw1 (norm_nonneg _) (by positivity)) hw2
              (norm_nonneg _) (by positivity)
        _ = r⁻¹ ^ 2 * ch.M ^ 2 * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ := by ring
    have h2 : |fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂)| ≤
        r⁻¹ * ch.M * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ := by
      have hg1 := huΨ_d1_norm _ (hΦ_maps_S hx)
      have hΦ2 : ‖fderiv ℝ (fderiv ℝ ch.Φ) x‖ ≤ ch.M := by
        rw [norm_fderiv_fderiv_eq_pb]; exact ch.hΦ_d2 x (hS_x_sub hx)
      calc |fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂)|
          = ‖fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x)‖ * ‖fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (r⁻¹ * ‖u_hs‖) * (ch.M * ‖w₁‖ * ‖w₂‖) := by
            have hw : ‖fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂‖ ≤ ch.M * ‖w₁‖ * ‖w₂‖ := by
              calc ‖fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂‖
                  ≤ ‖fderiv ℝ (fderiv ℝ ch.Φ) x w₁‖ * ‖w₂‖ := ContinuousLinearMap.le_opNorm _ _
                _ ≤ (‖fderiv ℝ (fderiv ℝ ch.Φ) x‖ * ‖w₁‖) * ‖w₂‖ :=
                    mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                _ ≤ (ch.M * ‖w₁‖) * ‖w₂‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hΦ2 (norm_nonneg _)) (norm_nonneg _)
                _ = ch.M * ‖w₁‖ * ‖w₂‖ := by ring
            exact mul_le_mul hg1 hw (norm_nonneg _) (by positivity)
        _ = r⁻¹ * ch.M * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ := by ring
    calc |fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁) (fderiv ℝ ch.Φ x w₂) +
          fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂)|
        ≤ |fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x) (fderiv ℝ ch.Φ x w₁) (fderiv ℝ ch.Φ x w₂)| +
          |fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x) (fderiv ℝ (fderiv ℝ ch.Φ) x w₁ w₂)| := abs_add_le _ _
      _ ≤ r⁻¹ ^ 2 * ch.M ^ 2 * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ + r⁻¹ * ch.M * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ :=
          add_le_add h1 h2
      _ = (r⁻¹ ^ 2 * ch.M ^ 2 + r⁻¹ * ch.M) * ‖u_hs‖ * ‖w₁‖ * ‖w₂‖ := by ring
  · -- Hölder bound on `iteratedFDeriv ℝ 2 u`
    rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
    refine HolderOnWith.of_dist_le fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    set dα : ℝ := ‖x₁ - x₂‖ ^ (α : ℝ)
    have hdα : 0 ≤ dα := Real.rpow_nonneg (norm_nonneg _) _
    have hdH1 : ‖fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x₁) -
        fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x₂)‖ ≤
        r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ‖u_hs‖ * dα := by
      have hd := hH1_hol.dist_le hx₁ hx₂
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hdL : ‖fderiv ℝ ch.Φ x₁ - fderiv ℝ ch.Φ x₂‖ ≤ (ch.M ^ 3 + 2 * ch.M) * dα := by
      have hd := hL_hol.dist_le hx₁ hx₂
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hdG : ‖fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x₁) - fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x₂)‖ ≤
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ‖u_hs‖ * dα := by
      have hd := hG_hol.dist_le hx₁ hx₂
      rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hd
    have hdHΦ : ‖fderiv ℝ (fderiv ℝ ch.Φ) x₁ - fderiv ℝ (fderiv ℝ ch.Φ) x₂‖ ≤ (ch.K : ℝ) * dα := by
      have h := ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two ch.Φ).mpr
        ch.hΦ_hol).dist_le (hS_x_sub hx₁) (hS_x_sub hx₂)
      rwa [dist_eq_norm, dist_eq_norm] at h
    set K_loc : ℝ := r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 +
        2 * r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) +
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M + r⁻¹ * (ch.K : ℝ)
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_hol_le hnorm0) hdα)
    rw [sub_apply, sub_apply, Real.norm_eq_abs,
      hd2_u x₁ hx₁ w₁ w₂, hd2_u x₂ hx₂ w₁ w₂]
    set H₁ := fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x₁)
    set H₂ := fderiv ℝ (fderiv ℝ (u ∘ ch.Ψ)) (ch.Φ x₂)
    set L₁ := fderiv ℝ ch.Φ x₁
    set L₂ := fderiv ℝ ch.Φ x₂
    set G₁ := fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x₁)
    set G₂ := fderiv ℝ (u ∘ ch.Ψ) (ch.Φ x₂)
    set P₁ := fderiv ℝ (fderiv ℝ ch.Φ) x₁
    set P₂ := fderiv ℝ (fderiv ℝ ch.Φ) x₂
    have hdecomp :
        (H₁ (L₁ w₁) (L₁ w₂) + G₁ (P₁ w₁ w₂)) - (H₂ (L₂ w₁) (L₂ w₂) + G₂ (P₂ w₁ w₂)) =
          ((H₁ - H₂) (L₁ w₁) (L₁ w₂) + H₂ ((L₁ - L₂) w₁) (L₁ w₂) +
            H₂ (L₂ w₁) ((L₁ - L₂) w₂)) +
          ((G₁ - G₂) (P₁ w₁ w₂) + G₂ ((P₁ - P₂) w₁ w₂)) := by
      simp only [sub_apply, map_sub]
      ring
    rw [hdecomp]
    have hL1 : ‖L₁ w₁‖ ≤ ch.M * ‖w₁‖ :=
      (L₁.le_opNorm w₁).trans
        (mul_le_mul_of_nonneg_right (ch.hΦ_d1 x₁ (hS_x_sub hx₁)) (norm_nonneg _))
    have hL1_2 : ‖L₁ w₂‖ ≤ ch.M * ‖w₂‖ :=
      (L₁.le_opNorm w₂).trans
        (mul_le_mul_of_nonneg_right (ch.hΦ_d1 x₁ (hS_x_sub hx₁)) (norm_nonneg _))
    have hL2 : ‖L₂ w₁‖ ≤ ch.M * ‖w₁‖ :=
      (L₂.le_opNorm w₁).trans
        (mul_le_mul_of_nonneg_right (ch.hΦ_d1 x₂ (hS_x_sub hx₂)) (norm_nonneg _))
    have hdLw1 : ‖(L₁ - L₂) w₁‖ ≤ (ch.M ^ 3 + 2 * ch.M) * dα * ‖w₁‖ :=
      ((L₁ - L₂).le_opNorm w₁).trans (mul_le_mul_of_nonneg_right hdL (norm_nonneg _))
    have hdLw2 : ‖(L₁ - L₂) w₂‖ ≤ (ch.M ^ 3 + 2 * ch.M) * dα * ‖w₂‖ :=
      ((L₁ - L₂).le_opNorm w₂).trans (mul_le_mul_of_nonneg_right hdL (norm_nonneg _))
    have hP1 : ‖P₁ w₁ w₂‖ ≤ ch.M * ‖w₁‖ * ‖w₂‖ := by
      have hP1n : ‖P₁‖ ≤ ch.M := by rw [norm_fderiv_fderiv_eq_pb]; exact ch.hΦ_d2 x₁ (hS_x_sub hx₁)
      calc ‖P₁ w₁ w₂‖ ≤ ‖P₁ w₁‖ * ‖w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖P₁‖ * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ (ch.M * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hP1n (norm_nonneg _)) (norm_nonneg _)
        _ = ch.M * ‖w₁‖ * ‖w₂‖ := by ring
    have hdPw : ‖(P₁ - P₂) w₁ w₂‖ ≤ (ch.K : ℝ) * dα * ‖w₁‖ * ‖w₂‖ := by
      calc ‖(P₁ - P₂) w₁ w₂‖ ≤ ‖(P₁ - P₂) w₁‖ * ‖w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖P₁ - P₂‖ * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((ch.K : ℝ) * dα * ‖w₁‖) * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hdHΦ (norm_nonneg _)) (norm_nonneg _)
        _ = (ch.K : ℝ) * dα * ‖w₁‖ * ‖w₂‖ := by ring
    have hH2n : ‖H₂‖ ≤ r⁻¹ ^ 2 * ‖u_hs‖ := huΨ_d2_norm _ (hΦ_maps_S hx₂)
    have hG2n : ‖G₂‖ ≤ r⁻¹ * ‖u_hs‖ := huΨ_d1_norm _ (hΦ_maps_S hx₂)
    have ht1 : |(H₁ - H₂) (L₁ w₁) (L₁ w₂)| ≤
        r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
      calc |(H₁ - H₂) (L₁ w₁) (L₁ w₂)|
          = ‖(H₁ - H₂) (L₁ w₁) (L₁ w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(H₁ - H₂) (L₁ w₁)‖ * ‖L₁ w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H₁ - H₂‖ * ‖L₁ w₁‖) * ‖L₁ w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ‖u_hs‖ * dα) * (ch.M * ‖w₁‖)) *
              (ch.M * ‖w₂‖) :=
            mul_le_mul (mul_le_mul hdH1 hL1 (norm_nonneg _) (by positivity)) hL1_2
              (norm_nonneg _) (by positivity)
        _ = r⁻¹ ^ 2 * r⁻¹ ^ (α : ℝ) * ch.M ^ (α : ℝ) * ch.M ^ 2 * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
            ring
    have ht2 : |H₂ ((L₁ - L₂) w₁) (L₁ w₂)| ≤
        r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
      calc |H₂ ((L₁ - L₂) w₁) (L₁ w₂)|
          = ‖H₂ ((L₁ - L₂) w₁) (L₁ w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H₂ ((L₁ - L₂) w₁)‖ * ‖L₁ w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H₂‖ * ‖(L₁ - L₂) w₁‖) * ‖L₁ w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((r⁻¹ ^ 2 * ‖u_hs‖) * ((ch.M ^ 3 + 2 * ch.M) * dα * ‖w₁‖)) * (ch.M * ‖w₂‖) :=
            mul_le_mul (mul_le_mul hH2n hdLw1 (norm_nonneg _) (by positivity)) hL1_2
              (norm_nonneg _) (by positivity)
        _ = r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by ring
    have ht3 : |H₂ (L₂ w₁) ((L₁ - L₂) w₂)| ≤
        r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
      calc |H₂ (L₂ w₁) ((L₁ - L₂) w₂)|
          = ‖H₂ (L₂ w₁) ((L₁ - L₂) w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖H₂ (L₂ w₁)‖ * ‖(L₁ - L₂) w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖H₂‖ * ‖L₂ w₁‖) * ‖(L₁ - L₂) w₂‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ((r⁻¹ ^ 2 * ‖u_hs‖) * (ch.M * ‖w₁‖)) * ((ch.M ^ 3 + 2 * ch.M) * dα * ‖w₂‖) :=
            mul_le_mul (mul_le_mul hH2n hL2 (norm_nonneg _) (by positivity)) hdLw2
              (norm_nonneg _) (by positivity)
        _ = r⁻¹ ^ 2 * ch.M * (ch.M ^ 3 + 2 * ch.M) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by ring
    have ht4 : |(G₁ - G₂) (P₁ w₁ w₂)| ≤
        (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
      calc |(G₁ - G₂) (P₁ w₁ w₂)|
          = ‖(G₁ - G₂) (P₁ w₁ w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G₁ - G₂‖ * ‖P₁ w₁ w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ‖u_hs‖ * dα) * (ch.M * ‖w₁‖ * ‖w₂‖) :=
            mul_le_mul hdG hP1 (norm_nonneg _) (by positivity)
        _ = (r⁻¹ ^ 2 * ch.M + 2 * r⁻¹) * ch.M * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by ring
    have ht5 : |G₂ ((P₁ - P₂) w₁ w₂)| ≤ r⁻¹ * (ch.K : ℝ) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by
      calc |G₂ ((P₁ - P₂) w₁ w₂)|
          = ‖G₂ ((P₁ - P₂) w₁ w₂)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖G₂‖ * ‖(P₁ - P₂) w₁ w₂‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (r⁻¹ * ‖u_hs‖) * ((ch.K : ℝ) * dα * ‖w₁‖ * ‖w₂‖) :=
            mul_le_mul hG2n hdPw (norm_nonneg _) (by positivity)
        _ = r⁻¹ * (ch.K : ℝ) * ‖u_hs‖ * dα * ‖w₁‖ * ‖w₂‖ := by ring
    have habs :
        |((H₁ - H₂) (L₁ w₁) (L₁ w₂) + H₂ ((L₁ - L₂) w₁) (L₁ w₂) +
            H₂ (L₂ w₁) ((L₁ - L₂) w₂)) +
          ((G₁ - G₂) (P₁ w₁ w₂) + G₂ ((P₁ - P₂) w₁ w₂))| ≤
          |(H₁ - H₂) (L₁ w₁) (L₁ w₂)| + |H₂ ((L₁ - L₂) w₁) (L₁ w₂)| +
            |H₂ (L₂ w₁) ((L₁ - L₂) w₂)| + |(G₁ - G₂) (P₁ w₁ w₂)| + |G₂ ((P₁ - P₂) w₁ w₂)| := by
      calc _ ≤ |(H₁ - H₂) (L₁ w₁) (L₁ w₂) + H₂ ((L₁ - L₂) w₁) (L₁ w₂) +
              H₂ (L₂ w₁) ((L₁ - L₂) w₂)| +
            |(G₁ - G₂) (P₁ w₁ w₂) + G₂ ((P₁ - P₂) w₁ w₂)| := abs_add_le _ _
        _ ≤ (|(H₁ - H₂) (L₁ w₁) (L₁ w₂) + H₂ ((L₁ - L₂) w₁) (L₁ w₂)| +
              |H₂ (L₂ w₁) ((L₁ - L₂) w₂)|) +
            (|(G₁ - G₂) (P₁ w₁ w₂)| + |G₂ ((P₁ - P₂) w₁ w₂)|) :=
            add_le_add (abs_add_le _ _) (abs_add_le _ _)
        _ ≤ ((|(H₁ - H₂) (L₁ w₁) (L₁ w₂)| + |H₂ ((L₁ - L₂) w₁) (L₁ w₂)|) +
              |H₂ (L₂ w₁) ((L₁ - L₂) w₂)|) +
            (|(G₁ - G₂) (P₁ w₁ w₂)| + |G₂ ((P₁ - P₂) w₁ w₂)|) :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ = _ := by ring
    exact habs.trans (by
      have hsum := add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) ht5
      refine hsum.trans (le_of_eq ?_)
      simp only [K_loc]
      ring)


end ChartBootstrap

end TauCeti.PDE
