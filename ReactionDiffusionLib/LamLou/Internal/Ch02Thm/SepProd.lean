/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.Separation
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic

/-!
# Separation argument, steps 1–3 (internal, Theorem 2.2.13 (ii))

Lam–Lou, proof of Theorem 2.2.13 (p. 49). For positive `PerData` functions `φ`, `ψ` with
`∫∫ φ ψ |∇ log(ψ/φ)|² = 0`:

* (`dwlogq_eq_zero`) `∇ log(ψ/φ) = 0` on `Ω × (0, 1)`;
* (`ratio_eq`) `ψ(x, t) φ(x₀, t) = ψ(x₀, t) φ(x, t)` (`ψ/φ` depends on `t` only);
* (`prod_eq`) if moreover `φ_t − d Δφ − c φ = l φ` and `−ψ_t − d Δψ − c ψ = l ψ`, then `φ ψ`
  does not depend on `t ∈ (0, 1)`;
* (`phi_ratio_eq`) hence `φ(x, t) φ(x₀, s) = φ(x, s) φ(x₀, t)` (book: `v = X(x) T(t)`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal Distributions ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ ψ : E × ℝ → ℝ} {Dφ Dψ : E × ℝ → E →L[ℝ] ℝ}
  {φxx ψxx : Fin N → Fin N → E × ℝ → ℝ} {φt ψt : E × ℝ → ℝ}

/-- **Step 1**: a vanishing weighted Dirichlet integral forces `∇ log(ψ/φ) = 0`. -/
theorem dwlogq_eq_zero (hφ : PerData Ω O φ Dφ φxx φt) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hS : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 = 0) :
    ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, Dwlogq φ ψ Dφ Dψ X = 0 := by
  have hLu := hφ.logAvgHyp_of_pos hφpos
  have hLv := hψ.logAvgHyp_of_pos hψpos
  have hDwc : ContinuousOn (Dwlogq φ ψ Dφ Dψ) (closure Ω ×ˢ Icc 0 1) :=
    (hLv.cont_inv.smul hψ.contD).sub (hLu.cont_inv.smul hφ.contD)
  set f : E × ℝ → ℝ := fun X =>
    φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 with hf
  have hfc : ContinuousOn f (closure Ω ×ˢ Icc 0 1) :=
    (hφ.cont.mul hψ.cont).mul (continuousOn_finsetSum _ fun i _ =>
      (hDwc.clm_apply continuousOn_const).pow 2)
  have hsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)] f :=
    ae_restrict_of_forall_mem hφ.measurableSet fun X hX =>
      mul_nonneg (mul_pos (hφpos X (hsub hX)) (hψpos X (hsub hX))).le
        (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn
    (integrableOn_cyl_of_continuousOn hφ.bdd hfc)).1 hS
  have hEq := Measure.eqOn_open_of_ae_eq hae (hφ.isOpen.prod isOpen_Ioo) (hfc.mono hsub)
    continuousOn_const
  intro X hX
  have h0 : f X = 0 := hEq hX
  have hpos := mul_pos (hφpos X (hsub hX)) (hψpos X (hsub hX))
  have hsum : ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 = 0 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h hpos.ne'
    · exact h
  have hi : ∀ i, Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1) = 0 := fun i =>
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hsum i (Finset.mem_univ i))
  ext v
  rw [← Comparison.sum_mul_apply_single]
  simp [hi]

/-- Componentwise form of step 1: `φ ∂ᵢψ = ψ ∂ᵢφ`. -/
theorem mul_D_eq (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {X : E × ℝ}
    (hX : X ∈ Ω ×ˢ Ioo (0 : ℝ) 1) (h : Dwlogq φ ψ Dφ Dψ X = 0) (v : E) :
    φ X * Dψ X v = ψ X * Dφ X v := by
  have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  have h1 := congrArg (fun L : E →L[ℝ] ℝ => L v) h
  simp only [Dwlogq, sub_apply, smul_apply,
    smul_eq_mul, zero_apply] at h1
  have hu0 := (hφpos X hXc).ne'
  have hv0 := (hψpos X hXc).ne'
  field_simp at h1
  linarith

/-- **Step 2**: `ψ/φ` depends on `t` only. -/
theorem ratio_eq (hΩc : IsPreconnected Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hD : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, Dwlogq φ ψ Dφ Dψ X = 0) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, ψ (x, t) * φ (x₀, t) = ψ (x₀, t) * φ (x, t) := by
  intro x hx t ht
  have hc : ∀ y ∈ Ω, (y, t) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := fun y hy =>
    ⟨subset_closure hy, Ioo_subset_Icc_self ht⟩
  have hw := eq_of_hasLineDerivAt_zero (f := fun y => wlogq φ ψ (y, t)) hφ.isOpen hΩc
    (fun y hy v => by
      have hY : (y, t) ∈ Ω ×ˢ Icc (0 : ℝ) 1 := ⟨hy, Ioo_subset_Icc_self ht⟩
      have hF : HasFDerivAt (fun y => wlogq φ ψ (y, t)) (Dwlogq φ ψ Dφ Dψ (y, t)) y :=
        ((hψ.hasFDeriv _ hY).log (hψpos _ (hc y hy)).ne').sub
          ((hφ.hasFDeriv _ hY).log (hφpos _ (hc y hy)).ne')
      rw [hD (y, t) ⟨hy, ht⟩] at hF
      simpa using hF.hasLineDerivAt v) hx hx₀
  simp only [wlogq] at hw
  have e1 := congrArg Real.exp hw
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hψpos _ (hc x hx)),
    Real.exp_log (hφpos _ (hc x hx)), Real.exp_log (hψpos _ (hc x₀ hx₀)),
    Real.exp_log (hφpos _ (hc x₀ hx₀))] at e1
  have h1 := (hφpos _ (hc x hx)).ne'
  have h2 := (hφpos _ (hc x₀ hx₀)).ne'
  field_simp at e1
  linarith

/-- **Step 3**: the product `φ ψ` does not depend on `t ∈ (0, 1)`. -/
theorem prod_eq (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hD : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, Dwlogq φ ψ Dφ Dψ X = 0) {c : E × ℝ → ℝ} {d l : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = l * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = l * ψ X) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      φ (x, t) * ψ (x, t) = φ (x, s) * ψ (x, s) := by
  have hQm := hφ.measurableSet
  have h1 := hφ.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hψ.weak_t (hφ.memLp_K hφ.cont)
    (hφ.memLp_K' hφ.memLp_t) (hφ.memLp_K hψ.cont) (hφ.memLp_K' hψ.memLp_t)
  simp only [ContinuousLinearMap.mul_apply'] at h1
  refine eq_of_tensor_deriv hφ.isOpen hφ.bdd (F := fun X => φ X * ψ X) (hφ.cont.mul hψ.cont)
    fun ζ χ => ?_
  refine (integral_tensor_time hφ.isOpen hφ.bdd hφ.hO (hφ.cont.mul hψ.cont) h1 ζ χ).trans ?_
  rw [neg_eq_zero]
  have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
  have hχc : Continuous (χ : ℝ → ℝ) := χ.continuous
  have hDζ : Continuous (fderiv ℝ (ζ : E → ℝ)) := ζ.contDiff.continuous_fderiv (by simp)
  set v : E × ℝ → ℝ := fun X => ζ X.1 * χ X.2 with hv
  set Dv : E × ℝ → E →L[ℝ] ℝ := fun X => χ X.2 • fderiv ℝ (ζ : E → ℝ) X.1 with hDv
  have hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 1) :=
    ((hζc.comp continuous_fst).mul (hχc.comp continuous_snd)).continuousOn
  have hDvc : ContinuousOn Dv (closure Ω ×ˢ Icc 0 1) :=
    ((hχc.comp continuous_snd).smul (hDζ.comp continuous_fst)).continuousOn
  have hvF : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1 :=
    fun X _ => ((ζ.contDiff.differentiable (by simp)) X.1).hasFDerivAt.mul_const (χ X.2)
  -- multipliers `v ψ` and `v φ`
  have g1 := hφ.integral_mul_lap_eq hΩ (v := fun X => v X * ψ X)
    (Dv := fun X => v X • Dψ X + ψ X • Dv X) (hvc.mul hψ.cont)
    ((hvc.smul hψ.contD).add (hψ.cont.smul hDvc))
    (fun X hX => (hvF X hX).mul (hψ.hasFDeriv X hX) |>.congr_fderiv (by
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]))
  have g2 := hψ.integral_mul_lap_eq hΩ (v := fun X => v X * φ X)
    (Dv := fun X => v X • Dφ X + φ X • Dv X) (hvc.mul hφ.cont)
    ((hvc.smul hφ.contD).add (hφ.cont.smul hDvc))
    (fun X hX => (hvF X hX).mul (hφ.hasFDeriv X hX) |>.congr_fderiv (by
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]))
  have I1 := hφ.integrableOn_mul_lap (f := fun X => v X * ψ X) (hvc.mul hψ.cont)
  have I2 := hψ.integrableOn_mul_lap (f := fun X => v X * φ X) (hvc.mul hφ.cont)
  have hae : (fun X => ζ X.1 * χ X.2 * (φt X * ψ X + φ X * ψt X)) =ᵐ[
      volume.restrict (Ω ×ˢ Ioo 0 1)] fun X =>
        d * (v X * ψ X * ∑ i, φxx i i X) - d * (v X * φ X * ∑ i, ψxx i i X) := by
    filter_upwards [hφeq, hψeq] with X h1 h2
    rw [← Finset.mul_sum] at h1 h2
    simp only [hv]
    linear_combination (ζ X.1 * χ X.2 * ψ X) * h1 - (ζ X.1 * χ X.2 * φ X) * h2
  rw [integral_congr_ae hae, integral_sub (I1.const_mul d) (I2.const_mul d), integral_const_mul,
    integral_const_mul, g1, g2, ← mul_sub, neg_sub_neg]
  have I3 : IntegrableOn (fun X => ∑ i, (v X • Dφ X + φ X • Dv X) (EuclideanSpace.single i 1) *
      Dψ X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφ.bdd (continuousOn_finsetSum _ fun i _ =>
      (((hvc.smul hφ.contD).add (hφ.cont.smul hDvc)).clm_apply continuousOn_const).mul
        (hψ.contDi i))
  have I4 : IntegrableOn (fun X => ∑ i, (v X • Dψ X + ψ X • Dv X) (EuclideanSpace.single i 1) *
      Dφ X (EuclideanSpace.single i 1)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hφ.bdd (continuousOn_finsetSum _ fun i _ =>
      (((hvc.smul hψ.contD).add (hψ.cont.smul hDvc)).clm_apply continuousOn_const).mul
        (hφ.contDi i))
  rw [← integral_sub I3 I4]
  have hz : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ((∑ i, (v X • Dφ X + φ X • Dv X)
      (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) -
      ∑ i, (v X • Dψ X + ψ X • Dv X) (EuclideanSpace.single i 1) *
        Dφ X (EuclideanSpace.single i 1)) = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (0 : ℝ) := by
    refine setIntegral_congr_fun hQm fun X hX => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm := mul_D_eq hφpos hψpos hX (hD X hX) (EuclideanSpace.single i 1)
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination Dv X (EuclideanSpace.single i 1) * hm
  rw [hz, integral_zero, mul_zero]

/-- **Step 3'**: `φ(x, t) φ(x₀, s) = φ(x, s) φ(x₀, t)` (book: `v = X(x) T(t)`). -/
theorem phi_ratio_eq (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hD : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, Dwlogq φ ψ Dφ Dψ X = 0) {c : E × ℝ → ℝ} {d l : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = l * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = l * ψ X) {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      φ (x, t) * φ (x₀, s) = φ (x, s) * φ (x₀, t) := by
  have hΩc : IsPreconnected Ω := (isSmoothConnectedDomain_iff.mp hΩ).2.isPreconnected
  have hP := prod_eq hΩ hφ hψ hφpos hψpos hD hφeq hψeq
  have hR := ratio_eq hΩc hφ hψ hφpos hψpos hD hx₀
  intro x hx t ht s hs
  have hc : ∀ y ∈ Ω, ∀ r ∈ Ioo (0 : ℝ) 1, (y, r) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    fun y hy r hr => ⟨subset_closure hy, Ioo_subset_Icc_self hr⟩
  have p1 := hφpos _ (hc x hx t ht)
  have p2 := hφpos _ (hc x hx s hs)
  have p3 := hφpos _ (hc x₀ hx₀ t ht)
  have p4 := hφpos _ (hc x₀ hx₀ s hs)
  have q3 := hψpos _ (hc x₀ hx₀ t ht)
  have q4 := hψpos _ (hc x₀ hx₀ s hs)
  -- `(φ(x, t) φ(x₀, s))² = (φ(x, s) φ(x₀, t))²`
  have hsq : (φ (x, t) * φ (x₀, s)) ^ 2 = (φ (x, s) * φ (x₀, t)) ^ 2 := by
    have e1 := hR x hx t ht
    have e2 := hR x hx s hs
    have e3 := hP x hx t ht s hs
    have e4 := hP x₀ hx₀ t ht s hs
    -- multiply out with `ψ(x, ·) = (ψ(x₀, ·)/φ(x₀, ·)) φ(x, ·)`
    have k1 : ψ (x, t) = ψ (x₀, t) / φ (x₀, t) * φ (x, t) := by
      field_simp; linarith
    have k2 : ψ (x, s) = ψ (x₀, s) / φ (x₀, s) * φ (x, s) := by
      field_simp; linarith
    rw [k1, k2] at e3
    have e5 : φ (x, t) ^ 2 * (ψ (x₀, t) * φ (x₀, s)) =
        φ (x, s) ^ 2 * (ψ (x₀, s) * φ (x₀, t)) := by
      field_simp at e3; linear_combination e3
    have e6 : ψ (x₀, t) = φ (x₀, s) * ψ (x₀, s) / φ (x₀, t) := by
      field_simp; linarith
    rw [e6] at e5
    field_simp at e5
    linear_combination e5
  exact (pow_left_inj₀ (mul_pos p1 p4).le (mul_pos p2 p3).le two_ne_zero).1 hsq

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
