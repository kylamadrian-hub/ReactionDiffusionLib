/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
public import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Approx
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder
import TauCeti.Analysis.Sobolev.Leibniz

/-!
# Integral identities for a periodic Neumann solution (internal)

Lam–Lou, Remark 2.2.15 (p. 50), first part. For `ψ` with `PerData` on `Ω × (0, 1)`:

* `integral_tder_sq`: `∫∫ G_t ψ² = −2 ∫∫ G ψ ψ_t` for a smooth `G` with `G(·, 0) = G(·, 1)`
  (the weak time derivative of `G ψ²`, whose time average vanishes);
* `integral_mul_lap_corr`: `∫∫ G ψ Δψ = −∫∫ ∇(G ψ) · ∇ψ` (Green, Neumann condition of `ψ`);
* `energy_adj`: for `−ψ_t − d Δψ − q ψ = ℓ ψ`,
  `d ∫∫ |∇ψ|² = ∫∫ q ψ² + ℓ ∫∫ ψ²` (multiplier `ψ`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Lim

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

variable {Ω : Set E} {O : Opens (E × ℝ)} {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ}
  {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}

/-- **Time integration by parts against a smooth weight**: `∫∫ G_t ψ² = −2 ∫∫ G ψ ψ_t`. -/
theorem integral_tder_sq (hψ : PerData Ω O ψ Dψ ψxx ψt) {G : E × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hG01 : ∀ x ∈ Ω, G (x, 0) = G (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ G X ((0 : E), (1 : ℝ)) * ψ X ^ 2 =
      -(2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, G X * ψ X * ψt X) := by
  have h1 := hψ.weak_t.bilin_of_memLp (ContinuousLinearMap.mul ℝ ℝ) (p := 2) (p' := 2)
    (q := 2) (q' := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [ENNReal.inv_two_add_inv_two]) (by norm_num [ENNReal.inv_two_add_inv_two])
    (by norm_num [ENNReal.inv_two_add_inv_two]) hψ.weak_t (hψ.memLp_K hψ.cont)
    (hψ.memLp_K' hψ.memLp_t) (hψ.memLp_K hψ.cont) (hψ.memLp_K' hψ.memLp_t)
  simp only [ContinuousLinearMap.mul_apply'] at h1
  have h2 := h1.contDiff_smul hG
  have hGc : Continuous G := hG.continuous
  have hGt : Continuous fun X => fderiv ℝ G X ((0 : E), (1 : ℝ)) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  set Lt : E × ℝ → ℝ := fun X => 2 * (G X * ψ X * ψt X) +
    fderiv ℝ G X ((0 : E), (1 : ℝ)) * ψ X ^ 2 with hLt
  have hL : HasWeakLineDerivOn volume O (fun X => G X • (ψ X * ψ X)) Lt (0, 1) :=
    h2.congr_ae_deriv (Eventually.of_forall fun X => by simp only [hLt, smul_eq_mul]; ring)
  have hLc : ContinuousOn (fun X => G X • (ψ X * ψ X)) (closure Ω ×ˢ Icc 0 1) :=
    hGc.continuousOn.smul (hψ.cont.mul hψ.cont)
  have hGψc : ContinuousOn (fun X => G X * ψ X) (closure Ω ×ˢ Icc 0 1) :=
    hGc.continuousOn.mul hψ.cont
  have I1 : IntegrableOn (fun X => 2 * (G X * ψ X * ψt X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hψ.integrableOn_mul_t hGψc).const_mul 2
  have I2 : IntegrableOn (fun X => fderiv ℝ G X ((0 : E), (1 : ℝ)) * ψ X ^ 2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd (hGt.continuousOn.mul (hψ.cont.pow 2))
  have hint : IntegrableOn Lt (Ω ×ˢ Ioo (0 : ℝ) 1) := I1.add I2
  have hae := ae_integral_timeDeriv_eq_zero (Ω := ⟨Ω, hψ.isOpen⟩) hψ.hO.ge hL
    (fun _ _ hKΩ => (integrableOn_cyl_of_continuousOn hψ.bdd hLc).mono_set
      (prod_mono hKΩ subset_rfl))
    (fun _ _ hKΩ => hint.mono_set (prod_mono hKΩ subset_rfl))
    (hLc.mono (prod_mono subset_closure subset_rfl))
    (fun x hx => by simp only [hψ.per x hx, hG01 x hx])
  have h0 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, Lt X = 0 := by
    rw [integral_cyl_space hint]
    refine integral_eq_zero_of_ae ?_
    rw [EventuallyEq, ae_restrict_iff' hψ.isOpen.measurableSet]
    exact hae
  rw [hLt] at h0
  beta_reduce at h0
  rw [integral_add I1 I2, integral_const_mul] at h0
  linarith

/-- **Green's identity with the multiplier `G ψ`**: `∫∫ G ψ Δψ = −∫∫ ∇(G ψ) · ∇ψ`. -/
theorem integral_mul_lap_corr (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, G X * ψ X * ∑ i, ψxx i i X =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (G X * Dψ X (EuclideanSpace.single i 1) +
        ψ X * dx G X (EuclideanSpace.single i 1)) * Dψ X (EuclideanSpace.single i 1) := by
  have hGc : Continuous G := hG.continuous
  have h := hψ.integral_mul_lap_eq hΩ (v := fun X => G X * ψ X)
    (Dv := fun X => G X • Dψ X + ψ X • dx G X) (hGc.continuousOn.mul hψ.cont)
    ((hGc.continuousOn.smul hψ.contD).add (hψ.cont.smul (continuous_dx hG).continuousOn))
    (fun X hX => (hasFDerivAt_dx hG X).mul (hψ.hasFDeriv X hX))
  rw [h]
  rfl

/-- **The energy identity of the adjoint problem**: if `−ψ_t − d Δψ − q ψ = ℓ ψ`, then
`d ∫∫ |∇ψ|² = ∫∫ q ψ² + ℓ ∫∫ ψ²`. -/
theorem energy_adj (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    {d ℓ : ℝ} {q : E × ℝ → ℝ} (hq : ContinuousOn q (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - q X * ψ X = ℓ * ψ X) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, q X * ψ X ^ 2) + ℓ * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X ^ 2 := by
  have h0 := hψ.integral_time_pair hψ
  have hψt : IntegrableOn (fun X => ψ X * ψt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hψ.integrableOn_mul_t hψ.cont
  have h0' : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X * ψt X = 0 := by
    rw [integral_add hψt hψt] at h0
    linarith
  have hgr := hψ.integral_mul_lap_eq hΩ hψ.cont hψ.contD hψ.hasFDeriv
  have hlap : IntegrableOn (fun X => ψ X * ∑ i, ψxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hψ.integrableOn_mul_lap hψ.cont
  have hqψ : IntegrableOn (fun X => q X * ψ X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd (hq.mul (hψ.cont.pow 2))
  have hψ2 : IntegrableOn (fun X => ψ X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd (hψ.cont.pow 2)
  have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ℓ * ψ X ^ 2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (-(ψ X * ψt X) - d * (ψ X * ∑ i, ψxx i i X) -
        q X * ψ X ^ 2) := by
    refine integral_congr_ae (heq.mono fun X hX => ?_)
    rw [← Finset.mul_sum] at hX
    change ℓ * ψ X ^ 2 = -(ψ X * ψt X) - d * (ψ X * ∑ i, ψxx i i X) - q X * ψ X ^ 2
    linear_combination (-ψ X) * hX
  have A1 : IntegrableOn (fun X => -(ψ X * ψt X)) (Ω ×ˢ Ioo (0 : ℝ) 1) := hψt.neg
  have A2 : IntegrableOn (fun X => d * (ψ X * ∑ i, ψxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hlap.const_mul d
  have A12 : IntegrableOn (fun X => -(ψ X * ψt X) - d * (ψ X * ∑ i, ψxx i i X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := A1.sub A2
  rw [integral_const_mul, integral_sub A12 hqψ, integral_sub A1 A2, integral_neg,
    integral_const_mul, h0', hgr] at e
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
