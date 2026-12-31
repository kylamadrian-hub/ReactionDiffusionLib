/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Lim.Ident

/-!
# The averaging estimate (internal)

Lam–Lou, Remark 2.2.15 (p. 50), first part. For the adjoint equation of the rescaled problem,
`−ψ_t − d Δψ − d c ψ = d λ ψ` (period `1`, `d = τ⁻¹`), and a smooth `G` with `G(·, 0) = G(·, 1)`:

`∫∫ G_t ψ² = −2 ∫∫ G ψ ψ_t = d (−2 ∫∫ ∇(G ψ) · ∇ψ + 2 ∫∫ G (c + λ) ψ²)`,

so `|∫∫ G_t ψ²| ≤ d ((2 B₀ + B₁) ∫∫ |∇ψ|² + (N B₁ + 2 B₀ B) ∫∫ ψ²)` with bounds `|G| ≤ B₀`,
`|∂_i G| ≤ B₁`, `|c + λ| ≤ B` (`abs_integral_tder_sq_le`). The time oscillation of `G_t` thus
costs a factor `d = τ⁻¹`.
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

theorem abs_term_le {G a p g B₀ B₁ : ℝ} (hG : |G| ≤ B₀) (hg : |g| ≤ B₁) :
    |(G * a + p * g) * a| ≤ (B₀ + B₁ / 2) * (a * a) + B₁ / 2 * p ^ 2 := by
  have hB₁ : 0 ≤ B₁ := (abs_nonneg _).trans hg
  have h0 : |(G * a + p * g) * a| ≤ |G| * (|a| * |a|) + |g| * (|p| * |a|) := by
    have e : (G * a + p * g) * a = G * a * a + p * g * a := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    simp only [abs_mul]
    ring
  have e1 : |a| * |a| = a * a := abs_mul_abs_self a
  have h2 : |G| * (|a| * |a|) ≤ B₀ * (|a| * |a|) :=
    mul_le_mul_of_nonneg_right hG (by positivity)
  have h3 : |g| * (|p| * |a|) ≤ B₁ * (|p| * |a|) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h4 : 2 * (|p| * |a|) ≤ p ^ 2 + a * a := by
    nlinarith [two_mul_le_add_sq |p| |a|, sq_abs p, sq_abs a]
  have h5 : B₁ * (|p| * |a|) ≤ B₁ * ((p ^ 2 + a * a) / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hB₁
  rw [e1] at h2 h0
  linarith

theorem abs_sum_term_le (a g : Fin N → ℝ) {G p B₀ B₁ : ℝ} (hG : |G| ≤ B₀)
    (hg : ∀ i, |g i| ≤ B₁) :
    |∑ i, (G * a i + p * g i) * a i| ≤
      (B₀ + B₁ / 2) * ∑ i, a i * a i + N * (B₁ / 2) * p ^ 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_term_le (a := a i) (p := p) hG (hg i)).trans
    (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

variable {Ω : Set E} {O : Opens (E × ℝ)} {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ}
  {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}

/-- **The averaging identity** `∫∫ G_t ψ² = d (−2 ∫∫ ∇(G ψ) · ∇ψ + 2 ∫∫ G (c + λ) ψ²)`. -/
theorem integral_tder_sq_eq (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    {d lam : ℝ} {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - d * c X * ψ X = d * lam * ψ X)
    {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG01 : ∀ x ∈ Ω, G (x, 0) = G (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ G X ((0 : E), (1 : ℝ)) * ψ X ^ 2 =
      d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        (-2 * ∑ i, (G X * Dψ X (EuclideanSpace.single i 1) +
          ψ X * dx G X (EuclideanSpace.single i 1)) * Dψ X (EuclideanSpace.single i 1) +
        2 * (G X * (c X + lam) * ψ X ^ 2)) := by
  have hGc : Continuous G := hG.continuous
  have h1 := integral_tder_sq hψ hG hG01
  have I1 : IntegrableOn (fun X => G X * ψ X * ∑ i, ψxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hψ.integrableOn_mul_lap (hGc.continuousOn.mul hψ.cont)
  have I2 : IntegrableOn (fun X => G X * (c X + lam) * ψ X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd
      ((hGc.continuousOn.mul (hc.add continuousOn_const)).mul (hψ.cont.pow 2))
  have hSc : ContinuousOn (fun X => ∑ i, (G X * Dψ X (EuclideanSpace.single i 1) +
      ψ X * dx G X (EuclideanSpace.single i 1)) * Dψ X (EuclideanSpace.single i 1))
      (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => ((hGc.continuousOn.mul (hψ.contDi i)).add
      (hψ.cont.mul ((continuous_dx hG).clm_apply continuous_const).continuousOn)).mul
        (hψ.contDi i)
  have I3 := integrableOn_cyl_of_continuousOn hψ.bdd hSc
  have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, G X * ψ X * ψt X =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (-(d * (G X * ψ X * ∑ i, ψxx i i X)) -
        d * (G X * (c X + lam) * ψ X ^ 2)) := by
    refine integral_congr_ae (heq.mono fun X hX => ?_)
    rw [← Finset.mul_sum] at hX
    change G X * ψ X * ψt X = -(d * (G X * ψ X * ∑ i, ψxx i i X)) -
      d * (G X * (c X + lam) * ψ X ^ 2)
    linear_combination (-(G X * ψ X)) * hX
  have I1' : IntegrableOn (fun X => -(d * (G X * ψ X * ∑ i, ψxx i i X)))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := (I1.const_mul d).neg
  rw [integral_sub I1' (I2.const_mul d), integral_neg, integral_const_mul, integral_const_mul,
    integral_mul_lap_corr hΩ hψ hG] at e
  rw [h1, e]
  have J1 : IntegrableOn (fun X => -2 * ∑ i, (G X * Dψ X (EuclideanSpace.single i 1) +
      ψ X * dx G X (EuclideanSpace.single i 1)) * Dψ X (EuclideanSpace.single i 1))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := I3.const_mul (-2)
  rw [integral_add J1 (I2.const_mul 2), integral_const_mul, integral_const_mul]
  ring

/-- **The averaging estimate**:
`|∫∫ G_t ψ²| ≤ d ((2 B₀ + B₁) ∫∫ |∇ψ|² + (N B₁ + 2 B₀ B) ∫∫ ψ²)`. -/
theorem abs_integral_tder_sq_le (hΩ : IsSmoothConnectedDomain Ω)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) {d lam : ℝ} (hd : 0 ≤ d) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - d * c X * ψ X = d * lam * ψ X)
    {G : E × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hG01 : ∀ x ∈ Ω, G (x, 0) = G (x, 1))
    {B₀ B₁ B : ℝ} (hB₀ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |G X| ≤ B₀)
    (hB₁ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ∀ i, |dx G X (EuclideanSpace.single i 1)| ≤ B₁)
    (hB : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X + lam| ≤ B) :
    |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, fderiv ℝ G X ((0 : E), (1 : ℝ)) * ψ X ^ 2| ≤
      d * ((2 * B₀ + B₁) * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) +
        (N * B₁ + 2 * B₀ * B) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X ^ 2) := by
  rw [integral_tder_sq_eq hΩ hψ hc heq hG hG01, abs_mul, abs_of_nonneg hd]
  refine mul_le_mul_of_nonneg_left ?_ hd
  have K1 : IntegrableOn (fun X =>
      ∑ i, Dψ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd
      (continuousOn_finsetSum _ fun i _ => (hψ.contDi i).mul (hψ.contDi i))
  have K2 : IntegrableOn (fun X => ψ X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hψ.bdd (hψ.cont.pow 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (K1.const_mul _)
    (K2.const_mul _)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((K1.const_mul _).add (K2.const_mul _)) ?_
  filter_upwards [ae_restrict_mem (hψ.isOpen.measurableSet.prod measurableSet_Ioo)] with X hX
  have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  have hS := abs_sum_term_le (fun i => Dψ X (EuclideanSpace.single i 1))
    (fun i => dx G X (EuclideanSpace.single i 1)) (p := ψ X) (hB₀ X hX') (hB₁ X hX')
  have hG0 : 0 ≤ B₀ := (abs_nonneg _).trans (hB₀ X hX')
  have h2 : |G X * (c X + lam) * ψ X ^ 2| ≤ B₀ * B * ψ X ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (ψ X))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB₀ X hX') (hB X hX') (abs_nonneg _) hG0)
      (sq_nonneg _)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Lim

end
