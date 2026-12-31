/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.WeakTest
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Bilinear.Holder

/-!
# The separation argument of Theorem 2.2.13 (internal)

Lam–Lou, proof of Theorem 2.2.13 (pp. 49–50). Let `φ` solve `φ_t − d Δφ − c φ = l φ` and `ψ`
solve `−ψ_t − d Δψ − c ψ = l ψ` (positive, `PerData`), and suppose
`∫∫ φ ψ |∇ log(ψ/φ)|² = 0`. Then `c(x, t) − c(y, t)` does not depend on `t ∈ (0, 1)`
(`sep_of_integral_eq_zero`).

Route (weak form of the book's argument, which substitutes `u = h(t) v` into the equations and
uses classical derivatives):

1. `∇ log(ψ/φ) = 0` on `Ω × (0, 1)` (continuous nonnegative integrand), so `ψ/φ` depends on
   `t` only and `φ ∇ψ = ψ ∇φ`;
2. the product `P = φ ψ` has weak time derivative `φ_t ψ + φ ψ_t = d (ψ Δφ − φ Δψ)`, and
   `∫∫ ζ χ (ψ Δφ − φ Δψ) = ∫∫ ∇(ζ χ) · (φ ∇ψ − ψ ∇φ) = 0`, so `P` does not depend on `t`
   (du Bois-Reymond lemma);
3. hence `φ(x, t)/φ(x₀, t)` does not depend on `t` (book: `v = X(x) T(t)`);
4. the weak form of the equation of `φ` tested with `ζ(x) χ(t)`, combined for two spatial test
   functions so that the time-derivative terms cancel, gives
   `∫_Ω ζ (c(·, t) − c(·, s₀)) φ(·, s₀) = κ(t) ∫_Ω ζ φ(·, s₀)` for all `ζ`, hence
   `c(x, t) − c(x, s₀) = κ(t)`.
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

/-- **Fundamental lemma on `Ω`** for continuous functions. -/
theorem eq_zero_of_forall_test {Ω : Set E} (hΩo : IsOpen Ω) {g : E → ℝ} (hg : ContinuousOn g Ω)
    (h : ∀ ζ : 𝓓(⟨Ω, hΩo⟩, ℝ), ∫ x in Ω, ζ x * g x = 0) : ∀ x ∈ Ω, g x = 0 := by
  have hae := hΩo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := g) (μ := volume)
    (hg.locallyIntegrableOn hΩo.measurableSet) fun φ hφ hφc hφs => by
      have h1 := h ⟨φ, hφ, hφc, hφs⟩
      rw [← h1]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hφs h')
      simp [this]
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hΩo.measurableSet).2 hae) hΩo hg
    continuousOn_const

/-- **Fundamental lemma on `(0, 1)`** for continuous functions. -/
theorem eq_zero_of_forall_test_Ioo {g : ℝ → ℝ} (hg : ContinuousOn g (Ioo 0 1))
    (h : ∀ χ : 𝓓(unitIoo, ℝ), ∫ t in Ioo (0 : ℝ) 1, χ t * g t = 0) :
    ∀ t ∈ Ioo (0 : ℝ) 1, g t = 0 := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := g) (μ := volume)
    (hg.locallyIntegrableOn measurableSet_Ioo) fun φ hφ hφc hφs => by
      have h1 := h ⟨φ, hφ, hφc, hφs⟩
      rw [← h1]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : φ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hx (hφs h')
      simp [this]
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).2 hae) isOpen_Ioo hg
    continuousOn_const

/-- A continuous function on the closed cylinder whose tensor-tested time derivative vanishes
does not depend on `t ∈ (0, 1)`. -/
theorem eq_of_tensor_deriv {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {F : E × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 1))
    (h : ∀ (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) (χ : 𝓓(unitIoo, ℝ)),
      ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * ∫ x in Ω, ζ x * F (x, t) = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, F (x, t) = F (x, s) := by
  -- for each `χ`, `γ(x) = ∫_0^1 χ' F(x, ·)` vanishes on `Ω`
  have key : ∀ χ : 𝓓(unitIoo, ℝ), ∀ x ∈ Ω,
      ∫ t in (0 : ℝ)..1, deriv (χ : ℝ → ℝ) t * F (x, t) = 0 := by
    intro χ
    have hχc : Continuous (deriv (χ : ℝ → ℝ)) := χ.contDiff.continuous_deriv (by simp)
    have hγc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, deriv (χ : ℝ → ℝ) t * F (x, t))
        (closure Ω) :=
      continuousOn_timeInt hΩb.isCompact_closure ((hχc.comp continuous_snd).continuousOn.mul hF)
    refine eq_zero_of_forall_test hΩo (hγc.mono subset_closure) fun ζ => ?_
    have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
    have hint : IntegrableOn (fun X => ζ X.1 * deriv (χ : ℝ → ℝ) X.2 * F X)
        (Ω ×ˢ Ioo (0 : ℝ) 1) :=
      integrableOn_cyl_of_continuousOn hΩb (((hζc.comp continuous_fst).mul
        (hχc.comp continuous_snd)).continuousOn.mul hF)
    have h1 := integral_cyl_space hint
    rw [integral_cyl_tensor hint, h ζ χ] at h1
    refine Eq.trans ?_ h1.symm
    refine setIntegral_congr_fun hΩo.measurableSet fun x _ => ?_
    simp only
    rw [eq_comm]
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul (ζ x) fun t => deriv (χ : ℝ → ℝ) t * F (x, t)
  intro x hx
  have hsl : ContinuousOn (fun t => F (x, t)) (Ioo 0 1) :=
    hF.comp (continuousOn_const.prodMk continuousOn_id) fun t ht =>
      ⟨subset_closure hx, Ioo_subset_Icc_self ht⟩
  obtain ⟨C, hC⟩ := hsl.exists_eqOn_const_Ioo_of_integral_deriv_smul_eq_zero fun g hg hgs => by
    have hgc : HasCompactSupport g :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        ((Metric.isBounded_Ioo 0 1).subset hgs)
    have h1 := key ⟨g, hg, hgc, hgs⟩ x hx
    simp only [smul_eq_mul]
    rw [← h1]
    exact integral_eq_of_vanish (deriv_testFun_vanish ⟨g, hg, hgc, hgs⟩) _
  intro t ht s hs
  exact (hC ht).trans (hC hs).symm

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
