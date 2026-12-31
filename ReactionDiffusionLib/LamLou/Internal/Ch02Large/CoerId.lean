/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Weighted
import Mathlib.Analysis.Calculus.Deriv.Prod
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenSpace
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeWeight
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est

/-!
# Testing the adjoint equation with a smooth function (internal)

Lam–Lou, Remark 2.2.12 (p. 45); the coercivity identity.
Let `ψ > 0` solve the adjoint equation `−ψ_t − d Δψ − c ψ = ℓ ψ` (periodic, Neumann, `PerData`),
`b = ⨍_Ω ψ`, `ψ* = ψ − b`, and let `g` be smooth with `g(·, 0) = g(·, 1)`, `ḡ = ⨍_Ω g`. Then

`∫∫ c (g − ḡ) b = ∫∫ g_t ψ* + d ∫∫ ∇g · ∇ψ − ∫∫ (c + ℓ) (g − ḡ) ψ*` (`coer_identity`).

With `g ≈ c` the left side is close to `∫∫ (c − c̄)² b`, which gives the lower bound
`‖d ∇ψ‖ ≥ κ b(0)` once `c` depends on `x` (`Coercive`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.test_identity`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.coer_identity`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The spatial derivative of a function on `E × ℝ`. -/
@[expose] def sgrad (g : E × ℝ → ℝ) (X : E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ g X).comp (ContinuousLinearMap.inl ℝ E ℝ)

/-- The time derivative of a function on `E × ℝ`. -/
@[expose] def tder (g : E × ℝ → ℝ) (X : E × ℝ) : ℝ := fderiv ℝ g X ((0 : E), (1 : ℝ))

theorem hasDerivAt_tder {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (X : E × ℝ) :
    HasDerivAt (fun s => g (X.1, s)) (tder g X) X.2 := by
  have h1 : HasDerivAt (fun s : ℝ => ((X.1 : E), s)) ((0 : E), (1 : ℝ)) X.2 :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
  exact (hg.differentiable (by simp) (X.1, X.2)).hasFDerivAt.comp_hasDerivAt X.2 h1

theorem hasFDerivAt_sgrad {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (X : E × ℝ) :
    HasFDerivAt (fun y => g (y, X.2)) (sgrad g X) X.1 :=
  (hg.differentiable (by simp) (X.1, X.2)).hasFDerivAt.comp X.1
    (hasFDerivAt_prodMk_left X.1 X.2)

theorem continuous_tder {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (tder g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

theorem continuous_sgrad {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : Continuous (sgrad g) :=
  (hg.continuous_fderiv (by simp)).clm_comp continuous_const

/-- `savg (f₁ − f₂) = savg f₁ − savg f₂` on `[0, 1]`. -/
theorem savg_sub {Ω : Set E} (hΩb : Bornology.IsBounded Ω) {f₁ f₂ : E × ℝ → ℝ}
    (h₁ : ContinuousOn f₁ (closure Ω ×ˢ Icc 0 1)) (h₂ : ContinuousOn f₂ (closure Ω ×ˢ Icc 0 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    savg Ω (fun X => f₁ X - f₂ X) t = savg Ω f₁ t - savg Ω f₂ t := by
  have hsl : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn (fun x => f (x, t)) Ω := fun hf =>
    ParamDependence.integrableOn_of_continuousOn_closure hΩb
      (hf.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨hx, ht⟩)
  simp only [savg_eq]
  rw [integral_sub (hsl h₁) (hsl h₂), sub_div]

/-- `|savg f₁ − savg f₂| ≤ δ` if `|f₁ − f₂| ≤ δ` on `Ω̄ × [0, 1]`. -/
theorem abs_savg_sub_le {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {f₁ f₂ : E × ℝ → ℝ}
    (h₁ : ContinuousOn f₁ (closure Ω ×ˢ Icc 0 1)) (h₂ : ContinuousOn f₂ (closure Ω ×ˢ Icc 0 1))
    {δ : ℝ} (hδ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |f₁ X - f₂ X| ≤ δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |savg Ω f₁ t - savg Ω f₂ t| ≤ δ := by
  have hb := hΩ.isBounded
  have e1 := savg_sub hb h₁ h₂ ht
  have e2 := savg_sub hb h₂ h₁ ht
  have l1 := le_savg (f := fun X => f₁ X - f₂ X) hΩ (h₁.sub h₂) ht (m := -δ) fun x hx => by
    have := hδ (x, t) ⟨hx, ht⟩; rw [abs_le] at this; linarith
  have l2 := le_savg (f := fun X => f₂ X - f₁ X) hΩ (h₂.sub h₁) ht (m := -δ) fun x hx => by
    have := hδ (x, t) ⟨hx, ht⟩; rw [abs_le] at this; linarith
  rw [e1] at l1
  rw [e2] at l2
  rw [abs_le]
  constructor <;> linarith

variable {Ω : Set E} {O : Opens (E × ℝ)} {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ}
  {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}

/-- **Testing the adjoint equation with a smooth periodic `g`**:
`∫∫ (c + ℓ) g ψ = ∫∫ g_t ψ + d ∫∫ ∇g · ∇ψ`. -/
theorem test_identity (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg01 : ∀ x, g (x, 0) = g (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * g X * ψ X =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * ψ X) +
        d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          ∑ i, sgrad g X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) := by
  have hΩb := hψ.bdd
  have hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1) := hg.continuous.continuousOn
  have hgtc : ContinuousOn (tder g) (closure Ω ×ˢ Icc 0 1) := (continuous_tder hg).continuousOn
  have hW := PerData.integral_weight hψ (W := g) (Wt := tder g) hgc hgtc
    (fun X _ => hasDerivAt_tder hg X) fun x _ => hg01 x
  have hG := hψ.integral_mul_lap_eq hΩ (v := g) (Dv := sgrad g) hgc
    (continuous_sgrad hg).continuousOn fun X _ => hasFDerivAt_sgrad hg X
  have i1 : IntegrableOn (fun X => g X * ψt X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hψ hgc hψ.memLp_t
  have i2 : IntegrableOn (fun X => tder g X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgtc.mul hψ.cont)
  have iL : IntegrableOn (fun X => g X * ∑ i, ψxx i i X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hψ.integrableOn_mul_lap hgc
  have iE : IntegrableOn (fun X => (c X + ℓ) * g X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (((hcc.add continuousOn_const).mul hgc).mul hψ.cont)
  rw [integral_add i1 i2] at hW
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), g X * ψt X =
      -d * (g X * ∑ i, ψxx i i X) - (c X + ℓ) * g X * ψ X := by
    filter_upwards [heq] with X hX
    rw [← Finset.mul_sum] at hX
    linear_combination (-g X) * hX
  have h3 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * ψt X =
      -d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * ∑ i, ψxx i i X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * g X * ψ X := by
    rw [integral_congr_ae hae, integral_sub (iL.const_mul _) iE, integral_const_mul]
  rw [hG] at h3
  linarith

section Adjoint

variable (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
  (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
  (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
  (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
include hΩ hψ hpos hcc heq

/-- `∫∫ g_t b = ∫∫ g a'_ψ` with `a'_ψ = ⨍_Ω (c + ℓ) ψ = −b'`. -/
theorem integral_tder_savg {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg01 : ∀ x, g (x, 0) = g (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * savg Ω ψ X.2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * sder Ω c ℓ ψ X.2 := by
  have hΩb := hψ.bdd
  have hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1) := hg.continuous.continuousOn
  have hgtc : ContinuousOn (tder g) (closure Ω ×ˢ Icc 0 1) := (continuous_tder hg).continuousOn
  have hbc : ContinuousOn (savg Ω ψ) (Icc 0 1) := continuousOn_savg hψ.isOpen hΩb hψ.cont
  have hb'c : ContinuousOn (fun t => -sder Ω c ℓ ψ t) (Icc 0 1) :=
    (continuousOn_sder hψ hcc ℓ).neg
  have hS := PerData.sub_tfun hψ hbc hb'c (adj_savg_hasDerivAt hΩ hψ hpos hcc heq)
    (savg_zero_eq_one hψ)
  have hW1 := PerData.integral_weight hψ (W := g) (Wt := tder g) hgc hgtc
    (fun X _ => hasDerivAt_tder hg X) fun x _ => hg01 x
  have hW2 := PerData.integral_weight hS (W := g) (Wt := tder g) hgc hgtc
    (fun X _ => hasDerivAt_tder hg X) fun x _ => hg01 x
  have i1 : IntegrableOn (fun X => g X * ψt X + tder g X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (integrableOn_contOn_mul hψ hgc hψ.memLp_t).add
      (integrableOn_cyl_of_continuousOn hΩb (hgtc.mul hψ.cont))
  have i2 : IntegrableOn (fun X => g X * (ψt X - -sder Ω c ℓ ψ X.2) +
      tder g X * (ψ X - savg Ω ψ X.2)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (integrableOn_contOn_mul hψ hgc hS.memLp_t).add
      (integrableOn_cyl_of_continuousOn hΩb (hgtc.mul hS.cont))
  have i3 : IntegrableOn (fun X => tder g X * savg Ω ψ X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgtc.mul (continuousOn_savg' hψ))
  have i4 : IntegrableOn (fun X => g X * sder Ω c ℓ ψ X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgc.mul (continuousOn_sder' hψ hcc ℓ))
  have h := congrArg₂ (· - ·) hW1 hW2
  simp only [sub_zero] at h
  rw [← integral_sub i1 i2] at h
  have e : (fun X => g X * ψt X + tder g X * ψ X - (g X * (ψt X - -sder Ω c ℓ ψ X.2) +
      tder g X * (ψ X - savg Ω ψ X.2))) =
      fun X => tder g X * savg Ω ψ X.2 - g X * sder Ω c ℓ ψ X.2 := by
    funext X; ring
  rw [e, integral_sub i3 i4] at h
  linarith

omit hpos heq in
/-- `∫∫ g a'_ψ = ∫∫ ḡ (c + ℓ) ψ` (Fubini). -/
theorem integral_mul_sder_eq {g : E × ℝ → ℝ} (hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * sder Ω c ℓ ψ X.2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω g X.2 * ((c X + ℓ) * ψ X) := by
  have hΩb := hψ.bdd
  have i1 : IntegrableOn (fun X => g X * sder Ω c ℓ ψ X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgc.mul (continuousOn_sder' hψ hcc ℓ))
  have i2 : IntegrableOn (fun X => savg Ω g X.2 * ((c X + ℓ) * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb
      ((PerData.continuousOn_tweight (Ω := Ω) (continuousOn_savg hψ.isOpen hΩb hgc)).mul
        ((hcc.add continuousOn_const).mul hψ.cont))
  rw [integral_cyl_interval i1, integral_cyl_interval i2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [integral_mul_const, integral_const_mul]
  rw [integral_eq_mul_savg hΩ g t, sder]
  field_simp [volume_real_ne_zero hΩ]

/-- **The coercivity identity**: for smooth `g` with `g(·, 0) = g(·, 1)` and `ḡ = ⨍_Ω g`,
`∫∫ c (g − ḡ) b = ∫∫ g_t ψ* + d ∫∫ ∇g · ∇ψ − ∫∫ (c + ℓ) (g − ḡ) ψ*`. -/
theorem coer_identity {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg01 : ∀ x, g (x, 0) = g (x, 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (g X - savg Ω g X.2) * savg Ω ψ X.2 =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * (ψ X - savg Ω ψ X.2)) +
        d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          ∑ i, sgrad g X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * (g X - savg Ω g X.2) * (ψ X - savg Ω ψ X.2) := by
  have hΩb := hψ.bdd
  have hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1) := hg.continuous.continuousOn
  have hgtc : ContinuousOn (tder g) (closure Ω ×ˢ Icc 0 1) := (continuous_tder hg).continuousOn
  have hbc : ContinuousOn (savg Ω ψ) (Icc 0 1) := continuousOn_savg hψ.isOpen hΩb hψ.cont
  have hbc' := continuousOn_savg' hψ
  have hgbc : ContinuousOn (fun X : E × ℝ => savg Ω g X.2) (closure Ω ×ˢ Icc 0 1) :=
    PerData.continuousOn_tweight (Ω := Ω) (continuousOn_savg hψ.isOpen hΩb hgc)
  have hψsc := continuousOn_dev hψ.isOpen hΩb hψ.cont
  have hcl := hcc.add (continuousOn_const (c := ℓ))
  have hT := test_identity hΩ hψ hcc heq hg hg01
  have hB := integral_tder_savg hΩ hψ hpos hcc heq hg hg01
  have hF := integral_mul_sder_eq hΩ hψ hcc (ℓ := ℓ) hgc
  have h0 := integral_tweight_dev hΩ hgc (w := fun t => ℓ * savg Ω ψ t)
    (continuousOn_const.mul hbc)
  have iA : IntegrableOn (fun X => (c X + ℓ) * g X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hcl.mul hgc).mul hψ.cont)
  have iB : IntegrableOn (fun X => savg Ω g X.2 * ((c X + ℓ) * ψ X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgbc.mul (hcl.mul hψ.cont))
  have iC : IntegrableOn (fun X => ℓ * savg Ω ψ X.2 * (g X - savg Ω g X.2))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((continuousOn_const.mul hbc').mul (hgc.sub hgbc))
  have iD : IntegrableOn (fun X => (c X + ℓ) * (g X - savg Ω g X.2) * (ψ X - savg Ω ψ X.2))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hcl.mul (hgc.sub hgbc)).mul hψsc)
  have iT : IntegrableOn (fun X => tder g X * ψ X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgtc.mul hψ.cont)
  have iTb : IntegrableOn (fun X => tder g X * savg Ω ψ X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hgtc.mul hbc')
  have iAB : IntegrableOn (fun X => (c X + ℓ) * g X * ψ X - savg Ω g X.2 * ((c X + ℓ) * ψ X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := iA.sub iB
  have iABC : IntegrableOn (fun X => (c X + ℓ) * g X * ψ X - savg Ω g X.2 * ((c X + ℓ) * ψ X) -
      ℓ * savg Ω ψ X.2 * (g X - savg Ω g X.2)) (Ω ×ˢ Ioo (0 : ℝ) 1) := iAB.sub iC
  have e1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (g X - savg Ω g X.2) * savg Ω ψ X.2 =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * g X * ψ X) -
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω g X.2 * ((c X + ℓ) * ψ X)) -
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ℓ * savg Ω ψ X.2 * (g X - savg Ω g X.2)) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          (c X + ℓ) * (g X - savg Ω g X.2) * (ψ X - savg Ω ψ X.2) := by
    rw [← integral_sub iA iB, ← integral_sub iAB iC, ← integral_sub iABC iD]
    exact integral_congr_ae (Eventually.of_forall fun X => by ring)
  have e2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * (ψ X - savg Ω ψ X.2) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * ψ X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, tder g X * savg Ω ψ X.2 := by
    rw [← integral_sub iT iTb]
    exact integral_congr_ae (Eventually.of_forall fun X => by ring)
  rw [e1, e2, h0, hT, hB, hF]
  ring

end Adjoint

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
