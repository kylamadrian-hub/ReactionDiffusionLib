/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Weighted
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass

/-!
# The gradient pairing for large diffusion: the weight `a/b` and a lower bound (internal)

Lam–Lou, Remark 2.2.12 (p. 45). Let
`φ > 0` solve `φ_t − d Δφ − c φ = ℓ φ` and `ψ > 0` solve `−ψ_t − d Δψ − c ψ = ℓ ψ` (periodic,
Neumann, `PerData`), `|c|, |ℓ| ≤ M`, `a = ⨍_Ω φ`, `b = ⨍_Ω ψ`, `φ* = φ − a`, `ψ* = ψ − b`,
`e = φ_t − a'`. With the weight `W = a/b` (`wgt`, derivative `wgtd`):

* `grad_split`: `d ∫∫ ∇φ·∇ψ = d ∫∫ W |∇ψ|² + ∫∫ (½ W' − (c + ℓ) W) ψ*² + ∫∫ (c + ℓ) φ* ψ*
  − ∫∫ ψ* e` (`grad_pair_eq` and `weighted_adj`, since `W ψ = a + W ψ*`);
* `wgt_lower`, `wgt_upper`, `abs_wgtd_le`: `r ≤ e^{4M} W ≤ e^{8M} r` with `r = a(0)/b(0)` and
  `|W'| ≤ 4 M W`;
* `grad_lower`: `d ∫∫ ∇φ·∇ψ ≥ d (r / e^{4M}) X − 4 M e^{4M} r C_P X
  − (2 M √(∫∫ φ*²) + √(∫∫ e²)) √C_P √X` with `X = ∫∫ |∇ψ|²` (Poincaré constant `C_P`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.grad_split`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.grad_lower`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- The weight `W(t) = a(t)/b(t)`, `a = ⨍_Ω φ`, `b = ⨍_Ω ψ`. -/
def wgt (Ω : Set E) (φ ψ : E × ℝ → ℝ) (t : ℝ) : ℝ := savg Ω φ t / savg Ω ψ t

/-- The derivative of the weight: `W' = (a' b − a b')/b²` with `a' = sder φ`, `b' = −sder ψ`. -/
def wgtd (Ω : Set E) (c : E × ℝ → ℝ) (ℓ : ℝ) (φ ψ : E × ℝ → ℝ) (t : ℝ) : ℝ :=
  (sder Ω c ℓ φ t * savg Ω ψ t + savg Ω φ t * sder Ω c ℓ ψ t) / savg Ω ψ t ^ 2

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ ψ : E × ℝ → ℝ} {Dφ Dψ : E × ℝ → E →L[ℝ] ℝ}
  {φxx ψxx : Fin N → Fin N → E × ℝ → ℝ} {φt ψt : E × ℝ → ℝ}

theorem hasDerivAt_wgt (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (wgt Ω φ ψ) (wgtd Ω c ℓ φ ψ t) t := fun t ht => by
  have ha := savg_hasDerivAt hΩ hφ hφpos hcc hφeq t ht
  have hb := adj_savg_hasDerivAt hΩ hψ hψpos hcc hψeq t ht
  have hb0 : savg Ω ψ t ≠ 0 := (savg_pos hΩ hψ hψpos (Ioo_subset_Icc_self ht)).ne'
  exact (ha.div hb hb0).congr_deriv (by simp only [wgtd]; ring)

theorem continuousOn_wgt (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) :
    ContinuousOn (wgt Ω φ ψ) (Icc 0 1) :=
  (continuousOn_savg hφ.isOpen hφ.bdd hφ.cont).div (continuousOn_savg hψ.isOpen hψ.bdd hψ.cont)
    fun _ ht => (savg_pos hΩ hψ hψpos ht).ne'

theorem continuousOn_wgtd (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (ℓ : ℝ) :
    ContinuousOn (wgtd Ω c ℓ φ ψ) (Icc 0 1) := by
  have ha := continuousOn_savg hφ.isOpen hφ.bdd hφ.cont
  have hb := continuousOn_savg hψ.isOpen hψ.bdd hψ.cont
  exact (((continuousOn_sder hφ hcc ℓ).mul hb).add (ha.mul (continuousOn_sder hψ hcc ℓ))).div
    (hb.pow 2) fun _ ht => pow_ne_zero 2 (savg_pos hΩ hψ hψpos ht).ne'

theorem wgt_zero_eq_one (hφ : PerData Ω O φ Dφ φxx φt) (hψ : PerData Ω O ψ Dψ ψxx ψt) :
    wgt Ω φ ψ 0 = wgt Ω φ ψ 1 := by
  rw [wgt, wgt, savg_zero_eq_one hφ, savg_zero_eq_one hψ]

section Bounds

variable (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
  (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) (hψ : PerData Ω O ψ Dψ ψxx ψt)
  (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
  (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
  (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
  (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
  {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M)
include hΩ hφ hφpos hψ hψpos hcc hφeq hψeq hM hℓ

/-- `a(0)/b(0) ≤ e^{4M} W(t)`. -/
theorem wgt_lower {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    savg Ω φ 0 / savg Ω ψ 0 ≤ Real.exp (4 * M) * wgt Ω φ ψ t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 := savg_le_exp_mul hΩ hφ hφpos hcc hφeq hM hℓ ht h0
  have h2 := adj_savg_le_exp_mul hΩ hψ hψpos hcc hψeq hM hℓ h0 ht
  have ha := savg_pos hΩ hφ hφpos ht
  have hb := savg_pos hΩ hψ hψpos ht
  have hb0 := savg_pos hΩ hψ hψpos h0
  have he : Real.exp (4 * M) = Real.exp (2 * M) * Real.exp (2 * M) := by
    rw [← Real.exp_add]; ring_nf
  rw [wgt, ← mul_div_assoc, div_le_div_iff₀ hb0 hb, he]
  calc savg Ω φ 0 * savg Ω ψ t
      ≤ (Real.exp (2 * M) * savg Ω φ t) * (Real.exp (2 * M) * savg Ω ψ 0) :=
        mul_le_mul h1 h2 hb.le (by positivity)
    _ = Real.exp (2 * M) * Real.exp (2 * M) * savg Ω φ t * savg Ω ψ 0 := by ring

/-- `W(t) ≤ e^{4M} a(0)/b(0)`. -/
theorem wgt_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    wgt Ω φ ψ t ≤ Real.exp (4 * M) * (savg Ω φ 0 / savg Ω ψ 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 := savg_le_exp_mul hΩ hφ hφpos hcc hφeq hM hℓ h0 ht
  have h2 := adj_savg_le_exp_mul hΩ hψ hψpos hcc hψeq hM hℓ ht h0
  have hb := savg_pos hΩ hψ hψpos ht
  have ha0 := savg_pos hΩ hφ hφpos h0
  have hb0 := savg_pos hΩ hψ hψpos h0
  have he : Real.exp (4 * M) = Real.exp (2 * M) * Real.exp (2 * M) := by
    rw [← Real.exp_add]; ring_nf
  rw [wgt, ← mul_div_assoc, div_le_div_iff₀ hb hb0, he]
  calc savg Ω φ t * savg Ω ψ 0
      ≤ (Real.exp (2 * M) * savg Ω φ 0) * (Real.exp (2 * M) * savg Ω ψ t) :=
        mul_le_mul h1 h2 hb0.le (by positivity)
    _ = Real.exp (2 * M) * Real.exp (2 * M) * savg Ω φ 0 * savg Ω ψ t := by ring

omit hφeq hψeq in
/-- `|W'(t)| ≤ 4 M W(t)`. -/
theorem abs_wgtd_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |wgtd Ω c ℓ φ ψ t| ≤ 4 * M * wgt Ω φ ψ t := by
  have h1 := abs_sder_le hΩ hφ hφpos hcc hM hℓ ht
  have h2 := abs_sder_le hΩ hψ hψpos hcc hM hℓ ht
  have ha := savg_pos hΩ hφ hφpos ht
  have hb := savg_pos hΩ hψ hψpos ht
  have key : |sder Ω c ℓ φ t * savg Ω ψ t + savg Ω φ t * sder Ω c ℓ ψ t| ≤
      4 * M * savg Ω φ t * savg Ω ψ t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb]
    nlinarith [mul_le_mul_of_nonneg_right h1 hb.le, mul_le_mul_of_nonneg_left h2 ha.le]
  rw [wgtd, wgt, abs_div, abs_of_pos (by positivity : (0 : ℝ) < savg Ω ψ t ^ 2),
    div_le_iff₀ (by positivity)]
  calc _ ≤ 4 * M * savg Ω φ t * savg Ω ψ t := key
    _ = 4 * M * (savg Ω φ t / savg Ω ψ t) * savg Ω ψ t ^ 2 := by field_simp

end Bounds

/-- **The split of the gradient pairing** with the weight `W = a/b`:
`d ∫∫ ∇φ·∇ψ = d ∫∫ W |∇ψ|² + ∫∫ (½ W' − (c + ℓ) W) ψ*² + ∫∫ (c + ℓ) φ* ψ* − ∫∫ ψ* e`. -/
theorem grad_split (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) :
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) =
      d * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          wgt Ω φ ψ X.2 * ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) +
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (1 / 2 * wgtd Ω c ℓ φ ψ X.2 - (c X + ℓ) * wgt Ω φ ψ X.2) *
          (ψ X - savg Ω ψ X.2) ^ 2) +
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * (φ X - savg Ω φ X.2) * (ψ X - savg Ω ψ X.2)) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) * (φt X - sder Ω c ℓ φ X.2) := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hgp := grad_pair_eq hΩ hφ hcc hφeq hψ (Dφ := Dφ)
  have hwa := weighted_adj hΩ hψ hψpos hcc hψeq (continuousOn_wgt hΩ hφ hψ hψpos)
    (continuousOn_wgtd hΩ hφ hψ hψpos hcc ℓ) (hasDerivAt_wgt hΩ hφ hφpos hψ hψpos hcc hφeq hψeq)
    (wgt_zero_eq_one hφ hψ)
  have hsnd : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 1) →
      ContinuousOn (fun X : E × ℝ => g X.2) (closure Ω ×ˢ Icc 0 1) := fun hg =>
    hg.comp continuous_snd.continuousOn fun _ hX => hX.2
  have hW := hsnd (continuousOn_wgt hΩ hφ hψ hψpos)
  have hW' := hsnd (continuousOn_wgtd hΩ hφ hψ hψpos hcc ℓ)
  have hcl : ContinuousOn (fun X => c X + ℓ) (closure Ω ×ˢ Icc 0 1) :=
    hcc.add continuousOn_const
  have hψs := continuousOn_dev hΩo hΩb hψ.cont
  have hφs := continuousOn_dev hΩo hΩb hφ.cont
  have i1 : IntegrableOn (fun X => (c X + ℓ) * wgt Ω φ ψ X.2 * ψ X * (ψ X - savg Ω ψ X.2))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (((hcl.mul hW).mul hψ.cont).mul hψs)
  have i2 : IntegrableOn (fun X => (c X + ℓ) * wgt Ω φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hcl.mul hW).mul (hψs.pow 2))
  have i3 : IntegrableOn (fun X => (c X + ℓ) * (φ X - savg Ω φ X.2) * (ψ X - savg Ω ψ X.2))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hcl.mul hφs).mul hψs)
  have i4 : IntegrableOn (fun X => wgtd Ω c ℓ φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb (hW'.mul (hψs.pow 2))
  -- `∫∫ (c + ℓ) φ ψ* = ∫∫ (c + ℓ) W ψ ψ* − ∫∫ (c + ℓ) W ψ*² + ∫∫ (c + ℓ) φ* ψ*`
  have hI1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * φ X * (ψ X - savg Ω ψ X.2) =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        (c X + ℓ) * wgt Ω φ ψ X.2 * ψ X * (ψ X - savg Ω ψ X.2)) -
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * wgt Ω φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2) +
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * (φ X - savg Ω φ X.2) * (ψ X - savg Ω ψ X.2) := by
    have i12 : IntegrableOn (fun X => (c X + ℓ) * wgt Ω φ ψ X.2 * ψ X * (ψ X - savg Ω ψ X.2) -
        (c X + ℓ) * wgt Ω φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) := i1.sub i2
    rw [← integral_sub i1 i2, ← integral_add i12 i3]
    refine setIntegral_congr_fun hQm fun X hX => ?_
    have hb : savg Ω ψ X.2 ≠ 0 :=
      (savg_pos hΩ hψ hψpos (Ioo_subset_Icc_self hX.2)).ne'
    simp only [wgt]
    field_simp
    ring
  have hS : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (1 / 2 * wgtd Ω c ℓ φ ψ X.2 -
        (c X + ℓ) * wgt Ω φ ψ X.2) * (ψ X - savg Ω ψ X.2) ^ 2 =
      1 / 2 * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, wgtd Ω c ℓ φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2) -
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * wgt Ω φ ψ X.2 * (ψ X - savg Ω ψ X.2) ^ 2 := by
    rw [← integral_const_mul, ← integral_sub (i4.const_mul _) i2]
    refine setIntegral_congr_fun hQm fun X _ => ?_
    ring
  rw [hgp, hI1, hS, hwa]
  ring

/-- **Lower bound for the gradient pairing** (fixed `d > 0`): with `r = a(0)/b(0)`,
`X = ∫∫ |∇ψ|²`, `C_P` the Poincaré constant,
`d ∫∫ ∇φ·∇ψ ≥ d (r/e^{4M}) X − 4 M e^{4M} r C_P X − (2 M ‖φ*‖ + ‖e‖) √C_P √X`. -/
theorem grad_lower (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = ℓ * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {CP : ℝ}
    (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2)
    (hd : 0 < d) :
    d * (savg Ω φ 0 / savg Ω ψ 0 / Real.exp (4 * M)) *
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) -
      4 * M * (Real.exp (4 * M) * (savg Ω φ 0 / savg Ω ψ 0)) * CP *
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) -
      (2 * M * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φ X - savg Ω φ X.2) ^ 2) +
          √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φt X - sder Ω c ℓ φ X.2) ^ 2)) * √CP *
        √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) ≤
    d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hM0 : 0 ≤ M := (abs_nonneg ℓ).trans hℓ
  have hsplit := grad_split hΩ hφ hφpos hψ hψpos hcc hφeq hψeq (Dφ := Dφ) (Dψ := Dψ)
  obtain ⟨r, hr⟩ : ∃ r, savg Ω φ 0 / savg Ω ψ 0 = r := ⟨_, rfl⟩
  obtain ⟨e4, he4⟩ : ∃ e, Real.exp (4 * M) = e := ⟨_, rfl⟩
  have he4p : 0 < e4 := he4 ▸ Real.exp_pos _
  have hr0 : 0 < r := hr ▸ div_pos (savg_pos hΩ hφ hφpos (left_mem_Icc.2 zero_le_one))
    (savg_pos hΩ hψ hψpos (left_mem_Icc.2 zero_le_one))
  obtain ⟨X, hX⟩ : ∃ X, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2 = X := ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2 = Y := ⟨_, rfl⟩
  rw [hr, he4, hX]
  have hsnd : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 1) →
      ContinuousOn (fun X : E × ℝ => g X.2) (closure Ω ×ˢ Icc 0 1) := fun hg =>
    hg.comp continuous_snd.continuousOn fun _ hX => hX.2
  have hW := hsnd (continuousOn_wgt hΩ hφ hψ hψpos)
  have hW' := hsnd (continuousOn_wgtd hΩ hφ hψ hψpos hcc ℓ)
  have hcl : ContinuousOn (fun X => c X + ℓ) (closure Ω ×ˢ Icc 0 1) :=
    hcc.add continuousOn_const
  have hψs := continuousOn_dev hΩo hΩb hψ.cont
  have hφs := continuousOn_dev hΩo hΩb hφ.cont
  have hG2 : ContinuousOn (fun X => ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2)
      (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => (hψ.contDi i).pow 2
  have hXc : ∀ {X : E × ℝ}, X ∈ Ω ×ˢ Ioo (0 : ℝ) 1 → X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    fun hX => ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  -- (A) the gradient term
  have hA : d * (r / e4 * X) ≤ d * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      wgt Ω φ ψ X.2 * ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ hd.le
    rw [← hX, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_cyl_of_continuousOn hΩb (continuousOn_const.mul hG2))
      (integrableOn_cyl_of_continuousOn hΩb (hW.mul hG2)) hQm fun Z hZ =>
        mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have h := wgt_lower hΩ hφ hφpos hψ hψpos hcc hφeq hψeq hM hℓ (Ioo_subset_Icc_self hZ.2)
    rw [hr, he4] at h
    rw [div_le_iff₀ he4p, mul_comm]
    exact h
  -- (B) the zero-order term of `ψ*`
  have hY : Y ≤ CP * X := hYd ▸ hX ▸ integral_dev_sq_le hψ hCP
  have hB : -(4 * M * (e4 * r) * (CP * X)) ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      (1 / 2 * wgtd Ω c ℓ φ ψ X.2 - (c X + ℓ) * wgt Ω φ ψ X.2) * (ψ X - savg Ω ψ X.2) ^ 2 := by
    have h1 : -(4 * M * (e4 * r) * Y) ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        (1 / 2 * wgtd Ω c ℓ φ ψ X.2 - (c X + ℓ) * wgt Ω φ ψ X.2) *
          (ψ X - savg Ω ψ X.2) ^ 2 := by
      have e : -(4 * M * (e4 * r) * Y) = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          -(4 * M * (e4 * r)) * (ψ X - savg Ω ψ X.2) ^ 2 := by
        rw [integral_const_mul, hYd]; ring
      rw [e]
      refine setIntegral_mono_on
        (integrableOn_cyl_of_continuousOn hΩb (continuousOn_const.mul (hψs.pow 2)))
        (integrableOn_cyl_of_continuousOn hΩb
          (((continuousOn_const.mul hW').sub (hcl.mul hW)).mul (hψs.pow 2)))
        hQm fun Z hZ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hZc := hXc hZ
      have hZt := Ioo_subset_Icc_self hZ.2
      have hw := abs_wgtd_le hΩ hφ hφpos hψ hψpos hcc hM hℓ hZt
      have hwu := wgt_upper hΩ hφ hφpos hψ hψpos hcc hφeq hψeq hM hℓ hZt
      rw [hr, he4] at hwu
      have hW0 : 0 < wgt Ω φ ψ Z.2 := div_pos (savg_pos hΩ hφ hφpos hZt)
        (savg_pos hΩ hψ hψpos hZt)
      have hc1 : |c Z + ℓ| ≤ 2 * M := (abs_add_le _ _).trans (by linarith [hM Z hZc])
      have hc2 : |(c Z + ℓ) * wgt Ω φ ψ Z.2| ≤ 2 * M * wgt Ω φ ψ Z.2 := by
        rw [abs_mul, abs_of_pos hW0]; exact mul_le_mul_of_nonneg_right hc1 hW0.le
      have h3 := mul_le_mul_of_nonneg_left hwu (by positivity : (0 : ℝ) ≤ 4 * M)
      have h4 := neg_abs_le (wgtd Ω c ℓ φ ψ Z.2)
      have h5 := le_abs_self ((c Z + ℓ) * wgt Ω φ ψ Z.2)
      linarith
    have h2 := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ 4 * M * (e4 * r))
    linarith
  -- (C) the mixed term `∫∫ (c + ℓ) φ* ψ*`
  have hC := abs_integral_weight_mul_le hΩo hΩb (B := 2 * M) (by linarith) hcl
    (fun Z hZ => (abs_add_le _ _).trans (by linarith [hM Z hZ]))
    (memLp_two_of_contOn hφ hφs) (memLp_two_of_contOn hφ hψs)
  rw [hYd] at hC
  -- (D) the time term `∫∫ ψ* e`
  have he : MemLp (fun X => φt X - sder Ω c ℓ φ X.2) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    hφ.memLp_t.sub (memLp_two_of_contOn hφ (continuousOn_sder' hφ hcc ℓ))
  have hD := abs_integral_weight_mul_le hΩo hΩb (w := fun _ => 1) (B := 1) zero_le_one
    continuousOn_const (fun _ _ => by simp) (memLp_two_of_contOn hφ hψs) he
  simp only [one_mul] at hD
  rw [hYd] at hD
  have hYs : √Y ≤ √CP * √X := by rw [← Real.sqrt_mul hCP0]; exact Real.sqrt_le_sqrt hY
  have h1 := mul_le_mul_of_nonneg_left hYs (by positivity :
    (0 : ℝ) ≤ 2 * M * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φ X - savg Ω φ X.2) ^ 2))
  have h2 := mul_le_mul_of_nonneg_right hYs (Real.sqrt_nonneg
    (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (φt X - sder Ω c ℓ φ X.2) ^ 2))
  have hC' := neg_abs_le (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    (c X + ℓ) * (φ X - savg Ω φ X.2) * (ψ X - savg Ω ψ X.2))
  have hD' := le_abs_self (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    (ψ X - savg Ω ψ X.2) * (φt X - sder Ω c ℓ φ X.2))
  rw [hsplit]
  nlinarith [hA, hB, hC, hD, h1, h2, hC', hD']

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
