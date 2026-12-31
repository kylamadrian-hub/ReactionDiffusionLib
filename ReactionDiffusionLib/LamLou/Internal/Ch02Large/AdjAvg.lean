/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.AvgBound
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Reflect

/-!
# Mass and energy bounds for the adjoint problem (internal)

Lam–Lou, Remark 2.2.12 (p. 45); adjoint versions of the estimates of `Energy` and `AvgBound`. Let
`ψ > 0` be a periodic Neumann solution (`PerData`) of the adjoint equation
`−ψ_t − d Δψ − c ψ = ℓ ψ`, `|c|, |ℓ| ≤ M`, and `b(t) = ⨍_Ω ψ(·, t)`. The time reflection
`ψ̃(x, t) = ψ(x, 1 − t)` (`PerData.reflect`) solves the forward equation with the potential
`c(x, 1 − t)`, so the forward results apply to it and translate back
(`∫∫ f(x, 1 − t) = ∫∫ f`, `integral_trefl`):

* `adj_savg_hasDerivAt`: `b' = −⨍_Ω (c + ℓ) ψ(·, t)` on `(0, 1)`;
* `adj_savg_le_exp_mul`: `b(t) ≤ e^{2M} b(s)`;
* `adj_dev_bound`: `d² ∫∫ (ψ − b)² ≤ 4 M² C_P² ∫∫ ψ²`;
* `adj_integral_sq_le_savg`: `∫∫ ψ² ≤ 4 e^{4M} b(t)² |Ω × (0, 1)|` once `d² ≥ 16 M² C_P²`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_trefl`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.adj_savg_hasDerivAt`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.adj_savg_le_exp_mul`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.adj_dev_bound`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.adj_integral_sq_le_savg`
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

theorem trefl_trefl (X : E × ℝ) : trefl (trefl X) = X := by
  ext <;> simp [trefl]

theorem measurableEmbedding_trefl : MeasurableEmbedding (trefl (N := N)) :=
  (Homeomorph.mk ⟨trefl, trefl, trefl_trefl, trefl_trefl⟩ continuous_trefl
    continuous_trefl).measurableEmbedding

/-- `∫∫ f(x, 1 − t) = ∫∫ f` over `Ω × (0, 1)`. -/
theorem integral_trefl {Ω : Set E} (hΩm : MeasurableSet Ω) (f : E × ℝ → ℝ) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f (trefl X) = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X :=
  (measurePreserving_trefl_cyl Ω hΩm).integral_comp measurableEmbedding_trefl f

variable {Ω : Set E} {O : Opens (E × ℝ)} {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ}
  {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}

/-- The reflected adjoint solves the forward equation with the potential `c(x, 1 − t)`. -/
theorem adj_reflect_eq (hψ : PerData Ω O ψ Dψ ψxx ψt) {c : E × ℝ → ℝ} {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) :
    ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt (trefl X) - ∑ i, d * ψxx i i (trefl X) - c (trefl X) * ψ (trefl X) =
        ℓ * ψ (trefl X) :=
  ae_trefl hψ.isOpen.measurableSet heq

theorem adj_reflect_pos (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) :
    ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ (trefl X) := fun _ hX =>
  hpos _ (mapsTo_trefl_Icc _ hX)

theorem adj_reflect_cont {c : E × ℝ → ℝ} (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) :
    ContinuousOn (fun X => c (trefl X)) (closure Ω ×ˢ Icc 0 1) :=
  hcc.comp continuous_trefl.continuousOn (mapsTo_trefl_Icc _)

section Adjoint

variable (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
  (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
  (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
  (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X)
include hΩ hψ hpos hcc heq

/-- **The adjoint mass ODE**: `b' = −⨍_Ω (c + ℓ) ψ(·, t)` on `(0, 1)`. -/
theorem adj_savg_hasDerivAt :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (savg Ω ψ) (-sder Ω c ℓ ψ t) t := by
  intro t ht
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := savg_hasDerivAt hΩ hψ.reflect (adj_reflect_pos hpos)
    (adj_reflect_cont hcc) (adj_reflect_eq hψ heq) (1 - t) ht'
  have h2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have h3 := h1.comp t h2
  have e1 : (savg Ω fun X => ψ (trefl X)) ∘ (fun s : ℝ => 1 - s) = savg Ω ψ := by
    funext s
    simp only [Function.comp_apply, savg, trefl, sub_sub_cancel]
  have e2 : sder Ω (fun X => c (trefl X)) ℓ (fun X => ψ (trefl X)) (1 - t) * -1 =
      -sder Ω c ℓ ψ t := by
    simp only [sder, trefl, sub_sub_cancel, mul_neg_one]
  rw [e1, e2] at h3
  exact h3

omit heq in
/-- `|b'| ≤ 2 M b`. -/
theorem adj_abs_sder_le {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |-sder Ω c ℓ ψ t| ≤ 2 * M * savg Ω ψ t := by
  rw [abs_neg]
  exact abs_sder_le hΩ hψ hpos hcc hM hℓ ht

/-- **`b(t) ≤ e^{2M} b(s)`** for `s, t ∈ [0, 1]`. -/
theorem adj_savg_le_exp_mul {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M)
    (hℓ : |ℓ| ≤ M) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    savg Ω ψ t ≤ Real.exp (2 * M) * savg Ω ψ s :=
  le_exp_mul_of_abs_deriv_le (continuousOn_savg hψ.isOpen hψ.bdd hψ.cont)
    (fun _ hr => savg_pos hΩ hψ hpos hr) (adj_savg_hasDerivAt hΩ hψ hpos hcc heq)
    (fun _ hr => adj_abs_sder_le hΩ hψ hpos hcc hM hℓ (Ioo_subset_Icc_self hr)) hs ht

/-- **`d² ∫∫ (ψ − b)² ≤ 4 M² C_P² ∫∫ ψ²`** for the adjoint. -/
theorem adj_dev_bound {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M)
    {CP : ℝ} (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2) :
    d ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2 ≤
      4 * M ^ 2 * CP ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X ^ 2 := by
  have hm := hψ.isOpen.measurableSet
  have h := dev_bound hΩ hψ.reflect (adj_reflect_pos hpos)
    (adj_reflect_cont hcc) (adj_reflect_eq hψ heq)
    (fun X hX => hM _ (mapsTo_trefl_Icc _ hX)) hℓ hCP0 hCP
  have e1 := integral_trefl hm fun Y => (ψ Y - savg Ω ψ Y.2) ^ 2
  have e2 := integral_trefl hm fun Y => ψ Y ^ 2
  have e3 : ∀ X : E × ℝ, (ψ (trefl X) - savg Ω (fun Y => ψ (trefl Y)) X.2) ^ 2 =
      (ψ (trefl X) - savg Ω ψ (trefl X).2) ^ 2 := fun X => rfl
  simp only [e3, e1, e2] at h
  exact h

/-- **`∫∫ ψ² ≤ 4 e^{4M} b(t)² |Ω × (0, 1)|`** for the adjoint, once `d² ≥ 16 M² C_P²`. -/
theorem adj_integral_sq_le_savg {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M)
    (hℓ : |ℓ| ≤ M) {CP : ℝ} (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2)
    (hd : 0 < d) (hdM : 16 * M ^ 2 * CP ^ 2 ≤ d ^ 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ψ X ^ 2 ≤
      4 * Real.exp (4 * M) * savg Ω ψ t ^ 2 * volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) := by
  have hm := hψ.isOpen.measurableSet
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h := integral_sq_le_savg hΩ hψ.reflect (adj_reflect_pos hpos)
    (adj_reflect_cont hcc) (adj_reflect_eq hψ heq)
    (fun X hX => hM _ (mapsTo_trefl_Icc _ hX)) hℓ hCP0 hCP hd hdM ht'
  have e2 := integral_trefl hm fun Y => ψ Y ^ 2
  have e3 : savg Ω (fun Y => ψ (trefl Y)) (1 - t) = savg Ω ψ t := by
    simp only [savg, trefl, sub_sub_cancel]
  rw [e2, e3] at h
  exact h

end Adjoint

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
