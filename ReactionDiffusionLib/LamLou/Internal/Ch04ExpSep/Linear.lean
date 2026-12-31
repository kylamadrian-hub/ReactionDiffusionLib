/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.IsCoeffX
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
public import ReactionDiffusionLib.LamLou.Ch04.IsDivClassicalSolutionFrom
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Expand
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Linear combinations of solutions of (4.23) (internal, Theorem 4.2.2(3))

* `divParabolicOp_neg`: `∂_t(−u) + L(−u) = −(∂_t u + L u)` (no regularity needed);
* `neg_isDivClassicalSolutionFrom`: `−u` is a classical solution with initial value `−u₀`;
* `sub_solution`: `v = M φ − u` satisfies, on `Ω × (s₀, ∞)` for `s₀ ≥ t₀`, the equation and the
  conormal condition of (4.23), with `D v = M D φ − D u` continuous up to `∂Ω` (the hypotheses of
  `sol_harnack`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `∂_t(−u) + L(−u) = −(∂_t u + L u)`. -/
theorem divParabolicOp_neg (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (u : E × ℝ → ℝ) (X : E × ℝ) :
    divParabolicOp a b (fun Y => -u Y) X = -divParabolicOp a b u X := by
  have h0 : deriv (fun s => -u (X.1, s)) X.2 = -deriv (fun s => u (X.1, s)) X.2 := deriv.neg
  have h1 : ∀ i, (fun y => ∑ j, a (y, X.2) i j *
      fderiv ℝ (fun z => -u (z, X.2)) y (EuclideanSpace.single j 1)) =
      fun y => -∑ j, a (y, X.2) i j *
        fderiv ℝ (fun z => u (z, X.2)) y (EuclideanSpace.single j 1) := fun i => by
    funext y
    simp [fderiv_fun_neg, Finset.sum_neg_distrib]
  have h2 : ∀ i, (fun y => b (y, X.2) i * -u (y, X.2)) = fun y => -(b (y, X.2) i * u (y, X.2)) :=
    fun i => by funext y; ring
  simp only [divParabolicOp, h0, h1, h2]
  simp only [fderiv_fun_neg, neg_apply, Finset.sum_neg_distrib]
  ring

/-- `−u` is a classical solution of (4.23) with initial value `−u₀`. -/
theorem neg_isDivClassicalSolutionFrom {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) :
    IsDivClassicalSolutionFrom Ω a b c p0 H t₀ (fun x => -u₀ x) (fun X => -u X) := by
  obtain ⟨⟨h21, hc, ut, Du, D2u, hutc, hDuc, hD2uc, hfld⟩, heq, ⟨Du', hDu'c, hDu', hbc⟩,
    htr⟩ := hu
  refine ⟨⟨Ch01Gen.IsC21On.neg h21, hc.neg, fun X => -ut X, fun X => -Du X, fun X => -D2u X,
    hutc.neg, hDuc.neg,
    (hD2uc.const_smul (-1 : ℝ)).congr fun X _ => (neg_one_smul ℝ (D2u X)).symm,
    fun X hX => ?_⟩, fun X hX => ?_,
    ⟨fun X => -Du' X, hDu'c.neg, fun X hX => (hDu' X hX).neg, fun X hX => ?_⟩, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hfld X hX
    have h2' : fderiv ℝ (fun y => -u (y, X.2)) = fun y => -fderiv ℝ (fun y => u (y, X.2)) y :=
      funext fun y => fderiv_fun_neg
    refine ⟨h1.neg, ?_, ?_⟩
    · change fderiv ℝ (fun y => -u (y, X.2)) X.1 = -Du X
      rw [fderiv_fun_neg, h2]
    · change fderiv ℝ (fderiv ℝ (fun y => -u (y, X.2))) X.1 = -D2u X
      rw [h2', fderiv_fun_neg, h3]
  · rw [divParabolicOp_neg, heq X hX]
    ring
  · have h := hbc X hX
    simp only [neg_apply]
    have e : ∀ i, (-inwardUnitNormal Ω X.1) i *
        (∑ j, a X i j * -Du' X (EuclideanSpace.single j 1) - b X i * -u X) =
        -((-inwardUnitNormal Ω X.1) i *
          (∑ j, a X i j * Du' X (EuclideanSpace.single j 1) - b X i * u X)) := fun i => by
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib]
    linear_combination -h
  · refine htr.congr fun t => ?_
    rw [← eLpNorm_neg]
    congr 1
    funext x
    simp only [Pi.neg_apply]
    ring

/-- **`M φ − u` solves (4.23) on `Ω × (s₀, ∞)`** (equation, conormal condition, `D v` continuous
up to `∂Ω`), for `s₀ ≥ t₀`. -/
theorem sub_solution {Ω : Set E} {β : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c p0 φ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}
    (hΩo : IsOpen Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) (M : ℝ) {s₀ : ℝ} (hs₀ : t₀ ≤ s₀) :
    ∃ Dv : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) (fun X => M * φ X - u X) ∧
      ContinuousOn (fun X => M * φ X - u X) (closure Ω ×ˢ Ioi s₀) ∧
      ContinuousOn Dv (closure Ω ×ˢ Ioi s₀) ∧
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => M * φ (y, X.2) - u (y, X.2)) (Dv X) X.1) ∧
      (∀ X ∈ Ω ×ˢ Ioi s₀, divParabolicOp a b (fun X => M * φ X - u X) X =
        c X * (M * φ X - u X) + H X.2 * (M * φ X - u X)) ∧
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * (M * φ X - u X)) +
          p0 X * (M * φ X - u X) = 0) := by
  obtain ⟨⟨hφ21, hφc, -⟩, -, hφeq, ⟨Dφ, hDφc, hDφ, hφbc⟩, -, -⟩ := h418
  obtain ⟨⟨hu21, huc, -⟩, hueq, ⟨Du, hDuc, hDu, hubc⟩, -⟩ := hu
  have hV : IsOpen (Ω ×ˢ Ioi s₀) := hΩo.prod isOpen_Ioi
  have hsub : Ω ×ˢ Ioi s₀ ⊆ Ω ×ˢ Ioi t₀ :=
    prod_mono subset_rfl fun t ht => lt_of_le_of_lt hs₀ ht
  have hsubu : Ω ×ˢ Ioi s₀ ⊆ Ω ×ˢ (univ : Set ℝ) := prod_mono subset_rfl (subset_univ _)
  have hcsub : closure Ω ×ˢ Ioi s₀ ⊆ closure Ω ×ˢ Ioi t₀ :=
    prod_mono subset_rfl fun t ht => lt_of_le_of_lt hs₀ ht
  have hcsubu : closure Ω ×ˢ Ioi s₀ ⊆ closure Ω ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  have hfsub : frontier Ω ×ˢ Ioi s₀ ⊆ frontier Ω ×ˢ Ioi t₀ :=
    prod_mono subset_rfl fun t ht => lt_of_le_of_lt hs₀ ht
  have hfsubu : frontier Ω ×ˢ Ioi s₀ ⊆ frontier Ω ×ˢ (univ : Set ℝ) :=
    prod_mono subset_rfl (subset_univ _)
  have hφ' : IsC21On (Ω ×ˢ Ioi s₀) φ := Ch01Gen.IsC21On.mono hφ21 hV hsubu
  have hu' : IsC21On (Ω ×ˢ Ioi s₀) u := Ch01Gen.IsC21On.mono hu21 hV hsub
  have hv' : IsC21On (Ω ×ˢ Ioi s₀) (fun X => M * φ X - u X) :=
    Ch01Gen.IsC21On.sub (Ch01Gen.IsC21On.const_mul hφ' M) hu'
  refine ⟨fun X => M • Dφ X - Du X, hv', ((continuousOn_const.mul hφc).mono hcsubu).sub
    (huc.mono hcsub), ((hDφc.const_smul M).mono hcsubu).sub (hDuc.mono hcsub),
    fun X hX => ((hDφ X (hsubu hX)).const_mul M).sub (hDu X (hsub hX)), fun X hX => ?_,
    fun X hX => ?_⟩
  · have ha : ∀ i j, DifferentiableAt ℝ (fun y => a (y, X.2) i j) X.1 := fun i j => by
      obtain ⟨-, Df, -, h2, -⟩ := hA.1 i j
      exact (h2 X (hsubu hX)).differentiableAt
    have hb : ∀ i, DifferentiableAt ℝ (fun y => b (y, X.2) i) X.1 := fun i => by
      obtain ⟨-, Df, -, h2, -⟩ := hA.2.1 i
      exact (h2 X (hsubu hX)).differentiableAt
    rw [divParabolicOp_eq ha hb (Ch01Gen.IsC21On.differentiableAt_slice hv' hX)
      (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hv' hX),
      Ch01Gen.parabolicOp_sub (Ch01Gen.IsC21On.const_mul hφ' M) hu' hX,
      Ch01Gen.parabolicOp_const_mul,
      ← divParabolicOp_eq ha hb (Ch01Gen.IsC21On.differentiableAt_slice hφ' hX)
        (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hφ' hX),
      ← divParabolicOp_eq ha hb (Ch01Gen.IsC21On.differentiableAt_slice hu' hX)
        (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hu' hX),
      hφeq X (hsubu hX), hueq X (hsub hX)]
    ring
  · have h1 := hφbc X (hfsubu hX)
    have h2 := hubc X (hfsub hX)
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have e : ∀ i, (-inwardUnitNormal Ω X.1) i *
        (∑ j, a X i j * (M * Dφ X (EuclideanSpace.single j 1) -
          Du X (EuclideanSpace.single j 1)) - b X i * (M * φ X - u X)) =
        M * ((-inwardUnitNormal Ω X.1) i *
          (∑ j, a X i j * Dφ X (EuclideanSpace.single j 1) - b X i * φ X)) -
        (-inwardUnitNormal Ω X.1) i *
          (∑ j, a X i j * Du X (EuclideanSpace.single j 1) - b X i * u X) := fun i => by
      have hs : ∑ j, a X i j * (M * Dφ X (EuclideanSpace.single j 1) -
          Du X (EuclideanSpace.single j 1)) =
          M * ∑ j, a X i j * Dφ X (EuclideanSpace.single j 1) -
            ∑ j, a X i j * Du X (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linear_combination M * h1 - h2

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
