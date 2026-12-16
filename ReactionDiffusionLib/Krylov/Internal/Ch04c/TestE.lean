/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.Space
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6Transl

/-!
# Test functions on `ℝ^d`

Infrastructure for Krylov, GSM 96, Theorem 4.3.8(ii) (p. 109): the density of
`(Δ − λ)C_0^∞(ℝ^d)` in `L_p(ℝ^d)`, proved as Theorem 2.1.6 (`Internal/Ch02/Thm2_1_6p.lean`)
with `ℝ^{d+1}` replaced by `ℝ^d`. This file defines `C_0^∞(ℝ^d)` (`IsTestE`), the derivatives
`D_i`, `D_j D_i`, `Δ − λ` and their basic properties. The functionals `ℓ(φ(· + y))` are handled by
the carrier-generic lemmas of `Internal/Ch02/Thm2_1_6Transl.lean` (`lpApply`,
`hasDerivAt_lpApply_translate`, `continuous_lpApply_translate`, `abs_lpApply_translate_le`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped ENNReal NNReal ContDiff Pointwise

variable {d : ℕ}

/-- `φ ∈ C_0^∞(ℝ^d)`, complex-valued. -/
def IsTestE (φ : (Fin d → ℝ) → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- The coordinate vector `e_i`. -/
def eX (i : Fin d) : Fin d → ℝ := Pi.single i 1

/-- `D_i φ`. -/
noncomputable def dE (φ : (Fin d → ℝ) → ℂ) (i : Fin d) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ φ x (eX i)

/-- `D_j D_i φ`. -/
noncomputable def dEE (φ : (Fin d → ℝ) → ℂ) (i j : Fin d) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ (dE φ i) x (eX j)

/-- `(Δ − λ)φ`. -/
noncomputable def lapE (lam : ℝ) (φ : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i, dEE φ i i x - (lam : ℂ) * φ x

theorem IsTestE.fderiv_apply {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (e : Fin d → ℝ) :
    IsTestE fun z => fderiv ℝ φ z e :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.fderiv_apply (𝕜 := ℝ) e⟩

theorem IsTestE.test_dE {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (i : Fin d) : IsTestE (dE φ i) :=
  hφ.fderiv_apply (eX i)

theorem IsTestE.test_dEE {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (i j : Fin d) :
    IsTestE (dEE φ i j) :=
  (hφ.test_dE i).fderiv_apply (eX j)

theorem IsTestE.translate {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (y : Fin d → ℝ) :
    IsTestE fun z => φ (z + y) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight y)⟩

theorem IsTestE.continuous {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) : Continuous φ :=
  hφ.1.continuous

theorem IsTestE.differentiable {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) : Differentiable ℝ φ :=
  hφ.1.differentiable (by simp)

theorem IsTestE.memLp {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (p : ℝ≥0∞) :
    MemLp φ p volume :=
  hφ.continuous.memLp_of_hasCompactSupport hφ.2

theorem IsTestE.bdd {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) : ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C :=
  hφ.continuous.bounded_above_of_compact_support hφ.2

theorem dE_translate (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) (i : Fin d) :
    dE (fun z => φ (z + y)) i = fun z => dE φ i (z + y) := by
  funext z
  simp only [dE]
  rw [fderiv_comp_add_right]

theorem dEE_translate (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) (i j : Fin d) :
    dEE (fun z => φ (z + y)) i j = fun z => dEE φ i j (z + y) := by
  funext z
  simp only [dEE, dE_translate]
  rw [fderiv_comp_add_right]

theorem lapE_translate (lam : ℝ) (φ : (Fin d → ℝ) → ℂ) (y : Fin d → ℝ) :
    lapE lam (fun z => φ (z + y)) = fun z => lapE lam φ (z + y) := by
  funext z
  simp only [lapE, dEE_translate]

/-- The derivative along the coordinate line through `x` in the direction `e_i`. -/
theorem hasDerivAt_update_comp {f : (Fin d → ℝ) → ℂ} (hf : Differentiable ℝ f) (i : Fin d)
    (x : Fin d → ℝ) :
    HasDerivAt (fun s => f (Function.update x i s)) (fderiv ℝ f x (eX i)) (x i) := by
  have h := (hf (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at h
  exact h

theorem IsTestE.isC2Witness {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) :
    IsC2Witness φ (dE φ) (dEE φ) :=
  ⟨fun i x => hasDerivAt_update_comp hφ.differentiable i x,
    fun i j x => hasDerivAt_update_comp (hφ.test_dE i).differentiable j x, hφ.continuous,
    fun i => (hφ.test_dE i).continuous, fun i j => (hφ.test_dEE i j).continuous, hφ.bdd,
    fun i => (hφ.test_dE i).bdd, fun i j => (hφ.test_dEE i j).bdd⟩

theorem IsTestE.isW2pSobolev {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (p : ℝ≥0∞) :
    IsW2pSobolev p φ (dE φ) (dEE φ) :=
  ⟨hφ.memLp p, fun i => (hφ.test_dE i).memLp p, fun i j => (hφ.test_dEE i j).memLp p, fun _ => φ,
    fun _ => dE φ, fun _ => dEE φ, fun _ => hφ.isC2Witness,
    fun _ => ⟨hφ.memLp p, fun i => (hφ.test_dE i).memLp p, fun i j => (hφ.test_dEE i j).memLp p⟩,
    by simp, fun _ => by simp, fun _ _ => by simp⟩

end ReactionDiffusionLib.Krylov.Ch04c

end
