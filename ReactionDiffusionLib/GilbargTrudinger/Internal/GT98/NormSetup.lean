/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Normalize
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Thm920Pointwise
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Cor921
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge

/-!
# The normalised supersolution inequality for the weak Harnack inequality

For `Lu ≤ f` under (9.47), the Sobolev function `W` representing `−u` satisfies, with the
normaliser `l` of `exists_normalizer_of_condition947`, the subsolution inequality
`(a/l)ˢʸᵐ : D²W + (b/l)·DW + (c/l)(−ū) ≥ −f⁺/λ` almost everywhere, as needed by
`ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.measureEstimate_levels`. Also two elementary
facts used in the assembly of Theorem 9.22.
-/

public section

noncomputable section

open MeasureTheory Metric TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

variable {n : ℕ}

/-- `ofReal(a + b)^p ≤ 2^p (ofReal a^p + ofReal b^p)`. -/
theorem ofReal_add_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < p) :
    ENNReal.ofReal (a + b) ^ p ≤
      ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal a ^ p + ENNReal.ofReal b ^ p) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ a + b) hp.le,
    ENNReal.ofReal_rpow_of_nonneg ha hp.le, ENNReal.ofReal_rpow_of_nonneg hb hp.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (by positivity) (by linarith [le_max_left a b, le_max_right a b]) hp.le
    _ = 2 ^ p * max a b ^ p := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

/-- A function continuous on an open set and almost everywhere nonnegative there is nonnegative
everywhere there. -/
theorem nonneg_of_ae_nonneg {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ContinuousOn v U)
    (h : ∀ᵐ x ∂(volume.restrict U), 0 ≤ v x) : ∀ x ∈ U, 0 ≤ v x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hxU, hx⟩ := hcon
  set V := U ∩ v ⁻¹' Set.Iio 0
  have hV : IsOpen V := hv.isOpen_inter_preimage hU isOpen_Iio
  have hV0 : volume V = 0 := by
    rw [ae_restrict_iff' hU.measurableSet] at h
    rw [ae_iff] at h
    refine measure_mono_null (fun y hy => ?_) h
    simp only [Set.mem_ofPred_eq, not_imp, not_le]
    exact ⟨hy.1, hy.2⟩
  have := (hV.measure_eq_zero_iff volume).1 hV0
  exact (Set.eq_empty_iff_forall_notMem.1 this) x ⟨hxU, hx⟩

/-- **The normalised inequality for `W = −u`.** -/
theorem ae_neg_le_normalized [Fact (1 ≤ ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞))]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam : ℝ}
    {l : EuclideanSpace ℝ (Fin n) → ℝ} (hlam : 0 < lam) (hl : ∀ x ∈ Ω, lam ≤ l x)
    (hu : HasW2pWeakDerivs (Ω : Set (EuclideanSpace ℝ (Fin n)))
      ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞) u Du D2u)
    (hLu : ∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x ≤ f x)
    (W : Wkp volume Ω ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞) 2)
    (hWG : ∀ i, (fun x ↦ Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i)
      =ᵐ[volume.restrict Ω] fun x ↦ -Du i x)
    (hWH : ∀ i j, (fun x ↦ Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i)
      =ᵐ[volume.restrict Ω] fun x ↦ -D2u i j x)
    {ū : EuclideanSpace ℝ (Fin n) → ℝ} (hūu : ū =ᵐ[volume.restrict Ω] u) :
    ∀ᵐ x ∂(volume.restrict Ω), -((f x)⁺ / lam) ≤
      ∑ i, ∑ j, ((l x)⁻¹ • coefficientSymmetricPart (a x)) i j *
          Wkp.iteratedGradient 1 W x (EuclideanSpace.single j 1) i +
        ∑ i, ((l x)⁻¹ • b x) i * Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) x i +
          c x / l x * -ū x := by
  have hsym := fun i j ↦ ae_D2u_symm_of_hasW2pWeakDerivs hu i j
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hLu,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hWH i j, ae_all_iff.2 hWG, hūu,
    ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hsym i j] with z h1 h2 h3 h4 h5 h6
  have hl0 : 0 < l z := hlam.trans_le (hl z h1)
  have h3' : ∀ i j, Wkp.iteratedGradient 1 W z (EuclideanSpace.single j 1) i = -D2u i j z := h3
  have h4' : ∀ i, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 W) z i = -Du i z := h4
  simp only [h3', h4', h5]
  have hs : ∀ i j, (fun i j x ↦ -D2u i j x) i j z = (fun i j x ↦ -D2u i j x) j i z := by
    intro i j; simp [h6 i j]
  have e := strongOp_div_eq (a := a) (b := b) (c := c) (u := fun x ↦ -u x)
    (Du := fun i x ↦ -Du i x) (D2u := fun i j x ↦ -D2u i j x) (l := l) (z := z) hs
  rw [strongOp_neg] at e
  simp only at e
  rw [e]
  have h7 : (l z)⁻¹ * -f z ≤ (l z)⁻¹ * -strongOp a b c u Du D2u z :=
    mul_le_mul_of_nonneg_left (neg_le_neg h2) (inv_nonneg.2 hl0.le)
  have h8 : -((f z)⁺ / lam) ≤ (l z)⁻¹ * -f z := by
    have hfp : f z ≤ (f z)⁺ := le_posPart _
    have h9 : (f z)⁺ / l z ≤ (f z)⁺ / lam :=
      div_le_div_of_nonneg_left (posPart_nonneg _) hlam (hl z h1)
    have h10 : (l z)⁻¹ * -f z ≥ -((f z)⁺ / l z) := by
      rw [inv_mul_eq_div, neg_div]
      exact neg_le_neg (div_le_div_of_nonneg_right hfp hl0.le)
    linarith
  linarith

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
