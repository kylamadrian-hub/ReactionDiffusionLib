/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Theorem2_2_12
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.BoxGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.RobinPiece
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.DataClassG
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Cutoffs
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.W01FlatT

/-!
# Inputs of the shallow-box chain

The constants, the operator input and the datum norms of the shallow-box chain, and piece
estimates from a raw bound.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Collecting the constants of the shallow-box chain
* The operator input of the shallow-box chain
* Vanishing and measurability of the flattened and straightened cut-off products
* Forward norm bounds for the second cut-off of a boundary piece
* The boundary datum of a piece in flat coordinates
* Piece estimates from a raw bound

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Collecting the constants of the shallow-box chain

Boundary piece of the bounded-domain assembly. For a shallow box the norm of `φ u` is bounded
through the chain

* unflattening (`wCut_le_wNormLam_flat_of_cut`): `wCut ≤ K₁ X`, `X` the weighted norm of the
  flat function;
* the flat piece estimate (`flat_piece_corr_le_fam`):
  `X ≤ 2 C (C_f N C_f (Y + b G) + C_f ((N k + 1) (a' (m W̃))))`, with `Y` the transported
  operator term, `G` the transported datum norm, `W̃` the norm of the transported margin
  function and `a' = (N_C A λ^{-1/2})⁺`;
* the operator transport (`eLpNorm_flat_straight_operator_le`):
  `Y ≤ P (c₀ opLoc + Λ₁ lowLoc)`;
* the datum transport (`DatumNorm`, with `λ ≥ (Λ / c₀)²`): `G ≤ Q c₀ gLoc`;
* the forward transport of the margin function (`ForwardNorm`): `W̃ ≤ R (wLoc + lowLoc)`.

`wCut_le_raw_of_chain` collects the constants into the raw form consumed by
`pieceBoundOnMρT_of_raw`:
`wCut ≤ N₀ c₀ (opLoc + gLoc) + K s wLoc + K lowLoc` with `s ≤ 1` (`s = λ^{-1/2}`),
`N₀ = K₁ 2 C C_f N C_f (P + b Q)` (no `Λ`, `ρ`, `c₀`) and
`K = K₁ 2 C C_f N C_f P Λ₁ + K₁ 2 C C_f (N k + 1) a m R`.
All quantities are abstract elements of `ℝ≥0∞` (constants in `ℝ≥0`), so the lemma applies
verbatim to the conclusions of the transport lemmas.
`ofReal_div_sqrt_le` splits the factor `(N_C A / √λ)⁺`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open scoped ENNReal NNReal

/-- `(x / √λ)⁺ ≤ x⁺ (√λ)⁻¹⁺`. -/
theorem ofReal_div_sqrt_le {x : ℝ} (hx : 0 ≤ x) (lam : ℝ) :
    ENNReal.ofReal (x / Real.sqrt lam) ≤
      ENNReal.ofReal x * ENNReal.ofReal (Real.sqrt lam)⁻¹ := by
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hx]

/-- `(√λ)⁻¹⁺ ≤ 1` for `λ ≥ 1`. -/
theorem ofReal_inv_sqrt_le_one {lam : ℝ} (hlam : 1 ≤ lam) :
    ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ 1 := by
  refine ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ?_)
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt hlam

/-- The constant of the operator transport (`eLpNorm_flat_straight_operator_le`) as an element
of `ℝ≥0`: the bound `E ≤ (L^d)^q ((L_Ψ^d)^q (c₀⁺ opL + Λ'⁺ lowL))` is the hypothesis `hY` of
`wCut_le_raw_of_chain` with `P = (L^d)^q (L_Ψ^d)^q`. -/
theorem le_coe_mul_of_le_rpow_mul {E opL lowL : ℝ≥0∞} {L LΨ : ℝ≥0} {d : ℕ} {q c₀ Λ' : ℝ}
    (hq : 0 ≤ q)
    (h : E ≤ ((L : ℝ≥0∞) ^ (d : ℝ)) ^ q * (((LΨ : ℝ≥0∞) ^ (d : ℝ)) ^ q *
      (ENNReal.ofReal c₀ * opL + ENNReal.ofReal Λ' * lowL))) :
    E ≤ (((L ^ (d : ℝ)) ^ q * (LΨ ^ (d : ℝ)) ^ q : ℝ≥0) : ℝ≥0∞) *
      (ENNReal.ofReal c₀ * opL + (Λ'.toNNReal : ℝ≥0∞) * lowL) := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [← mul_assoc] at h
  rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ hq, ENNReal.coe_rpow_of_nonneg _ hq,
    ENNReal.coe_rpow_of_nonneg _ hd, ENNReal.coe_rpow_of_nonneg _ hd]
  exact h

/-- **The constants of the shallow-box chain.** See the section docstring. -/
theorem wCut_le_raw_of_chain {wc X Y G W cc opL gL wL lowL a' s : ℝ≥0∞}
    {K₁ C N Cf P Q R b k a m Λ₁ : ℝ≥0} (hs : s ≤ 1)
    (h1 : wc ≤ K₁ * X)
    (h2 : X ≤ 2 * C * (Cf * N * Cf * (Y + b * G) + Cf * ((N * k + 1) * (a' * (m * W)))))
    (ha : a' ≤ a * s) (hY : Y ≤ P * (cc * opL + Λ₁ * lowL)) (hG : G ≤ Q * cc * gL)
    (hW : W ≤ R * (wL + lowL)) :
    wc ≤ ((K₁ * 2 * C * Cf * N * Cf * (P + b * Q) : ℝ≥0) : ℝ≥0∞) * cc * (opL + gL) +
      ((K₁ * 2 * C * Cf * N * Cf * P * Λ₁ + K₁ * 2 * C * Cf * (N * k + 1) * a * m * R :
        ℝ≥0) : ℝ≥0∞) * s * wL +
      ((K₁ * 2 * C * Cf * N * Cf * P * Λ₁ + K₁ * 2 * C * Cf * (N * k + 1) * a * m * R :
        ℝ≥0) : ℝ≥0∞) * lowL := by
  have hX : X ≤ 2 * C * (Cf * N * Cf * (P * (cc * opL + Λ₁ * lowL) + b * (Q * cc * gL)) +
      Cf * ((N * k + 1) * ((a * s) * (m * (R * (wL + lowL)))))) := h2.trans (by gcongr)
  calc wc ≤ K₁ * X := h1
    _ ≤ K₁ * (2 * C * (Cf * N * Cf * (P * (cc * opL + Λ₁ * lowL) + b * (Q * cc * gL)) +
        Cf * ((N * k + 1) * ((a * s) * (m * (R * (wL + lowL))))))) := by gcongr
    _ = K₁ * 2 * C * Cf * N * Cf * P * cc * opL + K₁ * 2 * C * Cf * N * Cf * b * Q * cc * gL +
        K₁ * 2 * C * Cf * N * Cf * P * Λ₁ * lowL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * s * wL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * lowL * s := by ring
    _ ≤ K₁ * 2 * C * Cf * N * Cf * P * cc * opL + K₁ * 2 * C * Cf * N * Cf * b * Q * cc * gL +
        K₁ * 2 * C * Cf * N * Cf * P * Λ₁ * lowL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * s * wL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * lowL * 1 := by gcongr
    _ ≤ (K₁ * 2 * C * Cf * N * Cf * P * cc * opL + K₁ * 2 * C * Cf * N * Cf * b * Q * cc * gL +
        K₁ * 2 * C * Cf * N * Cf * P * Λ₁ * lowL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * s * wL +
        K₁ * 2 * C * Cf * (N * k + 1) * a * m * R * lowL * 1) +
        (K₁ * 2 * C * Cf * N * Cf * P * cc * gL + K₁ * 2 * C * Cf * N * Cf * b * Q * cc * opL +
          K₁ * 2 * C * Cf * N * Cf * P * Λ₁ * s * wL) := le_self_add
    _ = _ := by push_cast; ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The operator input of the shallow-box chain

Boundary piece of the bounded-domain assembly: the input `hY` of `wCut_le_raw_of_chain` as a
single lemma.

* `eLpNorm_flat_straight_operator_le_coe`: for a cut-off `φ` on `S₀ ⊆ S` (`S₀` in a box) and
  coefficients satisfying the ellipticity and boundedness hypotheses on the open cylinder, the
  flattened and straightened operator of `φ u` satisfies
  `‖L̃ v‖ ≤ P (c₀ opLoc(1_S u) + Λ₁ lowLoc(1_S u))` with the chart constant
  `P = (L_Φ^d)^{1/p} (L_Ψ^d)^{1/p}` and `Λ₁ = Λ (1 + 3 d² κ⁻¹ + d K)` (both in `ℝ≥0`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The input `hY` of the shallow-box chain.** `eLpNorm_flat_straight_operator_le` with the
a.e. coefficient bounds derived from the ellipticity and boundedness hypotheses on `ℝ × Ω`, the
measurability of the localised operator, the cut-off on `S₀` enlarged to `S ⊇ S₀`, and the
constants collected in `ℝ≥0`. -/
theorem eLpNorm_flat_straight_operator_le_coe {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {KΨ LΨ : ℝ≥0} {MΨ : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hanti : AntilipschitzWith LΨ Ψ) {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (h₂ : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) (T : WithBot ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ} {κ Kb : ℝ} (hκ : 0 < κ)
    (hKb : 0 ≤ Kb) (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ Kb)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥))) (lam : ℝ)
    {Λ c₀ ρ t₀ : ℝ} {x₀ : Fin d → ℝ} (hΛ : 0 ≤ Λ) (hc₀ : 0 ≤ c₀)
    {S₀ S : Set (ℝ × (Fin d → ℝ))} {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOnT S₀ c₀ Λ φ)
    (hS : S₀ ⊆ S) (hSb : ∀ z ∈ S₀, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx) :
    eLpNorm (fun z =>
      chainDTT (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
          (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
          Φ Φt z +
        ∑ i, ∑ j, (pullA (fun i j w =>
            pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j) Φ DΦ z i j : ℂ) *
          chainDXXT
            (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
            (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
              (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
                u z * dXX φ i j z)) Ψ DΨ i j)) Φ DΦ i j z +
        ∑ i, (pullB (fun i j w =>
            pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j)
            (fun i w => pullB (fun i j w => a w i j) b (fun _ => Ψ) (fun _ _ => 0)
              (fun _ => DΨ) w i) Φ Φt DΦ z i : ℂ) *
          chainDXT
            (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
            Φ DΦ i z +
        (c (timeMap (fun _ => Ψ) (timeMap Φ z)) : ℂ) *
          cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φ z) -
        (lam : ℂ) * cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φ z))
      p (volume.restrict (neumannCyl k T)) ≤
      (((L ^ (d : ℝ)) ^ (1 / p).toReal * (LΨ ^ (d : ℝ)) ^ (1 / p).toReal : ℝ≥0) : ℝ≥0∞) *
        (ENNReal.ofReal c₀ * opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
          ((Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)).toNNReal : ℝ≥0∞) *
            lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) := by
  have hQm : MeasurableSet (parabolicCyl Ω T) := measurableSet_parabolicCyl hΩ.measurableSet T
  have hQb : parabolicCyl Ω T ⊆ parabolicCyl Ω ⊥ := fun z hz => ⟨WithBot.bot_lt_coe _, hz.2⟩
  have haQ : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i j, |a z i j| ≤ κ⁻¹ :=
    (ae_restrict_mem hQm).mono fun z hz i j =>
      abs_entry_le_of_ell hκ (ha_symm z (hQb hz)) (ha_ell z (hQb hz)) i j
  have hbQ : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i, |b i z| ≤ Kb :=
    (ae_restrict_mem hQm).mono fun z hz i => hb_bdd i z (hQb hz)
  have hm := aestronglyMeasurable_opL_cut hp1 hp hΩ ha_uc hb_meas hc_meas T lam hu
    hφ.toIsCutOn hSb
  exact le_coe_mul_of_le_rpow_mul ENNReal.toReal_nonneg
    (eLpNorm_flat_straight_operator_le hΩ hΨ hDΨ hM hanti hflat h₂ hΦk T hp1 hp lam hκ hKb hΛ
      hc₀ ((hφ.toIsCutOn).mono_set hS hc₀ hΛ) haQ hbQ hm)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Vanishing and measurability of the flattened and straightened cut-off products

Boundary piece of the bounded-domain assembly, inputs of one shallow box.

* `flat_tuple_eq_zero`: the Leibniz tuple of `φ u`, flattened by `Ψ`, vanishes at every point
  `y` with `(y_t, Ψ(y_x))` outside the set of the cut-off `φ` (with and without the chart cut).
* `straight_tuple_eq_zero`: the same after the straightening `Φ̃` (chain-rule derivatives).
* `flat_tuple_eq_of_over`: on `{y_k ≥ 0}` the chart cut is the identity on the flattened tuple of a
  cut-off supported over the chart neighbourhood.
* `aestronglyMeasurable_flat_straight_operator`: the flattened and straightened operator of
  `φ u` is a.e. strongly measurable on the half cylinder.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The chart cut of a function vanishing at `y` vanishes at `y`. -/
theorem flatCut_eq_zero_of_eq_zero {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ}
    {F : ℝ × (Fin d → ℝ) → ℂ} {y : ℝ × (Fin d → ℝ)} (h : F y = 0) : cut k y₀ r F y = 0 := by
  simp only [Flatten.cut, Set.indicator_apply_eq_zero]
  exact fun _ => h

/-- **The flattened Leibniz tuple of `φ u` vanishes off the cut-off set.** -/
theorem flat_tuple_eq_zero {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    {y : ℝ × (Fin d → ℝ)} (hy : spaceMap Ψ y ∉ S₀) :
    u (spaceMap Ψ y) * φ (spaceMap Ψ y) = 0 ∧
      chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ y = 0 ∧
      (∀ i, chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i y = 0) ∧
      ∀ i j, chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
        (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
          u z * dXX φ i j z)) Ψ DΨ i j y = 0 := by
  obtain ⟨h0, ht, hx, hxx⟩ := hφ.2 (spaceMap Ψ y)
  have e0 := eq_zero_of_abs_le_indicator h0 hy
  have et := eq_zero_of_abs_le_indicator ht hy
  have ex : ∀ i, dX φ i (spaceMap Ψ y) = 0 := fun i => eq_zero_of_abs_le_indicator (hx i) hy
  have exx : ∀ i j, dXX φ i j (spaceMap Ψ y) = 0 := fun i j =>
    eq_zero_of_abs_le_indicator (hxx i j) hy
  refine ⟨by simp [e0], by simp [chainDT, e0, et], fun i => ?_, fun i j => ?_⟩
  · simp [chainDX, e0, ex]
  · simp [chainDXX, e0, ex, exx]

/-- **The flattened Leibniz tuple, cut to the chart, vanishes off the cut-off set.** -/
theorem flat_cut_tuple_eq_zero {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    {y : ℝ × (Fin d → ℝ)} (hy : spaceMap Ψ y ∉ S₀) :
    cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) y = 0 ∧
      cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ) y = 0 ∧
      (∀ i, cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i) y = 0) ∧
      ∀ i j, cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
        (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
          u z * dXX φ i j z)) Ψ DΨ i j) y = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := flat_tuple_eq_zero hφ DΨ u ut ux uxx hy
  exact ⟨flatCut_eq_zero_of_eq_zero h0, flatCut_eq_zero_of_eq_zero h1,
    fun i => flatCut_eq_zero_of_eq_zero (h2 i),
    fun i j => flatCut_eq_zero_of_eq_zero (h3 i j)⟩

/-- **The straightened tuple vanishes off the pulled-back cut-off set.** -/
theorem straight_tuple_eq_zero {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (k : Fin d) (y₀ : Fin d → ℝ) (r : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    {z : ℝ × (Fin d → ℝ)} (hz : spaceMap Ψ (timeMap Φ z) ∉ S₀) :
    cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φ z) = 0 ∧
      chainDTT (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        Φ Φt z = 0 ∧
      (∀ i, chainDXT
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        Φ DΦ i z = 0) ∧
      ∀ i j, chainDXXT
        (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j)) Φ DΦ i j z = 0 := by
  obtain ⟨h0, h1, h2, h3⟩ := flat_cut_tuple_eq_zero hφ DΨ k y₀ r u ut ux uxx hz
  refine ⟨h0, ?_, fun i => ?_, fun i j => ?_⟩
  · simp [chainDTT, h1, h2]
  · simp [chainDXT, h2]
  · simp [chainDXXT, h2, h3]

/-- **The chart cut is the identity on the flattened tuple** at points with `y_k ≥ 0`, for a
cut-off supported over `W`, `Ψ⁻¹(W) ⊆ B_{r/4}(y₀)`. -/
theorem flat_tuple_eq_of_over {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ) {W : Set (EuclideanSpace ℝ (Fin d))}
    (hSW : ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∈ W) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    {y : ℝ × (Fin d → ℝ)} (hy : 0 ≤ y.2 k) :
    cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) y =
        u (spaceMap Ψ y) * φ (spaceMap Ψ y) ∧
      ∀ i, cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i) y =
        chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i y := by
  by_cases hb : y.2 ∈ ball y₀ r
  · exact ⟨cut_of_mem hb hy, fun i => cut_of_mem hb hy⟩
  · have hS : spaceMap Ψ y ∉ S₀ := fun h => hb <| by
      have h1 := mem_ball.1 (hWsub _ (hSW _ h))
      exact mem_ball.2 (by linarith)
    obtain ⟨h0, -, h2, -⟩ := flat_tuple_eq_zero hφ DΨ u u ux (fun _ _ _ => 0) hS
    exact ⟨by rw [cut_of_not_mem hb, h0], fun i => by rw [cut_of_not_mem hb, h2 i]⟩

/-- **Measurability of the flattened and straightened operator of `φ u`** on the half
cylinder (the input `hmeas` of the corrected flat piece bound). -/
theorem aestronglyMeasurable_flat_straight_operator {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {KΨ LΨ : ℝ≥0} {MΨ : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hanti : AntilipschitzWith LΨ Ψ) {k : Fin d} {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (h₂ : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) (T : WithBot ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥))) (lam : ℝ)
    {c₀ Λ ρ t₀ : ℝ} {x₀ : Fin d → ℝ} {S : Set (ℝ × (Fin d → ℝ))} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOn S c₀ Λ φ) (hSb : ∀ z ∈ S, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx) :
    AEStronglyMeasurable (fun z =>
      chainDTT (cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
          (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
          Φ Φt z +
        ∑ i, ∑ j, (pullA (fun i j w =>
            pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j) Φ DΦ z i j : ℂ) *
          chainDXXT
            (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
            (fun i j => cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
              (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
                u z * dXX φ i j z)) Ψ DΨ i j)) Φ DΦ i j z +
        ∑ i, (pullB (fun i j w =>
            pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j)
            (fun i w => pullB (fun i j w => a w i j) b (fun _ => Ψ) (fun _ _ => 0)
              (fun _ => DΨ) w i) Φ Φt DΦ z i : ℂ) *
          chainDXT
            (fun i => cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
            Φ DΦ i z +
        (c (timeMap (fun _ => Ψ) (timeMap Φ z)) : ℂ) *
          cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φ z) -
        (lam : ℂ) * cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φ z))
      (volume.restrict (neumannCyl k T)) := by
  have hm := aestronglyMeasurable_opL_cut hp1 hp hΩ ha_uc hb_meas hc_meas T lam hu hφ hSb
  obtain ⟨hmF, -⟩ := eLpNorm_flat_operator_le hΩ hΨ hDΨ hM hanti hflat T hp a b c lam φ hm
  have hN := measurableSet_neumannCyl k T
  refine (eLpNorm_pull_operator_le_of_vanish h₂ hN hN MeasurableSet.univ hp _ _
    (fun w => c (timeMap (fun _ => Ψ) w)) lam (fun z hz => Or.inl ⟨trivial, ?_, rfl, rfl,
      fun i => rfl, fun i j => rfl⟩) hmF).1
  have e := preimage_timeMap_neumannCyl hΦk T (Φ := Φ)
  rw [← e] at hz
  exact hz

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Forward norm bounds for the second cut-off of a boundary piece

Boundary piece of the bounded-domain assembly. The commutator term of the boundary condition
of a piece `φ u` is `c₂ w̃` with `w̃ = (χ u) ∘ Ψ ∘ Φ̃` (`χ` the margin cut-off, `= 1` on the
support of `φ`, supported in the doubled box `S`). Its weighted norm is bounded by the local
quantities on `S`:

* `wCut_le_loc`: for a cut-off `χ` with `|χ| ≤ c 1_S` and derivatives `≤ Λ 1_S`,
  `‖χ u‖_{W,λ} ≤ c wLoc(1_S u) + 2Λ(d+1)² lowLoc(1_S u)` (Leibniz rule; the commutator is
  lower order, `locComm_le`).
* `eLpNorm_cut_le_preimage`, `wNormLam_cut_flat_le`: the flattening (forward) bound
  `‖cut((u) ∘ Ψ)‖_{W,λ}(Q_T) ≤ C(Ψ) ‖u‖_{W,λ}(Ω_T)` for any `W^{1,2}_p(Ω_T)` tuple; no sign
  preservation of `Ψ` off `B_r(y₀)` is needed since the cut vanishes there.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### The Leibniz bound of a cut-off -/

section Leibniz

variable {p : ℝ≥0∞} {Q S : Set (ℝ × (Fin d → ℝ))} {c Λ : ℝ} {χ : ℝ × (Fin d → ℝ) → ℝ}

/-- **The Leibniz bound of a cut-off.** For `χ` a cut-off on a measurable `S`
(`|χ| ≤ c 1_S`, all derivatives `≤ Λ 1_S`):
`‖χ u‖_{W,λ} ≤ c wLoc(1_S u) + 2Λ(d+1)² lowLoc(1_S u)`. -/
theorem wCut_le_loc (hp1 : 1 ≤ p) (lam : ℝ) (hS : MeasurableSet S)
    (hΛ : 0 ≤ Λ) (hχ : IsCutOn S c Λ χ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Q))
    (hut : AEStronglyMeasurable ut (volume.restrict Q))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Q))
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Q)) :
    wCut p Q lam χ u ut ux uxx ≤
      ENNReal.ofReal c * wLoc p Q lam (S.indicator 1) u ut ux uxx +
        ENNReal.ofReal (2 * Λ * ((d : ℝ) + 1) ^ 2) * lowLoc p Q lam (S.indicator 1) u ux := by
  set μ := volume.restrict Q
  set I : ℝ × (Fin d → ℝ) → ℝ := S.indicator 1 with hIdef
  have hb := fun z => (hχ.2 z).1
  have hIm : AEStronglyMeasurable I μ :=
    (measurable_const.indicator hS).aestronglyMeasurable
  have hχc : Continuous χ := hχ.1.1.continuous
  have hcm : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Continuous f →
      AEStronglyMeasurable (fun z => (f z : ℂ)) μ := fun hf =>
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable
  have hχm := hcm hχc
  have hdT := hχ.1.continuous_dT
  have hdX := fun i => (hχ.1.differentiable_dX i).continuous
  have hdXX := hχ.1.continuous_dXX
  -- the `χ`-multiples
  have kC : ∀ {F : ℝ × (Fin d → ℝ) → ℂ}, AEStronglyMeasurable F μ →
      eLpNorm (fun z => F z * (χ z : ℂ)) p μ ≤
        ENNReal.ofReal c * eLpNorm (fun z => I z • F z) p μ := by
    intro F hF
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hF.mul hχm)
      (Eventually.of_forall fun z => ?_) p
    have hI0 : 0 ≤ I z := indicator_nonneg (fun _ _ => zero_le_one) z
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hI0]
    simp only [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖F z‖ * |χ z| ≤ ‖F z‖ * (c * I z) := mul_le_mul_of_nonneg_left (hb z) (norm_nonneg _)
      _ = c * (I z * ‖F z‖) := by ring
  have kR : ∀ {G : ℝ × (Fin d → ℝ) → ℝ}, AEStronglyMeasurable G μ → (∀ z, 0 ≤ G z) →
      eLpNorm (fun z => |χ z| * G z) p μ ≤ ENNReal.ofReal c * eLpNorm (fun z => I z • G z) p μ := by
    intro G hG hG0
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hχc.aestronglyMeasurable.norm.mul hG)
      (Eventually.of_forall fun z => ?_) p
    have hI0 : 0 ≤ I z := indicator_nonneg (fun _ _ => zero_le_one) z
    simp only [Pi.mul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hG0 z),
      abs_of_nonneg hI0]
    calc |χ z| * G z ≤ c * I z * G z := mul_le_mul_of_nonneg_right (hb z) (hG0 z)
      _ = c * (I z * G z) := by ring
  -- the four terms
  have hut1 : AEStronglyMeasurable (fun z => ut z * (χ z : ℂ)) μ := hut.mul hχm
  have hut2 : AEStronglyMeasurable (fun z => u z * (dT χ z : ℂ)) μ := hu.mul (hcm hdT)
  have T1 : eLpNorm (fun z => ut z * (χ z : ℂ) + u z * (dT χ z : ℂ)) p μ ≤
      ENNReal.ofReal c * eLpNorm (fun z => I z • ut z) p μ +
        eLpNorm (fun z => u z * (dT χ z : ℂ)) p μ :=
    (eLpNorm_add_le hp1).trans (add_le_add_left (kC hut) _)
  set A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i k z => uxx i k z * (χ z : ℂ)
  set R : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i k z => ux i z * (dX χ k z : ℂ) +
    (ux k z * (dX χ i z : ℂ) + u z * (dXX χ i k z : ℂ))
  have hAm : ∀ i k, AEStronglyMeasurable (A i k) μ := fun i k => (huxx i k).mul hχm
  have hRm : ∀ i k, AEStronglyMeasurable (R i k) μ := fun i k =>
    ((hux i).mul (hcm (hdX k))).add (((hux k).mul (hcm (hdX i))).add (hu.mul (hcm (hdXX i k))))
  have T2 : eLpNorm (hessNorm fun i k z => uxx i k z * (χ z : ℂ) + ux i z * (dX χ k z : ℂ) +
      (ux k z * (dX χ i z : ℂ) + u z * (dXX χ i k z : ℂ))) p μ ≤
      ENNReal.ofReal c * eLpNorm (fun z => I z • hessNorm uxx z) p μ +
        eLpNorm (hessNorm R) p μ := by
    have e : (fun i k z => uxx i k z * (χ z : ℂ) + ux i z * (dX χ k z : ℂ) +
        (ux k z * (dX χ i z : ℂ) + u z * (dXX χ i k z : ℂ))) = A + R := by
      funext i k z
      simp only [A, R, Pi.add_apply]
      ring
    rw [e]
    have hHA := aestronglyMeasurable_hessNorm hAm
    have hHR := aestronglyMeasurable_hessNorm hRm
    refine (eLpNorm_mono (g := fun z => hessNorm A z + hessNorm R z)
      (aestronglyMeasurable_hessNorm fun i k => (hAm i k).add (hRm i k)) fun z => ?_).trans
      ((eLpNorm_add_le hp1).trans (add_le_add_left ?_ _))
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hessNorm_nonneg _ _),
        abs_of_nonneg (add_nonneg (hessNorm_nonneg _ _) (hessNorm_nonneg _ _))]
      exact Krylov.hessNorm_add_le A R z
    · have e2 : hessNorm A = fun z => |χ z| * hessNorm uxx z := funext fun z =>
        hessNorm_mul_real uxx χ z
      rw [e2]
      exact kR (aestronglyMeasurable_hessNorm huxx) fun z => Real.sqrt_nonneg _
  have T3 : eLpNorm (gradNorm fun i z => ux i z * (χ z : ℂ) + u z * (dX χ i z : ℂ)) p μ ≤
      ENNReal.ofReal c * eLpNorm (fun z => I z • gradNorm ux z) p μ +
        eLpNorm (gradNorm fun i z => u z * (dX χ i z : ℂ)) p μ := by
    set B : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => ux i z * (χ z : ℂ)
    set B' : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i z => u z * (dX χ i z : ℂ)
    have e : (fun i z => ux i z * (χ z : ℂ) + u z * (dX χ i z : ℂ)) = B + B' := rfl
    rw [e]
    have hHB := aestronglyMeasurable_gradNorm (fun i => (hux i).mul hχm)
    have hHB' := aestronglyMeasurable_gradNorm (fun i => hu.mul (hcm (hdX i)))
    refine (eLpNorm_mono (g := fun z => gradNorm B z + gradNorm B' z)
      (aestronglyMeasurable_gradNorm fun i => ((hux i).mul hχm).add (hu.mul (hcm (hdX i))))
      fun z => ?_).trans
      ((eLpNorm_add_le hp1).trans (add_le_add_left ?_ _))
    · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg _ _),
        abs_of_nonneg (add_nonneg (gradNorm_nonneg _ _) (gradNorm_nonneg _ _))]
      exact gradNorm_add_le B B' z
    · have e2 : gradNorm B = fun z => |χ z| * gradNorm ux z := funext fun z =>
        gradNorm_mul_real ux χ z
      rw [e2]
      exact kR (aestronglyMeasurable_gradNorm hux) fun z => Real.sqrt_nonneg _
  have T4 := kC hu
  have hcomm := locComm_le hp1 (Ω := Q) lam hΛ hu hux hIm hdT.aestronglyMeasurable
    (fun i => (hdX i).aestronglyMeasurable) (fun i k => (hdXX i k).aestronglyMeasurable)
    (fun z => indicator_nonneg (fun _ _ => zero_le_one) z) (fun z => (hχ.2 z).2.1)
    (fun i z => (hχ.2 z).2.2.1 i) (fun i k z => (hχ.2 z).2.2.2 i k)
  unfold locComm at hcomm
  set sl := ENNReal.ofReal (Real.sqrt lam)
  set l := ENNReal.ofReal lam
  set oc := ENNReal.ofReal c
  calc wCut p Q lam χ u ut ux uxx
      ≤ (oc * eLpNorm (fun z => I z • ut z) p μ + eLpNorm (fun z => u z * (dT χ z : ℂ)) p μ) +
          (oc * eLpNorm (fun z => I z • hessNorm uxx z) p μ + eLpNorm (hessNorm R) p μ) +
          sl * (oc * eLpNorm (fun z => I z • gradNorm ux z) p μ +
            eLpNorm (gradNorm fun i z => u z * (dX χ i z : ℂ)) p μ) +
          l * (oc * eLpNorm (fun z => I z • u z) p μ) := by
        unfold wCut wNormH
        gcongr
    _ = oc * wLoc p Q lam I u ut ux uxx +
          (eLpNorm (fun z => u z * (dT χ z : ℂ)) p μ + eLpNorm (hessNorm R) p μ +
            sl * eLpNorm (gradNorm fun i z => u z * (dX χ i z : ℂ)) p μ) := by
        unfold wLoc
        ring
    _ ≤ _ := add_le_add_right hcomm _

end Leibniz

/-! ### The flattening bound -/

/-- The cut of `g` to `ℝ × B_r(y₀)` has `L_p(Q_T)` norm at most that of `g` on the preimage of
`Ω_T` under the chart, if `Ψ` flattens `Ω` on `B_r(y₀)`. -/
theorem eLpNorm_cut_le_preimage {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {k : Fin d} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {y₀ : Fin d → ℝ} {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (T : WithBot ℝ) (g : ℝ × (Fin d → ℝ) → E) :
    eLpNorm ({z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r ∧ 0 ≤ z.2 k}.indicator g) p
        (volume.restrict (neumannCyl k T)) ≤
      eLpNorm g p (volume.restrict (timeMap (fun _ => Ψ) ⁻¹' parabolicCyl Ω T)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict
      (Flatten.measurableSet_cutSet k y₀ r).nullMeasurableSet,
    Measure.restrict_restrict (Flatten.measurableSet_cutSet k y₀ r)]
  refine eLpNorm_mono_measure _ (Measure.restrict_mono (fun z hz => ?_) le_rfl)
  obtain ⟨⟨hb, -⟩, hT, hk⟩ := hz
  exact ⟨hT, (hflat z.2 hb).2 hk⟩

/-- **The flattening (forward) bound.** For `(f, f_t, f_x, f_xx) ∈ W^{1,2}_p(Ω_T)` and a global
`C^{1,1}` bi-Lipschitz chart `Ψ` flattening `Ω` on `B_r(y₀)`, the cut transport (as produced by
`IsFlatTransport`) satisfies `‖cut(f ∘ Ψ)‖_{W,λ}(Q_T) ≤ wConst d p K_Ψ L_Ψ M_Ψ 0 ‖f‖_{W,λ}(Ω_T)`. -/
theorem wNormLam_cut_flat_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {k : Fin d}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k) {T : WithBot ℝ}
    {f ft : ℝ × (Fin d → ℝ) → ℂ} {fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {fxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hf : IsW12pSobolev p (parabolicCyl Ω T) f ft fx fxx) {lam : ℝ} (hlam : 1 ≤ lam) :
    wNormLam p (neumannCyl k T) lam (Flatten.cut k y₀ r fun z => f (spaceMap Ψ z))
        (Flatten.cut k y₀ r (chainDT ft Ψ)) (fun i => Flatten.cut k y₀ r (chainDX fx Ψ DΨ i))
        (fun i j => Flatten.cut k y₀ r (chainDXX fx fxx Ψ DΨ i j)) ≤
      wConst d p KΨ LΨ MΨ 0 * wNormLam p (parabolicCyl Ω T) lam f ft fx fxx := by
  have hfam := isC11Family_const hΨ hDΨ hMΨ hanti
  have h := wNormLam_chainT_le hp1 hp
    (Flatten.measurableSet_parabolicCyl hΩ.measurableSet T) hf hfam hlam
  refine le_trans ?_ h
  have eT : chainDT ft Ψ = chainDTT ft fx (fun _ => Ψ) fun _ _ => 0 := by
    funext z
    simp [chainDT, chainDTT, timeMap, spaceMap]
  unfold wNormLam
  rw [eT]
  gcongr with i _ i j _ i _
  · exact eLpNorm_cut_le_preimage hflat T _
  · exact eLpNorm_cut_le_preimage hflat T _
  · exact eLpNorm_cut_le_preimage hflat T _
  · exact eLpNorm_cut_le_preimage hflat T _

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The boundary datum of a piece in flat coordinates

Boundary piece of the bounded-domain assembly. The datum of the flattened and straightened
piece is `s (φ g) ∘ Ψ ∘ Φ̃` (`s = ±1`, `φ` the cut-off of the piece, `Ψ` the flattening chart).
This section provides its membership in the lift class `G` and the bound of its `G`-norm by the
local quantity `gLoc(1_S g)`:

* `isLiftClassG_datum_flat`: `s (φ g) ∘ Ψ ∈ G(Q_T)` of the half space (the product with the
  cut-off, the constant `s`, and the flattening, which needs the support of `φ` over `W`).
* `gNormH_cut_mul_le_gLoc`: `‖φ g‖_{G,λ} ≤ (c₀ + (d+1) Λ λ^{-1/2}) gLoc(1_S g)` for a cut-off
  `φ` on `S` (the product sees `g` only on `S`).
* `gNormLam_chainT_le`: the componentwise `G`-norm under a `C^{1,1}` family,
  `≤ L^{d/p} (1 + d M + d H)` times the norm before.
* `gNormLam_datum_flat_le`: the flattening bound of the `G`-norm for data vanishing outside
  the chart (no sign preservation of `Ψ` off the chart ball is needed).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem dT_fun_const (s : ℝ) : dT (fun _ : ℝ × (Fin d → ℝ) => s) = 0 := by
  funext z
  simp [dT]

theorem dX_fun_const (s : ℝ) (i : Fin d) : dX (fun _ : ℝ × (Fin d → ℝ) => s) i = 0 := by
  funext z
  simp [dX]

/-- **The flat datum is in `G`.** For `g ∈ G(Ω_T)`, a cut-off `φ` (`IsCutOn S c₀ Λ`) vanishing
with its first derivatives outside `ℝ × W`, a constant `s` and a flattening chart `Ψ` of `Ω`
on `B_r(y₀)` with `Ψ⁻¹(W) ⊆ B_{r/4}(y₀)`: `s (φ g) ∘ Ψ ∈ G(Q_T)`. -/
theorem isLiftClassG_datum_flat {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ} (hc₀ : 0 ≤ c₀) (hΛ : 0 ≤ Λ)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S c₀ Λ φ) (hSW : ∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W)
    (s : ℝ) :
    IsLiftClassG p (neumannCyl k T)
      (fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z)))
      (fun z => (s : ℂ) * ((dT φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
        (φ (spaceMap Ψ z) : ℂ) * gt (spaceMap Ψ z)))
      (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z)) Ψ DΨ) := by
  set B := max c₀ Λ
  have hI : ∀ z, S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ 1 := fun z =>
    indicator_le_self' (fun _ _ => zero_le_one) z
  have hle : ∀ {a : ℝ}, 0 ≤ a → a ≤ B → ∀ z, a * S.indicator 1 z ≤ B := fun ha haB z =>
    (mul_le_of_le_one_right ha (hI z)).trans haB
  have h1 := isLiftClassG_ofReal_mul hp1 hp hg (hφ.1.1.of_le (by norm_num)) (B := B)
    (fun z => ((hφ.2 z).1).trans (hle hc₀ (le_max_left _ _) z))
    (fun z => ((hφ.2 z).2.1).trans (hle hΛ (le_max_right _ _) z))
    (fun i z => ((hφ.2 z).2.2.1 i).trans (hle hΛ (le_max_right _ _) z))
  have h2 := isLiftClassG_ofReal_mul hp1 hp h1 (contDiff_const (c := s)) (B := |s|)
    (fun _ => le_rfl) (fun z => by simp [dT_fun_const]) (fun i z => by simp [dX_fun_const])
  simp only [dT_fun_const, dX_fun_const, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    zero_add] at h2
  refine Flatten.IsLiftClassG.comp_flat_parabolicCyl hp1 hp hΩ h2 hΨ hDΨ hM hanti hr hflat
    fun t y hy => ?_
  have hyW : WithLp.toLp 2 (Ψ y) ∉ W := fun h => by
    have := mem_ball.1 (hWsub y h)
    rw [dist_comm] at hy
    linarith [dist_comm y y₀]
  have hzS : ((t, Ψ y) : ℝ × (Fin d → ℝ)) ∉ S := fun h => hyW (hSW _ h)
  obtain ⟨h0, ht, hx, -⟩ := hφ.2 (t, Ψ y)
  rw [eq_zero_of_abs_le_indicator h0 hzS, eq_zero_of_abs_le_indicator ht hzS]
  refine ⟨by simp, by simp, fun i => ?_⟩
  rw [eq_zero_of_abs_le_indicator (hx i) hzS]
  simp

/-- **The `G`-norm of a cut-off product is local.** For a cut-off `φ` on a measurable `S`
(`|φ| ≤ c₀ 1_S`, first derivatives `≤ Λ 1_S`) and `λ ≥ 1`:
`‖φ g‖_{G,λ} ≤ (c₀ + (d+1) Λ λ^{-1/2}) gLoc(1_S g)`. -/
theorem gNormH_cut_mul_le_gLoc {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q S : Set (ℝ × (Fin d → ℝ))}
    (hS : MeasurableSet S) {lam : ℝ} (hlam : 1 ≤ lam) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hgm : AEStronglyMeasurable g (volume.restrict Q))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Q)) {c₀ Λ : ℝ} (hc₀ : 0 ≤ c₀)
    (hΛ : 0 ≤ Λ) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S c₀ Λ φ) :
    gNormH p Q lam (fun z => (φ z : ℂ) * g z)
        (fun z => (dT φ z : ℂ) * g z + (φ z : ℂ) * gt z)
        (fun i z => (dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z) ≤
      ENNReal.ofReal (c₀ + (d + 1) * Λ * (Real.sqrt lam)⁻¹) *
        gLoc p Q lam (S.indicator 1) g gt gx := by
  set I : ℝ × (Fin d → ℝ) → ℝ := S.indicator 1 with hIdef
  have hI0 : ∀ z, 0 ≤ I z := fun z => indicator_nonneg (fun _ _ => zero_le_one) z
  have hIm : Measurable I := measurable_const.indicator hS
  have hI1 : ∀ z ∈ S, I z = 1 := fun z hz => by simp [hIdef, indicator_of_mem hz]
  have hc := hφ.1
  -- localise the datum
  have e0 : (fun z => (φ z : ℂ) * g z) = fun z => (φ z : ℂ) * (I z • g z) := by
    funext z
    by_cases hz : z ∈ S
    · rw [hI1 z hz, one_smul]
    · rw [eq_zero_of_abs_le_indicator (hφ.2 z).1 hz]; simp
  have e1 : (fun z => (dT φ z : ℂ) * g z + (φ z : ℂ) * gt z) =
      fun z => (dT φ z : ℂ) * (I z • g z) + (φ z : ℂ) * (I z • gt z) := by
    funext z
    by_cases hz : z ∈ S
    · rw [hI1 z hz, one_smul, one_smul]
    · rw [eq_zero_of_abs_le_indicator (hφ.2 z).1 hz,
        eq_zero_of_abs_le_indicator (hφ.2 z).2.1 hz]; simp
  have e2 : (fun i z => (dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z) =
      fun i z => (dX φ i z : ℂ) * (I z • g z) + (φ z : ℂ) * (I z • gx i z) := by
    funext i z
    by_cases hz : z ∈ S
    · rw [hI1 z hz, one_smul, one_smul]
    · rw [eq_zero_of_abs_le_indicator (hφ.2 z).1 hz,
        eq_zero_of_abs_le_indicator ((hφ.2 z).2.2.1 i) hz]; simp
  rw [e0, e1, e2]
  have hle : ∀ {a : ℝ} (z : ℝ × (Fin d → ℝ)), 0 ≤ a → a * I z ≤ a := fun z ha =>
    mul_le_of_le_one_right ha (indicator_le_self' (fun _ _ => zero_le_one) z)
  refine (gNormH_ofReal_mul_le_sup hp1 hlam (hIm.aestronglyMeasurable.smul hgm)
    (fun i => hIm.aestronglyMeasurable.smul (hgxm i)) hc₀ hΛ hc.1.continuous.measurable
    hc.continuous_dT.measurable (fun i => (hc.differentiable_dX i).continuous.measurable)
    (fun z => (hφ.2 z).1.trans (hle z hc₀)) (fun z => (hφ.2 z).2.1.trans (hle z hΛ))
    (fun i z => ((hφ.2 z).2.2.1 i).trans (hle z hΛ))).trans_eq ?_
  congr 1
  have eg : (gradNorm fun i => I • gx i) = fun z => I z • gradNorm gx z := by
    funext z
    have e : (fun i => I • gx i) = fun i z => gx i z * (I z : ℂ) := by
      funext i w
      change I w • gx i w = gx i w * (I w : ℂ)
      rw [Complex.real_smul, mul_comm]
    rw [e, gradNorm_mul_real, abs_of_nonneg (hI0 z), smul_eq_mul]
  unfold gNormH gLoc
  rw [eg]
  rfl

/-- **The componentwise `G`-norm under a `C^{1,1}` family** (`λ ≥ 1`). -/
theorem gNormLam_chainT_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {g gt : ℝ × (Fin d → ℝ) → ℂ}
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (hgm : AEStronglyMeasurable g (volume.restrict Ω))
    (hgtm : AEStronglyMeasurable gt (volume.restrict Ω))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Ω))
    {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) {lam : ℝ} (hlam : 1 ≤ lam) :
    gNormLam p (timeMap Φ ⁻¹' Ω) lam (fun z => g (timeMap Φ z)) (chainDTT gt gx Φ Φt)
        (chainDXT gx Φ DΦ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (1 + d * (M.toNNReal : ℝ≥0∞) + d * (H.toNNReal : ℝ≥0∞)) *
        gNormLam p Ω lam g gt gx := by
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  set M' : ℝ≥0 := M.toNNReal
  set H' : ℝ≥0 := H.toNNReal
  set μ := volume.restrict Ω
  set μ' := volume.restrict (timeMap Φ ⁻¹' Ω)
  set S1 := ∑ k, eLpNorm (gx k) p μ
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M' := fun i k z =>
    (abs_dPhi_le (hfam.norm_deriv_le z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    ((continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)).measurable
  have hTB : ∀ k z, |Φt (z : ℝ × (Fin d → ℝ)).1 z.2 k| ≤ H' := fun k z =>
    ((norm_le_pi_norm _ k).trans (hfam.norm_time_le _ _)).trans (Real.le_coe_toNNReal H)
  have hTm : ∀ k, Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2 k := fun k =>
    (measurable_pi_apply k).comp hfam.measurable_time
  have hS1 : ∀ k, eLpNorm (gx k) p μ ≤ S1 := fun k =>
    Finset.single_le_sum (f := fun k => eLpNorm (gx k) p μ) (fun _ _ => zero_le)
      (Finset.mem_univ k)
  have P1 : eLpNorm (chainDTT gt gx Φ Φt) p μ' ≤ C * eLpNorm gt p μ + d * (H' * (C * S1)) := by
    have e : chainDTT gt gx Φ Φt = (fun z => gt (timeMap Φ z)) +
        ∑ k, fun z => gx k (timeMap Φ z) * Φt z.1 z.2 k := by
      funext z; simp [chainDTT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add (hfam.eLpNorm_comp_le hΩ hp hgtm) ?_)
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ k, eLpNorm (fun z => gx k (timeMap Φ z) * Φt z.1 z.2 k) p μ'
        ≤ ∑ _k : Fin d, (H' : ℝ≥0∞) * (C * S1) := Finset.sum_le_sum fun k _ =>
          (eLpNorm_comp_mul_leT hfam hΩ hp (hgxm k) (hTm k) (hTB k)).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS1 k) zero_le) zero_le)
      _ = d * (H' * (C * S1)) := by simp
  have PX : ∀ i, eLpNorm (chainDXT gx Φ DΦ i) p μ' ≤ M' * (C * S1) := by
    intro i
    have e : chainDXT gx Φ DΦ i = ∑ k, fun z => gx k (timeMap Φ z) * dPhiT DΦ i k z := by
      funext z; simp [chainDXT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ k, eLpNorm (fun z => gx k (timeMap Φ z) * dPhiT DΦ i k z) p μ'
        ≤ ∑ k, (M' : ℝ≥0∞) * (C * eLpNorm (gx k) p μ) := Finset.sum_le_sum fun k _ =>
          eLpNorm_comp_mul_leT hfam hΩ hp (hgxm k) (hdPm i k) (hdP i k)
      _ = M' * (C * S1) := by rw [Finset.mul_sum, Finset.mul_sum]
  have P0 := hfam.eLpNorm_comp_le hΩ hp hgm (p := p)
  set sl := ENNReal.ofReal (Real.sqrt lam)
  set s' := ENNReal.ofReal (Real.sqrt lam)⁻¹
  set a := eLpNorm g p μ
  set b := eLpNorm gt p μ
  have hs' : s' ≤ 1 :=
    ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 hlam))
  set G := S1 + sl * a + s' * b
  have hG1 : S1 ≤ G := le_add_right (le_add_right le_rfl)
  have hG2 : sl * a + s' * b ≤ G := by
    simp only [G, add_assoc]
    exact le_add_self
  unfold gNormLam
  calc ∑ i, eLpNorm (chainDXT gx Φ DΦ i) p μ' + sl * eLpNorm (fun z => g (timeMap Φ z)) p μ' +
        s' * eLpNorm (chainDTT gt gx Φ Φt) p μ'
      ≤ ∑ _i : Fin d, (M' : ℝ≥0∞) * (C * S1) + sl * (C * a) +
          s' * (C * b + d * (H' * (C * S1))) := by
        gcongr with i
        · exact PX i
    _ ≤ ∑ _i : Fin d, (M' : ℝ≥0∞) * (C * S1) + sl * (C * a) +
          (s' * (C * b) + d * (H' * (C * S1))) := by
        rw [mul_add]
        gcongr _ + (_ + ?_)
        exact mul_le_of_le_one_left zero_le hs'
    _ = C * ((sl * a + s' * b) + d * M' * S1 + d * H' * S1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ C * (G + d * M' * G + d * H' * G) := by gcongr
    _ = C * (1 + d * M' + d * H') * G := by ring

/-- **Flattening bound of the `G`-norm** for data vanishing at `(t, Ψ y)` when
`|y − y₀| ≥ r/4` (`Ψ` flattens `Ω` on `B_r(y₀)`). -/
theorem gNormLam_datum_flat_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgm : AEStronglyMeasurable g (volume.restrict (parabolicCyl Ω T)))
    (hgtm : AEStronglyMeasurable gt (volume.restrict (parabolicCyl Ω T)))
    (hgxm : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict (parabolicCyl Ω T)))
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ →
      g (t, Ψ y) = 0 ∧ gt (t, Ψ y) = 0 ∧ ∀ i, gx i (t, Ψ y) = 0)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    gNormLam p (neumannCyl k T) lam (fun z => g (spaceMap Ψ z)) (fun z => gt (spaceMap Ψ z))
        (chainDX gx Ψ DΨ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (1 + d * (M.toNNReal : ℝ≥0∞) + d * ((0 : ℝ).toNNReal : ℝ≥0∞)) *
        gNormLam p (parabolicCyl Ω T) lam g gt gx := by
  have hfam := isC11Family_const hΨ hDΨ hM hanti
  have hQm := Flatten.measurableSet_parabolicCyl hΩ.measurableSet T (d := d)
  have h := gNormLam_chainT_le hp1 hp hQm hgm hgtm hgxm hfam hlam
  refine le_trans ?_ h
  set N := neumannCyl k T
  set N' : Set (ℝ × (Fin d → ℝ)) := N ∩ {z | z.2 ∈ ball y₀ (r / 4)}
  have hN'm : MeasurableSet N' :=
    (measurableSet_neumannCyl k T).inter (isOpen_ball.preimage continuous_snd).measurableSet
  have hN'N : N' ⊆ N := inter_subset_left
  have hN'P : N' ⊆ timeMap (fun _ => Ψ) ⁻¹' parabolicCyl Ω T := by
    rintro z ⟨⟨hT, hk⟩, hb⟩
    have hr : 0 < r := by
      have := (dist_nonneg).trans_lt (mem_ball.1 hb)
      linarith
    exact ⟨hT, (hflat z.2 (ball_subset_ball (by linarith) hb)).2 hk⟩
  have hvan : ∀ z ∈ N, z ∉ N' → g (spaceMap Ψ z) = 0 ∧ gt (spaceMap Ψ z) = 0 ∧
      ∀ i, chainDX gx Ψ DΨ i z = 0 := by
    intro z hz hzN
    have hd : r / 4 ≤ dist z.2 y₀ := by
      by_contra h
      exact hzN ⟨hz, mem_ball.2 (not_le.1 h)⟩
    obtain ⟨h0, h1, h2⟩ := hsupp z.1 z.2 hd
    refine ⟨h0, h1, fun i => ?_⟩
    simp [chainDX, spaceMap, h2]
  have eT : (fun z => gt (spaceMap Ψ z)) = chainDTT gt gx (fun _ => Ψ) fun _ _ => 0 := by
    funext z
    simp [chainDTT, timeMap, spaceMap]
  have r1 : ∀ {F : ℝ × (Fin d → ℝ) → ℂ}, (∀ z ∈ N, z ∉ N' → F z = 0) →
      eLpNorm F p (volume.restrict N) ≤
        eLpNorm F p (volume.restrict (timeMap (fun _ => Ψ) ⁻¹' parabolicCyl Ω T)) := by
    intro F hF
    rw [eLpNorm_restrict_eq_of_vanish_sdiff (measurableSet_neumannCyl k T) hN'm hN'N hF]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hN'P le_rfl)
  unfold gNormLam
  rw [← eT]
  exact add_le_add (add_le_add (Finset.sum_le_sum fun i _ =>
    r1 fun z hz hzN => (hvan z hz hzN).2.2 i)
    (mul_le_mul_right (r1 fun z hz hzN => (hvan z hz hzN).1) _))
    (mul_le_mul_right (r1 fun z hz hzN => (hvan z hz hzN).2.1) _)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Piece estimates from a raw bound

Boundary piece of the bounded-domain assembly, last step. The chain of transports for a
shallow box (unflatten, straighten, gauge, Lemma C, operator and datum transports) ends in a
bound of the form
`‖φ u‖_{W,λ} ≤ N₀ c₀ (opLoc 1_S u + gLoc 1_S g) + K λ^{-1/2} wLoc 1_S u + K lowLoc 1_S u`
for `λ ≥ λ₁`, with `N₀` independent of the radius `ρ`, of `Λ` and of `c₀`, and `K, λ₁`
depending on them. `pieceBoundOnMρT_of_raw` turns such a bound into `PieceBoundOnMρT`:
the term `K λ^{-1/2} wLoc` is absorbed into `N_b c₀ C_b λ^{-1/2} wLoc` with
`C_b ≥ K / (N_b c₀)`, and the case `c₀ = 0` is trivial (`φ = 0`,
`wCut_eq_zero_of_isCutOn_zero`).

`add_mul_inv_sqrt_le_of_sq_le` is the choice `λ ≥ (Λ / c₀)²` that turns a factor
`c₀ + M Λ λ^{-1/2}` (datum transport) into `(1 + M) c₀`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ} {p : ℝ≥0∞}

/-- The norm of `φ u` vanishes for a cut-off with `c₀ = 0` (then `φ = 0`). -/
theorem wCut_eq_zero_of_isCutOn_zero {S : Set (ℝ × (Fin d → ℝ))} {Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S 0 Λ φ) (Q : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : wCut p Q lam φ u ut ux uxx = 0 := by
  have h0 : φ = fun _ => 0 := funext fun z => abs_nonpos_iff.1 (by simpa using (hφ.2 z).1)
  subst h0
  have hH : (hessNorm fun (_ _ : Fin d) (_ : ℝ × (Fin d → ℝ)) => (0 : ℂ)) = 0 := by
    funext z; simp [hessNorm]
  have hG : (gradNorm fun (_ : Fin d) (_ : ℝ × (Fin d → ℝ)) => (0 : ℂ)) = 0 := by
    funext z; simp [gradNorm]
  have hX : ∀ i, dX (fun _ : ℝ × (Fin d → ℝ) => (0 : ℝ)) i = 0 := fun i =>
    funext fun z => by simp [dX]
  simp [wCut, wNormH, dT, dXX, hX, hH, hG]

/-- With `λ ≥ (Λ / c₀)²`, `c₀ + M Λ λ^{-1/2} ≤ (1 + M) c₀`. -/
theorem add_mul_inv_sqrt_le_of_sq_le {c₀ Λ M lam : ℝ} (hc₀ : 0 < c₀) (hΛ : 0 ≤ Λ)
    (hM : 0 ≤ M) (hlam : (Λ / c₀) ^ 2 ≤ lam) :
    c₀ + M * Λ * (Real.sqrt lam)⁻¹ ≤ (1 + M) * c₀ := by
  have hq : 0 ≤ Λ / c₀ := div_nonneg hΛ hc₀.le
  have hs : Λ / c₀ ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hlam
  have hΛs : Λ * (Real.sqrt lam)⁻¹ ≤ c₀ := by
    rcases hq.eq_or_lt with h | h
    · have : Λ = 0 := by
        rcases (div_eq_zero_iff.1 h.symm) with h' | h'
        · exact h'
        · exact absurd h' hc₀.ne'
      simp [this, hc₀.le]
    · have hpos : 0 < Real.sqrt lam := h.trans_le hs
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      rw [div_le_iff₀ hc₀] at hs
      linarith
  nlinarith [mul_le_mul_of_nonneg_left hΛs hM]

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

/-- `K s ≤ N c₀ (ε + C s)` for `C ≥ K / (N c₀)`. -/
theorem coe_mul_ofReal_le_of_div_le {K N C : ℝ≥0} {c₀ ε s : ℝ} (hN : 0 < N) (hc₀ : 0 < c₀)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hC : K / (N * c₀.toNNReal) ≤ C) :
    (K : ℝ≥0∞) * ENNReal.ofReal s ≤
      (N : ℝ≥0∞) * ENNReal.ofReal c₀ * ENNReal.ofReal (ε + C * s) := by
  have hNc : (0 : ℝ) < N * c₀ := mul_pos hN hc₀
  have hC' : (K : ℝ) ≤ N * c₀ * C := by
    have h := (NNReal.coe_le_coe.2 hC)
    rw [NNReal.coe_div, NNReal.coe_mul, Real.coe_toNNReal _ hc₀.le, div_le_iff₀ hNc] at h
    linarith
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := N),
    ← ENNReal.ofReal_mul K.coe_nonneg, ← ENNReal.ofReal_mul N.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg N.coe_nonneg hc₀.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (K : ℝ) * s ≤ N * c₀ * C * s := mul_le_mul_of_nonneg_right hC' hs
  have h2 : 0 ≤ (N : ℝ) * c₀ * ε := mul_nonneg hNc.le hε
  nlinarith

/-- **Piece estimate from a raw bound.** If, for radii `ρ ≤ r₀`, every admissible piece with
`c₀ > 0` satisfies
`‖φ u‖_{W,λ} ≤ N₀ c₀ (opLoc + gLoc) + K λ^{-1/2} wLoc + K lowLoc` for `λ ≥ max(1, λ₁)`,
with `N₀` fixed and `K, λ₁` depending on `ρ, Λ, c₀`, then `PieceBoundOnMρT` holds. -/
theorem pieceBoundOnMρT_of_raw
    {Adm : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop} (N₀ : ℝ≥0)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ Λ : ℝ, 0 ≤ Λ → ∀ c₀ : ℝ, 0 < c₀ →
      ∃ K lam₁ : ℝ≥0, ∀ (S₀ S : Set (ℝ × (Fin d → ℝ))), Adm ρ S₀ S →
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, IsCutOnT S₀ c₀ Λ φ →
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → (lam₁ : ℝ) ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
      ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
        (N₀ : ℝ≥0∞) * ENNReal.ofReal c₀ *
            (opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
              gLoc p (parabolicCyl Ω T) lam (S.indicator 1) g gt gx) +
          (K : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt lam)⁻¹ *
            wLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ut ux uxx +
          (K : ℝ≥0∞) * lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux) :
    PieceBoundOnMρT p Ω a b c β γ Adm := by
  set Nb : ℝ≥0 := max N₀ 1 with hNb
  have hNb0 : 0 < Nb := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Nb, fun ε hε => ⟨r₀, hr₀, fun ρ hρ hρr Λ hΛ c₀ hc₀ => ?_⟩⟩
  rcases hc₀.eq_or_lt with h0 | hpos
  · subst h0
    refine ⟨0, fun S₀ S _ φ hφ T lam _ _ u ut ux uxx _ g gt gx _ _ => ?_⟩
    rw [wCut_eq_zero_of_isCutOn_zero hφ.1]
    exact zero_le
  obtain ⟨K, lam₁, hK⟩ := h ρ hρ hρr Λ hΛ c₀ hpos
  refine ⟨max lam₁ (max K (K / (Nb * c₀.toNNReal))), fun S₀ S hS φ hφ T lam hlam hCl u ut ux
    uxx hu g gt gx hg hB => ?_⟩
  set Cb : ℝ≥0 := max lam₁ (max K (K / (Nb * c₀.toNNReal)))
  have hl1 : (lam₁ : ℝ) ≤ lam :=
    (NNReal.coe_le_coe.2 (le_max_left lam₁ (max K (K / (Nb * c₀.toNNReal))))).trans hCl
  refine (hK S₀ S hS φ hφ T lam hlam hl1 u ut ux uxx hu g gt gx hg hB).trans ?_
  have hN : (N₀ : ℝ≥0∞) ≤ Nb := by exact_mod_cast le_max_left N₀ 1
  have hKC : K ≤ Cb := (le_max_left _ _).trans (le_max_right _ _)
  have hKC' : K / (Nb * c₀.toNNReal) ≤ Cb := (le_max_right _ _).trans (le_max_right _ _)
  have hmid := coe_mul_ofReal_le_of_div_le hNb0 hpos hε.le (inv_nonneg.2 (Real.sqrt_nonneg lam))
    hKC'
  refine add_le_add (add_le_add ?_ ?_) ?_
  · gcongr
  · exact mul_le_mul_left hmid _
  · gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
