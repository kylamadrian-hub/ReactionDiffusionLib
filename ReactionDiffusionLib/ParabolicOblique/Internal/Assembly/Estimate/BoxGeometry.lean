/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvEst
public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Prod
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.EstimateWiring
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PushForwardCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.PieceAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Transport
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.W01FlatT

/-!
# Margin boxes over a chart

The operator through the flattening chart and the straightening, the geometry of margin
boxes, unflattening the weighted norm, and the freezing point of a shallow box.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The operator through the flattening chart and the straightening
* Geometry of a margin box in flat and straightened coordinates
* Unflattening the weighted norm of a boundary piece
* The three kinds of margin boxes over a chart
* Measurability of the localised operator and the freezing point of a shallow box
* Shallow boxes below the boundary at scale `ρ`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The operator through the flattening chart and the straightening

Boundary piece of the bounded-domain assembly (the `hop` input of `flat_piece_corr_le_fam`).

* `isC11Family_const`: a global `C^{1,1}` antilipschitz chart `Ψ` is a time-independent
  `IsC11Family` (`Φt = 0`, `H = 0`).
* The flattening chart is not sign-preserving on the whole space (it maps `{y_k > 0}` into `Ω`
  only on the chart ball), so `eLpNorm_pull_operator_le` does not apply to it. The local
  version `eLpNorm_pull_operator_le_of_vanish` only needs, at each point `z` of the new
  cylinder, either `timeMap Φ z ∈ Q` and the chain-rule derivatives, or vanishing of the new
  function and its derivatives; it also gives the measurability of the new operator.
* `eLpNorm_flat_operator_le`: the flattened operator of the cut transported `φ u`
  (the output of `IsFlatTransport`) is bounded by `L_Ψ^{d/p} ‖L(φu)‖_{L_p(Q_T)}`.
* `eLpNorm_flat_straight_operator_le`: composed with a sign-preserving straightening family
  and `eLpNorm_opL_cut_le`: `‖L̃ v‖ ≤ L_Φ^{d/p} L_Ψ^{d/p} (c₀ ‖1_S L u‖ + Λ C₁ ‖1_S (u, Du)‖)`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **A global chart as a time-independent family.** -/
theorem isC11Family_const {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ) (hM : ∀ y, ‖DΨ y‖ ≤ M)
    (hanti : AntilipschitzWith L Ψ) :
    IsC11Family (fun _ => Ψ) (fun _ => DΨ) (fun _ _ => 0) K L M 0 where
  hasFDerivAt _ := hΨ
  lipschitz_deriv _ := hDΨ
  norm_deriv_le _ := hM
  continuous_deriv := hDΨ.continuous.comp continuous_snd
  antilipschitz _ := hanti
  lip_time _ _ _ := by simp
  hasDerivAt_time := Eventually.of_forall fun _ => hasDerivAt_const _ _
  measurable_time := measurable_const
  norm_time_le _ _ := by simp

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- **The pulled-back operator, local form.** At each point `z ∈ N` either `z ∈ E`,
`timeMap Φ z ∈ Q` and `(v, v_t, Dv, D²v)` are the chain-rule derivatives of `u ∘ Ψ`, or `z ∉ E` and
`v` vanishes with its derivatives. Then the new operator is measurable on `N` and
`‖L̃ v‖_{L_p(N)} ≤ L^{d/p} ‖L u‖_{L_p(Q)}`. No sign preservation of `Φ` is needed. -/
theorem eLpNorm_pull_operator_le_of_vanish (h : IsC11Family Φ DΦ Φt K L M H)
    {N Q E : Set (ℝ × (Fin d → ℝ))} (hN : MeasurableSet N) (hQ : MeasurableSet Q)
    (hE : MeasurableSet E)
    {p : ℝ≥0∞} (hp : p ≠ ∞)
    (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (B : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (C : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) {u ut v vt : ℝ × (Fin d → ℝ) → ℂ}
    {ux vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ z ∈ N, (z ∈ E ∧ timeMap Φ z ∈ Q ∧ v z = u (timeMap Φ z) ∧
        vt z = chainDTT ut ux Φ Φt z ∧ (∀ i, vx i z = chainDXT ux Φ DΦ i z) ∧
        ∀ i j, vxx i j z = chainDXXT ux uxx Φ DΦ i j z) ∨
      (z ∉ E ∧ v z = 0 ∧ vt z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0))
    (hm : AEStronglyMeasurable (fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
      ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y)
      (volume.restrict Q)) :
    AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (pullA A Φ DΦ z i j : ℂ) * vxx i j z +
        ∑ i, (pullB A B Φ Φt DΦ z i : ℂ) * vx i z + (C (timeMap Φ z) : ℂ) * v z -
        (lam : ℂ) * v z) (volume.restrict N) ∧
    eLpNorm (fun z => vt z + ∑ i, ∑ j, (pullA A Φ DΦ z i j : ℂ) * vxx i j z +
        ∑ i, (pullB A B Φ Φt DΦ z i : ℂ) * vx i z + (C (timeMap Φ z) : ℂ) * v z -
        (lam : ℂ) * v z) p (volume.restrict N) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        eLpNorm (fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
          ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y) p
          (volume.restrict Q) := by
  set F : ℝ × (Fin d → ℝ) → ℂ := fun y => ut y + ∑ i, ∑ j, (A i j y : ℂ) * uxx i j y +
    ∑ i, (B i y : ℂ) * ux i y + (C y : ℂ) * u y - (lam : ℂ) * u y with hF
  set G : ℝ × (Fin d → ℝ) → ℂ := fun z => F (timeMap Φ z) with hG
  set S := timeMap Φ ⁻¹' Q
  have key : ∀ z, genOp (fun i j z => (pullA A Φ DΦ z i j : ℂ))
      (fun i z => (pullB A B Φ Φt DΦ z i : ℂ)) (fun z => (C (timeMap Φ z) : ℂ) - lam)
      (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ)
      (chainDXXT ux uxx Φ DΦ) z =
      genOp (fun i j y => (A i j y : ℂ)) (fun i y => (B i y : ℂ)) (fun y => (C y : ℂ) - lam)
        u ut ux uxx (timeMap Φ z) :=
    chain_operator_comp (fun z k l => pullA_transA h A z k l)
      (fun z k => pullB_transBT h A B z k) (fun _ => rfl)
  have hpt : ∀ z ∈ N, (fun z => vt z + ∑ i, ∑ j, (pullA A Φ DΦ z i j : ℂ) * vxx i j z +
      ∑ i, (pullB A B Φ Φt DΦ z i : ℂ) * vx i z + (C (timeMap Φ z) : ℂ) * v z -
      (lam : ℂ) * v z) z = E.indicator G z := by
    intro z hz
    rcases hv z hz with ⟨hzE, -, h0, h1, h2, h3⟩ | ⟨hzE, h0, h1, h2, h3⟩
    · rw [indicator_of_mem hzE]
      have kz := key z
      simp only [genOp] at kz
      simp only [h0, h1, h2, h3, hG, hF]
      linear_combination kz
    · rw [indicator_of_notMem hzE]
      simp [h0, h1, h2, h3]
  have hsub : E ∩ N ⊆ S := by
    intro z ⟨hzE, hzN⟩
    rcases hv z hzN with ⟨-, hQz, -⟩ | ⟨hzE', -⟩
    · exact hQz
    · exact absurd hzE hzE'
  have hle : volume.restrict (E ∩ N) ≤ volume.restrict S := Measure.restrict_mono hsub le_rfl
  have hGm : AEStronglyMeasurable G (volume.restrict S) := by
    have hl := h.map_restrict_timeMap_le hQ
    have hf' : AEStronglyMeasurable F (Measure.map (timeMap Φ) (volume.restrict S)) :=
      hm.mono_ac (Measure.absolutelyContinuous_of_le_smul hl)
    exact hf'.comp_aemeasurable h.measurable_timeMap.aemeasurable
  have hae := ae_restrict_of_forall_mem (μ := volume) hN hpt
  refine ⟨?_, ?_⟩
  · refine AEStronglyMeasurable.congr ?_ (EventuallyEq.symm hae)
    rw [aestronglyMeasurable_indicator_iff hE, Measure.restrict_restrict hE]
    exact hGm.mono_measure hle
  · rw [eLpNorm_congr_ae hae, eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet,
      Measure.restrict_restrict hE]
    exact (eLpNorm_mono_measure _ hle).trans (h.eLpNorm_comp_le hQ hp hm)

/-- **The flattened operator of the cut transport.** For a global antilipschitz `C^{1,1}`
chart `Ψ` flattening `Ω` on `B_r(y₀)`, the transported `φ u` of `IsFlatTransport` (cut off
outside the chart ball) satisfies `‖L̃ (φu)~‖_{L_p(N_T)} ≤ L_Ψ^{d/p} ‖L(φu)‖_{L_p(Q_T)}`, where
`L̃` has the coefficients `pullA`, `pullB` of the time-independent family `Ψ` and `c ∘ Ψ`. -/
theorem eLpNorm_flat_operator_le {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) {k : Fin d} {y₀ : Fin d → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k) (T : WithBot ℝ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (φ : ℝ × (Fin d → ℝ) → ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) (volume.restrict (parabolicCyl Ω T))) :
    AEStronglyMeasurable (fun z =>
      cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ) z +
        ∑ i, ∑ j, (pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) z i j : ℂ) *
          cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
            (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
              u z * dXX φ i j z)) Ψ DΨ i j) z +
        ∑ i, (pullB (fun i j w => a w i j) b (fun _ => Ψ) (fun _ _ => 0) (fun _ => DΨ) z i :
          ℂ) * cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i) z +
        (c (timeMap (fun _ => Ψ) z) : ℂ) *
          cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) z -
        (lam : ℂ) * cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) z)
      (volume.restrict (neumannCyl k T)) ∧
    eLpNorm (fun z =>
      cut k y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ) z +
        ∑ i, ∑ j, (pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) z i j : ℂ) *
          cut k y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
            (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
              u z * dXX φ i j z)) Ψ DΨ i j) z +
        ∑ i, (pullB (fun i j w => a w i j) b (fun _ => Ψ) (fun _ _ => 0) (fun _ => DΨ) z i :
          ℂ) * cut k y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i) z +
        (c (timeMap (fun _ => Ψ) z) : ℂ) *
          cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) z -
        (lam : ℂ) * cut k y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) z) p
      (volume.restrict (neumannCyl k T)) ≤
      ((LΨ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        eLpNorm (fun z => (ut z * φ z + u z * dT φ z) +
          ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
            (ux j z * dX φ i z + u z * dXX φ i j z)) +
          ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
          (lam : ℂ) * (u z * φ z)) p (volume.restrict (parabolicCyl Ω T)) := by
  have h := isC11Family_const hΨ hDΨ hM hanti
  have hE : MeasurableSet {z : ℝ × (Fin d → ℝ) | z.2 ∈ ball y₀ r} :=
    isOpen_ball.measurableSet.preimage measurable_snd
  refine eLpNorm_pull_operator_le_of_vanish h (measurableSet_neumannCyl k T)
    (isOpen_parabolicCyl_of hΩ T).measurableSet hE hp (fun i j w => a w i j) b c lam
    (u := fun z => u z * φ z) (ut := fun z => ut z * φ z + u z * dT φ z)
    (ux := fun i z => ux i z * φ z + u z * dX φ i z)
    (uxx := fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
      u z * dXX φ i j z)) (fun z hz => ?_) hm
  by_cases hzb : z.2 ∈ ball y₀ r
  · have hk : 0 ≤ z.2 k := hz.2.le
    refine Or.inl ⟨hzb, (flat_parabolicCyl_neumannCyl hflat T z.1 z.2 hzb).2 hz,
      cut_of_mem hzb hk, ?_, fun i => cut_of_mem hzb hk, fun i j => cut_of_mem hzb hk⟩
    rw [cut_of_mem hzb hk]
    simp [chainDT, chainDTT, timeMap, spaceMap]
  · exact Or.inr ⟨hzb, cut_of_not_mem hzb, cut_of_not_mem hzb, fun i => cut_of_not_mem hzb,
      fun i j => cut_of_not_mem hzb⟩

/-- **The `hop` bound: flattening, straightening and the cut-off commutator.** With `Ψ` as in
`eLpNorm_flat_operator_le`, a sign-preserving `C^{1,1}` family `Φ` (the straightening) and a
cut-off `φ` (`IsCutOn S c₀ Λ`), the operator of `v = (φu)~ ∘ Φ` with the twice pulled-back
coefficients satisfies
`‖L̃ v‖_{L_p(N_T)} ≤ L_Φ^{d/p} L_Ψ^{d/p} (c₀ ‖1_S L u‖ + Λ (1 + 3d²κ⁻¹ + dK) ‖1_S (u, Du)‖)`. -/
theorem eLpNorm_flat_straight_operator_le {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) {k : Fin d} {y₀ : Fin d → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (h₂ : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) (T : WithBot ℝ)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ} (lam : ℝ)
    {κ Kb Λ c₀ : ℝ} (hκ : 0 < κ) (hKb : 0 ≤ Kb) (hΛ : 0 ≤ Λ) (hc₀ : 0 ≤ c₀)
    {S : Set (ℝ × (Fin d → ℝ))} {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S c₀ Λ φ)
    (haQ : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i j, |a z i j| ≤ κ⁻¹)
    (hbQ : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω T)), ∀ i, |b i z| ≤ Kb)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) (volume.restrict (parabolicCyl Ω T))) :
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
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal * (((LΨ : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (ENNReal.ofReal c₀ * opLoc p (parabolicCyl Ω T) lam a b c (S.indicator 1) u ut ux uxx +
          ENNReal.ofReal (Λ * (1 + 3 * (d : ℝ) ^ 2 * κ⁻¹ + d * Kb)) *
            lowLoc p (parabolicCyl Ω T) lam (S.indicator 1) u ux)) := by
  obtain ⟨hmF, hF⟩ := eLpNorm_flat_operator_le hΩ hΨ hDΨ hM hanti hflat T hp a b c lam φ hm
  refine (eLpNorm_pull_operator_le h₂ hΦk T hp _ _ (fun w => c (timeMap (fun _ => Ψ) w)) lam
    hmF).trans ?_
  gcongr
  exact hF.trans (by
    gcongr
    exact eLpNorm_opL_cut_le hp1 hκ hKb hΛ hc₀ hφ haQ hbQ lam hm)

/-- **Ellipticity of the twice-frozen matrix.** For an elliptic constant `A` and two `C^{1,1}`
families, `R₂(z₂)ᵀ R₁(z₁)ᵀ A R₁(z₁) R₂(z₂)` with `R = invJacT` is elliptic with constant
`κ / (1 + d² M₀²)²`, `M₀ ≥ M₁, L₁, M₂, L₂`. This is the `A₀` of `exists_osc_radius`. -/
theorem isCh4Coeff_congrR_invJacT (hd : 0 < d) {Φ₁ Φ₁t Φ₂ Φ₂t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ₁ DΦ₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ K₂ L₂ : ℝ≥0}
    {M₁ H₁ M₂ H₂ : ℝ} (h₁ : IsC11Family Φ₁ DΦ₁ Φ₁t K₁ L₁ M₁ H₁)
    (h₂ : IsC11Family Φ₂ DΦ₂ Φ₂t K₂ L₂ M₂ H₂) {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ fun _ => A) {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hM₁ : M₁ ≤ M₀) (hL₁ : (L₁ : ℝ) ≤ M₀) (hM₂ : M₂ ≤ M₀) (hL₂ : (L₂ : ℝ) ≤ M₀)
    (z₁ z₂ : ℝ × (Fin d → ℝ)) :
    IsCh4Coeff (κ / (1 + (d : ℝ) * d * M₀ ^ 2) ^ 2) fun _ =>
      Matrix.of (congrR (congrR (fun i j => A i j) (fun m i => invJacT DΦ₁ m i z₁))
        (fun m i => invJacT DΦ₂ m i z₂)) :=
  isCh4Coeff_congrR_congrR hd hκ hA hM₀ (fun m i => (abs_invJacT_le h₁ m i z₁).trans hL₁)
    (fun i k => (abs_dPhiT_le h₁ i k z₁).trans hM₁) (sum_dPhiT_mul_invJacT h₁ z₁)
    (fun m i => (abs_invJacT_le h₂ m i z₂).trans hL₂)
    (fun i k => (abs_dPhiT_le h₂ i k z₂).trans hM₂) (sum_dPhiT_mul_invJacT h₂ z₂)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Geometry of a margin box in flat and straightened coordinates

Boundary piece of the bounded-domain assembly. A margin box `S₀ ⊆ closedBox t₀ x₀ ρ` over a
chart neighbourhood `W` (`IsMarginBoxOverρ`) is mapped by the flattening chart `Φ` (curved →
flat, `M_Φ`-Lipschitz) near the flat point `y₁ = Φ(x₀)`, and then by the inverse of a
straightening family anchored at the boundary point `A = (0, y₁′)` below `y₁`.

* `dist_flat_le_of_mem`: `|Φ(x) − Φ(x₀)| ≤ M_Φ |x − x₀|` for `x, x₀` over `W` (chart identity).
* `dist_straight_le_of_box`: for `z` with `(z_t, Ψ(Φ̃(z)))` in the box,
  `|z_t − t₀| ≤ ρ` and `|z_x − A| ≤ L_Φ̃ (M_Φ ρ + |y₁^0|)` (antilipschitz family fixing `A`).
* `mem_ball_and_cyl_of_box`: hence, when `L_Φ̃ (M_Φ ρ + |y₁^0|) ≤ min(1/8, r)` and `ρ ≤ τ`,
  `ρ ≤ 1/8`, the point lies in the sup ball `B_{1/4}(t₀, A)` (`chartGauge_hinv`) and in the
  straightening cylinder `|t − t₀| ≤ τ`, `|(0, z_x′) − A| ≤ r` (`hfix_of_cyl`).
* `isInteriorBox_of_deep`: a box whose flat centre has depth `y₁^0 > M_Φ ρ` is an interior
  box (`IsInteriorBox Ω ρ (closedBox t₀ x₀ ρ)`); such boxes are handled by the interior pieces.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

section General

variable {d : ℕ}

/-- **Flat image of points over `W`.** -/
theorem dist_flat_le_of_mem {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {MΦ : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {W : Set (EuclideanSpace ℝ (Fin d))} {y₀ : Fin d → ℝ} {r : ℝ}
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) {y : Fin d → ℝ}
    (hy : WithLp.toLp 2 (Ψ y) ∈ W) (x₀ : Fin d → ℝ) :
    dist y (Φ x₀) ≤ MΦ * dist (Ψ y) x₀ := by
  have hy4 := hW y hy
  have hr : 0 < r := by have := (dist_nonneg).trans_lt (mem_ball.1 hy4); linarith
  have hyr : y ∈ ball y₀ r := ball_subset_ball (by linarith) hy4
  calc dist y (Φ x₀) = ‖Φ (Ψ y) - Φ x₀‖ := by rw [hΦΨ y hyr, dist_eq_norm]
    _ ≤ MΦ * ‖Ψ y - x₀‖ := Flatten.norm_sub_le_of_fderiv_le hΦ hMΦ _ _
    _ = MΦ * dist (Ψ y) x₀ := by rw [dist_eq_norm]

/-- **Deep boxes are interior boxes.** If the doubled box lies over `W` and the flat image
`Φ(x₀)` of its centre has depth `> M_Φ ρ`, then `closedBox t₀ x₀ ρ` is an interior box. -/
theorem isInteriorBox_of_deep (hd : 0 < d) {Ω W : Set (EuclideanSpace ℝ (Fin d))}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {y₀ : Fin d → ℝ} {r : ℝ}
    (hΩ : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {t₀ ρ : ℝ}
    {x₀ : Fin d → ℝ} (hS : ∀ x, dist x x₀ ≤ ρ → WithLp.toLp 2 x ∈ W)
    (hdeep : MΦ * ρ < Φ x₀ ⟨0, hd⟩) :
    IsInteriorBox Ω ρ (closedBox t₀ x₀ ρ) := by
  have hM0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hK : WithLp.toLp 2 '' closedBall x₀ ρ ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    have hxW := hS x (mem_closedBall.1 hx)
    set y := Φ x
    have hxy : Ψ y = x := hΨΦ (WithLp.toLp 2 x) hxW
    have hy4 : y ∈ ball y₀ (r / 4) := hW y (by rw [hxy]; exact hxW)
    have hr : 0 < r := by have := (dist_nonneg).trans_lt (mem_ball.1 hy4); linarith
    have hyr : y ∈ ball y₀ r := ball_subset_ball (by linarith) hy4
    have h1 : |y ⟨0, hd⟩ - Φ x₀ ⟨0, hd⟩| ≤ MΦ * ρ := by
      have := norm_le_pi_norm (Φ x - Φ x₀) ⟨0, hd⟩
      rw [Real.norm_eq_abs] at this
      refine this.trans ((Flatten.norm_sub_le_of_fderiv_le hΦ hMΦ x x₀).trans ?_)
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) hM0
    have hpos : 0 < y ⟨0, hd⟩ := by
      have := (abs_le.1 h1).1
      linarith
    have := (hΩ y hyr).2 hpos
    rwa [hxy] at this
  refine ⟨⟨t₀, x₀, (isClosed_closedBox t₀ x₀ ρ).measurableSet, fun z hz => ⟨hz.1, hz.2, ?_⟩⟩,
    WithLp.toLp 2 '' closedBall x₀ ρ,
    (isCompact_closedBall x₀ ρ).image (PiLp.continuous_toLp 2 _), hK,
    fun z hz => ⟨z.2, mem_closedBall.2 hz.2, rfl⟩⟩
  exact hK ⟨z.2, mem_closedBall.2 hz.2, rfl⟩

end General

section Straight

variable {n : ℕ}

/-- The boundary point below `y`: `finBdry (y′) = (0, y′)`. -/
theorem finBdry_tail_eq_update (y : Fin (n + 1) → ℝ) :
    finBdry (WithLp.toLp 2 (Fin.tail y)) = Function.update y 0 0 := by
  apply (finToProd n).injective
  rw [finToProd_finBdry]
  refine Prod.ext ?_ ?_
  · rw [finToProd_fst, Function.update_self]
  · ext j
    simp [finToProd, Fin.tail]

/-- Setting the normal coordinate to `0` does not increase the distance to a boundary
point. -/
theorem dist_update_zero_le (x y : Fin (n + 1) → ℝ) (hy : y 0 = 0) :
    dist (Function.update x 0 0) y ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self, hy, dist_self]
    exact dist_nonneg
  · rw [Function.update_of_ne hi]
    exact dist_le_pi_dist x y i

/-- The distance from `y` to the boundary point below it is `|y^0|`. -/
theorem dist_update_zero_self (y : Fin (n + 1) → ℝ) :
    dist y (Function.update y 0 0) ≤ |y 0| := by
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun i => ?_
  by_cases hi : i = 0
  · subst hi
    rw [Function.update_self, Real.dist_eq, sub_zero]
  · rw [Function.update_of_ne hi, dist_self]
    exact abs_nonneg _

variable {Φ' Φ't : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {DΦ' : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {K L : ℝ≥0}
  {M H : ℝ}

/-- **Straightened support of a box.** Let `Φ′` be an antilipschitz family fixing the boundary
point `A = (0, y₁′)` below `y₁ = Φ(x₀)` for `|t − t₀| ≤ τ`, and `ρ ≤ τ`. If
`(z_t, Ψ(Φ′(z)))` lies in `closedBox t₀ x₀ ρ` over `W`, then `|z_t − t₀| ≤ ρ` and
`|z_x − A| ≤ L (M_Φ ρ + |y₁^0|)`. -/
theorem dist_straight_le_of_box {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΦ : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {y₀ : Fin (n + 1) → ℝ} {r : ℝ}
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (h : IsC11Family Φ' DΦ' Φ't K L M H) {x₀ : Fin (n + 1) → ℝ} {t₀ τ ρ : ℝ} (hρτ : ρ ≤ τ)
    (hfix : ∀ t, |t - t₀| ≤ τ → Φ' t (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) =
      finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))))
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : (z.1, Ψ (Φ' z.1 z.2)) ∈ closedBox t₀ x₀ ρ)
    (hzW : WithLp.toLp 2 (Ψ (Φ' z.1 z.2)) ∈ W) :
    |z.1 - t₀| ≤ ρ ∧ dist z.2 (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) ≤
      L * (MΦ * ρ + |Φ x₀ 0|) := by
  have hM0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  refine ⟨hz.1, ?_⟩
  set A := finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))
  have hA : A = Function.update (Φ x₀) 0 0 := finBdry_tail_eq_update _
  have h1 : dist (Φ' z.1 z.2) (Φ x₀) ≤ MΦ * ρ :=
    (dist_flat_le_of_mem hΦ hMΦ hΦΨ hW hzW x₀).trans (mul_le_mul_of_nonneg_left hz.2 hM0)
  have h2 : dist (Φ x₀) A ≤ |Φ x₀ 0| := by rw [hA]; exact dist_update_zero_self _
  have h3 : dist (Φ' z.1 z.2) A ≤ MΦ * ρ + |Φ x₀ 0| :=
    (dist_triangle _ _ _).trans (add_le_add h1 h2)
  have h4 := (h.antilipschitz z.1).le_mul_dist z.2 A
  rw [hfix z.1 (hz.1.trans hρτ)] at h4
  exact h4.trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)

/-- **The support conditions of the gauge and of the straightening cylinder.** Under the
hypotheses of `dist_straight_le_of_box` and `L (M_Φ ρ + |y₁^0|) ≤ min(1/8, r_s)`, `ρ ≤ 1/8`:
`z ∈ B_{1/4}(t₀, A)` (sup ball), `|z_t − t₀| ≤ τ` and `|(0, z_x′) − A| ≤ r_s`. -/
theorem mem_ball_and_cyl_of_box {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΦ : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} {y₀ : Fin (n + 1) → ℝ} {r : ℝ}
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hW : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (h : IsC11Family Φ' DΦ' Φ't K L M H) {x₀ : Fin (n + 1) → ℝ} {t₀ τ ρ rs : ℝ}
    (hρτ : ρ ≤ τ) (hρ8 : ρ ≤ 1 / 8) (h8 : (L : ℝ) * (MΦ * ρ + |Φ x₀ 0|) ≤ 1 / 8)
    (hrs : (L : ℝ) * (MΦ * ρ + |Φ x₀ 0|) ≤ rs)
    (hfix : ∀ t, |t - t₀| ≤ τ → Φ' t (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) =
      finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))))
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : (z.1, Ψ (Φ' z.1 z.2)) ∈ closedBox t₀ x₀ ρ)
    (hzW : WithLp.toLp 2 (Ψ (Φ' z.1 z.2)) ∈ W) :
    z ∈ ball (t₀, finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) (1 / 4) ∧ |z.1 - t₀| ≤ τ ∧
      dist (Function.update z.2 0 0) (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) ≤ rs := by
  obtain ⟨ht, hx⟩ := dist_straight_le_of_box hΦ hMΦ hΦΨ hW h hρτ hfix hz hzW
  refine ⟨?_, ht.trans hρτ, (dist_update_zero_le _ _ (finBdry_zero _)).trans (hx.trans hrs)⟩
  rw [mem_ball, Prod.dist_eq, Real.dist_eq]
  exact max_lt (by linarith) (by linarith)

/-- The straightening anchored at `(t₀, y₁′)` fixes the anchor `finBdry y₁′` for
`|t − t₀| ≤ τ` (the `hfix` of `dist_straight_le_of_box`). -/
theorem straightenGlob_fix_anchor {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {rs τ t₀ : ℝ} (hrs : 0 < rs)
    (y₁ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : |t - t₀| ≤ τ) :
    straightenGlob ψ V1 V' rs τ t₀ y₁ t (finBdry y₁) = finBdry y₁ :=
  straightenGlob_bdry_fix hrs y₁ ht (by rw [dist_self]; exact hrs.le) (finBdry_zero y₁)

end Straight

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Unflattening the weighted norm of a boundary piece

Boundary piece of the bounded-domain assembly. Let `Ψ` flatten `Ω` on `B_r(y₀)`, with inverse
`Φ` (`Ψ ∘ Φ = id` over the chart neighbourhood `W`, `Φ` a global `C^{1,1}` bi-Lipschitz map),
let `φ` be a cut-off supported over `W` and `v = (u φ) ∘ Ψ` (cut to `ℝ × B_r(y₀)`) the flat
function with any Sobolev derivatives in `W^{1,2}_p(Q_T)` of the half space. Then the weighted
norm of `φ u` with the Leibniz derivatives on the cylinder `(T, ∞) × Ω` is bounded by a constant
of `Φ` times the weighted norm of `v`:

`‖φ u‖_{W,λ}(Ω_T) ≤ C(Φ) ‖v‖_{W,λ}(Q_T)`.

On the open set `Ω_T ∩ (ℝ × W)` the function `φ u` equals `v ∘ Φ`, so its Sobolev derivatives
agree almost everywhere with the chain-rule derivatives of `v ∘ Φ` (uniqueness of Sobolev
derivatives); outside `ℝ × W` all four Leibniz terms vanish. The chain rule bound of the
weighted norm (`wNormLam_chainT_le`) finishes the comparison; no sign preservation of `Φ` is
needed.

* `eLpNorm_restrict_eq_of_vanish_sdiff`, `wNormH_restrict_eq_of_vanish`: restriction to the
  set where the functions live.
* `wNormLam_congr_ae_all`, `wNormLam_mono_set`.
* `wCut_le_wNormLam_flat`: the comparison, with the Leibniz membership as a hypothesis;
  `wCut_le_wNormLam_flat_of_cut`: the same for a cut-off on a box over `W`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §2.2 (uniqueness of Sobolev derivatives), §§8.3–8.5 (flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The `L_p` norm on `Q` equals the one on `O ⊆ Q` if the function vanishes on `Q \ O`. -/
theorem eLpNorm_restrict_eq_of_vanish_sdiff {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    {Q O : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) (hO : MeasurableSet O) (hOQ : O ⊆ Q)
    {f : ℝ × (Fin d → ℝ) → E} (hf : ∀ z ∈ Q, z ∉ O → f z = 0) :
    eLpNorm f p (volume.restrict Q) = eLpNorm f p (volume.restrict O) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hO.nullMeasurableSet]
  congr 1
  funext z
  by_cases hzO : z ∈ O
  · rw [indicator_of_mem hzO, indicator_of_mem (hOQ hzO)]
  · rw [indicator_of_notMem hzO]
    by_cases hzQ : z ∈ Q
    · rw [indicator_of_mem hzQ, hf z hzQ hzO]
    · rw [indicator_of_notMem hzQ]

/-- `wNormH` on `Q` equals the one on `O ⊆ Q` if all four functions vanish on `Q \ O`. -/
theorem wNormH_restrict_eq_of_vanish {p : ℝ≥0∞} {Q O : Set (ℝ × (Fin d → ℝ))}
    (hQ : MeasurableSet Q) (hO : MeasurableSet O) (hOQ : O ⊆ Q) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ z ∈ Q, z ∉ O → u z = 0 ∧ ut z = 0 ∧ (∀ i, ux i z = 0) ∧ ∀ i j, uxx i j z = 0) :
    wNormH p Q lam u ut ux uxx = wNormH p O lam u ut ux uxx := by
  unfold wNormH
  rw [eLpNorm_restrict_eq_of_vanish_sdiff hQ hO hOQ fun z hz hzO => (h z hz hzO).2.1,
    eLpNorm_restrict_eq_of_vanish_sdiff hQ hO hOQ fun z hz hzO => by
      simp [hessNorm, (h z hz hzO).2.2.2],
    eLpNorm_restrict_eq_of_vanish_sdiff hQ hO hOQ fun z hz hzO => by
      simp [gradNorm, (h z hz hzO).2.2.1],
    eLpNorm_restrict_eq_of_vanish_sdiff hQ hO hOQ fun z hz hzO => (h z hz hzO).1]

/-- `wNormLam` only depends on the a.e. classes of all four functions. -/
theorem wNormLam_congr_ae_all {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {u u' ut ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (h0 : u =ᵐ[volume.restrict Ω] u')
    (h : ut =ᵐ[volume.restrict Ω] ut' ∧ (∀ i, ux i =ᵐ[volume.restrict Ω] ux' i) ∧
      ∀ i j, uxx i j =ᵐ[volume.restrict Ω] uxx' i j) :
    wNormLam p Ω lam u ut ux uxx = wNormLam p Ω lam u' ut' ux' uxx' := by
  rw [wNormLam_congr_ae h]
  simp only [wNormLam, eLpNorm_congr_ae h0]

/-- `wNormLam` is monotone in the set. -/
theorem wNormLam_mono_set {p : ℝ≥0∞} {Ω Ω' : Set (ℝ × (Fin d → ℝ))} (hs : Ω' ⊆ Ω) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wNormLam p Ω' lam u ut ux uxx ≤ wNormLam p Ω lam u ut ux uxx := by
  have hle : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hs le_rfl
  unfold wNormLam
  gcongr

/-- **Unflattening the weighted norm of a piece.** With the flattening data of a chart pair
(`Ψ` flattens `Ω` on `B_r(y₀)` in direction `k`, `Φ` is a global `C^{1,1}` bi-Lipschitz map with
`Ψ ∘ Φ = id` over `W`, and `Φ(W) ⊆ B_{r/4}(y₀)` through `hWsub`), for a cut-off `φ` vanishing
with its derivatives outside `ℝ × W` and any Sobolev derivatives of the flat function
`v = cut((u φ) ∘ Ψ)` in `W^{1,2}_p(Q_T)`:
`‖φ u‖_{W,λ}(Ω_T) ≤ C(Φ) ‖v‖_{W,λ}(Q_T)`, `C(Φ) = wConst d p K_Φ L_Φ M_Φ 0`. -/
theorem wCut_le_wNormLam_flat {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hWo : IsOpen W) {k : Fin d}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΦ LΦ : ℝ≥0} {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ)
    (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφu : IsW12pSobolev p (parabolicCyl Ω T) (fun z => u z * φ z)
      (fun z => ut z * φ z + u z * dT φ z) (fun i z => ux i z * φ z + u z * dX φ i z)
      (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
        u z * dXX φ i j z)))
    (hφW : ∀ z, WithLp.toLp 2 z.2 ∉ W →
      φ z = 0 ∧ dT φ z = 0 ∧ (∀ i, dX φ i z = 0) ∧ ∀ i j, dXX φ i j z = 0)
    {vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k T)
      (Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) vt vx vxx)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
      wConst d p KΦ LΦ MΦ 0 * wNormLam p (neumannCyl k T) lam
        (Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) vt vx vxx := by
  set Q := parabolicCyl Ω T with hQdef
  set v := Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * (φ (spaceMap Ψ z) : ℂ) with hvdef
  set O : Set (ℝ × (Fin d → ℝ)) := Q ∩ {z | WithLp.toLp 2 z.2 ∈ W} with hOdef
  have hQo : IsOpen Q := Flatten.isOpen_parabolicCyl_of hΩ T
  have hOo : IsOpen O :=
    hQo.inter (hWo.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd))
  have hOQ : O ⊆ Q := inter_subset_left
  have hfam := isC11Family_const hΦ hDΦ hMΦ hantiΦ
  have hw := ChangeOfVariables.IsW12pSobolev.comp_timeMap hp1 hp (measurableSet_neumannCyl k T)
    hv (hasSmoothW12pApprox_neumannCyl_all hp1 hp T hv) hfam
  -- the flat image of a point of `O`
  have hpt : ∀ z ∈ O, Ψ (Φ z.2) = z.2 ∧ Φ z.2 ∈ ball y₀ r ∧ 0 < Φ z.2 k := by
    intro z hz
    have hzW : WithLp.toLp 2 z.2 ∈ W := hz.2
    have e : Ψ (Φ z.2) = z.2 := by simpa using hΨΦ _ hzW
    have hb : Φ z.2 ∈ ball y₀ (r / 4) := hWsub _ (by rw [e]; exact hzW)
    have hr : 0 ≤ r := by
      have := (dist_nonneg).trans_lt (mem_ball.1 hb)
      linarith
    have hb' : Φ z.2 ∈ ball y₀ r := ball_subset_ball (by linarith) hb
    refine ⟨e, hb', (hflat _ hb').1 ?_⟩
    rw [e]
    exact hz.1.2
  have hON : O ⊆ timeMap (fun _ => Φ) ⁻¹' neumannCyl k T := by
    intro z hz
    exact ⟨hz.1.1, (hpt z hz).2.2⟩
  have heq : ∀ z ∈ O, v (timeMap (fun _ => Φ) z) = u z * φ z := by
    intro z hz
    obtain ⟨e, hb, hk⟩ := hpt z hz
    simp only [hvdef, timeMap]
    rw [Flatten.cut_of_mem hb hk.le]
    simp [spaceMap, e]
  have hw' := isW12pSobolev_mono hw hON
  have hw'' := Krylov.IsW12pSobolev.congr_ae hw'
    ((ae_restrict_mem hOo.measurableSet).mono fun z hz => heq z hz) EventuallyEq.rfl
    (fun _ => EventuallyEq.rfl) (fun _ _ => EventuallyEq.rfl)
  have hL := isW12pSobolev_mono hφu hOQ
  have hae := IsW12pSobolev.ae_eq hp1 hOo hL hw''
  have hvan : ∀ z ∈ Q, z ∉ O → (u z * φ z = 0 ∧ ut z * φ z + u z * dT φ z = 0 ∧
      (∀ i, ux i z * φ z + u z * dX φ i z = 0) ∧ ∀ i j, uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z) = 0) := by
    intro z hz hzO
    have hzW : WithLp.toLp 2 z.2 ∉ W := fun h => hzO ⟨hz, h⟩
    obtain ⟨h0, h1, h2, h3⟩ := hφW z hzW
    simp [h0, h1, h2, h3]
  have hQm : MeasurableSet Q := hQo.measurableSet
  calc wCut p Q lam φ u ut ux uxx
      = wNormH p O lam (fun z => u z * φ z) (fun z => ut z * φ z + u z * dT φ z)
          (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) :=
        wNormH_restrict_eq_of_vanish hQm hOo.measurableSet hOQ lam hvan
    _ ≤ wNormLam p O lam (fun z => u z * φ z) (fun z => ut z * φ z + u z * dT φ z)
          (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) :=
        wNormH_le_wNormLam hp1 _ _ (fun i => (hL.2.2.1 i).aestronglyMeasurable)
          fun i j => (hL.2.2.2.1 i j).aestronglyMeasurable
    _ = wNormLam p O lam (fun z => v (timeMap (fun _ => Φ) z))
          (chainDTT vt vx (fun _ => Φ) fun _ _ => 0) (chainDXT vx (fun _ => Φ) fun _ => DΦ)
          (chainDXXT vx vxx (fun _ => Φ) fun _ => DΦ) :=
        wNormLam_congr_ae_all
          (((ae_restrict_mem hOo.measurableSet).mono fun z hz => (heq z hz).symm)) hae
    _ ≤ wNormLam p (timeMap (fun _ => Φ) ⁻¹' neumannCyl k T) lam
          (fun z => v (timeMap (fun _ => Φ) z))
          (chainDTT vt vx (fun _ => Φ) fun _ _ => 0) (chainDXT vx (fun _ => Φ) fun _ => DΦ)
          (chainDXXT vx vxx (fun _ => Φ) fun _ => DΦ) := wNormLam_mono_set hON _ _ _ _ _
    _ ≤ wConst d p KΦ LΦ MΦ 0 * wNormLam p (neumannCyl k T) lam v vt vx vxx :=
        wNormLam_chainT_le hp1 hp (measurableSet_neumannCyl k T) hv hfam hlam

/-- **Unflattening for a cut-off on a box over `W`** (`IsCutOn S₀ c₀ Λ φ`, `S₀` in a box of
radius `ρ` around `(t₀, x₀)` and over `W`): the Leibniz membership and the vanishing outside
`ℝ × W` of `wCut_le_wNormLam_flat` hold. -/
theorem wCut_le_wNormLam_flat_of_cut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) (hWo : IsOpen W) {k : Fin d}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {KΦ LΦ : ℝ≥0} {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ)
    (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ) (hantiΦ : AntilipschitzWith LΦ Φ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx) {S₀ : Set (ℝ × (Fin d → ℝ))}
    {c₀ Λ ρ t₀ : ℝ} {x₀ : Fin d → ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S₀ c₀ Λ φ)
    (hSb : ∀ z ∈ S₀, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ)
    (hSW : ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∈ W)
    {vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k T)
      (Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) vt vx vxx)
    {lam : ℝ} (hlam : 1 ≤ lam) :
    wCut p (parabolicCyl Ω T) lam φ u ut ux uxx ≤
      wConst d p KΦ LΦ MΦ 0 * wNormLam p (neumannCyl k T) lam
        (Flatten.cut k y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) vt vx vxx := by
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_of_isCutOn hφ hSb
  have hφu := Ch04d.isW12pSobolev_mul_loc hp1 le_rfl hp hu hφ.1 l0 l1 l2 l3
  refine wCut_le_wNormLam_flat hp1 hp hΩ hWo hΦ hDΦ hMΦ hantiΦ hflat hWsub hΨΦ hφu
    (fun z hz => ?_) hv hlam
  have hzS : z ∉ S₀ := fun h => hz (hSW z h)
  obtain ⟨h0, h1, h2, h3⟩ := hφ.2 z
  exact ⟨eq_zero_of_abs_le_indicator h0 hzS, eq_zero_of_abs_le_indicator h1 hzS,
    fun i => eq_zero_of_abs_le_indicator (h2 i) hzS,
    fun i j => eq_zero_of_abs_le_indicator (h3 i j) hzS⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The three kinds of margin boxes over a chart

Boundary piece of the bounded-domain assembly. A margin box over a chart neighbourhood `W`
(`IsMarginBoxOverρ W ρ S₀ S`, centre `(t₀, x₀)`) is classified by the depth `(Φ x₀)_0` of the
flat image of its centre (`Φ` the flattening map, `M_Φ`-Lipschitz), for a threshold `δ₁ > 0`
and radii `ρ` with `M_Φ ρ < δ₁`:

* shallow, `|(Φ x₀)_0| ≤ δ₁` (`IsShallowBoxOver`): the genuine boundary pieces;
* deep, `(Φ x₀)_0 > δ₁`: the box `closedBox t₀ x₀ ρ ⊇ S₀` is an interior box
  (`isInteriorBox_of_deep`), handled by the interior piece estimate;
* outside, `(Φ x₀)_0 < -δ₁`: `S₀` lies outside `Ω`, the cut-off vanishes on `Ω_T` and the
  piece is trivial.

`boundaryPieceBoundMρT_of_shallow` reduces `BoundaryPieceBoundMρT` to the shallow boxes, and
`exists_estimate_of_shallow_pieces` is the resulting form of the global estimate (ii), with the
shallow-box estimates for all chart data (`ShallowPieceBounds`) as the remaining input.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Shallow margin boxes**: margin boxes of radius `ρ` over `W` whose centre `x₀` has flat
depth `|(Φ x₀)_k| ≤ δ₁`. -/
def IsShallowBoxOver (W : Set (EuclideanSpace ℝ (Fin d))) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (k : Fin d) (δ₁ ρ : ℝ) (S₀ S : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ (t₀ : ℝ) (x₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ x₀ ρ ∧ S = closedBox t₀ x₀ (2 * ρ) ∧
    (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) ∧ |Φ x₀ k| ≤ δ₁

/-- The body of `Flatten.IsFlatChartPair` for given chart data. -/
def IsFlatChartData (p : ℝ≥0∞) (hd : 0 < d) (Ω W : Set (EuclideanSpace ℝ (Fin d)))
    (Ψ : (Fin d → ℝ) → Fin d → ℝ) (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (KΨ LΨ : ℝ≥0) (MΨ : ℝ) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (KΦ LΦ : ℝ≥0) (MΦ : ℝ)
    (y₀ : Fin d → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ y, HasFDerivAt Ψ (DΨ y) y) ∧ LipschitzWith KΨ DΨ ∧ (∀ y, ‖DΨ y‖ ≤ MΨ) ∧
    AntilipschitzWith LΨ Ψ ∧ (∀ x, HasFDerivAt Φ (DΦ x) x) ∧ LipschitzWith KΦ DΦ ∧
    (∀ x, ‖DΦ x‖ ≤ MΦ) ∧ AntilipschitzWith LΦ Φ ∧
    (∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩) ∧
    (∀ y ∈ ball y₀ r, Φ (Ψ y) = y) ∧ IsOpen W ∧
    (∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4)) ∧
    (∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) ∧
    Flatten.IsFlatTransport p (parabolicCyl Ω ⊥) (halfCyl ⟨0, hd⟩) ⟨0, hd⟩ y₀ r Ψ DΨ W ∧
    ∀ T : ℝ, Flatten.IsFlatTransport p (parabolicCyl Ω (T : WithBot ℝ))
      (neumannCyl ⟨0, hd⟩ (T : WithBot ℝ)) ⟨0, hd⟩ y₀ r Ψ DΨ W

theorem isFlatChartPair_iff {p : ℝ≥0∞} (hd : 0 < d) {Ω W : Set (EuclideanSpace ℝ (Fin d))} :
    Flatten.IsFlatChartPair p hd Ω W ↔ ∃ Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r,
      IsFlatChartData p hd Ω W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r :=
  Iff.rfl

section Combine

variable {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}

/-- **Small radii and larger inner sets.** If every admissible `(S₀, S)` of radius
`ρ ≤ r₀` has an inner set `S₀' ⊇ S₀` admissible for `A'`, an estimate for `A'` gives one for
`A`. -/
theorem PieceBoundOnMρT.of_small_enlarge
    {A A' : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (h : PieceBoundOnMρT p Ω a b c β γ A') {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hA : ∀ ρ S₀ S, 0 < ρ → ρ ≤ r₀ → A ρ S₀ S → ∃ S₀', S₀ ⊆ S₀' ∧ A' ρ S₀' S) :
    PieceBoundOnMρT p Ω a b c β γ A := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ε hε => ?_⟩
  obtain ⟨r, hr, hC⟩ := hN ε hε
  refine ⟨min r r₀, lt_min hr hr₀, fun ρ hρ hρr Λ hΛ c₀ hc₀ => ?_⟩
  obtain ⟨Cb, hCb⟩ := hC ρ hρ (hρr.trans (min_le_left _ _)) Λ hΛ c₀ hc₀
  refine ⟨Cb, fun S₀ S hS φ hφ => ?_⟩
  obtain ⟨S₀', hsub, hS'⟩ := hA ρ S₀ S hρ (hρr.trans (min_le_right _ _)) hS
  exact hCb S₀' S hS' φ (hφ.mono_set hsub hc₀ hΛ)

/-- `wCut` vanishes if the cut-off and its derivatives vanish on `Q`. -/
theorem wCut_eq_zero_of_vanish {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) (lam : ℝ)
    {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : ∀ z ∈ Q, φ z = 0 ∧ dT φ z = 0 ∧ (∀ i, dX φ i z = 0) ∧ ∀ i j, dXX φ i j z = 0)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    wCut p Q lam φ u ut ux uxx = 0 := by
  unfold wCut
  rw [wNormH_restrict_eq_of_vanish hQ MeasurableSet.empty (empty_subset Q) lam
    fun z hz _ => by
      obtain ⟨h0, h1, h2, h3⟩ := hφ z hz
      simp [h0, h1, h2, h3]]
  simp [wNormH]

/-- **Pieces outside `Ω`**: if every admissible inner set lies outside `Ω`, the piece estimate
holds trivially. -/
theorem PieceBoundOnMρT.of_outside (hΩ : MeasurableSet Ω)
    {A : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop}
    (hA : ∀ ρ S₀ S, A ρ S₀ S → ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∉ Ω) :
    PieceBoundOnMρT p Ω a b c β γ A := by
  refine ⟨0, fun ε _ => ⟨1, one_pos, fun ρ _ _ Λ _ c₀ _ => ⟨0, fun S₀ S hS φ hφ T lam _ _ u ut
    ux uxx _ g gt gx _ _ => ?_⟩⟩⟩
  rw [wCut_eq_zero_of_vanish (Flatten.measurableSet_parabolicCyl hΩ T) lam (fun z hz => ?_)]
  · exact zero_le
  have hzS : z ∉ S₀ := fun h => hA ρ S₀ S hS z h hz.2
  obtain ⟨h0, h1, h2, h3⟩ := hφ.1.2 z
  exact ⟨eq_zero_of_abs_le_indicator h0 hzS, eq_zero_of_abs_le_indicator h1 hzS,
    fun i => eq_zero_of_abs_le_indicator (h2 i) hzS,
    fun i j => eq_zero_of_abs_le_indicator (h3 i j) hzS⟩

end Combine

/-- **Reduction to the shallow boxes.** With the chart data of a flat chart pair over `W`
(only the flattening map `Φ`, its Lipschitz bound and the chart identities are used) and a
depth threshold `δ₁ > 0`, the boundary-piece estimate over `W` follows from the one for the
shallow boxes, the interior piece estimate (deep boxes) and the trivial outside boxes. -/
theorem boundaryPieceBoundMρT_of_shallow (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1)
    (hK : 0 ≤ K) {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hsh : PieceBoundOnMρT p Ω a b c β γ (IsShallowBoxOver W Φ ⟨0, hd⟩ δ₁)) :
    BoundaryPieceBoundMρT p Ω W a b c β γ := by
  have hM0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  set k : Fin d := ⟨0, hd⟩
  set r₀ : ℝ := δ₁ / (MΦ + 1) with hr₀def
  have hr₀ : 0 < r₀ := div_pos hδ₁ (by linarith)
  have hMr : ∀ ρ, 0 < ρ → ρ ≤ r₀ → MΦ * ρ < δ₁ := by
    intro ρ hρ hρr
    have h1 : (MΦ + 1) * ρ ≤ δ₁ := by
      rw [hr₀def, le_div_iff₀ (by linarith)] at hρr
      linarith
    nlinarith
  -- the depth of a point of the inner box
  have hdepth : ∀ {x x₀ : Fin d → ℝ} {ρ : ℝ}, dist x x₀ ≤ ρ →
      |Φ x k - Φ x₀ k| ≤ MΦ * ρ := by
    intro x x₀ ρ hx
    have := norm_le_pi_norm (Φ x - Φ x₀) k
    rw [Real.norm_eq_abs] at this
    refine this.trans ((Flatten.norm_sub_le_of_fderiv_le hΦ hMΦ x x₀).trans ?_)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hx hM0
  set Deep : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop := fun ρ S₀ S =>
    ∃ (t₀ : ℝ) (x₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ x₀ ρ ∧ S = closedBox t₀ x₀ (2 * ρ) ∧
      (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) ∧ δ₁ < Φ x₀ k
  set Out : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop := fun ρ S₀ S =>
    ∃ (t₀ : ℝ) (x₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ x₀ ρ ∧ S = closedBox t₀ x₀ (2 * ρ) ∧
      (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) ∧ Φ x₀ k < -δ₁
  have hInt := pieceBoundOnMρT_interior hp hp' hΩo hκ hK β γ ha_symm ha_ell ha_uc hb_meas
    hb_bdd hc_meas hc_bdd
  have hDeep : PieceBoundOnMρT p Ω a b c β γ Deep := by
    refine hInt.of_small_enlarge hr₀ fun ρ S₀ S hρ hρr hS => ?_
    obtain ⟨t₀, x₀, hS₀, rfl, hSW, hdeep⟩ := hS
    have hbox : closedBox t₀ x₀ ρ ⊆ closedBox t₀ x₀ (2 * ρ) := fun z hz =>
      ⟨hz.1.trans (by linarith), hz.2.trans (by linarith)⟩
    refine ⟨closedBox t₀ x₀ ρ, hS₀, isInteriorBox_of_deep hd hΦ hMΦ hflat hWsub hΨΦ
      (fun x hx => hSW (t₀, x) (hbox ⟨by simp; linarith, hx⟩)) ?_, hbox⟩
    linarith [hMr ρ hρ hρr]
  have hOut : PieceBoundOnMρT p Ω a b c β γ fun ρ S₀ S => Out ρ S₀ S ∧ ρ ≤ r₀ := by
    refine PieceBoundOnMρT.of_outside hΩo.measurableSet fun ρ S₀ S hS z hz hzΩ => ?_
    obtain ⟨⟨t₀, x₀, hS₀, rfl, hSW, hout⟩, hρr⟩ := hS
    have hzb := hS₀ hz
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans hzb.1
    have hzW : WithLp.toLp 2 z.2 ∈ W :=
      hSW z ⟨hzb.1.trans (by linarith), hzb.2.trans (by linarith)⟩
    have e : Ψ (Φ z.2) = z.2 := by simpa using hΨΦ _ hzW
    have hy4 : Φ z.2 ∈ ball y₀ (r / 4) := hWsub _ (by rw [e]; exact hzW)
    have hr : 0 < r := by have := (dist_nonneg).trans_lt (mem_ball.1 hy4); linarith
    have hyr : Φ z.2 ∈ ball y₀ r := ball_subset_ball (by linarith) hy4
    have hpos := (hflat _ hyr).1 (by rw [e]; exact hzΩ)
    have h1 := (abs_le.1 (hdepth hzb.2)).2
    have h2 : MΦ * ρ ≤ MΦ * r₀ := mul_le_mul_of_nonneg_left hρr hM0
    have h3 : MΦ * r₀ < δ₁ := hMr r₀ hr₀ le_rfl
    linarith
  have hOut' : PieceBoundOnMρT p Ω a b c β γ Out :=
    hOut.of_small_enlarge hr₀ fun ρ S₀ S _ hρr hS => ⟨S₀, le_rfl, hS, hρr⟩
  refine ((hsh.or hDeep).or hOut').mono fun ρ S₀ S hS => ?_
  obtain ⟨t₀, x₀, hS₀, hSeq, hSW⟩ := hS
  rcases le_or_gt |Φ x₀ k| δ₁ with h | h
  · exact Or.inl (Or.inl ⟨t₀, x₀, hS₀, hSeq, hSW, h⟩)
  · rcases lt_abs.1 h with h' | h'
    · exact Or.inl (Or.inr ⟨t₀, x₀, hS₀, hSeq, hSW, h'⟩)
    · exact Or.inr ⟨t₀, x₀, hS₀, hSeq, hSW, by linarith⟩

/-- The shallow-box estimate over every chart neighbourhood meeting `∂Ω`, for every choice of
the chart data: the remaining input of the boundary pieces. -/
def ShallowPieceBounds (p : ℝ≥0∞) (hd : 0 < d) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (γ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
    (∃ x ∈ W, x ∈ frontier Ω) → ∀ Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r,
    IsFlatChartData p hd Ω W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ PieceBoundOnMρT p Ω a b c β γ (IsShallowBoxOver W Φ ⟨0, hd⟩ δ₁)

/-- **The global estimate (ii) from the shallow boxes**: `exists_estimate_of_boundary_piecesMρT'`
with its boundary input `hbdryMρT'` discharged by `boundaryPieceBoundMρT_of_shallow`. -/
theorem exists_estimate_of_shallow_pieces (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {κ K : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ} {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hsh : ShallowPieceBounds p hd Ω a b c β γ) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam0 ≤ lam →
      ∀ u ut ux uxx, IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx →
        ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx →
          IsW01pZero p (parabolicCyl Ω T)
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (parabolicCyl Ω T)) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
                  (volume.restrict (parabolicCyl Ω T)) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam) *
                  eLpNorm g p (volume.restrict (parabolicCyl Ω T)) +
                ENNReal.ofReal (Real.sqrt lam)⁻¹ *
                  eLpNorm gt p (volume.restrict (parabolicCyl Ω T))) := by
  refine exists_estimate_of_boundary_piecesMρT' hd hp hp' hΩ hκ hK ha_symm ha_ell ha_uc hb_meas
    hb_bdd hc_meas hc_bdd fun W hWo hWb hpair hx => ?_
  obtain ⟨Ψ, DΨ, KΨ, LΨ, MΨ, Φ, DΦ, KΦ, LΦ, MΦ, y₀, r, hdata⟩ := (isFlatChartPair_iff hd).1 hpair
  obtain ⟨δ₁, hδ₁, hS⟩ := hsh W hWo hWb hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  obtain ⟨-, -, -, -, -, hΦ, -, hMΦ, -, hflat, -, -, hWsub, hΨΦ, -⟩ := hdata
  exact boundaryPieceBoundMρT_of_shallow hd hp hp' hΩ.isOpen hκ hK ha_symm ha_ell ha_uc hb_meas
    hb_bdd hc_meas hc_bdd hΦ hMΦ hflat hWsub hΨΦ hδ₁ hS

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Measurability of the localised operator and the freezing point of a shallow box

Boundary piece of the bounded-domain assembly.

* `aestronglyMeasurable_opL_cut`: the operator applied to the Leibniz tuple of `φ u` is
  a.e. strongly measurable on `Ω_T` (the measurability input of
  `eLpNorm_flat_straight_operator_le`).
* `exists_interior_point_near_flat`: for a point `x₀` over the chart neighbourhood `W` whose flat
  image has depth `|(Φ x₀)_k| ≤ δ₁`, the point `x₁ = Ψ(y₁)`, `y₁ = (Φ x₀)` with `k`-th coordinate
  replaced by `η > 0`, lies in `Ω` and `|x₁ − x₀| ≤ M_Ψ (η + δ₁)`. The ellipticity of `a`
  (assumed on the open cylinder `ℝ × Ω` only) is available at `(t, x₁)`; the coefficient of a
  shallow box is frozen there.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (freezing of the coefficients near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Measurability of the localised operator.** For `u ∈ W^{1,2}_p(Ω_T)` and a cut-off `φ` on a
box (`IsCutOn S c₀ Λ`, `S` bounded by a box around `(t₀, x₀)`), the operator of the target
equation applied to the Leibniz tuple of `φ u` is a.e. strongly measurable on `Ω_T`. -/
theorem aestronglyMeasurable_opL_cut {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ}
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥))) (T : WithBot ℝ)
    (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx) {S : Set (ℝ × (Fin d → ℝ))}
    {c₀ Λ ρ t₀ : ℝ} {x₀ : Fin d → ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsCutOn S c₀ Λ φ)
    (hSb : ∀ z ∈ S, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ) :
    AEStronglyMeasurable (fun z => (ut z * φ z + u z * dT φ z) +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx i j z * φ z + ux i z * dX φ j z +
        (ux j z * dX φ i z + u z * dXX φ i j z)) +
      ∑ i, (b i z : ℂ) * (ux i z * φ z + u z * dX φ i z) + (c z : ℂ) * (u z * φ z) -
      (lam : ℂ) * (u z * φ z)) (volume.restrict (parabolicCyl Ω T)) := by
  obtain ⟨l0, l1, l2, l3⟩ := isLoc_of_isCutOn hφ hSb
  have hφu := Ch04d.isW12pSobolev_mul_loc hp1 le_rfl hp hu hφ.1 l0 l1 l2 l3
  exact aestronglyMeasurable_opL_of_frozen hΩ ha_uc hb_meas hc_meas
    (fun z (hz : z ∈ parabolicCyl Ω T) => ⟨WithBot.bot_lt_coe _, hz.2⟩) lam hφu

/-- **An interior point near a shallow centre.** With the flattening data over `W` (`Ψ`
flattens `Ω` on `B_r(y₀)` in direction `k`, `Ψ⁻¹(W) ⊆ B_{r/4}(y₀)`, `Ψ ∘ Φ = id` over `W`,
`Ψ` is `M_Ψ`-Lipschitz), for `x₀` over `W` and `η > 0` with `η + |(Φ x₀)_k| < 3r/4`, the point
`x₁ = Ψ(update (Φ x₀) k η)` lies in `Ω` and `|x₁ − x₀| ≤ M_Ψ (η + |(Φ x₀)_k|)`. -/
theorem exists_interior_point_near_flat {Ω W : Set (EuclideanSpace ℝ (Fin d))} {k : Fin d}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) {y₀ : Fin d → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {x₀ : Fin d → ℝ}
    (hx₀ : WithLp.toLp 2 x₀ ∈ W) {η : ℝ} (hη : 0 < η) (hηr : η + |Φ x₀ k| < 3 * r / 4) :
    WithLp.toLp 2 (Ψ (Function.update (Φ x₀) k η)) ∈ Ω ∧
      dist (Ψ (Function.update (Φ x₀) k η)) x₀ ≤ MΨ * (η + |Φ x₀ k|) := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hMΨ 0)
  have e : Ψ (Φ x₀) = x₀ := by simpa using hΨΦ _ hx₀
  have hb : Φ x₀ ∈ ball y₀ (r / 4) := hWsub _ (by rw [e]; exact hx₀)
  set y₁ := Function.update (Φ x₀) k η
  have hd1 : dist y₁ (Φ x₀) ≤ η + |Φ x₀ k| := by
    refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
    by_cases hj : j = k
    · subst hj
      simp only [y₁, Function.update_self, Real.dist_eq]
      calc |η - Φ x₀ j| ≤ |η| + |Φ x₀ j| := abs_sub _ _
        _ = η + |Φ x₀ j| := by rw [abs_of_pos hη]
    · simp only [y₁, Function.update_of_ne hj, dist_self]
      positivity
  have hy₁ : y₁ ∈ ball y₀ r := by
    rw [mem_ball] at hb ⊢
    calc dist y₁ y₀ ≤ dist y₁ (Φ x₀) + dist (Φ x₀) y₀ := dist_triangle _ _ _
      _ < 3 * r / 4 + r / 4 := add_lt_add_of_le_of_lt (hd1.trans hηr.le) hb
      _ = r := by ring
  refine ⟨(hflat y₁ hy₁).2 (by simp [y₁, hη]), ?_⟩
  calc dist (Ψ y₁) x₀ = ‖Ψ y₁ - Ψ (Φ x₀)‖ := by rw [e, dist_eq_norm]
    _ ≤ MΨ * ‖y₁ - Φ x₀‖ := Flatten.norm_sub_le_of_fderiv_le hΨ hMΨ _ _
    _ ≤ MΨ * (η + |Φ x₀ k|) := by
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left hd1 hM0

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Shallow boxes below the boundary at scale `ρ`

Boundary piece of the bounded-domain assembly. A shallow margin box of radius `ρ`
(`IsShallowBoxOver W Φ k δ₁`, centre `x₀`) whose flat depth satisfies `(Φ x₀)_k < -M_Φ ρ`
lies outside `Ω` (every point of the inner box has negative flat depth), so its piece is
trivial. `pieceBoundOnMρT_shallow_of_near` reduces the shallow boxes to those with
`-M_Φ ρ ≤ (Φ x₀)_k` (`IsShallowBoxNear`), where the coefficients can be frozen at a point of
`Ω` within distance `O(ρ)` of `x₀` (`exists_interior_point_near_flat` with `η = ρ`, or `x₀`
itself if `(Φ x₀)_k > 0`), so that the threshold `δ₁` depends on the chart only.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation and flattening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Shallow margin boxes not below the boundary at scale `ρ`**: shallow boxes
(`|(Φ x₀)_k| ≤ δ₁`) with `-M_Φ ρ ≤ (Φ x₀)_k`. -/
def IsShallowBoxNear (W : Set (EuclideanSpace ℝ (Fin d))) (Φ : (Fin d → ℝ) → Fin d → ℝ)
    (k : Fin d) (MΦ δ₁ ρ : ℝ) (S₀ S : Set (ℝ × (Fin d → ℝ))) : Prop :=
  ∃ (t₀ : ℝ) (x₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ x₀ ρ ∧ S = closedBox t₀ x₀ (2 * ρ) ∧
    (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) ∧ |Φ x₀ k| ≤ δ₁ ∧ -(MΦ * ρ) ≤ Φ x₀ k

/-- **Reduction to the shallow boxes near the boundary.** Shallow boxes with
`(Φ x₀)_k < -M_Φ ρ` lie outside `Ω` and are trivial. -/
theorem pieceBoundOnMρT_shallow_of_near (hd : 0 < d) {p : ℝ≥0∞}
    {Ω W : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {c : ℝ × (Fin d → ℝ) → ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ} {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {MΦ : ℝ} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {y₀ : Fin d → ℝ} {r : ℝ}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {δ₁ : ℝ}
    (h : PieceBoundOnMρT p Ω a b c β γ (IsShallowBoxNear W Φ ⟨0, hd⟩ MΦ δ₁)) :
    PieceBoundOnMρT p Ω a b c β γ (IsShallowBoxOver W Φ ⟨0, hd⟩ δ₁) := by
  have hM0 : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  set k : Fin d := ⟨0, hd⟩
  have hdepth : ∀ {x x₀ : Fin d → ℝ} {ρ : ℝ}, dist x x₀ ≤ ρ →
      |Φ x k - Φ x₀ k| ≤ MΦ * ρ := by
    intro x x₀ ρ hx
    have := norm_le_pi_norm (Φ x - Φ x₀) k
    rw [Real.norm_eq_abs] at this
    refine this.trans ((Flatten.norm_sub_le_of_fderiv_le hΦ hMΦ x x₀).trans ?_)
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left hx hM0
  set Out : ℝ → Set (ℝ × (Fin d → ℝ)) → Set (ℝ × (Fin d → ℝ)) → Prop := fun ρ S₀ S =>
    ∃ (t₀ : ℝ) (x₀ : Fin d → ℝ), S₀ ⊆ closedBox t₀ x₀ ρ ∧ S = closedBox t₀ x₀ (2 * ρ) ∧
      (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) ∧ Φ x₀ k < -(MΦ * ρ)
  have hOut : PieceBoundOnMρT p Ω a b c β γ Out := by
    refine PieceBoundOnMρT.of_outside hΩ fun ρ S₀ S hS z hz hzΩ => ?_
    obtain ⟨t₀, x₀, hS₀, rfl, hSW, hout⟩ := hS
    have hzb := hS₀ hz
    have hzW : WithLp.toLp 2 z.2 ∈ W :=
      hSW z ⟨hzb.1.trans (by linarith [(abs_nonneg _).trans hzb.1]),
        hzb.2.trans (by linarith [(abs_nonneg _).trans hzb.1])⟩
    have e : Ψ (Φ z.2) = z.2 := by simpa using hΨΦ _ hzW
    have hy4 : Φ z.2 ∈ ball y₀ (r / 4) := hWsub _ (by rw [e]; exact hzW)
    have hr : 0 < r := by have := (dist_nonneg).trans_lt (mem_ball.1 hy4); linarith
    have hyr : Φ z.2 ∈ ball y₀ r := ball_subset_ball (by linarith) hy4
    have hpos := (hflat _ hyr).1 (by rw [e]; exact hzΩ)
    have h1 := (abs_le.1 (hdepth hzb.2)).2
    linarith
  refine (h.or hOut).mono fun ρ S₀ S hS => ?_
  obtain ⟨t₀, x₀, hS₀, hSeq, hSW, hsh⟩ := hS
  rcases le_or_gt (-(MΦ * ρ)) (Φ x₀ k) with h' | h'
  · exact Or.inl ⟨t₀, x₀, hS₀, hSeq, hSW, hsh, h'⟩
  · exact Or.inr ⟨t₀, x₀, hS₀, hSeq, hSW, h'⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
