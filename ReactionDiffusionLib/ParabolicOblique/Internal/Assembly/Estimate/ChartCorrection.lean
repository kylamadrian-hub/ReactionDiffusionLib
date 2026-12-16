/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.BoxGeometry
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartNormalisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.LemmaC
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.CommutatorTrace
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ShallowBoxChain
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ShallowBoxEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.StraighteningFamily
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.BoundaryCoeffRegularity
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenWitness

/-!
# The corrected flat piece bounds and the estimate input

The corrected flat piece bound on one shallow box and on one chart, and the estimate input
`hest` from the hypotheses of the target theorem.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The corrected flat piece bound on one shallow box
* The Lemma C cut-off at the base point
* The corrected flat piece bounds of one chart
* The estimate input `hest` from the hypotheses of the target theorem

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The corrected flat piece bound on one shallow box

Boundary piece of the bounded-domain assembly, per-box wiring of the corrected flat piece bound.

* `FlatBoxBound`: the conclusion of `flat_piece_corr_le_famK` for one base point, with the
  straightening family `(Φ̃, D_xΦ̃, ∂_tΦ̃)` of that base point as parameters.
* `flatBox_corr_le`: on one shallow box `(t₀, x₀, ρ)` near the boundary, `FlatBoxBound` for the
  straightening anchored at `(t₀, (0, (Φ x₀)′))` gives the bound of `ShallowCorrBound` for the
  flattened `φ u`. The inputs of the corrected flat piece bound are discharged here: the
  transported `φ u` and `χ u` (`IsFlatTransport`), the straightened datum (`G`-class), the
  coefficients frozen off the pulled-back support of `φ` (`frozen_op_eq`) with the matrix
  frozen at an interior point `w₁` near the anchor, the operator bound
  (`eLpNorm_flat_straight_operator_le_coe`) and its measurability, the boundary condition (a
  hypothesis in the form of `exists_chart_straight_bdry`), the fixed points of the
  straightening and of the Lemma C cut-off, and the inverse gauge (`chartGauge_hinv`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening and freezing near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- **The corrected flat piece bound for one base point** (the body of the conclusion of
`flat_piece_corr_le_famK` after `∀ t₀ y₀`, with the straightening of that base point replaced
by the parameters `Φs, Φst, DΦs`). -/
def FlatBoxBound (p : ℝ≥0∞) (θ KM LM HM : ℝ) (C N : ℝ≥0) (κ NC : ℝ)
    (Φs Φst : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΦs : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) : Prop :=
  ∀ {Km Lm Hm : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m →
    0 ≤ Hm → 0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
    ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
    (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
    ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B →
    ∀ {G : ℝ × (Fin (n + 1) → ℝ) → ℝ}, IsBoundaryCoeff θ KM LM HM G →
    ∀ (T : WithBot ℝ) (lam A : ℝ), 1 ≤ lam → 0 ≤ A →
    ∀ {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 ηC → ∀ {RC : ℝ},
    (∀ z, RC < ‖z‖ → ηC z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → ηC z = 0) →
    (∀ z, |ηC z| ≤ A) → (∀ z, |dT ηC z| ≤ A) → (∀ i z, |dX ηC i z| ≤ A * Real.sqrt lam) →
    (∀ t (x y : Fin (n + 1) → ℝ), |ηC (t, x) - ηC (t, y)| ≤ A * Real.sqrt lam * dist x y) →
    (∀ i t (x y : Fin (n + 1) → ℝ),
      |dX ηC i (t, x) - dX ηC i (t, y)| ≤ A * lam * dist x y) →
    ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
      {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
    ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
      {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      v = (fun z => u (timeMap Φs z)) → vt = chainDTT ut ux Φs Φst →
      vx = chainDXT ux Φs DΦs → vxx = chainDXXT ux uxx Φs DΦs →
    ∀ (A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A₀) →
    ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
      {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
      (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i j, |A₀ i j - a z i j| ≤ ε) →
      (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i, |b i z| ≤ Kb) →
      (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), |cc z| ≤ Kb) →
      AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
        ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
        (volume.restrict (neumannCyl 0 T)) →
    ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) T) g gt gx →
    ∀ {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
      {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW12pSobolev p (neumannCyl 0 T) w wt wx wxx →
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, w z * (robinMul ψg m η z : ℂ) ≠ 0 →
        Φs z.1 (Function.update z.2 0 0) = Function.update z.2 0 0 ∧
          ηC (z.1, Function.update z.2 0 0) = 1) →
      IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z =>
        vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z -
          (G (timeMap Φs z) : ℂ) * w z) →
    ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
      wNormLam p (neumannCyl 0 T) lam v vt vx vxx ≤
        Cf * wNormLam p (neumannCyl 0 T) lam
          (fun z => v z * robinMul ψg m η z)
          (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
          (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
          (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
            (vx j z * dX (robinMul ψg m η) i z +
              v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
      eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
        ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
        (volume.restrict (neumannCyl 0 T)) ≤ Cop * Lu + E' →
      Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
        ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
        2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
      wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
        2 * C * (Cf * N * Cf * (Cop * Lu + E' +
          ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 T) lam g gt gx) +
          Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
            (ENNReal.ofReal (NC * A / Real.sqrt lam) *
              (ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B) *
                wNormLam p (neumannCyl 0 T) lam w wt wx wxx))))


/-- **The corrected flat piece bound on one shallow box.** See the section docstring. The
straightening `Φs` of the box is anchored at `z₀ = (t₀, (0, (Φ x₀)′))`; `hbdry` is the
boundary condition of `exists_chart_straight_bdry` for this box, `hoscR` the oscillation radius
of `exists_osc_radius_near` at the anchor, and `Kb'` bounds the pulled-back lower-order
coefficients. -/
theorem flatBox_corr_le {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩ : IsOpen Ω)
    {a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hMΨ : ∀ y, ‖DΨ y‖ ≤ MΨ) (hantiΨ : AntilipschitzWith LΨ Ψ)
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΦ : ℝ}
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hMΦ : ∀ x, ‖DΦ x‖ ≤ MΦ)
    {y₀ : Fin (n + 1) → ℝ} {r : ℝ} (hr : 0 < r)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y 0)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    (hTr : ∀ T : WithBot ℝ,
      IsFlatTransport p (parabolicCyl Ω T) (neumannCyl 0 T) 0 y₀ r Ψ DΨ W)
    {Φs Φst : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦs : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {Ks Ls : ℝ≥0} {Ms Hs : ℝ} (hfam : IsC11Family Φs DΦs Φst Ks Ls Ms Hs)
    (hΦk : ∀ t x, 0 < Φs t x 0 ↔ 0 < x 0)
    {θ KM LM HM : ℝ} (hθ : 1 / 2 < θ) {C N : ℝ≥0} {M₀ NC : ℝ}
    (hbox : FlatBoxBound p θ KM LM HM C N
      (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2) ^ 2) NC Φs Φst DΦs)
    (hM₀ : 0 < M₀) (hM₁ : MΨ ≤ M₀) (hL₁ : (LΨ : ℝ) ≤ M₀) (hM₂ : Ms ≤ M₀) (hL₂ : (Ls : ℝ) ≤ M₀)
    {ρ t₀ : ℝ} {x₀ : Fin (n + 1) → ℝ} {S₀ : Set (ℝ × (Fin (n + 1) → ℝ))} {c₀ Λ Λχ : ℝ}
    {φ χ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hρ : 0 < ρ) (hc₀ : 0 < c₀) (hΛ : 0 ≤ Λ)
    (hS₀ : S₀ ⊆ closedBox t₀ x₀ ρ)
    (hSW : ∀ z ∈ closedBox t₀ x₀ (2 * ρ), WithLp.toLp 2 z.2 ∈ W)
    (hφ : IsCutOnT S₀ c₀ Λ φ) (hχ : IsCutOn (closedBox t₀ x₀ (2 * ρ)) 1 Λχ χ)
    {z₀ : ℝ × (Fin (n + 1) → ℝ)} (hz₀ : z₀ = (t₀, finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))))
    {τ rs : ℝ} (hrs : 0 < rs) (hρτ : 2 * ρ ≤ τ) (hρ8 : 2 * ρ ≤ 1 / 8)
    (h8 : (Ls : ℝ) * (MΦ * (2 * ρ) + |Φ x₀ 0|) ≤ 1 / 8)
    (hrs2 : (Ls : ℝ) * (MΦ * (2 * ρ) + |Φ x₀ 0|) ≤ rs / 2)
    (hfixA : ∀ t, |t - t₀| ≤ τ → Φs t (finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀)))) =
      finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))))
    (hbfix : ∀ t (x : Fin (n + 1) → ℝ), |t - t₀| ≤ τ → dist x z₀.2 ≤ rs → x 0 = 0 →
      Φs t x = x)
    {εo δo C₂ θs η : ℝ} (hεo : 0 ≤ εo) (hδρ : 2 * ρ ≤ δo)
    (hδL : (Ls : ℝ) * (MΦ * (2 * ρ) + |Φ x₀ 0|) ≤ δo)
    (hDosc : ∀ z : ℝ × (Fin (n + 1) → ℝ), |z.1 - t₀| ≤ τ → dist z.2 z₀.2 < rs →
      ‖DΦs z.1 z.2 - DΦs z₀.1 z₀.2‖ ≤ C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θs))
    (hoscR : ∀ w₁ ∈ parabolicCyl Ω ⊥, dist (timeMap (fun _ => Ψ) z₀) w₁ ≤ δo →
      ∀ z : ℝ × (Fin (n + 1) → ℝ), dist z z₀ ≤ δo →
      timeMap (fun _ => Ψ) (timeMap Φs z) ∈ parabolicCyl Ω ⊥ →
      ‖DΦs z.1 z.2 - DΦs z₀.1 z₀.2‖ ≤ C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θs) →
      ∀ k l, |congrR (congrR (a w₁) (fun m i => invJacT (fun _ => DΨ) m i z₀))
          (fun m i => invJacT DΦs m i z₀) k l -
        pullA (fun i j w => pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j)
          Φs DΦs z k l| ≤ εo)
    (hη : 0 < η) (hηr : η + |Φ x₀ 0| < 3 * r / 4) (hηδ : MΨ * η ≤ δo)
    {ψg : ℝ × (Fin n → ℝ) → ℝ} (hψg : ContDiff ℝ 2 ψg) (hψgc : HasCompactSupport ψg)
    (hψg1 : ∫ q, ψg q = 1) {B : ℝ} {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {Km Lm Hm : ℝ}
    (hm : IsBoundaryCoeff θ Km Lm Hm m) (hHm : 0 ≤ Hm) (hLm : 0 ≤ Lm)
    (hgs : ContDiff ℝ 2 (chartGauge n z₀))
    (hgR : ∀ z, 1 / 2 + ‖z₀‖ < ‖z‖ → chartGauge n z₀ z = 0)
    (hg0 : ∀ z, 1 ≤ |z.2 0| → chartGauge n z₀ z = 0)
    (hgB : IsRobinGaugeBound ψg m (chartGauge n z₀) B)
    (hgBn : IsRobinGaugeBound ψg (fun q => -m q) (chartGauge n z₀) B)
    {Cf : ℝ≥0∞} (hCf1 : 1 ≤ Cf) (hCfB : ENNReal.ofReal B ≤ Cf)
    (hCfm : max 1 (ENNReal.ofReal (((n + 1 + 1) ^ 2 + 1) * B)) ≤ Cf)
    {G : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hG : IsBoundaryCoeff θ KM LM HM G)
    (T : WithBot ℝ) {lam A' : ℝ} (hlam : 1 ≤ lam) (hA' : 0 ≤ A')
    {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hηC : ContDiff ℝ 2 ηC) {RC : ℝ}
    (hηCR : ∀ z, RC < ‖z‖ → ηC z = 0) (hηC0 : ∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → ηC z = 0)
    (hηCA : ∀ z, |ηC z| ≤ A') (hηCt : ∀ z, |dT ηC z| ≤ A')
    (hηCx : ∀ i z, |dX ηC i z| ≤ A' * Real.sqrt lam)
    (hηCl : ∀ t (x y : Fin (n + 1) → ℝ), |ηC (t, x) - ηC (t, y)| ≤ A' * Real.sqrt lam * dist x y)
    (hηCdl : ∀ i t (x y : Fin (n + 1) → ℝ),
      |dX ηC i (t, x) - dX ηC i (t, y)| ≤ A' * lam * dist x y)
    (hηC1 : ∀ t (x : Fin (n + 1) → ℝ), |t - t₀| ≤ τ → dist x z₀.2 ≤ rs → x 0 = 0 →
      ηC (t, x) = 1)
    {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hu : IsW12pSobolev p (parabolicCyl Ω T) u ut ux uxx)
    {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx) (s : ℝ)
    (hbdry : ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
      {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
      {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW12pSobolev p (neumannCyl 0 T) v vt vx vxx →
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
        v z = u (spaceMap Ψ z) * (φ (spaceMap Ψ z) : ℂ) ∧
          ∀ i, vx i z = chainDX (fun i z => ux i z * (φ z : ℂ) + u z * (dX φ i z : ℂ)) Ψ DΨ i z) →
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
        ¬(|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) z₀.2 < rs) →
          v (timeMap Φs z) = 0 ∧ ∀ k, vx k (timeMap Φs z) = 0) →
      IsW01pZero p (neumannCyl 0 T) fun z =>
        chainDXT vx Φs DΦs 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) *
            v (timeMap Φs z) -
          (s : ℂ) * ((φ (spaceMap Ψ (timeMap Φs z)) : ℂ) * g (spaceMap Ψ (timeMap Φs z))) -
          (G (timeMap Φs z) : ℂ) *
            ((χ (spaceMap Ψ (timeMap Φs z)) : ℂ) * u (spaceMap Ψ (timeMap Φs z))))
    {Kb' : ℝ} (hKbc : K ≤ Kb')
    (hKbb : ((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ) * ((K + 0 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
        (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * (LΨ : ℝ) ^ 2) * KΨ)) * LΨ) + Hs +
        ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
          (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * (LΨ : ℝ) ^ 2) * (Ls : ℝ) ^ 2) * Ks)) *
        Ls) ≤ Kb')
    (hsmall : Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * εo +
        ((n + 1 : ℕ) : ℝ) * Kb' * (Real.sqrt lam)⁻¹ + Kb' * lam⁻¹) +
        2 * ENNReal.ofReal (robinDeltaConst n
          (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2) ^ 2) * B *
            (Real.sqrt lam)⁻¹)) ≤ 2⁻¹) :
    wNormLam p (neumannCyl 0 T) lam
      (cut 0 y₀ r fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z))
      (cut 0 y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
      (fun i => cut 0 y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
      (fun i j => cut 0 y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
        (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
          u z * dXX φ i j z)) Ψ DΨ i j)) ≤
    2 * C * (Cf * N * Cf *
      ((((Ls ^ (((n + 1 : ℕ) : ℝ))) ^ (1 / p).toReal *
            (LΨ ^ (((n + 1 : ℕ) : ℝ))) ^ (1 / p).toReal : ℝ≥0) : ℝ≥0∞) *
          (ENNReal.ofReal c₀ *
              opLoc p (parabolicCyl Ω T) lam a b c ((closedBox t₀ x₀ (2 * ρ)).indicator 1)
                u ut ux uxx +
            ((Λ * (1 + 3 * ((n + 1 : ℕ) : ℝ) ^ 2 * κ⁻¹ + ((n + 1 : ℕ) : ℝ) * K)).toNNReal :
                ℝ≥0∞) *
              lowLoc p (parabolicCyl Ω T) lam ((closedBox t₀ x₀ (2 * ρ)).indicator 1) u ux) +
          0 +
        ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 T) lam
          (fun z => (fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z)))
            (timeMap Φs z))
          (chainDTT (fun z => (s : ℂ) * ((dT φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
              (φ (spaceMap Ψ z) : ℂ) * gt (spaceMap Ψ z)))
            (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
              Ψ DΨ) Φs Φst)
          (chainDXT
            (chainDX (fun i z => (s : ℂ) * ((dX φ i z : ℂ) * g z + (φ z : ℂ) * gx i z))
              Ψ DΨ) Φs DΦs)) +
      Cf * ((N * ENNReal.ofReal
          (1 + (κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2) ^ 2)⁻¹) + 1) *
        (ENNReal.ofReal (NC * A' / Real.sqrt lam) *
          (ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B) *
        wNormLam p (neumannCyl 0 T) lam
          (fun z => cut 0 y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z))
            (timeMap Φs z))
          (chainDTT (cut 0 y₀ r (chainDT (fun z => ut z * χ z + u z * dT χ z) Ψ))
            (fun i => cut 0 y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            Φs Φst)
          (chainDXT (fun i => cut 0 y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            Φs DΦs)
          (chainDXXT (fun i => cut 0 y₀ r
              (chainDX (fun i z => ux i z * χ z + u z * dX χ i z) Ψ DΨ i))
            (fun i j => cut 0 y₀ r (chainDXX (fun i z => ux i z * χ z + u z * dX χ i z)
              (fun i j z => uxx i j z * χ z + ux i z * dX χ j z + (ux j z * dX χ i z +
                u z * dXX χ i j z)) Ψ DΨ i j)) Φs DΦs))))) := by
  subst hz₀
  have hp1 : 1 ≤ p := hp.le
  have hpi : p ≠ ∞ := hp'.ne
  set A := finBdry (WithLp.toLp 2 (Fin.tail (Φ x₀))) with hAdef
  have h₁ := isC11Family_const hΨ hDΨ hMΨ hantiΨ
  have hbox2 : closedBox t₀ x₀ ρ ⊆ closedBox t₀ x₀ (2 * ρ) := fun z hz =>
    ⟨hz.1.trans (by linarith), hz.2.trans (by linarith)⟩
  have hS₀2 : S₀ ⊆ closedBox t₀ x₀ (2 * ρ) := hS₀.trans hbox2
  have hS₀W : ∀ z ∈ S₀, WithLp.toLp 2 z.2 ∈ W := fun z hz => hSW z (hS₀2 hz)
  have hSb : ∀ z ∈ S₀, |z.1 - t₀| ≤ ρ ∧ dist z.2 x₀ ≤ ρ := fun z hz => hS₀ hz
  -- geometry of the straightened box
  have geo : ∀ z : ℝ × (Fin (n + 1) → ℝ), spaceMap Ψ (timeMap Φs z) ∈ closedBox t₀ x₀ (2 * ρ) →
      z ∈ ball (t₀, A) (1 / 4) ∧ |z.1 - t₀| ≤ τ ∧
        dist (Function.update z.2 0 0) A ≤ rs / 2 :=
    fun z hz => mem_ball_and_cyl_of_box hΦ hMΦ hΦΨ hWsub hfam hρτ hρ8 h8 hrs2 hfixA hz
      (hSW _ hz)
  have geo2 : ∀ z : ℝ × (Fin (n + 1) → ℝ),
      spaceMap Ψ (timeMap Φs z) ∈ closedBox t₀ x₀ (2 * ρ) →
      |z.1 - t₀| ≤ 2 * ρ ∧ dist z.2 A ≤ Ls * (MΦ * (2 * ρ) + |Φ x₀ 0|) :=
    fun z hz => dist_straight_le_of_box hΦ hMΦ hΦΨ hWsub hfam hρτ hfixA hz (hSW _ hz)
  -- points of the pulled-back support lie over `Ω`
  have hinΩ : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, spaceMap Ψ (timeMap Φs z) ∈ S₀ →
      timeMap (fun _ => Ψ) (timeMap Φs z) ∈ parabolicCyl Ω ⊥ := by
    intro z hz hzS
    have hb := hWsub _ (hS₀W _ hzS)
    exact ⟨WithBot.bot_lt_coe _,
      (hflat _ (ball_subset_ball (by linarith) hb)).2 ((hΦk _ _).2 hz.2)⟩
  -- the transported functions and the datum
  have hcl := isClosed_closedBox t₀ x₀ (2 * ρ)
  have hU := hTr T hu hφ.1.1
    ((hφ.1.tsupport_subset hS₀2 hcl).trans fun z hz => hSW z hz)
  have hFχ := hTr T hu hχ.1 ((hχ.tsupport_subset subset_rfl hcl).trans fun z hz => hSW z hz)
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hpi hFχ hfam hΦk
  have hgS := IsLiftClassG.comp_timeMap_neumannCyl hp1 hpi
    (isLiftClassG_datum_flat hp1 hpi hΩ hg hΨ hDΨ hMΨ hantiΨ hr hflat hWsub hc₀.le
      hΛ hφ.1 hS₀W s) hfam hΦk
  -- the interior freezing point and the frozen matrix
  have hx₀W : WithLp.toLp 2 x₀ ∈ W := hSW (t₀, x₀) ⟨by simp only [sub_self, abs_zero]; positivity,
    by simp only [dist_self]; positivity⟩
  obtain ⟨hy₂Ω, -⟩ := exists_interior_point_near_flat hΨ hMΨ hflat hWsub hΨΦ hx₀W hη hηr
  set w₁ : ℝ × (Fin (n + 1) → ℝ) := (t₀, Ψ (Function.update (Φ x₀) 0 η)) with hw₁def
  have hw₁ : w₁ ∈ parabolicCyl Ω ⊥ := ⟨WithBot.bot_lt_coe _, hy₂Ω⟩
  have hδ0 : 0 ≤ δo := by linarith
  have hw₁d : dist (timeMap (fun _ => Ψ) (t₀, A)) w₁ ≤ δo := by
    have hAu : A = Function.update (Φ x₀) 0 0 := finBdry_tail_eq_update _
    have h1 : ‖A - Function.update (Φ x₀) 0 η‖ ≤ η := by
      refine (pi_norm_le_iff_of_nonneg hη.le).2 fun j => ?_
      by_cases hj : j = 0
      · subst hj; simp [hAu, abs_of_pos hη]
      · simp [hAu, Function.update_of_ne hj, hη.le]
    have h2 := Flatten.norm_sub_le_of_fderiv_le hΨ hMΨ A (Function.update (Φ x₀) 0 η)
    have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hMΨ 0)
    rw [Prod.dist_eq]
    refine max_le (by simp [timeMap, w₁, hδ0]) ?_
    simp only [timeMap, w₁]
    rw [dist_eq_norm]
    nlinarith
  have hA₀ell : IsCh4Coeff κ (fun _ => a w₁) :=
    ⟨fun _ _ => aemeasurable_const, fun _ i j => ha_symm w₁ hw₁ i j,
      fun _ ξ => ha_ell w₁ hw₁ ξ⟩
  have hA₀ := isCh4Coeff_congrR_invJacT n.succ_pos h₁ hfam hκ hA₀ell hM₀ hM₁ hL₁ hM₂ hL₂
    (t₀, A) (t₀, A)
  -- the coefficients frozen off the pulled-back support of `φ`
  set S : Set (ℝ × (Fin (n + 1) → ℝ)) := {z | spaceMap Ψ (timeMap Φs z) ∈ S₀} with hSdef
  set at' : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun z =>
    pullA (fun i j w => pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j)
      Φs DΦs z with hat'
  set bt : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ := fun i z =>
    pullB (fun i j w => pullA (fun i j w => a w i j) (fun _ => Ψ) (fun _ => DΨ) w i j)
      (fun i w => pullB (fun i j w => a w i j) b (fun _ => Ψ) (fun _ _ => 0)
        (fun _ => DΨ) w i) Φs Φst DΦs z i with hbt
  set ct : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun z => c (timeMap (fun _ => Ψ) (timeMap Φs z))
    with hct
  have hvan : ∀ z ∉ S,
      (fun z => cut 0 y₀ r (fun z => u (spaceMap Ψ z) * φ (spaceMap Ψ z)) (timeMap Φs z)) z =
        0 ∧
      (∀ i, chainDXT
        (fun i => cut 0 y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        Φs DΦs i z = 0) ∧
      ∀ i j, chainDXXT
        (fun i => cut 0 y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
        (fun i j => cut 0 y₀ r (chainDXX (fun i z => ux i z * φ z + u z * dX φ i z)
          (fun i j z => uxx i j z * φ z + ux i z * dX φ j z + (ux j z * dX φ i z +
            u z * dXX φ i j z)) Ψ DΨ i j)) Φs DΦs i j z = 0 := fun z hz => by
    obtain ⟨h0, -, h2, h3⟩ := straight_tuple_eq_zero hφ.1 DΨ 0 y₀ r u ut ux uxx Φs Φst DΦs hz
    exact ⟨h0, h2, h3⟩
  have e := frozen_op_eq (S := S) (a := at') (A₀ := Matrix.of (congrR
      (congrR (fun i j => a w₁ i j) (fun m i => invJacT (fun _ => DΨ) m i (t₀, A)))
      (fun m i => invJacT DΦs m i (t₀, A)))) (b := bt) (cc := ct)
    (vt := chainDTT (cut 0 y₀ r (chainDT (fun z => ut z * φ z + u z * dT φ z) Ψ))
      (fun i => cut 0 y₀ r (chainDX (fun i z => ux i z * φ z + u z * dX φ i z) Ψ DΨ i))
      Φs Φst) lam hvan
  have hopU := eLpNorm_flat_straight_operator_le_coe hΩ hΨ hDΨ hMΨ hantiΨ hflat hfam hΦk T
    hp1 hpi hκ hK ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas lam hΛ hc₀.le hφ hS₀2 hSb hu
  have hmeasU := aestronglyMeasurable_flat_straight_operator hΩ hΨ hDΨ hMΨ hantiΨ hflat hfam
    hΦk T hp1 hpi ha_uc hb_meas hc_meas lam hφ.1 hSb hu
  -- coefficient bounds
  have hKb0 : 0 ≤ Kb' := hK.trans hKbc
  have haz : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, z ∈ S → ∀ i j,
      |a (timeMap (fun _ => Ψ) (timeMap Φs z)) i j| ≤ κ⁻¹ := fun z hz hzS i j =>
    abs_entry_le_of_ell hκ (ha_symm _ (hinΩ z hz hzS)) (ha_ell _ (hinΩ z hz hzS)) i j
  have hbB : ∀ᵐ z ∂(volume.restrict (neumannCyl (0 : Fin (n + 1)) T)), ∀ i,
      |S.indicator (bt i) z| ≤ Kb' := by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 T)] with z hz i
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]
      have hA1 := fun i j => abs_pullA_le h₁ (fun i j w => a w i j) (timeMap Φs z)
        (haz z hz hzS) i j
      have hB1 := fun k => abs_pullB_le_of_family h₁ (fun i j w => a w i j) b (timeMap Φs z)
        (haz z hz hzS) (fun k => hb_bdd k _ (hinΩ z hz hzS)) k
      exact (abs_pullB_le_of_family hfam _ _ z hA1 hB1 i).trans hKbb
    · rw [Set.indicator_of_notMem hzS, abs_zero]; exact hKb0
  have hcB : ∀ᵐ z ∂(volume.restrict (neumannCyl (0 : Fin (n + 1)) T)),
      |S.indicator ct z| ≤ Kb' := by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 T)] with z hz
    by_cases hzS : z ∈ S
    · rw [Set.indicator_of_mem hzS]; exact (hc_bdd _ (hinΩ z hz hzS)).trans hKbc
    · rw [Set.indicator_of_notMem hzS, abs_zero]; exact hKb0
  have hosc : ∀ᵐ z ∂(volume.restrict (neumannCyl (0 : Fin (n + 1)) T)), ∀ i j,
      |Matrix.of (congrR
        (congrR (fun i j => a w₁ i j) (fun m i => invJacT (fun _ => DΨ) m i (t₀, A)))
        (fun m i => invJacT DΦs m i (t₀, A))) i j -
        frozenOn S at' (Matrix.of (congrR
          (congrR (fun i j => a w₁ i j) (fun m i => invJacT (fun _ => DΨ) m i (t₀, A)))
          (fun m i => invJacT DΦs m i (t₀, A)))) z i j| ≤ εo := by
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 T)] with z hz i j
    unfold frozenOn
    split_ifs with hzS
    · have hzB := hS₀2 hzS
      obtain ⟨ht2, hd2⟩ := geo2 z hzB
      obtain ⟨-, htτ, -⟩ := geo z hzB
      have hdz : dist z (t₀, A) ≤ δo := by
        rw [Prod.dist_eq, Real.dist_eq]; exact max_le (by linarith) (by linarith)
      have hlt : dist z.2 A < rs := by linarith
      exact hoscR w₁ hw₁ hw₁d z hdz (hinΩ z hz hzS) (hDosc z htτ hlt) i j
    · simpa using hεo
  refine hbox hm hHm hLm hψg hψgc hψg1 hgs hgR hg0 hgB hG T lam A' hlam hA' hηC hηCR hηC0
    hηCA hηCt hηCx hηCl hηCdl hU rfl rfl rfl rfl _ hA₀ (frozenOn S at' _)
    (fun i => S.indicator (bt i)) (S.indicator ct) hεo hKb0 hosc hbB hcB
    ((congrArg (fun f => AEStronglyMeasurable f (volume.restrict (neumannCyl 0 T))) e).mpr
      hmeasU) hgS hw ?hfix ?hbd hCf1 hCfB ?hinv
    ((le_of_eq (congrArg (fun f => eLpNorm f p (volume.restrict (neumannCyl 0 T))) e)).trans
      (hopU.trans (add_zero _).symm.le)) hsmall
  case hfix =>
    intro z hz hP
    have hw0 := left_ne_zero_of_mul hP
    have hzB : spaceMap Ψ (timeMap Φs z) ∈ closedBox t₀ x₀ (2 * ρ) := by
      by_contra hc
      exact hw0 (flat_cut_tuple_eq_zero hχ DΨ 0 y₀ r u ut ux uxx hc).1
    obtain ⟨-, ht, hd⟩ := geo z hzB
    have hd' : dist (Function.update z.2 0 0) A ≤ rs := by linarith
    exact ⟨hbfix z.1 _ ht hd' (Function.update_self _ _ _),
      hηC1 z.1 _ ht hd' (Function.update_self _ _ _)⟩
  case hinv =>
    refine (chartGauge_hinv hm hθ hHm hLm hψg hψgc hψg1 (t₀, A) hgs hgR hg0 hgBn hp1 _ hlam
      fun z hz => ?_).trans (by gcongr)
    by_cases hzS : spaceMap Ψ (timeMap Φs z) ∈ S₀
    · exact absurd (geo z (hS₀2 hzS)).1 hz
    · exact straight_tuple_eq_zero hφ.1 DΨ 0 y₀ r u ut ux uxx Φs Φst DΦs hzS
  case hbd =>
    have h := hbdry hU (fun z hz => flat_tuple_eq_of_over hφ.1 hS₀W DΨ hr hWsub u ux hz.2.le)
      (fun z hz hn => by
        by_cases hzS : spaceMap Ψ (timeMap Φs z) ∈ S₀
        · obtain ⟨-, ht, hd⟩ := geo z (hS₀2 hzS)
          exact absurd ⟨ht, by linarith⟩ hn
        · obtain ⟨h0, -, h2, -⟩ := flat_cut_tuple_eq_zero hφ.1 DΨ 0 y₀ r u ut ux uxx hzS
          exact ⟨h0, h2⟩)
    refine h.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 T)] with z hz
    by_cases hχz : χ (spaceMap Ψ (timeMap Φs z)) = 0
    · have h0 : cut 0 y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z)) (timeMap Φs z) = 0 :=
        flatCut_eq_zero_of_eq_zero (by simp [hχz])
      simp only [h0, hχz]
      simp
    · have hzB : spaceMap Ψ (timeMap Φs z) ∈ closedBox t₀ x₀ (2 * ρ) := by
        by_contra hc
        exact hχz (eq_zero_of_abs_le_indicator (hχ.2 _).1 hc)
      have hb := hWsub _ (hSW _ hzB)
      have hpos := (hΦk z.1 z.2).2 hz.2
      have e2 : cut 0 y₀ r (fun z => u (spaceMap Ψ z) * χ (spaceMap Ψ z)) (timeMap Φs z) =
          u (spaceMap Ψ (timeMap Φs z)) * χ (spaceMap Ψ (timeMap Φs z)) :=
        cut_of_mem (ball_subset_ball (by linarith) hb) hpos.le
      simp only [e2]
      ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The Lemma C cut-off at the base point

Boundary piece of the bounded-domain assembly, flat side. `flat_piece_corr_le` needs a Lemma C
cut-off `η_C` with eight bounds (constant `A`, parameter `λ`) and, through `hfix_of_cyl`,
`η_C = 1` on the flat part of the straightening cylinder `|t − t₀| ≤ τ`, `|x − (0, y₀)| ≤ r`.
Here `η_C(z) = χ(√λ (z − a)_0) ζ(z − a)` with the fixed bump `χ` of the gauge
(`gaugeBump1`, `χ = 1` on `[-1/4, 1/4]`) and a bump `ζ` equal to `1` on the sup-norm ball of
radius `R` (`R ≥ max(r, τ)`), translated to the base point `a = (t₀, (0, y₀))`. The constant `A`
depends on `R` only (`exists_lemmaCCut`), not on `λ` or the base point.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The space-time bump of the Lemma C cut-off: `1` on `B̄_{|R|+1}(0)`, `0` off `B_{2(|R|+1)}(0)`
(sup norm). -/
noncomputable def lemmaCZeta (n : ℕ) (R : ℝ) : ContDiffBump (0 : ℝ × (Fin (n + 1) → ℝ)) :=
  ⟨|R| + 1, 2 * (|R| + 1), by positivity, by linarith [abs_nonneg R]⟩

/-- The Lemma C cut-off `χ(√λ (z − a)_0) ζ(z − a)` at the base point `a`. -/
noncomputable def lemmaCCut (n : ℕ) (R lam : ℝ) (a : ℝ × (Fin (n + 1) → ℝ)) :
    ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  fun z => cutLam (gaugeBump1 : ℝ → ℝ) (lemmaCZeta n R : ℝ × (Fin (n + 1) → ℝ) → ℝ) 0 lam
    (z - a)

/-- **The Lemma C cut-off at the base point.** One `A ≥ 0` (depending on `R` only) gives, for
every `λ ≥ 1` and every base point `a` with `a_0 = 0`, the eight Lemma C bounds of
`η_C = lemmaCCut n R λ a` (radius `2(|R| + 1) + ‖a‖`), and `η_C = 1` at every flat point
`(t, x)` (`x_0 = 0`) with `|t − a_t| ≤ R`, `|x − a_x| ≤ R`. -/
theorem exists_lemmaCCut (R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ lam : ℝ, 1 ≤ lam → ∀ a : ℝ × (Fin (n + 1) → ℝ), a.2 0 = 0 →
      ContDiff ℝ 2 (lemmaCCut n R lam a) ∧
      (∀ z, 2 * (|R| + 1) + ‖a‖ < ‖z‖ → lemmaCCut n R lam a z = 0) ∧
      (∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → lemmaCCut n R lam a z = 0) ∧
      (∀ z, |lemmaCCut n R lam a z| ≤ A) ∧ (∀ z, |dT (lemmaCCut n R lam a) z| ≤ A) ∧
      (∀ i z, |dX (lemmaCCut n R lam a) i z| ≤ A * Real.sqrt lam) ∧
      (∀ t (x y : Fin (n + 1) → ℝ),
        |lemmaCCut n R lam a (t, x) - lemmaCCut n R lam a (t, y)| ≤
          A * Real.sqrt lam * dist x y) ∧
      (∀ i t (x y : Fin (n + 1) → ℝ), |dX (lemmaCCut n R lam a) i (t, x) -
        dX (lemmaCCut n R lam a) i (t, y)| ≤ A * lam * dist x y) ∧
      ∀ t (x : Fin (n + 1) → ℝ), |t - a.1| ≤ R → dist x a.2 ≤ R → x 0 = 0 →
        lemmaCCut n R lam a (t, x) = 1 := by
  obtain ⟨A, hA0, hAb⟩ := exists_cutLam_bounds (gaugeBump1.contDiff (n := 2))
    (fun s hs => gaugeBump1.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero]; exact le_trans (by norm_num [gaugeBump1]) hs))
    ((lemmaCZeta n R).contDiff (n := 2)) (R := 2 * (|R| + 1))
    (fun z hz => (lemmaCZeta n R).zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)) 0
  refine ⟨A, hA0, fun lam hlam a ha => ?_⟩
  obtain ⟨hs, hR, h0, hB, hT, hX, hL, hDL⟩ := hAb lam hlam
  obtain ⟨hsa, hRa, h0a, hBa, hTa, hXa, hLa, hDLa⟩ :=
    translate_cut_bounds hs hR h0 hB hT hX hL hDL a ha
  refine ⟨hsa, hRa, h0a, hBa, hTa, hXa, hLa, hDLa, fun t x ht hx hx0 => ?_⟩
  have hz : ((t, x) : ℝ × (Fin (n + 1) → ℝ)) - a = (t - a.1, x - a.2) := rfl
  have h1 : (gaugeBump1 : ℝ → ℝ) (Real.sqrt lam * (x - a.2) 0) = 1 := by
    refine gaugeBump1.one_of_mem_closedBall ?_
    simp only [Pi.sub_apply, hx0, ha, sub_zero, mul_zero, mem_closedBall, dist_self]
    norm_num [gaugeBump1]
  have h2 : (lemmaCZeta n R : ℝ × (Fin (n + 1) → ℝ) → ℝ) (t - a.1, x - a.2) = 1 := by
    refine (lemmaCZeta n R).one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    have e1 : ‖t - a.1‖ = |t - a.1| := Real.norm_eq_abs _
    have e2 : ‖x - a.2‖ = dist x a.2 := (dist_eq_norm _ _).symm
    simp only [e1, e2]
    exact max_le (by simp only [lemmaCZeta]; linarith [le_abs_self R])
      (by simp only [lemmaCZeta]; linarith [le_abs_self R])
  simp only [lemmaCCut, cutLam, hz, h1, h2, mul_one]

/-- **`η_C = 1` on the flat part of the straightening cylinder** (the `hηC` input of
`hfix_of_cyl`), for `R ≥ max(r, τ)` and the base point `a = (t₀, (0, y₀))`. -/
theorem lemmaCCut_eq_one_cyl {R lam r τ t₀ : ℝ} (hrR : r ≤ R) (hτR : τ ≤ R)
    (y₀ : EuclideanSpace ℝ (Fin n))
    (h1 : ∀ t (x : Fin (n + 1) → ℝ), |t - t₀| ≤ R → dist x (finBdry y₀) ≤ R → x 0 = 0 →
      lemmaCCut n R lam (t₀, finBdry y₀) (t, x) = 1) :
    ∀ t (x : Fin (n + 1) → ℝ), |t - t₀| ≤ τ → dist x (finBdry y₀) ≤ r → x 0 = 0 →
      lemmaCCut n R lam (t₀, finBdry y₀) (t, x) = 1 :=
  fun t x ht hx hx0 => h1 t x (ht.trans hτR) (hx.trans hrR) hx0

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The corrected flat piece bounds of one chart

Boundary piece of the bounded-domain assembly, chart-level wiring. For one chart neighbourhood
`W` meeting `∂Ω` with flattening chart data, `shallowCorrBound_of_chart` produces the depth
`δ₁`, the radius `r₀`, the straightening family, the sign `s` and the chart constants of
`ShallowCorrBounds`, with `ShallowCorrBound`. The choices are made in the order

1. the sign and the chart coefficients `V¹, V′, m` (`exists_chart_straight_bdry`);
2. a mollifier `ψ` and the straightening radii, family constants and `C`
   (`flat_piece_corr_le_famK`, no ellipticity constant yet);
3. the ellipticity constant `κ′ = κ / (1 + d² M₀²)²` of the twice transported frozen matrix and
   then `N`;
4. the chart gauge bound `B` (`exists_chartGauge`) and `C_f = max(1, ((n + 2)² + 1) B)`;
5. the oscillation tolerance `ε` and radius `δ` (`exists_osc_radius_near`);
6. the Lemma C cut-off constant `A` (`exists_lemmaCCut`), then `δ₁` and `r₀`;

and per `(ρ, Λ_χ, Λ, c₀)` the commutator coefficient bounds, `N_C`, `x = N_C A` and `λ₁`; the
box itself is `flatBox_corr_le`.

* `shallowCorrBound_of_chart`: the corrected flat piece bounds of one chart;
* `chartCorr_small_real`: the real smallness estimate fixing `ε` and `λ₁`;
* `chartCorr_small_ennreal`: the smallness condition in `ℝ≥0∞` from its real form.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening and freezing near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The smallness condition of the corrected flat piece bound in `ℝ≥0∞` from its real form. -/
theorem chartCorr_small_ennreal (Cf N : ℝ≥0) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (h : (Cf : ℝ) * N * (Cf * X + 2 * Y) ≤ 1 / 2) :
    (Cf : ℝ≥0∞) * N * (Cf * ENNReal.ofReal X + 2 * ENNReal.ofReal Y) ≤ 2⁻¹ := by
  have e : (Cf : ℝ≥0∞) * N * (Cf * ENNReal.ofReal X + 2 * ENNReal.ofReal Y) =
      ENNReal.ofReal ((Cf : ℝ) * N * (Cf * X + 2 * Y)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp
  rw [e]
  calc _ ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal h
    _ = 2⁻¹ := by rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp

/-- **The real smallness estimate.** With `M = c² N d² ≥ 0`, `ε = 1/(8(M + 1))`,
`Z = c N (c (d K + K) + 2 R B) ≥ 0` and `λ ≥ max(1, (8Z + 1)²)`:
`c N (c (d² ε + d K/√λ + K/λ) + 2 R B/√λ) ≤ 1/2`. -/
theorem chartCorr_small_real {cf Nr d' Kb R B lam : ℝ} (hcf : 0 ≤ cf) (hN : 0 ≤ Nr)
    (hd : 0 ≤ d') (hKb : 0 ≤ Kb) (hR : 0 ≤ R) (hB : 0 ≤ B) (hlam : 1 ≤ lam)
    (hlam₁ : (8 * (cf * Nr * (cf * (d' * Kb + Kb) + 2 * (R * B))) + 1) ^ 2 ≤ lam) :
    cf * Nr * (cf * (d' ^ 2 * (1 / (8 * (cf * Nr * cf * d' ^ 2 + 1))) +
        d' * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) + 2 * (R * B * (Real.sqrt lam)⁻¹)) ≤
      1 / 2 := by
  set Z := cf * Nr * (cf * (d' * Kb + Kb) + 2 * (R * B)) with hZ
  set M := cf * Nr * cf * d' ^ 2 with hM
  have hZ0 : 0 ≤ Z := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hs1 : 1 ≤ Real.sqrt lam := Real.one_le_sqrt.2 hlam
  have hsZ : 8 * Z + 1 ≤ Real.sqrt lam := Real.le_sqrt_of_sq_le hlam₁
  set q := (Real.sqrt lam)⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.2 (by linarith)
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hlq : lam⁻¹ = q * q := by
    rw [hq, ← mul_inv, Real.mul_self_sqrt (by linarith)]
  have hqZ : Z * q ≤ 1 / 8 := by
    have h1 : (8 * Z + 1) * q ≤ 1 := by
      rw [hq, ← div_eq_mul_inv, div_le_one (by linarith)]; exact hsZ
    nlinarith
  have hMe : M * (1 / (8 * (M + 1))) ≤ 1 / 8 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hkq : Kb * lam⁻¹ ≤ Kb * q := by
    rw [hlq]; exact mul_le_mul_of_nonneg_left (by nlinarith) hKb
  have e1 : cf * Nr * (cf * (d' ^ 2 * (1 / (8 * (M + 1))) + d' * Kb * q + Kb * q) +
      2 * (R * B * q)) = M * (1 / (8 * (M + 1))) + Z * q := by
    rw [hM, hZ]; ring
  have hmono : cf * Nr * (cf * (d' ^ 2 * (1 / (8 * (M + 1))) + d' * Kb * q + Kb * lam⁻¹) +
      2 * (R * B * q)) ≤ cf * Nr * (cf * (d' ^ 2 * (1 / (8 * (M + 1))) + d' * Kb * q +
      Kb * q) + 2 * (R * B * q)) := by
    have hcN : 0 ≤ cf * Nr := by positivity
    have := mul_le_mul_of_nonneg_left hkq hcf
    nlinarith
  linarith [hmono, e1]

/-- **The corrected flat piece bounds of one chart.** See the section docstring. The coefficient
hypotheses are those of the target theorem, with the bounds of `β`, `γ` in the uniform form of
`exists_chart_straight_bdry`; the conclusion is the body of `ShallowCorrBounds` for the chart
data. -/
theorem shallowCorrBound_of_chart {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩo : IsOpen Ω) {κ K θ Lc H δ : ℝ}
    (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hθ : 1 / 2 < θ ∧ θ ≤ 1) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    {a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {c : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin (n + 1) → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    {W : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hx : ∃ x ∈ W, x ∈ frontier Ω)
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {KΨ LΨ : ℝ≥0}
    {MΨ : ℝ} {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {KΦ LΦ : ℝ≥0}
    {MΦ : ℝ} {y₀ : Fin (n + 1) → ℝ} {r : ℝ}
    (hdata : IsFlatChartData p n.succ_pos Ω W Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ r₀ : ℝ, 0 < r₀ ∧
    ∃ (Fs Fst : ℝ → (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
      (DFs : ℝ → (Fin (n + 1) → ℝ) → ℝ → (Fin (n + 1) → ℝ) →
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
      (Ks Ls : ℝ≥0) (Ms Hs : ℝ),
      (∀ t₀ x₀, IsC11Family (Fs t₀ x₀) (DFs t₀ x₀) (Fst t₀ x₀) Ks Ls Ms Hs) ∧
      (∀ t₀ x₀ t x, 0 < Fs t₀ x₀ t x ⟨0, n.succ_pos⟩ ↔ 0 < x ⟨0, n.succ_pos⟩) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ C N Cf b₁ k₁ m₁ : ℝ≥0,
        ShallowCorrBound p Ω W a b c β γ Ψ DΨ LΨ Φ MΦ ⟨0, n.succ_pos⟩ y₀ r Fs Fst DFs Ls κ K s
          δ₁ r₀ C N Cf b₁ k₁ m₁ := by
  have hp1 : 1 ≤ p := hp.le
  have hpi : p ≠ ∞ := hp'.ne
  have hθ0 : 0 < θ := by linarith [hθ.1]
  obtain ⟨hr, hΨ, hDΨ, hMΨ, hantiΨ, hΦ, hDΦ, hMΦ, hantiΦ, hflat, hΦΨ, -, hWsub, hΨΦ, hTrBot,
    hTrR⟩ := hdata
  have hTr : ∀ T : WithBot ℝ, IsFlatTransport p (parabolicCyl Ω T) (neumannCyl 0 T) 0 y₀ r Ψ
      DΨ W := by
    intro T
    induction T using WithBot.recBotCoe with
    | bot => rw [HalfSpaceOblique.neumannCyl_bot]; exact hTrBot
    | coe T => exact hTrR T
  have hy₀ := abs_center_lt_of_frontier n.succ_pos hΨ hDΨ hantiΨ hflat hWsub hΨΦ hx
  -- 1. the sign and the chart coefficients
  obtain ⟨s, cV, K', L', H', Km, Lm, hs, hcV, hL', hH', hLm, hV1, hV', hc1, hm, hch⟩ :=
    exists_chart_straight_bdry hΩo hΨ hDΨ hMΨ hantiΨ hΦ hDΦ hflat hΦΨ hWsub hy₀ hθ0 hK hL0 hH
      hβK hβL hβH hγK hγL hγH hδ hobl
  have hKm : 0 ≤ Km := (abs_nonneg _).trans (hm.abs_le 0)
  have hsa : |s| ≤ 1 := by rcases hs with rfl | rfl <;> norm_num
  -- 2. mollifier, straightening, `C`
  obtain ⟨ψ, hψ, hψc, hψ0, hψ1⟩ := exists_probKernel (n := n)
  obtain ⟨rs, τ, hrs, hrs3, hτ, ⟨Ks, Ls, Ms, Hs, hfamAll⟩, C, hK'⟩ :=
    flat_piece_corr_le_famK hV1 hV' hθ.1 hH' hL' hψ hψc hψ0 hψ1 hcV hc1 hp hp'
  have hΦk : ∀ t₀ (y₁ : EuclideanSpace ℝ (Fin n)) t (x : Fin (n + 1) → ℝ),
      0 < straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁ t x 0 ↔ 0 < x 0 :=
    fun t₀ y₁ t x => straightenGlob_zero_pos_iff hψ1 hψ0 hV1 hV' hθ0 (hψ.of_le (by norm_num))
      hψc hcV hc1 rs τ t₀ y₁ t x
  -- 3. the ellipticity constant of the frozen matrix, then `N`
  have hM0Ψ : 0 ≤ MΨ := (norm_nonneg _).trans (hMΨ 0)
  have hM0Φ : 0 ≤ MΦ := (norm_nonneg _).trans (hMΦ 0)
  have hMs : 0 ≤ Ms := (hfamAll 0 0).M_nonneg
  have hHs : 0 ≤ Hs := (hfamAll 0 0).H_nonneg
  set M₀ : ℝ := max (max MΨ LΨ) (max Ms Ls) + 1 with hM₀def
  have hM₀ : 0 < M₀ := by positivity
  have hM₁ : MΨ ≤ M₀ := by
    have := le_max_left MΨ (LΨ : ℝ); have := le_max_left (max MΨ (LΨ : ℝ)) (max Ms (Ls : ℝ))
    linarith
  have hL₁ : (LΨ : ℝ) ≤ M₀ := by
    have := le_max_right MΨ (LΨ : ℝ); have := le_max_left (max MΨ (LΨ : ℝ)) (max Ms (Ls : ℝ))
    linarith
  have hM₂ : Ms ≤ M₀ := by
    have := le_max_left Ms (Ls : ℝ); have := le_max_right (max MΨ (LΨ : ℝ)) (max Ms (Ls : ℝ))
    linarith
  have hL₂ : (Ls : ℝ) ≤ M₀ := by
    have := le_max_right Ms (Ls : ℝ); have := le_max_right (max MΨ (LΨ : ℝ)) (max Ms (Ls : ℝ))
    linarith
  set κ' : ℝ := κ / (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2) ^ 2 with hκ'def
  have hden : 1 ≤ (1 + ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2) ^ 2 := by
    have : 0 ≤ ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * M₀ ^ 2 := by positivity
    nlinarith
  have hκ' : 0 < κ' ∧ κ' < 1 := ⟨div_pos hκ.1 (by linarith),
    (div_le_self hκ.1.le hden).trans_lt hκ.2⟩
  obtain ⟨N, hN⟩ := hK' hκ'
  -- 4. the chart gauge
  obtain ⟨ψg, hψg, hψgc, -, hψg1⟩ := exists_probabilityKernel (E := Fin n → ℝ)
  have hψg2 : ContDiff ℝ 2 ψg := hψg.of_le (by norm_num)
  obtain ⟨B, hB0, hgauge⟩ := exists_chartGauge hθ.1 hKm hH hLm hψg2 hψgc hψg1
  set Cf' : ℝ≥0 := max 1 (((((n : ℝ) + 1 + 1) ^ 2 + 1) * B).toNNReal) with hCf'
  have hCfe : (Cf' : ℝ≥0∞) = max 1 (ENNReal.ofReal ((((n : ℝ) + 1 + 1) ^ 2 + 1) * B)) := by
    rw [hCf', ENNReal.coe_max]; rfl
  have hCf1 : (1 : ℝ≥0∞) ≤ Cf' := by rw [hCfe]; exact le_max_left _ _
  have hCfB : ENNReal.ofReal B ≤ Cf' := by rw [hCfe]; exact ofReal_le_chartGauge_Cf hB0
  have hcf1 : (1 : ℝ) ≤ Cf' := by exact_mod_cast le_max_left (1 : ℝ≥0) _
  -- 5. the oscillation radius
  have h₁ := isC11Family_const hΨ hDΨ hMΨ hantiΨ
  obtain ⟨C₂, hC₂, hD⟩ := norm_straightenGlobD_sub_le hV1 hV' hθ.1.le hH' hL' hψ hψc hψ1
  set Kb' : ℝ := max K (((n + 1 : ℕ) : ℝ) * ((((n + 1 : ℕ) : ℝ) * ((K + 0 +
      ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
        (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * (LΨ : ℝ) ^ 2) * KΨ)) * LΨ) + Hs +
      ((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) *
        (((n + 1 : ℕ) : ℝ) * (n + 1 : ℕ) * (κ⁻¹ * (LΨ : ℝ) ^ 2) * (Ls : ℝ) ^ 2) * Ks)) * Ls))
    with hKb'
  have hKb0 : 0 ≤ Kb' := hK.trans (le_max_left _ _)
  set εo : ℝ := 1 / (8 * ((Cf' : ℝ) * N * Cf' * ((n + 1 : ℕ) : ℝ) ^ 2 + 1)) with hεo
  have hεo0 : 0 < εo := by positivity
  have hKA : ∀ w ∈ parabolicCyl Ω ⊥, ∀ i j, |a w i j| ≤ κ⁻¹ := fun w hw i j =>
    abs_entry_le_of_ell hκ.1 (ha_symm w hw) (ha_ell w hw) i j
  obtain ⟨δo, hδo, hosc⟩ := exists_osc_radius_near h₁ (fun _ _ _ => rfl) ha_uc
    (inv_nonneg.2 hκ.1.le) hKA (L₂ := Ls) hMs hHs hC₂ hθ0 hεo0
  -- 6. the Lemma C cut-off, `δ₁`, `r₀`
  obtain ⟨A', hA', hLC⟩ := exists_lemmaCCut (n := n) (max rs τ)
  set Xg : ℝ := min (min (1 / 8) (rs / 2)) δo with hXg
  have hXg0 : 0 < Xg := lt_min (lt_min (by norm_num) (by linarith)) hδo
  have hLs0 : (0 : ℝ) ≤ Ls := Ls.coe_nonneg
  set δ₁ : ℝ := min (Xg / (2 * (Ls + 1))) (r / 4) with hδ₁
  set r₀ : ℝ := min (min (τ / 2) (1 / 16)) (min (δo / 2) (Xg / (4 * (Ls * MΦ + 1))))
    with hr₀
  have hδ₁0 : 0 < δ₁ := lt_min (by positivity) (by linarith)
  have hr₀0 : 0 < r₀ := lt_min (lt_min (by linarith) (by norm_num)) (lt_min (by linarith)
    (by positivity))
  set η : ℝ := min (r / 4) (δo / (MΨ + 1)) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  refine ⟨δ₁, hδ₁0, r₀, hr₀0,
    fun t₀ x₀ => straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
      (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀
      (WithLp.toLp 2 (Fin.tail (Φ x₀))),
    fun t₀ x₀ => straightenGlobT ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
      (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀
      (WithLp.toLp 2 (Fin.tail (Φ x₀))),
    fun t₀ x₀ => straightenGlobD ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
      (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀
      (WithLp.toLp 2 (Fin.tail (Φ x₀))),
    Ks, Ls, Ms, Hs, fun t₀ x₀ => hfamAll t₀ _, fun t₀ x₀ t x => hΦk t₀ _ t x, s, hs, C, N, Cf',
    ((n + 3) * B).toNNReal, (1 + κ'⁻¹).toNNReal,
    (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B).toNNReal, ?_⟩
  intro ρ hρ hρr Λχ hΛχ Λ hΛ c₀ hc₀
  -- per `(ρ, Λ_χ, Λ, c₀)`: the commutator coefficient bounds and `N_C`
  have hr4 : 0 < r / 4 := by linarith
  have hKM : 0 ≤ ((n + 1 : ℕ) : ℝ) * (K * Λ) := by positivity
  have hHM : 0 ≤ ((n + 1 : ℕ) : ℝ) * (H * Λ + K * (2 * Λ)) := by positivity
  have hLM : 0 ≤ ((n + 1 : ℕ) : ℝ) * (Lc * Λ + K * (((n + 1 : ℕ) : ℝ) * Λ)) * eucC (n + 1) * MΨ +
      ((n + 1 : ℕ) : ℝ) * (K * Λ) * (r / 4)⁻¹ := by
    have : 0 ≤ eucC (n + 1) := by unfold eucC; positivity
    positivity
  obtain ⟨NC, hNC0, hNC⟩ := hN hKM hHM hLM hψg2 hψgc hψg1
  set R' : ℝ := robinDeltaConst n κ' with hR'
  have hR'0 : 0 ≤ R' := robinDeltaConst_nonneg n hκ'.1
  set Z : ℝ := (Cf' : ℝ) * N * ((Cf' : ℝ) * (((n + 1 : ℕ) : ℝ) * Kb' + Kb') + 2 * (R' * B))
    with hZ
  refine ⟨NC * A', mul_nonneg hNC0 hA', ((8 * Z + 1) ^ 2).toNNReal, ?_⟩
  intro t₀ x₀ S₀ hS₀ hSW hδx hMρ φ hφ χ hχ hχ1 T lam hlam hlam₁ u ut ux uxx hu g gt gx hg hB
  have hlamZ : (8 * Z + 1) ^ 2 ≤ lam := (Real.le_coe_toNNReal _).trans hlam₁
  -- the geometry of the box
  have hρτ : 2 * ρ ≤ τ := by
    linarith [(hρr.trans ((min_le_left _ _).trans (min_le_left _ _)) : ρ ≤ τ / 2)]
  have hρ8 : 2 * ρ ≤ 1 / 8 := by
    linarith [(hρr.trans ((min_le_left _ _).trans (min_le_right _ _)) : ρ ≤ 1 / 16)]
  have hρδ : 2 * ρ ≤ δo := by
    linarith [(hρr.trans ((min_le_right _ _).trans (min_le_left _ _)) : ρ ≤ δo / 2)]
  have hρX : ρ ≤ Xg / (4 * (Ls * MΦ + 1)) :=
    hρr.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδx' : |Φ x₀ 0| ≤ δ₁ := hδx
  have hδX : |Φ x₀ 0| ≤ Xg / (2 * (Ls + 1)) := hδx'.trans (min_le_left _ _)
  have hδr : |Φ x₀ 0| ≤ r / 4 := hδx'.trans (min_le_right _ _)
  have hgeo : (Ls : ℝ) * (MΦ * (2 * ρ) + |Φ x₀ 0|) ≤ Xg := by
    have h1 : (Ls * MΦ + 1) * (2 * ρ) ≤ Xg / 2 := by
      rw [le_div_iff₀ (by positivity)] at hρX
      linarith [show (Ls * MΦ + 1) * (2 * ρ) = ρ * (4 * (Ls * MΦ + 1)) / 2 by ring]
    have h2 : (Ls + 1) * |Φ x₀ 0| ≤ Xg / 2 := by
      rw [le_div_iff₀ (by positivity)] at hδX
      linarith [show (Ls + 1) * |Φ x₀ 0| = |Φ x₀ 0| * (2 * (Ls + 1)) / 2 by ring]
    have h3 : 0 ≤ |Φ x₀ 0| := abs_nonneg _
    have e : (Ls * MΦ + 1) * (2 * ρ) + (Ls + 1) * |Φ x₀ 0| -
        (Ls : ℝ) * (MΦ * (2 * ρ) + |Φ x₀ 0|) = 2 * ρ + |Φ x₀ 0| := by ring
    linarith
  have hX8 : Xg ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hXrs : Xg ≤ rs / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hXδ : Xg ≤ δo := min_le_right _ _
  have hηr : η + |Φ x₀ 0| < 3 * r / 4 := by
    have : η ≤ r / 4 := min_le_left _ _
    linarith
  have hηδ : MΨ * η ≤ δo := by
    have h1 : η ≤ δo / (MΨ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by linarith)] at h1
    linarith [show η * (MΨ + 1) = MΨ * η + η by ring, hη]
  -- the anchor
  set y₁ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.tail (Φ x₀)) with hy₁
  have hfixA : ∀ t, |t - t₀| ≤ τ →
      straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
        (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁ t (finBdry y₁) =
        finBdry y₁ := fun t ht => straightenGlob_fix_anchor hrs y₁ t ht
  have hz₀fix : timeMap (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
      (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) (t₀, finBdry y₁) =
      (t₀, finBdry y₁) := Prod.ext rfl (hfixA t₀ (by simp [hτ.le]))
  obtain ⟨hgs, hgR, hg0, -, hgm⟩ := hgauge (t₀, finBdry y₁) (finBdry_zero y₁)
  obtain ⟨hgB, hgBn⟩ := hgm hm
  obtain ⟨hsC, hRC, h0C, hBC, hTC, hXC, hLC', hDLC, h1C⟩ := hLC lam hlam (t₀, finBdry y₁)
    (finBdry_zero y₁)
  have hS₀2 : S₀ ⊆ closedBox t₀ x₀ (2 * ρ) := fun z hz =>
    ⟨(hS₀ hz).1.trans (by linarith), (hS₀ hz).2.trans (by linarith)⟩
  have hχ0 : ∀ z, z ∉ closedBox t₀ x₀ (2 * ρ) → χ z = 0 := fun z hz =>
    eq_zero_of_abs_le_indicator (hχ.2 z).1 hz
  have hsm := chartCorr_small_real (cf := Cf') (Nr := N) (d' := ((n + 1 : ℕ) : ℝ)) (Kb := Kb')
    (R := R') (B := B) (by positivity) N.coe_nonneg (by positivity) hKb0 hR'0 hB0 hlam hlamZ
  refine flatBox_corr_le hp hp' hΩo hκ.1 hK ha_symm ha_ell ha_uc hb_meas hb_bdd hc_meas hc_bdd
    hΨ hDΨ hMΨ hantiΨ hΦ hMΦ hr hflat hΦΨ hWsub hΨΦ hTr (hfamAll t₀ y₁) (hΦk t₀ y₁) hθ.1
    (hNC t₀ y₁) hM₀ hM₁ hL₁ hM₂ hL₂ hρ hc₀ hΛ hS₀ hSW hφ hχ rfl hrs hρτ hρ8
    (hgeo.trans hX8) (hgeo.trans hXrs) hfixA
    (fun t x ht hx hx0 => straightenGlob_bdry_fix hrs y₁ ht hx hx0) hεo0.le hρδ
    (hgeo.trans hXδ) (fun z ht hz => ?_) (fun w₁ hw₁ hd z hz hzS hJ => hosc (hfamAll t₀ y₁)
      (t₀, finBdry y₁) hz₀fix w₁ hw₁ hd z hz hzS hJ) hη hηr hηδ hψg2 hψgc hψg1 hm hH hLm hgs
    hgR hg0 hgB hgBn hCf1 hCfB hCfe.ge (isBoundaryCoeff_commGlob hΩo hΨ hMΨ hflat hr4
      (by linarith) (by linarith) hθ0 hθ.2 hK hL0 hH hβK hβL hβH hφ hΛ hsa) T hlam hA' hsC hRC
    h0C hBC hTC hXC hLC' hDLC
    (fun t x ht hx hx0 => h1C t x (ht.trans (le_max_right _ _)) (hx.trans (le_max_left _ _))
      hx0) hu hg s
    (fun {v vt vx vxx} hv hvdef hcyl => hch (hψ.of_le (by norm_num)) hψc hψ1 hrs y₁
      (hfamAll t₀ y₁) (hΦk t₀ y₁) hp1 hpi T hB hφ.1 hS₀ hS₀2 (fun z hz => hχ1 z (hS₀ hz)) hχ0
      hSW hv hvdef hcyl)
    (le_max_left _ _) (le_max_right _ _)
    (chartCorr_small_ennreal Cf' N (by positivity) (by positivity) ?_)
  · -- the Hölder bound of `D_xΦ̃` at the anchor
    have h := hD rs τ t₀ y₁ z.1 z.2 hrs hrs3 ht hz
    rw [straightenGlobD_anchor hrs hτ.le y₁]
    simpa using h
  · exact hsm

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The estimate input `hest` from the hypotheses of the target theorem

Boundary piece of the bounded-domain assembly, final wiring of the a-priori estimate.

* `shallowCorrBounds_of_frozen`: the corrected flat piece bounds of all charts
  (`ShallowCorrBounds`, with the ellipticity constant `κ` and the bound `K` of the target
  theorem) from the hypotheses of `parabolic_obliqueRobin_W12p`. The Lipschitz and Hölder
  constants of the components of `β` and of `γ` are summed into common constants; then every
  chart is `shallowCorrBound_of_chart`.
* `obliqueEstimate_of_frozen`: the input `hest` of `parabolic_obliqueRobin_W12p_of_inputs`
  from the hypotheses of the target theorem alone (`obliqueEstimate_of_shallow_corr`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening and freezing near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov TauCeti.PDE
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

/-- **The corrected flat piece bounds from the hypotheses of the target theorem.** The binders
are those of `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`. -/
theorem shallowCorrBounds_of_frozen (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|) :
    ShallowCorrBounds p hd Ω a b c β γ κ K := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  choose Lb hLb using hβ_lipx
  choose Hb hHb using hβ_holt
  obtain ⟨Lg, hLg⟩ := hγ_lipx
  obtain ⟨Hg, hHg⟩ := hγ_holt
  have hs0 : ∀ (f : Fin (n + 1) → ℝ≥0), 0 ≤ ∑ i, (f i : ℝ) := fun f =>
    Finset.sum_nonneg fun i _ => (f i).2
  have hs1 : ∀ (f : Fin (n + 1) → ℝ≥0) (i : Fin (n + 1)), (f i : ℝ) ≤ ∑ i, (f i : ℝ) :=
    fun f i => Finset.single_le_sum (f := fun i => (f i : ℝ)) (fun j _ => (f j).2)
      (Finset.mem_univ i)
  have hpow : ∀ t s : ℝ, 0 ≤ |t - s| ^ θ := fun t s => Real.rpow_nonneg (abs_nonneg _) _
  intro W _ _ hx Ψ DΨ KΨ LΨ MΨ Φ DΦ KΦ LΦ MΦ y₀ r hdata
  exact shallowCorrBound_of_chart hp hp' hΩ.isOpen hκ hK hθ
    (add_nonneg (hs0 Lb) Lg.2) (add_nonneg (hs0 Hb) Hg.2) ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd
    (fun k t x hx => hβ_bdd k _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun k t x hx y hy => (hLb k t x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (hs1 Lb k) Lg.2) dist_nonneg))
    (fun k t s x hx => (hHb k t s x hx).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (hs1 Hb k) Hg.2) (hpow t s)))
    (fun t x hx => hγ_bdd _ (mem_closure_parabolicCyl_bot (by simpa using hx)))
    (fun t x hx y hy => (hLg t x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Lb)) dist_nonneg))
    (fun t s x hx => (hHg t s x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hs0 Hb)) (hpow t s)))
    hδ hobl hx hdata

/-- **The input `hest` of `parabolic_obliqueRobin_W12p_of_inputs` from the hypotheses of the
target theorem.** The binders are those of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`. -/
theorem obliqueEstimate_of_frozen (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsC11Domain hd Ω)
    {κ K δ θ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ ∧ θ ≤ 1)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|) :
    ∃ lam1 : ℝ, 0 < lam1 ∧ ∃ N : ℝ≥0, ∀ T : WithBot ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ObliqueEstimate p (parabolicCyl Ω T) a b c β γ lam N :=
  obliqueEstimate_of_shallow_corr d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc
    hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl
    (shallowCorrBounds_of_frozen d hd hp hp' hΩ hκ hK hδ hθ a b c β γ ha_symm ha_ell ha_uc
      hb_meas hb_bdd hc_meas hc_bdd hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt hγ_bdd hobl)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
