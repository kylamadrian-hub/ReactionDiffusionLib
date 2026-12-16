/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.NormBoundT
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.TransformedEquationT
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.HasLift
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceModelGrad
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenGlobInv
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenTransport

/-!
# Transport and freezing for the boundary piece

Weighted norms and the equation under a time-dependent change of variables, and the boundary
piece with frozen principal coefficients and the model estimate.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The `λ`-weighted `W^{1,2}_p` norm under a time-dependent change of variables
* Two-sided weighted norm comparison under the globalised straightening map
* Transport of the equation and of its `L_p` norm under a time-dependent change of variables
* The boundary piece of the a-priori estimate, conditional on the model estimate
* Freezing the principal coefficients and the model estimate on `{t > T, x_0 > 0}`
* The boundary piece on `Q_T = {t > T, x_0 > 0}` with the model estimate and freezing supplied

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The `λ`-weighted `W^{1,2}_p` norm under a time-dependent change of variables

For `λ ≥ 1` and the weighted norm
`‖u‖_{W,λ} = ‖u_t‖ + Σ_{ij}‖D_{ij}u‖ + √λ Σ_i‖D_i u‖ + λ‖u‖` (`BoundaryStraightening.wNormLam`), and
`Ψ(t, x) = (t, Φ(t, x))` with `IsC11Family Φ DΦ Φt K L M H`,

`‖u ∘ Ψ‖_{W,λ}(Ψ⁻¹Ω) ≤ L^{d/p} (2 + d H + d M + d²(M² + K)) ‖u‖_{W,λ}(Ω)`

(`wNormLam_chainT_le`). The lower-order terms created by the chain rule (the drift
`Σ_k D_k u ∂_tΦ^k` and `Σ_k D_k u D_{ij}Φ^k`) are absorbed using `‖Du‖ ≤ √λ ‖Du‖` for `λ ≥ 1`,
so the constant does not depend on `λ`. Applied to the inverse family it gives the reverse
inequality.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.4 (flattening of the boundary, partitions of unity; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **The weighted norm under a time-dependent change of variables** (`λ ≥ 1`). -/
theorem wNormLam_chainT_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) {lam : ℝ} (hlam : 1 ≤ lam) :
    wNormLam p (timeMap Φ ⁻¹' Ω) lam (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
        (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (2 + d * (H.toNNReal : ℝ≥0∞) + d * (M.toNNReal : ℝ≥0∞) +
          d * d * ((M.toNNReal : ℝ≥0∞) * (M.toNNReal : ℝ≥0∞) + (K : ℝ≥0∞))) *
        wNormLam p Ω lam u ut ux uxx := by
  obtain ⟨hu1, hu2, hu3, hu4, -⟩ := hu
  set C : ℝ≥0∞ := ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal
  set M' : ℝ≥0 := M.toNNReal
  set H' : ℝ≥0 := H.toNNReal
  set μ := volume.restrict Ω
  set μ' := volume.restrict (timeMap Φ ⁻¹' Ω)
  set W := wNormLam p Ω lam u ut ux uxx
  set S1 := ∑ k, eLpNorm (ux k) p μ
  set S2 := ∑ k, ∑ l, eLpNorm (uxx k l) p μ
  have hsq : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have hW1 : eLpNorm ut p μ ≤ W := by
    simp only [W, wNormLam]
    exact le_add_right (le_add_right (le_add_right le_rfl))
  have hW2 : S2 ≤ W := by
    simp only [W, wNormLam]
    exact le_add_right (le_add_right (le_add_left le_rfl))
  have hW3' : ENNReal.ofReal (Real.sqrt lam) * S1 ≤ W := by
    simp only [W, wNormLam]
    exact le_add_right (le_add_left le_rfl)
  have hW3 : S1 ≤ W := (le_mul_of_one_le_left zero_le hsq).trans hW3'
  have hW4 : ENNReal.ofReal lam * eLpNorm u p μ ≤ W := by
    simp only [W, wNormLam]; exact le_add_left le_rfl
  have hdP : ∀ i k z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ))| ≤ M' := fun i k z =>
    (abs_dPhi_le (hfam.norm_deriv_le z.1) i k z.2).trans (Real.le_coe_toNNReal M)
  have hdPP : ∀ i j k l z, |dPhiT DΦ i k (z : ℝ × (Fin d → ℝ)) * dPhiT DΦ j l z| ≤
      (M' * M' : ℝ≥0) := fun i j k l z => by
    rw [abs_mul, NNReal.coe_mul]
    exact mul_le_mul (hdP i k z) (hdP j l z) (abs_nonneg _) M'.coe_nonneg
  have hd2 : ∀ i j k z, |d2PhiT DΦ i j k (z : ℝ × (Fin d → ℝ))| ≤ K := fun i j k z =>
    abs_d2Phi_le (hfam.lipschitz_deriv z.1) i j k z.2
  have hdPm : ∀ i k, Measurable fun z : ℝ × (Fin d → ℝ) => dPhiT DΦ i k z := fun i k =>
    ((continuous_apply k).comp (hfam.continuous_deriv.clm_apply continuous_const)).measurable
  have hdPPm : ∀ i j k l, Measurable fun z : ℝ × (Fin d → ℝ) =>
      dPhiT DΦ i k z * dPhiT DΦ j l z := fun i j k l => (hdPm i k).mul (hdPm j l)
  have hTB : ∀ k z, |Φt (z : ℝ × (Fin d → ℝ)).1 z.2 k| ≤ H' := fun k z =>
    ((norm_le_pi_norm _ k).trans (hfam.norm_time_le _ _)).trans (Real.le_coe_toNNReal H)
  have hTm : ∀ k, Measurable fun z : ℝ × (Fin d → ℝ) => Φt z.1 z.2 k := fun k =>
    (measurable_pi_apply k).comp hfam.measurable_time
  -- time derivative
  have P1 : eLpNorm (chainDTT ut ux Φ Φt) p μ' ≤ C * W + d * (H' * (C * W)) := by
    have e : chainDTT ut ux Φ Φt = (fun z => ut (timeMap Φ z)) +
        ∑ k, fun z => ux k (timeMap Φ z) * Φt z.1 z.2 k := by
      funext z; simp [chainDTT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · exact (hfam.eLpNorm_comp_le hΩ hp hu2.aestronglyMeasurable).trans
        (mul_le_mul_of_nonneg_left hW1 zero_le)
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * Φt z.1 z.2 k) p μ'
          ≤ ∑ _k : Fin d, (H' : ℝ≥0∞) * (C * W) := Finset.sum_le_sum fun k _ =>
            (eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable (hTm k)
              (hTB k)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                ((Finset.single_le_sum (f := fun k => eLpNorm (ux k) p μ)
                  (fun _ _ => zero_le) (Finset.mem_univ k)).trans hW3) zero_le) zero_le)
        _ = d * (H' * (C * W)) := by simp
  -- first derivatives: `√λ Σ_i ‖D_i(u ∘ Ψ)‖ ≤ d M' C (√λ S1)`
  have PX : ∀ i, eLpNorm (chainDXT ux Φ DΦ i) p μ' ≤ M' * (C * S1) := by
    intro i
    have e : chainDXT ux Φ DΦ i = ∑ k, fun z => ux k (timeMap Φ z) * dPhiT DΦ i k z := by
      funext z; simp [chainDXT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le hp1).trans ?_
    calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * dPhiT DΦ i k z) p μ'
        ≤ ∑ k, (M' : ℝ≥0∞) * (C * eLpNorm (ux k) p μ) := Finset.sum_le_sum fun k _ =>
          eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable (hdPm i k) (hdP i k)
      _ = M' * (C * S1) := by rw [Finset.mul_sum, Finset.mul_sum]
  -- second derivatives
  have PXX : ∀ i j, eLpNorm (chainDXXT ux uxx Φ DΦ i j) p μ' ≤
      (M' * M' : ℝ≥0) * (C * W) + K * (C * W) := by
    intro i j
    have e : chainDXXT ux uxx Φ DΦ i j =
        (∑ k, ∑ l, fun z => uxx k l (timeMap Φ z) *
          (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) +
        ∑ k, fun z => ux k (timeMap Φ z) * d2PhiT DΦ i j k z := by
      funext z; simp [chainDXXT, Finset.sum_apply]
    rw [e]
    refine (eLpNorm_add_le hp1).trans (add_le_add ?_ ?_)
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (∑ l, fun z => uxx k l (timeMap Φ z) *
            (dPhiT DΦ i k z * dPhiT DΦ j l z : ℝ)) p μ'
          ≤ ∑ k, ∑ l, ((M' * M' : ℝ≥0) : ℝ≥0∞) * (C * eLpNorm (uxx k l) p μ) :=
            Finset.sum_le_sum fun k _ => (eLpNorm_sum_le hp1).trans
              (Finset.sum_le_sum fun l _ => eLpNorm_comp_mul_leT hfam hΩ hp
                (hu4 k l).aestronglyMeasurable (hdPPm i j k l) (hdPP i j k l))
        _ = (M' * M' : ℝ≥0) * (C * S2) := by
            simp only [S2, Finset.mul_sum]
        _ ≤ (M' * M' : ℝ≥0) * (C * W) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW2 zero_le) zero_le
    · refine (eLpNorm_sum_le hp1).trans ?_
      calc ∑ k, eLpNorm (fun z => ux k (timeMap Φ z) * d2PhiT DΦ i j k z) p μ'
          ≤ ∑ k, (K : ℝ≥0∞) * (C * eLpNorm (ux k) p μ) := Finset.sum_le_sum fun k _ =>
            eLpNorm_comp_mul_leT hfam hΩ hp (hu3 k).aestronglyMeasurable
              (measurable_d2PhiT hfam i j k) (hd2 i j k)
        _ = K * (C * S1) := by rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ K * (C * W) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW3 zero_le) zero_le
  -- zeroth order
  have P0 : ENNReal.ofReal lam * eLpNorm (fun z => u (timeMap Φ z)) p μ' ≤ C * W := by
    calc ENNReal.ofReal lam * eLpNorm (fun z => u (timeMap Φ z)) p μ'
        ≤ ENNReal.ofReal lam * (C * eLpNorm u p μ) :=
          mul_le_mul_of_nonneg_left (hfam.eLpNorm_comp_le hΩ hp hu1.aestronglyMeasurable)
            zero_le
      _ = C * (ENNReal.ofReal lam * eLpNorm u p μ) := by ring
      _ ≤ C * W := mul_le_mul_of_nonneg_left hW4 zero_le
  have PXs : ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (chainDXT ux Φ DΦ i) p μ' ≤
      d * (M' * (C * W)) := by
    calc ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (chainDXT ux Φ DΦ i) p μ'
        ≤ ENNReal.ofReal (Real.sqrt lam) * ∑ _i : Fin d, (M' : ℝ≥0∞) * (C * S1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => PX i) zero_le
      _ = d * (M' * (C * (ENNReal.ofReal (Real.sqrt lam) * S1))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ d * (M' * (C * W)) := by gcongr
  unfold wNormLam
  calc _ ≤ (C * W + d * (H' * (C * W))) +
        ∑ _i : Fin d, ∑ _j : Fin d, ((M' * M' : ℝ≥0) * (C * W) + K * (C * W)) +
        d * (M' * (C * W)) + C * W :=
        add_le_add (add_le_add (add_le_add P1 (Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => PXX i j)) PXs) P0
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.coe_mul]
      ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Two-sided weighted norm comparison under the globalised straightening map

For a time-dependent `C^{1,1}` family `Φ` preserving `halfCyl k` whose inverse family is again
`C^{1,1}` and preserves `halfCyl k`, the weighted norms `‖·‖_{W,λ}` (`λ ≥ 1`) of `u` and of
`u ∘ Ψ` on `halfCyl k` are comparable in both directions:
* `wNormLam_comp_le_halfCyl`: `‖u ∘ Ψ‖_{W,λ} ≤ C ‖u‖_{W,λ}`;
* `wNormLam_le_comp_halfCyl`: `‖u‖_{W,λ} ≤ C′ ‖u ∘ Ψ‖_{W,λ}`, where `u` carries its own Sobolev
  derivatives (uniqueness of Sobolev derivatives identifies them with the chain-rule derivatives
  of `(u ∘ Ψ) ∘ Ψ⁻¹ = u`).
* `exists_straightenGlob_wNormLam_equiv`: for the globalised straightening map, with one constant
  for all base points and all `λ ≥ 1`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Definition 2.2.1 and §8.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The constant of `wNormLam_chainT_le`. -/
noncomputable def wConst (d : ℕ) (p : ℝ≥0∞) (K L : ℝ≥0) (M H : ℝ) : ℝ≥0∞ :=
  ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
    (2 + d * (H.toNNReal : ℝ≥0∞) + d * (M.toNNReal : ℝ≥0∞) +
      d * d * ((M.toNNReal : ℝ≥0∞) * (M.toNNReal : ℝ≥0∞) + (K : ℝ≥0∞)))

theorem wConst_ne_top (d : ℕ) (p : ℝ≥0∞) (K L : ℝ≥0) (M H : ℝ) : wConst d p K L M H ≠ ∞ := by
  unfold wConst
  refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top)) ?_
  finiteness

/-- Forward comparison on `halfCyl k`. -/
theorem wNormLam_comp_le_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    wNormLam p (halfCyl k) lam (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
        (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) ≤
      wConst d p K L M H * wNormLam p (halfCyl k) lam u ut ux uxx := by
  have h := wNormLam_chainT_le hp1 hp (measurableSet_halfCyl k) hu hfam hlam
  rwa [preimage_timeMap_halfCyl hΦk] at h

/-- `wNormLam` only depends on the a.e. classes of the derivatives. -/
theorem wNormLam_congr_ae {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {u ut ut' : ℝ × (Fin d → ℝ) → ℂ} {ux ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ut =ᵐ[volume.restrict Ω] ut' ∧ (∀ i, ux i =ᵐ[volume.restrict Ω] ux' i) ∧
      ∀ i j, uxx i j =ᵐ[volume.restrict Ω] uxx' i j) :
    wNormLam p Ω lam u ut ux uxx = wNormLam p Ω lam u ut' ux' uxx' := by
  obtain ⟨h1, h2, h3⟩ := h
  have e2 : ∀ i, eLpNorm (ux i) p (volume.restrict Ω) = eLpNorm (ux' i) p (volume.restrict Ω) :=
    fun i => eLpNorm_congr_ae (h2 i)
  have e3 : ∀ i j, eLpNorm (uxx i j) p (volume.restrict Ω) =
      eLpNorm (uxx' i j) p (volume.restrict Ω) := fun i j => eLpNorm_congr_ae (h3 i j)
  simp only [wNormLam, eLpNorm_congr_ae h1, e2, e3]

/-- Backward comparison on `halfCyl k`: `‖u‖_{W,λ} ≤ C′ ‖u ∘ Ψ‖_{W,λ}`, the constant being
that of the inverse family. -/
theorem wNormLam_le_comp_halfCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) {Φ Φt Ψ Ψt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ DΨ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L K' L' : ℝ≥0}
    {M H M' H' : ℝ} (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k)
    (hinv : IsC11Family Ψ DΨ Ψt K' L' M' H') (hΨk : ∀ t y, 0 < Ψ t y k ↔ 0 < y k)
    (hΦΨ : ∀ t y, Φ t (Ψ t y) = y) {lam : ℝ} (hlam : 1 ≤ lam) :
    wNormLam p (halfCyl k) lam u ut ux uxx ≤
      wConst d p K' L' M' H' * wNormLam p (halfCyl k) lam (fun z => u (timeMap Φ z))
        (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) := by
  have hv := IsW12pSobolev.comp_timeMap_halfCyl hp1 hp hu hfam hΦk
  have hw := IsW12pSobolev.comp_timeMap_halfCyl hp1 hp hv hinv hΨk
  have hid : (fun z => (fun z => u (timeMap Φ z)) (timeMap Ψ z)) = u := by
    funext z; simp [timeMap, hΦΨ]
  rw [hid] at hw
  rw [wNormLam_congr_ae (IsW12pSobolev.ae_eq hp1 (isOpen_halfCyl k) hu hw)]
  have h := wNormLam_comp_le_halfCyl hp1 hp hv hinv hΨk hlam
  rwa [hid] at h

/-- **Two-sided weighted comparison for the globalised straightening map**, with one constant
for every base point and every `λ ≥ 1`. -/
theorem exists_straightenGlob_wNormLam_equiv {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C : ℝ≥0, ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
      ∀ lam : ℝ, 1 ≤ lam → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (halfCyl 0) u ut ux uxx →
        wNormLam p (halfCyl 0) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) ≤
          C * wNormLam p (halfCyl 0) lam u ut ux uxx ∧
        wNormLam p (halfCyl 0) lam u ut ux uxx ≤
          C * wNormLam p (halfCyl 0) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, K₁, L₁, K₂, L₂, M₁, H₁, M₂, H₂, hfam⟩ :=
    exists_isC11Family_straightenGlob_inv hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set C : ℝ≥0 := (max (wConst (n + 1) p K₁ L₁ M₁ H₁) (wConst (n + 1) p K₂ L₂ M₂ H₂)).toNNReal
  have hC1 : wConst (n + 1) p K₁ L₁ M₁ H₁ ≤ C := by
    rw [ENNReal.coe_toNNReal (max_ne_top (wConst_ne_top _ _ _ _ _ _) (wConst_ne_top _ _ _ _ _ _))]
    exact le_max_left _ _
  have hC2 : wConst (n + 1) p K₂ L₂ M₂ H₂ ≤ C := by
    rw [ENNReal.coe_toNNReal (max_ne_top (wConst_ne_top _ _ _ _ _ _) (wConst_ne_top _ _ _ _ _ _))]
    exact le_max_right _ _
  refine ⟨r, τ, hr0, hr3, hτ0, C, fun t₀ y₀ lam hlam u ut ux uxx hu => ?_⟩
  obtain ⟨hF, hI, hΦΨ, -, hk', -⟩ := hfam t₀ y₀
  have hk := straightenGlob_zero_pos_iff hψ1 hψ0 hV hV' hθ0 hψ' hψc hc0 hc r τ t₀ y₀
  exact ⟨(wNormLam_comp_le_halfCyl hp1 hp hu hF hk hlam).trans (by gcongr),
    (wNormLam_le_comp_halfCyl hp1 hp hu hF hk hI hk' hΦΨ hlam).trans (by gcongr)⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Transport of the equation and of its `L_p` norm under a time-dependent change of variables

Let `Ψ(t, x) = (t, Φ(t, x))` with `IsC11Family Φ DΦ Φt K L M H`, and let `a, b, c` be
coefficients on the side of `w = u ∘ Ψ`. Suppose the coefficients `A, B, C` on the side of `u`
satisfy `A(Ψ z)^{kl} = Σ_{ij} a^{ij}(z) D_iΦ^k D_jΦ^l` (`transA`),
`B(Ψ z) = b̃(z) + ∂_tΦ(z)` with `b̃^k = Σ_i b^i D_iΦ^k + Σ_{ij} a^{ij} D_jD_iΦ^k` (`transB`,
`transBT`) and `C(Ψ z) = c(z)`. Then, pointwise, the operator of `w` at `z` equals the operator
of `u` at `Ψ z` (`chain_operator_comp`), hence
* `eLpNorm_chain_operator_le`: `‖w_t + a D²w + b Dw + c w‖_{L_p(Ψ⁻¹Ω)} ≤
  L^{d/p} ‖u_t + A D²u + B Du + C u‖_{L_p(Ω)}`;
* `ae_chain_operator_eq`: if `u_t + A D²u + B Du + C u = f` a.e. in `Ω`, then
  `w_t + a D²w + b Dw + c w = f ∘ Ψ` a.e. in `Ψ⁻¹Ω`.
Applied to the inverse family they give the reverse direction.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (equations near the boundary after flattening; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The general second-order operator `u_t + A D²u + B Du + C u`. -/
noncomputable def genOp (A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (B : Fin d → ℝ × (Fin d → ℝ) → ℂ) (C : ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ut z + ((∑ i, ∑ j, A i j z * uxx i j z) + ∑ i, B i z * ux i z) + C z * u z

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
  {a A : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {b B : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {c C : ℝ × (Fin d → ℝ) → ℂ} {u ut : ℝ × (Fin d → ℝ) → ℂ}
  {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {K L : ℝ≥0} {M H : ℝ}

/-- Pointwise: the operator of `w = u ∘ Ψ` equals the transformed operator of `u` at `Ψ z`. -/
theorem chain_operator_comp
    (hA : ∀ z k l, A k l (timeMap Φ z) =
      transA (fun i j => a i j z) (fun i k => dPhiT DΦ i k z) k l)
    (hB : ∀ z k, B k (timeMap Φ z) = transBT (fun i j => a i j z) (fun i => b i z)
      (fun i k => dPhiT DΦ i k z) (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k)
    (hC : ∀ z, C (timeMap Φ z) = c z) (z : ℝ × (Fin d → ℝ)) :
    genOp a b c (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ)
        (chainDXXT ux uxx Φ DΦ) z =
      genOp A B C u ut ux uxx (timeMap Φ z) := by
  rw [genOp, chain_equation_eqT, genOp, hC]
  simp only [hA, hB]

/-- **`L_p` norm of the transported operator.** -/
theorem eLpNorm_chain_operator_le (hfam : IsC11Family Φ DΦ Φt K L M H)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (hA : ∀ z k l, A k l (timeMap Φ z) =
      transA (fun i j => a i j z) (fun i k => dPhiT DΦ i k z) k l)
    (hB : ∀ z k, B k (timeMap Φ z) = transBT (fun i j => a i j z) (fun i => b i z)
      (fun i k => dPhiT DΦ i k z) (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k)
    (hC : ∀ z, C (timeMap Φ z) = c z)
    (hm : AEStronglyMeasurable (genOp A B C u ut ux uxx) (volume.restrict Ω)) :
    eLpNorm (genOp a b c (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ)
        (chainDXXT ux uxx Φ DΦ)) p (volume.restrict (timeMap Φ ⁻¹' Ω)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        eLpNorm (genOp A B C u ut ux uxx) p (volume.restrict Ω) := by
  have he : genOp a b c (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ)
      (chainDXXT ux uxx Φ DΦ) = fun z => genOp A B C u ut ux uxx (timeMap Φ z) :=
    funext (chain_operator_comp hA hB hC)
  rw [he]
  exact hfam.eLpNorm_comp_le hΩ hp hm

/-- **Transport of the equation.** -/
theorem ae_chain_operator_eq (hfam : IsC11Family Φ DΦ Φt K L M H)
    {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : MeasurableSet Ω)
    (hA : ∀ z k l, A k l (timeMap Φ z) =
      transA (fun i j => a i j z) (fun i k => dPhiT DΦ i k z) k l)
    (hB : ∀ z k, B k (timeMap Φ z) = transBT (fun i j => a i j z) (fun i => b i z)
      (fun i k => dPhiT DΦ i k z) (fun i j k => d2PhiT DΦ i j k z) (Φt z.1 z.2) k)
    (hC : ∀ z, C (timeMap Φ z) = c z) {f : ℝ × (Fin d → ℝ) → ℂ}
    (heq : ∀ᵐ y ∂volume.restrict Ω, genOp A B C u ut ux uxx y = f y) :
    ∀ᵐ z ∂volume.restrict (timeMap Φ ⁻¹' Ω),
      genOp a b c (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ)
        (chainDXXT ux uxx Φ DΦ) z = f (timeMap Φ z) := by
  filter_upwards [ae_comp_timeMap hfam hΩ heq] with z hz
  rw [chain_operator_comp hA hB hC, hz]

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The boundary piece of the a-priori estimate, conditional on the model estimate

The boundary piece is obtained by composing: flattening (its output enters as the function `u`
on `halfCyl 0`), the time-dependent straightening `Ψ̃` (`v = u ∘ Ψ̃`), the model estimate in the
straightened coordinates, and the reverse transport. Each step is an inequality "one side
`≤ C ·` other side `+` remainder":
* the reverse comparison `‖u‖_{W,λ} ≤ C ‖v‖_{W,λ}` (`exists_straightenGlob_wNormLam_equiv`);
* the model estimate for `v`, a hypothesis: `‖v‖_{W,λ} ≤ N (‖L_Ã v‖ + G) + E`;
* the operator comparison, a hypothesis: `‖L_Ã v‖ ≤ C_op ‖L u‖ + ε ‖v‖_{W,λ} + E′` (freezing
  error `ε` and commutators `E′`; the transported operator is controlled by
  `eLpNorm_chain_operator_le`).
If `N ε ≤ 1/2`, the `ε`-term is absorbed (`absorb_le`), giving
`‖u‖_{W,λ} ≤ 2 C (N (C_op ‖L u‖ + G + E′) + E)` (`boundary_piece_le`). The forward comparison
supplies the finiteness of `‖v‖_{W,λ}` needed for the absorption (`wNormLam_lt_top`).
`exists_boundary_piece_le` packages this for the globalised straightening map, with constants
independent of the base point and of `λ ≥ 1`; the model estimate and the operator comparison
enter as hypotheses (to be supplied by the half-space model theorem and the flattening
package).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Absorption.** If `x < ∞` and `x ≤ X + c x` with `c ≤ 1/2`, then `x ≤ 2 X`. -/
theorem absorb_le {x X c : ℝ≥0∞} (hx : x ≠ ∞) (hc : c ≤ 2⁻¹) (h : x ≤ X + c * x) :
    x ≤ 2 * X := by
  have h1 : x ≤ X + 2⁻¹ * x := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hc
    zero_le))
  have hhalf : 2⁻¹ * x ≠ ∞ := ENNReal.mul_ne_top (by simp) hx
  have h2 : 2⁻¹ * x + 2⁻¹ * x ≤ X + 2⁻¹ * x := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]; exact h1
  have h3 : 2⁻¹ * x ≤ X := (ENNReal.add_le_add_iff_right hhalf).1 h2
  calc x = 2 * (2⁻¹ * x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ 2 * X := mul_le_mul_of_nonneg_left h3 zero_le

/-- **The boundary piece, abstract form.** -/
theorem boundary_piece_le {W Wv Lu Lv G E E' : ℝ≥0∞} {C N Cop ε : ℝ≥0∞}
    (hback : W ≤ C * Wv) (hmodel : Wv ≤ N * (Lv + G) + E)
    (hop : Lv ≤ Cop * Lu + ε * Wv + E') (hfin : Wv ≠ ∞)
    (hsmall : N * ε ≤ 2⁻¹) :
    W ≤ 2 * C * (N * (Cop * Lu + G + E') + E) := by
  have h : Wv ≤ (N * (Cop * Lu + G + E') + E) + N * ε * Wv := by
    refine hmodel.trans ?_
    calc N * (Lv + G) + E ≤ N * (Cop * Lu + ε * Wv + E' + G) + E := by gcongr
      _ = N * (Cop * Lu + G + E') + E + N * ε * Wv := by ring
  have h' := absorb_le hfin hsmall h
  calc W ≤ C * Wv := hback
    _ ≤ C * (2 * (N * (Cop * Lu + G + E') + E)) := mul_le_mul_of_nonneg_left h' zero_le
    _ = 2 * C * (N * (Cop * Lu + G + E') + E) := by ring

/-- The weighted norm of a `W^{1,2}_p` function is finite. -/
theorem wNormLam_lt_top {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx) :
    wNormLam p Ω lam u ut ux uxx < ∞ := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hu
  unfold wNormLam
  refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨h2.eLpNorm_lt_top,
    ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => (h4 i j).eLpNorm_lt_top⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.sum_lt_top.2 fun i _ => (h3 i).eLpNorm_lt_top)⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1.eLpNorm_lt_top⟩

/-- **The boundary piece for the globalised straightening map** (conditional on the model
estimate and the operator comparison, which enter as hypotheses `hmodel`, `hop`). There are
`r, τ` and `C` such that for every base point, every `λ ≥ 1` and every `u ∈ W^{1,2}_p(halfCyl 0)`:
if `v = u ∘ Ψ̃` satisfies the model estimate `‖v‖_{W,λ} ≤ N(Lv + G) + E` and
`Lv ≤ C_op Lu + ε ‖v‖_{W,λ} + E′` with `N ε ≤ 1/2`, then
`‖u‖_{W,λ} ≤ 2C (N (C_op Lu + G + E′) + E)`. -/
theorem exists_boundary_piece_le {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C : ℝ≥0, ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
      ∀ lam : ℝ, 1 ≤ lam → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (halfCyl 0) u ut ux uxx →
        ∀ {Lu Lv G E E' N Cop ε : ℝ≥0∞}, N * ε ≤ 2⁻¹ →
        (wNormLam p (halfCyl 0) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) ≤ N * (Lv + G) + E) →
        (Lv ≤ Cop * Lu + ε * wNormLam p (halfCyl 0) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) + E') →
        wNormLam p (halfCyl 0) lam u ut ux uxx ≤
          2 * C * (N * (Cop * Lu + G + E') + E) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hp1 hp
  refine ⟨r, τ, hr0, hr3, hτ0, C, fun t₀ y₀ lam hlam u ut ux uxx hu Lu Lv G E E' N Cop ε
    hsmall hmodel hop => ?_⟩
  obtain ⟨hfwd, hback⟩ := hC t₀ y₀ lam hlam hu
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (wNormLam_lt_top (lam := lam) hu).ne) hfwd
  exact boundary_piece_le hback hmodel hop hfin hsmall

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Freezing the principal coefficients and the model estimate on `{t > T, x_0 > 0}`

Let `L v = v_t + a^{ij} D_{ij} v + b^i D_i v + c v − λ v` (variable coefficients) and
`L_A v = v_t + A^{ij} D_{ij} v − λ v` (a constant matrix `A`). If `|A^{ij} − a^{ij}| ≤ ε` and
`|b^i|, |c| ≤ K` a.e., then (`eLpNorm_frozenOp_le`)
`‖L_A v‖ ≤ ‖L v‖ + d²ε ‖D²v‖ + dK ‖Dv‖ + K ‖v‖`, and for `λ > 0`
(`eLpNorm_frozenOp_le_wNormH`)
`‖L_A v‖ ≤ ‖L v‖ + (d²ε + dK λ^{-1/2} + K λ^{-1}) (‖v_t‖ + ‖D²v‖ + √λ‖Dv‖ + λ‖v‖)`.

The model estimate in trace form on `Q_T = {t > T, x_0 > 0}`, every `T ∈ [−∞, ∞)`
(`HalfSpaceTrace.trace_model_wNormH`, with the half-space lift
`HalfSpaceLift.exists_hasHalfSpaceLift`) is restated with the componentwise weighted norm
`BoundaryStraightening.wNormLam` and with the operator in the order of the
target equation (`model_wNormLam_le`).

Together with the transport of the weighted norms under the straightening map this
instantiates the two hypotheses of `exists_boundary_piece_le`
(`exists_boundary_piece_trace_le`): the model estimate is supplied by the trace-form model
theorem, and the operator comparison by freezing; what remains as hypotheses are the
straightened boundary condition `D_0 v − ĝ ∈ W̊` with `ĝ ∈ G`, the oscillation bound of the
straightened principal coefficients, the bounds of the straightened lower-order coefficients,
and the comparison of the straightened operator with the original one.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case) and
  Theorem 4.3.8.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Pointwise bounds -/

theorem norm_sum_sum_mul_le {X : Type*} (m : Fin d → Fin d → ℝ) {ε : ℝ}
    (hm : ∀ i j, |m i j| ≤ ε) (uxx : Fin d → Fin d → X → ℂ) (z : X) :
    ‖∑ i, ∑ j, (m i j : ℂ) * uxx i j z‖ ≤ (d : ℝ) ^ 2 * ε * hessNorm uxx z := by
  calc ‖∑ i, ∑ j, (m i j : ℂ) * uxx i j z‖ ≤ ∑ i, ‖∑ j, (m i j : ℂ) * uxx i j z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, ε * hessNorm uxx z := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hm i j) (norm_entry_le_hessNorm' uxx z i j) (norm_nonneg _)
          ((abs_nonneg _).trans (hm i j))
    _ = (d : ℝ) ^ 2 * ε * hessNorm uxx z := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem norm_sum_mul_le {X : Type*} (b : Fin d → ℝ) {K : ℝ} (hb : ∀ i, |b i| ≤ K)
    (ux : Fin d → X → ℂ) (z : X) :
    ‖∑ i, (b i : ℂ) * ux i z‖ ≤ (d : ℝ) * K * gradNorm ux z := by
  calc ‖∑ i, (b i : ℂ) * ux i z‖ ≤ ∑ i, ‖(b i : ℂ) * ux i z‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin d, K * gradNorm ux z := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hb i) (norm_le_gradNorm ux z i) (norm_nonneg _)
          ((abs_nonneg _).trans (hb i))
    _ = (d : ℝ) * K * gradNorm ux z := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Pointwise freezing identity bound. -/
theorem norm_frozenOp_le (A : Matrix (Fin d) (Fin d) ℝ) (a : Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ) (c : ℝ) {ε K : ℝ} (hosc : ∀ i j, |A i j - a i j| ≤ ε)
    (hb : ∀ i, |b i| ≤ K) (hc : |c| ≤ K) (lam : ℝ) {X : Type*} (u ut : X → ℂ)
    (ux : Fin d → X → ℂ) (uxx : Fin d → Fin d → X → ℂ) (z : X) :
    ‖ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z‖ ≤
      ‖ut z + ∑ i, ∑ j, (a i j : ℂ) * uxx i j z + ∑ i, (b i : ℂ) * ux i z + (c : ℂ) * u z -
          (lam : ℂ) * u z‖ +
        (d : ℝ) ^ 2 * ε * hessNorm uxx z + (d : ℝ) * K * gradNorm ux z + K * ‖u z‖ := by
  have e : ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z =
      (ut z + ∑ i, ∑ j, (a i j : ℂ) * uxx i j z + ∑ i, (b i : ℂ) * ux i z + (c : ℂ) * u z -
          (lam : ℂ) * u z) +
        ∑ i, ∑ j, ((A i j - a i j : ℝ) : ℂ) * uxx i j z - ∑ i, (b i : ℂ) * ux i z -
          (c : ℂ) * u z := by
    simp only [Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [e]
  have h1 := norm_sum_sum_mul_le (fun i j => A i j - a i j) hosc uxx z
  have h2 := norm_sum_mul_le b hb ux z
  have h3 : ‖(c : ℂ) * u z‖ ≤ K * ‖u z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  calc _ ≤ ‖_ + ∑ i, ∑ j, ((A i j - a i j : ℝ) : ℂ) * uxx i j z - ∑ i, (b i : ℂ) * ux i z‖ +
        ‖(c : ℂ) * u z‖ := norm_sub_le _ _
    _ ≤ ‖_ + ∑ i, ∑ j, ((A i j - a i j : ℝ) : ℂ) * uxx i j z‖ + ‖∑ i, (b i : ℂ) * ux i z‖ +
        ‖(c : ℂ) * u z‖ := by gcongr; exact norm_sub_le _ _
    _ ≤ _ := by
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr

/-! ### `L_p` bounds -/

section Lp

variable {μ : Measure (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}

theorem eLpNorm_ofReal_mul (c : ℝ) (hc : 0 ≤ c) (f : ℝ × (Fin d → ℝ) → ℝ) :
    eLpNorm (fun z => c * f z) p μ = ENNReal.ofReal c * eLpNorm f p μ := by
  have : (fun z => c * f z) = c • f := rfl
  rw [this, eLpNorm_const_smul, Real.eNorm_of_nonneg hc]

/-- **Freezing in `L_p`.** -/
theorem eLpNorm_frozenOp_le (hp1 : 1 ≤ p) (A : Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hosc : ∀ᵐ z ∂μ, ∀ i j, |A i j - a z i j| ≤ ε) (hb : ∀ᵐ z ∂μ, ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂μ, |c z| ≤ K) (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hum : AEStronglyMeasurable u μ) (hutm : AEStronglyMeasurable ut μ)
    (huxm : ∀ i, AEStronglyMeasurable (ux i) μ)
    (huxxm : ∀ i j, AEStronglyMeasurable (uxx i j) μ)
    (hLm : AEStronglyMeasurable (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) μ) :
    eLpNorm (fun z => ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z) p μ ≤
      eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
          ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p μ +
        ENNReal.ofReal ((d : ℝ) ^ 2 * ε) * eLpNorm (hessNorm uxx) p μ +
        ENNReal.ofReal ((d : ℝ) * K) * eLpNorm (gradNorm ux) p μ +
        ENNReal.ofReal K * eLpNorm u p μ := by
  set Lf := fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
    ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z
  have hAm : AEStronglyMeasurable
      (fun z => ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z) μ :=
    (hutm.add (Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
        aestronglyMeasurable_const.mul (huxxm i j))).sub (aestronglyMeasurable_const.mul hum)
  have hH := aestronglyMeasurable_hessNorm huxxm
  have hG := aestronglyMeasurable_gradNorm huxm
  have hpt : ∀ᵐ z ∂μ, ‖ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z‖ ≤
      ‖Lf z‖ + (d : ℝ) ^ 2 * ε * hessNorm uxx z + (d : ℝ) * K * gradNorm ux z +
        K * ‖u z‖ := by
    filter_upwards [hosc, hb, hc] with z h1 h2 h3
    exact norm_frozenOp_le A (a z) (fun i => b i z) (c z) h1 h2 h3 lam u ut ux uxx z
  refine (eLpNorm_mono_ae_real hAm hpt).trans ?_
  have m1 : AEStronglyMeasurable (fun z => ‖Lf z‖) μ := hLm.norm
  have m2 : AEStronglyMeasurable (fun z => (d : ℝ) ^ 2 * ε * hessNorm uxx z) μ :=
    aestronglyMeasurable_const.mul hH
  have m3 : AEStronglyMeasurable (fun z => (d : ℝ) * K * gradNorm ux z) μ :=
    aestronglyMeasurable_const.mul hG
  have m4 : AEStronglyMeasurable (fun z => K * ‖u z‖) μ := aestronglyMeasurable_const.mul hum.norm
  calc eLpNorm (fun z => ‖Lf z‖ + (d : ℝ) ^ 2 * ε * hessNorm uxx z +
        (d : ℝ) * K * gradNorm ux z + K * ‖u z‖) p μ
      ≤ eLpNorm (fun z => ‖Lf z‖ + (d : ℝ) ^ 2 * ε * hessNorm uxx z +
          (d : ℝ) * K * gradNorm ux z) p μ + eLpNorm (fun z => K * ‖u z‖) p μ :=
        eLpNorm_add_le hp1
    _ ≤ eLpNorm (fun z => ‖Lf z‖ + (d : ℝ) ^ 2 * ε * hessNorm uxx z) p μ +
          eLpNorm (fun z => (d : ℝ) * K * gradNorm ux z) p μ +
          eLpNorm (fun z => K * ‖u z‖) p μ := by
        gcongr; exact eLpNorm_add_le hp1
    _ ≤ eLpNorm (fun z => ‖Lf z‖) p μ +
          eLpNorm (fun z => (d : ℝ) ^ 2 * ε * hessNorm uxx z) p μ +
          eLpNorm (fun z => (d : ℝ) * K * gradNorm ux z) p μ +
          eLpNorm (fun z => K * ‖u z‖) p μ := by
        gcongr; exact eLpNorm_add_le hp1
    _ = _ := by
        rw [eLpNorm_norm _ hLm, eLpNorm_ofReal_mul _ (by positivity),
          eLpNorm_ofReal_mul _ (by positivity), eLpNorm_ofReal_mul _ hK,
          eLpNorm_norm _ hum]

end Lp

/-- **Freezing, weighted form.** For `λ > 0`:
`‖L_A v‖ ≤ ‖L v‖ + (d²ε + dK λ^{-1/2} + K λ^{-1}) ‖v‖_{W,λ}`. -/
theorem eLpNorm_frozenOp_le_wNormH {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) {ε K : ℝ} (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hosc : ∀ᵐ z ∂(volume.restrict Ω), ∀ i j, |A i j - a z i j| ≤ ε)
    (hb : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂(volume.restrict Ω), |c z| ≤ K) {lam : ℝ} (hlam : 0 < lam)
    {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p Ω u ut ux uxx)
    (hLm : AEStronglyMeasurable (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) (volume.restrict Ω)) :
    eLpNorm (fun z => ut z + ∑ i, ∑ j, (A i j : ℂ) * uxx i j z - (lam : ℂ) * u z) p
        (volume.restrict Ω) ≤
      eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
          ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
          (volume.restrict Ω) +
        ENNReal.ofReal ((d : ℝ) ^ 2 * ε + (d : ℝ) * K * (Real.sqrt lam)⁻¹ + K * lam⁻¹) *
          wNormH p Ω lam u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hu
  have H := eLpNorm_frozenOp_le hp1 A a b c hε hK hosc hb hc lam h1.aestronglyMeasurable
    h2.aestronglyMeasurable (fun i => (h3 i).aestronglyMeasurable)
    (fun i j => (h4 i j).aestronglyMeasurable) hLm
  refine H.trans ?_
  set μ := volume.restrict Ω
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  set s := Real.sqrt lam
  set Hn := eLpNorm (hessNorm uxx) p μ
  set Gn := eLpNorm (gradNorm ux) p μ
  set Un := eLpNorm u p μ
  have e2 : ENNReal.ofReal ((d : ℝ) * K) * Gn =
      ENNReal.ofReal ((d : ℝ) * K * s⁻¹) * (ENNReal.ofReal s * Gn) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, inv_mul_cancel₀ hs.ne',
      mul_one]
  have e3 : ENNReal.ofReal K * Un = ENNReal.ofReal (K * lam⁻¹) * (ENNReal.ofReal lam * Un) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc, inv_mul_cancel₀ hlam.ne',
      mul_one]
  have hsum : ENNReal.ofReal ((d : ℝ) ^ 2 * ε + (d : ℝ) * K * s⁻¹ + K * lam⁻¹) =
      ENNReal.ofReal ((d : ℝ) ^ 2 * ε) + ENNReal.ofReal ((d : ℝ) * K * s⁻¹) +
        ENNReal.ofReal (K * lam⁻¹) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [hsum, e2, e3]
  set c1 := ENNReal.ofReal ((d : ℝ) ^ 2 * ε)
  set c2 := ENNReal.ofReal ((d : ℝ) * K * s⁻¹)
  set c3 := ENNReal.ofReal (K * lam⁻¹)
  rw [add_assoc, add_assoc, add_assoc]
  gcongr
  unfold wNormH
  set W := eLpNorm ut p μ + Hn + ENNReal.ofReal s * Gn + ENNReal.ofReal lam * Un
  have hH : Hn ≤ W := le_add_right (le_add_right le_add_self)
  have hG : ENNReal.ofReal s * Gn ≤ W := le_add_right le_add_self
  have hU : ENNReal.ofReal lam * Un ≤ W := le_add_self
  calc c1 * Hn + (c2 * (ENNReal.ofReal s * Gn) + c3 * (ENNReal.ofReal lam * Un))
      ≤ c1 * W + (c2 * W + c3 * W) := by gcongr
    _ = (c1 + (c2 + c3)) * W := by ring

/-- **Model estimate on `{t > T, x_0 > 0}` (every `T ∈ [−∞, ∞)`) in the weighted componentwise
norm** (operator in the order of the target equation). The half-space lift is
`HalfSpaceLift.exists_hasHalfSpaceLift`. -/
theorem model_wNormLam_le {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    {n : ℕ} :
    ∃ N : ℝ≥0, ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, IsCh4Coeff κ (fun _ => A) →
      ∀ lam : ℝ, 1 ≤ lam → ∀ T : WithBot ℝ,
      ∀ v vt vx vxx,
        IsW12pSobolev p (HalfSpaceNeumann.neumannCyl (0 : Fin (n + 1)) T) v vt vx vxx →
        ∀ g gt gx, IsLiftClassG p (HalfSpaceNeumann.neumannCyl (0 : Fin (n + 1)) T) g gt gx →
        IsW01pZero p (HalfSpaceNeumann.neumannCyl (0 : Fin (n + 1)) T)
          (fun z => vx 0 z - g z) →
        wNormLam p (HalfSpaceNeumann.neumannCyl 0 T) lam v vt vx vxx ≤
          (N : ℝ≥0∞) * (eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
              (lam : ℂ) * v z) p (volume.restrict (HalfSpaceNeumann.neumannCyl 0 T)) +
            gNormH p (HalfSpaceNeumann.neumannCyl 0 T) lam g gt gx) := by
  obtain ⟨NL, hlift⟩ := HalfSpaceLift.exists_hasHalfSpaceLift hp.le hp'.ne (0 : Fin (n + 1))
  obtain ⟨N, hN⟩ := HalfSpaceTrace.trace_model_wNormH hκ hp hp' (0 : Fin (n + 1)) hlift
  refine ⟨((n + 1 : ℕ) + 1 : ℝ≥0) ^ 2 * N, fun A hA lam hlam T v vt vx vxx hv g gt gx hg hB =>
    ?_⟩
  have H := hN A hA lam hlam T v vt vx vxx hv g gt gx hg hB
  have hR : (fun z => modelOp (fun _ => A) vxx z + vt z - (lam : ℂ) * v z) =
      fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z - (lam : ℂ) * v z := by
    funext z; simp only [modelOp]; ring
  rw [hR] at H
  refine (wNormLam_le_wNormH v vt (fun i => (hv.2.2.1 i).aestronglyMeasurable)
    (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)).trans ?_
  calc (((n + 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 *
        wNormH p (HalfSpaceNeumann.neumannCyl 0 T) lam v vt vx vxx
      ≤ (((n + 1 : ℕ) : ℝ≥0∞) + 1) ^ 2 * ((N : ℝ≥0∞) * _) := mul_le_mul_of_nonneg_left H zero_le
    _ = _ := by push_cast; ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The boundary piece on `Q_T = {t > T, x_0 > 0}` with the model estimate and freezing supplied

Let `T ∈ [−∞, ∞)` and `Q_T = {t > T, x_0 > 0}` (`T = −∞` is `{x_0 > 0}`). The globalised
straightening map `Ψ̃` maps `Q_T` onto itself and `W^{1,2}_p(Q_T)` into itself
(`IsW12pSobolev.comp_timeMap_neumannCyl`), and the weighted norms of `u` and `v = u ∘ Ψ̃` are
comparable with constants independent of the base point, of `T` and of `λ ≥ 1`
(`wNormLam_comp_le_neumannCyl`, `wNormLam_le_comp_neumannCyl`,
`exists_straightenGlob_wNormLam_equiv_sob`).

In straightened coordinates the model estimate in trace form (`model_wNormLam_le`) and the
freezing bound (`eLpNorm_frozenOp_le_wNormH`) supply the two abstract hypotheses of
`boundary_piece_le`. The result (`exists_boundary_piece_trace_le`): there are `r, τ`, `C` and
`N` such that for every base point, every `T`, every `λ ≥ 1`, every `u ∈ W^{1,2}_p(Q_T)`,
every constant `κ`-elliptic `A` and every variable-coefficient operator
`L̃ v = v_t + ã^{ij} D_{ij} v + b̃^i D_i v + c̃ v − λ v` with `|A − ã| ≤ ε`, `|b̃|, |c̃| ≤ K`
a.e. on `Q_T`: if `D_0 v − ĝ ∈ W̊(Q_T)` for some `ĝ ∈ G(Q_T)`, `‖L̃ v‖ ≤ C_op Lu + E′` and
`N (d²ε + dK λ^{-1/2} + K λ^{-1}) ≤ 1/2`, then
`‖u‖_{W,λ} ≤ 2C (N (C_op Lu + ‖ĝ‖_{G,λ} + E′))`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Forward comparison on `Q_T`. -/
theorem wNormLam_comp_le_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) {lam : ℝ}
    (hlam : 1 ≤ lam) :
    wNormLam p (neumannCyl k T) lam (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
        (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) ≤
      wConst d p K L M H * wNormLam p (neumannCyl k T) lam u ut ux uxx := by
  have h := wNormLam_chainT_le hp1 hp (measurableSet_neumannCyl k T) hu hfam hlam
  rwa [preimage_timeMap_neumannCyl hΦk] at h

/-- Backward comparison on `Q_T` (through the inverse family). -/
theorem wNormLam_le_comp_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx)
    {Φ Φt Ψ Ψt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ DΨ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L K' L' : ℝ≥0}
    {M H M' H' : ℝ} (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k)
    (hinv : IsC11Family Ψ DΨ Ψt K' L' M' H') (hΨk : ∀ t y, 0 < Ψ t y k ↔ 0 < y k)
    (hΦΨ : ∀ t y, Φ t (Ψ t y) = y) {lam : ℝ} (hlam : 1 ≤ lam) :
    wNormLam p (neumannCyl k T) lam u ut ux uxx ≤
      wConst d p K' L' M' H' * wNormLam p (neumannCyl k T) lam (fun z => u (timeMap Φ z))
        (chainDTT ut ux Φ Φt) (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) := by
  have hv := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hu hfam hΦk
  have hw := IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hv hinv hΨk
  have hid : (fun z => (fun z => u (timeMap Φ z)) (timeMap Ψ z)) = u := by
    funext z; simp [timeMap, hΦΨ]
  rw [hid] at hw
  rw [wNormLam_congr_ae (IsW12pSobolev.ae_eq hp1 (isOpen_neumannCyl k T) hu hw)]
  have h := wNormLam_comp_le_neumannCyl hp1 hp hv hinv hΨk hlam
  rwa [hid] at h

/-- The backward weighted comparison for the globalised straightening map on `Q_T`, together
with the membership `u ∘ Ψ̃ ∈ W^{1,2}_p(Q_T)`; one `r, τ, C` for all base points, all `T` and
all `λ ≥ 1`. -/
theorem exists_straightenGlob_wNormLam_equiv_sob {n : ℕ}
    {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C : ℝ≥0, ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
        IsW12pSobolev p (neumannCyl 0 T)
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) ∧
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          C * wNormLam p (neumannCyl 0 T) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, K₁, L₁, K₂, L₂, M₁, H₁, M₂, H₂, hfam⟩ :=
    exists_isC11Family_straightenGlob_inv hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set C : ℝ≥0 := (wConst (n + 1) p K₂ L₂ M₂ H₂).toNNReal
  have hC2 : wConst (n + 1) p K₂ L₂ M₂ H₂ ≤ C := by
    rw [ENNReal.coe_toNNReal (wConst_ne_top _ _ _ _ _ _)]
  refine ⟨r, τ, hr0, hr3, hτ0, C, fun t₀ y₀ T lam hlam u ut ux uxx hu => ?_⟩
  obtain ⟨hF, hI, hΦΨ, -, hk', -⟩ := hfam t₀ y₀
  have hk := straightenGlob_zero_pos_iff hψ1 hψ0 hV hV' hθ0 hψ' hψc hc0 hc r τ t₀ y₀
  exact ⟨IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hu hF hk,
    (wNormLam_le_comp_neumannCyl hp1 hp hu hF hk hI hk' hΦΨ hlam).trans (by gcongr)⟩

/-- **The boundary piece on `Q_T` in straightened coordinates, model estimate and freezing
supplied** (every `T ∈ [−∞, ∞)`). -/
theorem exists_boundary_piece_trace_le {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)), ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 T)) →
      ∀ g gt gx, IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) T) g gt gx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z => vx 0 z - g z) →
      ∀ {Lu Cop E' : ℝ≥0∞},
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 T)) ≤ Cop * Lu + E' →
        (N : ℝ≥0∞) * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          2 * C * ((N : ℝ≥0∞) * (Cop * Lu + gNormH p (neumannCyl 0 T) lam g gt gx + E') +
            0) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hp.le
      hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, C, N, fun t₀ y₀ T lam hlam u ut ux uxx hu v vt vx vxx ev evt
    evx evxx A hA a b cc ε Kb hε hKb hosc hb hcc hLm g gt gx hg hB Lu Cop E' hop hsmall => ?_⟩
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  set ε' := ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
    ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  have hmodel := hN A hA lam hlam T v vt vx vxx hv g gt gx hg hB
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLm
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  have hop' : eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z - (lam : ℂ) * v z) p
      (volume.restrict (neumannCyl 0 T)) ≤
      Cop * Lu + ε' * wNormLam p (neumannCyl 0 T) lam v vt vx vxx + E' := by
    calc _ ≤ Cop * Lu + E' + ε' * wNormH p (neumannCyl 0 T) lam v vt vx vxx :=
          hfreeze.trans (add_le_add hop le_rfl)
      _ ≤ Cop * Lu + E' + ε' * wNormLam p (neumannCyl 0 T) lam v vt vx vxx := by gcongr
      _ = _ := by ring
  exact boundary_piece_le hback (by simpa using hmodel) hop' (wNormLam_lt_top hv).ne hsmall

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
