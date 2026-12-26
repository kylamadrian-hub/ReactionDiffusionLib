/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinW12p
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroInitialExists
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.ZeroInitialEstimate

/-!
# The forward oblique/Robin problem with zero initial value: assembly

The reversed coefficients `a(−t, x)`, … satisfy every hypothesis of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p`; with `μ = max(λ₀, 1)` and
the gauge `m` of `exists_bumpGauge`, existence, uniqueness and the estimate follow from
`exists_zeroInitial`, `zeroInitial_eq_zero` and `zeroInitial_estimate` (Krylov, GSM 96, §2.5,
proof of Theorem 2.5.3).

## Main statements

* `obliqueRobin_ivp_zeroInitial`: the statement of
  `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp_zeroInitial`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS 2008, §2.5, Definition 2.5.1 and Theorem 2.5.3, pp. 67–70.
-/

public section

namespace ReactionDiffusionLib.ParabolicOblique.IVP

open MeasureTheory Filter Topology Set TauCeti.PDE ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

variable {d : ℕ}

local notation "H₀" => halfSpace d ((0 : ℝ) : WithBot ℝ)

/-- The difference of two tuples with zero initial value has zero initial value. -/
theorem IsW12pZeroInitial.sub {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ}
    {u ut w wt : ℝ × (Fin d → ℝ) → ℂ} {ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pZeroInitial p Ω T u ut ux uxx) (hw : IsW12pZeroInitial p Ω T w wt wx wxx) :
    IsW12pZeroInitial p Ω T (u - w) (ut - wt) (ux - wx) (uxx - wxx) := by
  refine And.intro (hu.1.sub hw.1) ?_
  have h := hu.2.sub hw.2
  convert h using 1
  · ext z
    exact congrFun (Set.indicator_sub' _ _ _) z
  · ext z
    exact congrFun (Set.indicator_sub' _ _ _) z
  · funext i
    ext z
    exact congrFun (Set.indicator_sub' _ _ _) z
  · funext i j
    ext z
    exact congrFun (Set.indicator_sub' _ _ _) z

/-- **The forward oblique/Robin problem with zero initial value** (the statement of
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_ivp_zeroInitial`). -/
theorem obliqueRobin_ivp_zeroInitial
    (d : ℕ) (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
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
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hd Ω x i|)
    (T : ℝ) (hT : 0 < T) :
    ∃ N : ℝ≥0,
      (∀ f : ℝ × (Fin d → ℝ) → ℂ,
        MemLp f p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          ∃ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
              ut z = ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
                (c z : ℂ) * u z + f z) ∧
            IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
              (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) ∧
            ∀ u' ut' ux' uxx', IsW12pZeroInitial p Ω T u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
                ut' z = ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z + ∑ i, (b i z : ℂ) * ux' i z +
                  (c z : ℂ) * u' z + f z) →
              IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
                (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) →
              u' =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] u) ∧
      ∀ u ut ux uxx, IsW12pZeroInitial p Ω T u ut ux uxx →
        ∀ (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ),
          IsLiftClassG p (parabolicCyl Ω ⊥ ∩ {z | z.1 < T})
            ((halfSpace d (0 : ℝ)).indicator g) ((halfSpace d (0 : ℝ)).indicator gt)
            (fun i => (halfSpace d (0 : ℝ)).indicator (gx i)) →
          IsW01pZero p (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
            (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (hessNorm uxx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm (gradNorm ux) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
              eLpNorm u p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z - (∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z)) p
                  (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm (gradNorm gx) p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm g p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
                eLpNorm gt p (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) := by
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hp1 : 1 ≤ p := hp.le
  have hpt : p ≠ ∞ := hp'.ne
  -- the reversed coefficients satisfy the hypotheses of the backward theorem
  have hS0m : MeasurableSet (parabolicCyl Ω ⊥) := (isOpen_parabolicCyl_bot' hΩo).measurableSet
  have hrev : ∀ z ∈ parabolicCyl Ω ⊥, timeRev z ∈ parabolicCyl Ω ⊥ := fun z hz => by
    rw [mem_parabolicCyl_bot] at hz ⊢
    simpa using hz
  have hrevc : ∀ z ∈ closure (parabolicCyl Ω ⊥), timeRev z ∈ closure (parabolicCyl Ω ⊥) := by
    intro z hz
    have e := closure_preimage_timeRev (parabolicCyl Ω ⊥)
    rw [preimage_timeRev_parabolicCyl_bot] at e
    rw [e] at hz
    exact hz
  have hrevU : UniformContinuousOn (timeRev (d := d)) (parabolicCyl Ω ⊥) :=
    timeRevCLE.toContinuousLinearMap.uniformContinuous.uniformContinuousOn
  have hqmp : QuasiMeasurePreserving (timeRev (d := d))
      (volume.restrict (parabolicCyl Ω ⊥)) (volume.restrict (parabolicCyl Ω ⊥)) := by
    have h := measurePreserving_timeRev.restrict_preimage hS0m
    rw [preimage_timeRev_parabolicCyl_bot] at h
    exact h.quasiMeasurePreserving
  obtain ⟨lam0, -, N₀, hS⟩ := parabolic_obliqueRobin_W12p d hd hp hp' hΩ hκ hK hδ hθ
    (fun z => a (timeRev z)) (fun i z => b i (timeRev z)) (fun z => c (timeRev z))
    (fun i z => β i (timeRev z)) (fun z => γ (timeRev z))
    (fun z hz i j => ha_symm _ (hrev z hz) i j) (fun z hz ξ => ha_ell _ (hrev z hz) ξ)
    (fun i j => (ha_uc i j).comp hrevU hrev) (fun i => (hb_meas i).comp_quasiMeasurePreserving hqmp)
    (fun i z hz => hb_bdd i _ (hrev z hz)) (hc_meas.comp_quasiMeasurePreserving hqmp)
    (fun z hz => hc_bdd _ (hrev z hz))
    (fun i => (hβ_lipx i).imp fun L hL t x hx y hy => hL (-t) x hx y hy)
    (fun i => (hβ_holt i).imp fun L hL t s x hx => by
      have h := hL (-t) (-s) x hx
      rw [neg_sub_neg, abs_sub_comm s t] at h
      exact h)
    (fun i z hz => hβ_bdd i _ (hrevc z hz))
    (hγ_lipx.imp fun L hL t x hx y hy => hL (-t) x hx y hy)
    (hγ_holt.imp fun L hL t s x hx => by
      have h := hL (-t) (-s) x hx
      rw [neg_sub_neg, abs_sub_comm s t] at h
      exact h)
    (fun z hz => hγ_bdd _ (hrevc z hz)) (fun t x hx => hobl (-t) x hx)
  set μ := max lam0 1 with hμdef
  have hμ1 : 1 ≤ μ := le_max_right _ _
  have hμl : lam0 ≤ μ := le_max_left _ _
  obtain ⟨m, hm, ⟨C, -, hC⟩, hmR⟩ := exists_bumpGauge μ (T + 1)
  have hSolR : BackwardSolvable p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((-T : ℝ) : WithBot ℝ) := (hS _ μ hμl).1
  have hSol0 : BackwardSolvable p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((0 : ℝ) : WithBot ℝ) := (hS _ μ hμl).1
  have hEst : BackwardEstimate p Ω (fun z => a (timeRev z)) (fun i z => b i (timeRev z))
      (fun z => c (timeRev z)) (fun i z => β i (timeRev z)) (fun z => γ (timeRev z)) μ
      ((-T : ℝ) : WithBot ℝ) N₀ := (hS _ μ hμl).2
  refine ⟨2 * (Real.exp (μ * T)).toNNReal * N₀ * C.toNNReal * (1 + (Real.sqrt μ).toNNReal) + 1,
    ?_, ?_⟩
  · intro f hf g gt gx hg
    obtain ⟨u, ut, ux, uxx, hu, heq, hbc⟩ := exists_zeroInitial hp1 hpt hΩo hT a b c β γ
      (lt_of_lt_of_le one_pos hμ1) hm hC hmR hSolR hSol0 hf hg
    refine ⟨u, ut, ux, uxx, hu, heq, hbc, fun u' ut' ux' uxx' hu' heq' hbc' => ?_⟩
    have hTm : MeasurableSet (cylIoo Ω 0 T) := (isOpen_cylIoo hΩo 0 T).measurableSet
    have hw := zeroInitial_eq_zero hΩo a b c β γ hm hC hmR hSolR (IsW12pZeroInitial.sub hu' hu)
      (by
        filter_upwards [heq, heq'] with z h1 h2
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        linear_combination h2 - h1)
      (IsW01pZero.congr_on hTm (hbc'.sub hbc) fun z _ => by
        simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring)
    filter_upwards [hw] with z hz
    simpa [sub_eq_zero] using hz
  · intro u ut ux uxx hu g gt gx hg hbc
    exact zeroInitial_estimate hp1 hΩo a b c β γ hμ1 hm hC hmR hEst hu hg hbc

end ReactionDiffusionLib.ParabolicOblique.IVP

end
