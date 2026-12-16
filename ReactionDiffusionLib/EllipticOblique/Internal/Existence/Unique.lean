/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pSobolevOn
public import ReactionDiffusionLib.EllipticOblique.IsW1pZeroOn
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Uniqueness for the elliptic oblique/Robin problem from the a priori estimate

`W^2_p(Ω)` and `W̊^1_p(Ω)` are closed under subtraction; then the estimate (ii) of
`elliptic_obliqueRobin_W2p` with `g = 0`, applied to the difference of two solutions, gives
`λ‖u' − u‖_{L_p(Ω)} = 0` (`ae_eq_of_estimate`).

## Main statements

* `IsW2pSobolevOn.sub`, `IsW1pZeroOn.sub`, `ae_eq_of_estimate`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Section 9.3.
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Existence

open MeasureTheory Filter Topology Set ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem IsBddContExtendsToClosureOn.sub {X : Type*} [TopologicalSpace X] {Ω : Set X}
    {f g : X → ℂ} (hf : IsBddContExtendsToClosureOn Ω f) (hg : IsBddContExtendsToClosureOn Ω g) :
    IsBddContExtendsToClosureOn Ω (f - g) := by
  obtain ⟨⟨C, hC⟩, hfc, F, hF, hFe⟩ := hf
  obtain ⟨⟨C', hC'⟩, hgc, G, hG, hGe⟩ := hg
  refine ⟨⟨C + C', fun x hx => (norm_sub_le _ _).trans (add_le_add (hC x hx) (hC' x hx))⟩,
    ContinuousOn.sub hfc hgc, F - G, ContinuousOn.sub hF hG, fun x hx => ?_⟩
  simp [hFe hx, hGe hx]

theorem IsC2BarWitnessOn.sub {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {v v' : EuclideanSpace ℝ (Fin d) → ℂ} {vx vx' : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {vxx vxx' : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsC2BarWitnessOn Ω v vx vxx) (h' : IsC2BarWitnessOn Ω v' vx' vxx') :
    IsC2BarWitnessOn Ω (v - v') (vx - vx') (vxx - vxx') :=
  ⟨fun i x hx => (h.1 i x hx).sub (h'.1 i x hx),
    fun i j x hx => (h.2.1 i j x hx).sub (h'.2.1 i j x hx),
    IsBddContExtendsToClosureOn.sub h.2.2.1 h'.2.2.1,
    fun i => IsBddContExtendsToClosureOn.sub (h.2.2.2.1 i) (h'.2.2.2.1 i),
    fun i j => IsBddContExtendsToClosureOn.sub (h.2.2.2.2 i j) (h'.2.2.2.2 i j)⟩

theorem tendsto_eLpNorm_sub_sub {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {f g : ℕ → α → ℂ} {F G : α → ℂ}
    (_hf : ∀ n, AEStronglyMeasurable (f n - F) μ)
    (_hg : ∀ n, AEStronglyMeasurable (g n - G) μ)
    (h1 : Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => eLpNorm (g n - G) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((f n - g n) - (F - G)) p μ) atTop (𝓝 0) := by
  have h := h1.add h2
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun n => ?_
  have e : (f n - g n) - (F - G) = (f n - F) - (g n - G) := by abel
  rw [e]
  exact eLpNorm_sub_le hp1

theorem IsW2pSobolevOn.sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u u' : EuclideanSpace ℝ (Fin d) → ℂ} {Du Du' : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {D2u D2u' : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : IsW2pSobolevOn p Ω u Du D2u) (h' : IsW2pSobolevOn p Ω u' Du' D2u') :
    IsW2pSobolevOn p Ω (u - u') (Du - Du') (D2u - D2u') := by
  obtain ⟨a1, a2, a3, v, vx, vxx, hv, hvL, c1, c2, c3⟩ := h
  obtain ⟨b1, b2, b3, w, wx, wxx, hw, hwL, d1, d2, d3⟩ := h'
  refine ⟨a1.sub b1, fun i => (a2 i).sub (b2 i), fun i j => (a3 i j).sub (b3 i j),
    fun n => v n - w n, fun n => vx n - wx n, fun n => vxx n - wxx n,
    fun n => IsC2BarWitnessOn.sub (hv n) (hw n),
    fun n => ⟨(hvL n).1.sub (hwL n).1, fun i => ((hvL n).2.1 i).sub ((hwL n).2.1 i),
      fun i j => ((hvL n).2.2 i j).sub ((hwL n).2.2 i j)⟩, ?_, fun i => ?_, fun i j => ?_⟩
  · exact tendsto_eLpNorm_sub_sub hp1 (fun n => ((hvL n).1.sub a1).aestronglyMeasurable)
      (fun n => ((hwL n).1.sub b1).aestronglyMeasurable) c1 d1
  · exact tendsto_eLpNorm_sub_sub hp1
      (fun n => (((hvL n).2.1 i).sub (a2 i)).aestronglyMeasurable)
      (fun n => (((hwL n).2.1 i).sub (b2 i)).aestronglyMeasurable) (c2 i) (d2 i)
  · exact tendsto_eLpNorm_sub_sub hp1
      (fun n => (((hvL n).2.2 i j).sub (a3 i j)).aestronglyMeasurable)
      (fun n => (((hwL n).2.2 i j).sub (b3 i j)).aestronglyMeasurable) (c3 i j) (d3 i j)

theorem IsW1pZeroOn.sub {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {h h' : EuclideanSpace ℝ (Fin d) → ℂ} (H : IsW1pZeroOn p Ω h) (H' : IsW1pZeroOn p Ω h') :
    IsW1pZeroOn p Ω (h - h') := by
  obtain ⟨a1, Dh, φ, a2, hφ, c1, c2⟩ := H
  obtain ⟨b1, Dh', φ', b2, hφ', d1, d2⟩ := H'
  have hcd : ∀ (ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℂ), (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) →
      ∀ i n, AEStronglyMeasurable (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1))
        (volume.restrict Ω) := fun ψ hψ i n =>
    (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  refine ⟨a1.sub b1, Dh - Dh', fun n => φ n - φ' n, fun i => (a2 i).sub (b2 i),
    fun n => ⟨ContDiff.sub (hφ n).1 (hφ' n).1, HasCompactSupport.sub (hφ n).2.1 (hφ' n).2.1,
      (tsupport_sub _ _).trans (union_subset (hφ n).2.2 (hφ' n).2.2)⟩, ?_, fun i => ?_⟩
  · exact tendsto_eLpNorm_sub_sub hp1
      (fun n => ((hφ n).1.continuous.aestronglyMeasurable).sub a1.aestronglyMeasurable)
      (fun n => ((hφ' n).1.continuous.aestronglyMeasurable).sub b1.aestronglyMeasurable) c1 d1
  · have e : ∀ n, (fun x => fderiv ℝ (φ n - φ' n) x (EuclideanSpace.single i 1) -
        (Dh - Dh') i x) =
        (fun x => fderiv ℝ (φ n) x (EuclideanSpace.single i 1)) -
          (fun x => fderiv ℝ (φ' n) x (EuclideanSpace.single i 1)) - (Dh i - Dh' i) :=
      fun n => by
        funext x
        rw [fderiv_sub ((hφ n).1.differentiable (by simp) x)
          ((hφ' n).1.differentiable (by simp) x)]
        simp
    simp only [e]
    exact tendsto_eLpNorm_sub_sub hp1
      (fun n => (hcd φ (fun n => (hφ n).1) i n).sub (a2 i).aestronglyMeasurable)
      (fun n => (hcd φ' (fun n => (hφ' n).1) i n).sub (b2 i).aestronglyMeasurable)
      (c2 i) (d2 i)

/-- **Uniqueness from the estimate.** If the estimate (ii) of `elliptic_obliqueRobin_W2p`
holds at `λ > 0`, two `W^2_p(Ω)` solutions of `Lu − λu = f`, `Bu − g ∈ W̊^1_p(Ω)` agree a.e. -/
theorem ae_eq_of_estimate {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : Fin d → EuclideanSpace ℝ (Fin d) → ℝ) (γ : EuclideanSpace ℝ (Fin d) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {N : ℝ≥0}
    (hest : ∀ u Du D2u, IsW2pSobolevOn p Ω u Du D2u →
        ∀ g Dg, IsW1pSobolevOn p Ω g Dg →
          IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x) →
          eLpNorm (hessNorm D2u) p (volume.restrict Ω) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm Du) p (volume.restrict Ω) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
                  ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x) p
                  (volume.restrict Ω) +
                eLpNorm (gradNorm Dg) p (volume.restrict Ω) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω)))
    {f g : EuclideanSpace ℝ (Fin d) → ℂ}
    {u u' : EuclideanSpace ℝ (Fin d) → ℂ} {Du Du' : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {D2u D2u' : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : IsW2pSobolevOn p Ω u Du D2u)
    (heq : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, (a x i j : ℂ) * D2u i j x +
      ∑ i, (b i x : ℂ) * Du i x + (c x : ℂ) * u x - (lam : ℂ) * u x = f x)
    (hbc : IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du i x + (γ x : ℂ) * u x - g x))
    (hu' : IsW2pSobolevOn p Ω u' Du' D2u')
    (heq' : ∀ᵐ x ∂(volume.restrict Ω), ∑ i, ∑ j, (a x i j : ℂ) * D2u' i j x +
      ∑ i, (b i x : ℂ) * Du' i x + (c x : ℂ) * u' x - (lam : ℂ) * u' x = f x)
    (hbc' : IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * Du' i x + (γ x : ℂ) * u' x - g x)) :
    u' =ᵐ[volume.restrict Ω] u := by
  have hw := IsW2pSobolevOn.sub hp1 hu' hu
  have hz : IsW1pSobolevOn p Ω 0 0 :=
    ⟨MemLp.zero, fun i => MemLp.zero, fun _ => 0, fun _ => contDiff_const, by simp,
      fun i => by simp⟩
  have hbw : IsW1pZeroOn p Ω (fun x => ∑ i, (β i x : ℂ) * (Du' - Du) i x +
      (γ x : ℂ) * (u' - u) x - (0 : EuclideanSpace ℝ (Fin d) → ℂ) x) := by
    convert IsW1pZeroOn.sub hp1 hbc' hbc using 1
    funext x
    simp only [Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have h := hest _ _ _ hw 0 0 hz hbw
  have h0 : eLpNorm (fun x => ∑ i, ∑ j, (a x i j : ℂ) * (D2u' - D2u) i j x +
      ∑ i, (b i x : ℂ) * (Du' - Du) i x + (c x : ℂ) * (u' - u) x -
      (lam : ℂ) * (u' - u) x) p (volume.restrict Ω) = 0 := by
    refine (eLpNorm_congr_ae (g := 0) ?_).trans eLpNorm_zero
    filter_upwards [heq, heq'] with x hx hx'
    simp only [Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination hx' - hx
  have hg0 : gradNorm (d := d) (0 : Fin d → EuclideanSpace ℝ (Fin d) → ℂ) = 0 := by
    funext x
    simp [gradNorm]
  rw [h0, hg0] at h
  simp only [eLpNorm_zero, mul_zero, add_zero] at h
  have h1 : ENNReal.ofReal lam * eLpNorm (u' - u) p (volume.restrict Ω) = 0 :=
    le_antisymm (le_trans le_add_self h) zero_le
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact absurd h2 (ENNReal.ofReal_pos.2 hlam).ne'
  · have := (eLpNorm_eq_zero_iff (zero_lt_one.trans_le hp1).ne').1 h2
    filter_upwards [this] with x hx
    simpa [sub_eq_zero] using hx

end ReactionDiffusionLib.EllipticOblique.Existence

end
