/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135
public import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Lemma139
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-!
# Lam–Lou, Lemma 1.3.5 in the setting of Chapter 1 (internal form)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Lemma 1.3.5
(p. 15): "Let `p > N`. Suppose `w ∈ W^{2,p}(Ω)` is a nonnegative, strong solution to `L w ≥ 0`
in `Ω`, `B w ≥ 0` on `∂Ω`. If `inf_Ω w = 0`, then `w ≡ 0` in `Ω̄`."

This file derives the statement in the standing setting of Chapter 1 (smooth bounded domain,
coefficients continuous on `Ω̄`, uniform ellipticity, `pⁱnᵢ > 0`) from the internal form
`ReactionDiffusionLib.LamLou.StrongMax.eqOn_zero_of_bookOp_nonneg_of_oblique`:

* `w ∈ C¹(Ω̄)` is obtained from the continuity of `w` and of its weak gradient `Dw` on `Ω̄`
  (`hasFDerivAt_of_hasW2pWeakDerivs`: a continuous function whose weak gradient is continuous
  is classically differentiable, with derivative the weak gradient);
* the interior ball with `⟪p(x), x - y⟫ > 0` at every boundary point comes from the interior
  sphere condition of the smooth boundary (`exists_ball_subset_of_isSmoothBoundedDomain`) and
  `⟪p, n⟫ > 0`;
* the bounds `|aᵢⱼ|, ‖b‖, |c| ≤ K` come from the continuity of the coefficients on `Ω̄`.

The case `N = 0` (a one-point space) is elementary.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.hasFDerivAt_of_hasW2pWeakDerivs`
* `ReactionDiffusionLib.LamLou.Internal.lemma135_main`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer, 2022,
  Lemma 1.3.5 and its proof.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal

open MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ}

/-- The coordinate projection `EuclideanSpace.proj i` evaluates the `i`-th coordinate. -/
theorem proj_apply' (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.proj (𝕜 := ℝ) i v = v i :=
  rfl

/-- **A continuous function with a continuous weak gradient is `C¹`.** If `w` has weak first
derivatives `Dw` on an open set `Ω` (`HasW2pWeakDerivs`) and `w`, `Dw` are continuous on `Ω`, then
`w` has Fréchet derivative `∑ᵢ Dwᵢ(x) eᵢ*` at every `x ∈ Ω`. -/
theorem hasFDerivAt_of_hasW2pWeakDerivs {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {q : ℝ≥0∞} {w : EuclideanSpace ℝ (Fin n) → ℝ} {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hW : HasW2pWeakDerivs Ω q w Dw D2w)
    (hwc : ContinuousOn w Ω) (hDc : ∀ i, ContinuousOn (Dw i) Ω) :
    ∀ x ∈ Ω, HasFDerivAt w (∑ i, Dw i x • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  set O : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩ with hO
  have hW' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin n))) q w Dw D2w := hW
  set U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ ∑ i, Dw i x • EuclideanSpace.proj (𝕜 := ℝ) i with hU
  have hUapply : ∀ x v, U x v = ∑ j, v j * Dw j x := fun x v ↦ by
    simp only [hU, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, proj_apply',
      smul_eq_mul, mul_comm]
  have hloc : LocallyIntegrableOn w O volume :=
    locallyIntegrableOn_of_memLp_restrict hW.1 hW.2.1
  have hweak : HasWeakFDerivOn volume O w U := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsum := HasWeakLineDerivOn.sum_direction (μ := volume) (Ω := O) (u := w)
      (u' := fun j ↦ v j • Dw j) (w := fun j ↦ v j • EuclideanSpace.single j (1 : ℝ))
      Finset.univ hloc fun j _ ↦ (hasWeakLineDerivOn_Du hW' j).smul_direction (v j)
    have hv : ∑ j, v j • EuclideanSpace.single j (1 : ℝ) = v := by
      ext k
      simp [Pi.single_apply]
    rw [hv] at hsum
    convert hsum using 1
    funext x
    simp only [hUapply, Pi.smul_apply, smul_eq_mul]
  have hUc : ContinuousOn U O :=
    continuousOn_finsetSum _ fun i _ ↦ (hDc i).smul continuousOn_const
  obtain ⟨g, hg, hae, hfd⟩ := hweak.exists_contDiffOn_one_ae_eq hUc
  have heq : EqOn w g Ω := Measure.eqOn_open_of_ae_eq hae hΩ hwc hg.continuousOn
  intro x hx
  exact (hfd x hx).congr_of_eventuallyEq (Filter.eventually_of_mem (hΩ.mem_nhds hx) heq)

/-- **Internal form of Lam–Lou, Lemma 1.3.5** (p. 15), with the standing setting
`IsObliqueEllipticSetting` split into its components (`p₀ ≥ 0` is not used): if `w ∈ W^{2,q}(Ω)`,
`q > N`, is nonnegative in `Ω`, continuous with continuous weak gradient on `Ω̄`, `L w ≥ 0` a.e.
in `Ω`, `B w ≥ 0` on `∂Ω` and `inf_Ω w = 0`, then `w ≡ 0` on `Ω̄`. -/
theorem lemma135_main {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hΩ : IsSmoothConnectedDomain Ω)
    (ha : ContinuousOn a (closure Ω)) (hb : ContinuousOn b (closure Ω))
    (hc : ContinuousOn c (closure Ω))
    (hell : ∃ lam0 : ℝ, 0 < lam0 ∧ ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hp : ∀ x ∈ frontier Ω, 0 < inner ℝ (p x) (-inwardUnitNormal Ω x))
    {q : ℝ≥0∞} (hq : (n : ℝ≥0∞) < q) {w : EuclideanSpace ℝ (Fin n) → ℝ}
    {Dw : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2w : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : HasW2pWeakDerivs Ω q w Dw D2w) (hw_cont : ContinuousOn w (closure Ω))
    (hDw_cont : ∀ i, ContinuousOn (Dw i) (closure Ω)) (hw_nonneg : ∀ x ∈ Ω, 0 ≤ w x)
    (hLw : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ -strongOp a b c w Dw D2w x)
    (hBw : ∀ x ∈ frontier Ω, 0 ≤ ∑ i, p x i * Dw i x + p0 x * w x)
    (hinf : sInf (w '' Ω) = 0) :
    ∀ x ∈ closure Ω, w x = 0 := by
  have hΩb := hΩ.isSmoothBoundedDomain
  have hΩc := (isSmoothConnectedDomain_iff.1 hΩ).2
  have hΩo := hΩb.isOpen
  have hne := hΩc.nonempty
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    have hsing : ∀ x y : EuclideanSpace ℝ (Fin 0), x = y := fun x y ↦
      PiLp.ext fun i ↦ i.elim0
    obtain ⟨z, hz⟩ := hne
    have himg : w '' Ω = {w z} := by
      ext t
      simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨y, _, hy⟩ ↦ by rw [← hy, hsing y z], fun ht ↦ ⟨z, hz, ht.symm⟩⟩
    rw [himg, csInf_singleton] at hinf
    intro x _
    rw [hsing x z]
    exact hinf
  obtain ⟨lam, hlam, hell'⟩ := hell
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  set Dw₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ↦ ∑ i, Dw i x • EuclideanSpace.proj (𝕜 := ℝ) i with hDw₁
  have hfd := hasFDerivAt_of_hasW2pWeakDerivs hΩo hw (hw_cont.mono subset_closure)
    fun i ↦ (hDw_cont i).mono subset_closure
  have hDw₁c : ContinuousOn Dw₁ (closure Ω) :=
    continuousOn_finsetSum _ fun i _ ↦ (hDw_cont i).smul continuousOn_const
  have hsph : ∀ x ∈ frontier Ω, ∃ y : EuclideanSpace ℝ (Fin n), ∃ R : ℝ, 0 < R ∧
      ball y R ⊆ Ω ∧ ‖x - y‖ = R ∧ 0 < ⟪p x, x - y⟫ := fun x hx ↦ by
    obtain ⟨hν1, R, hR, hball⟩ := exists_ball_subset_of_isSmoothBoundedDomain hΩb hx
    refine ⟨x + R • inwardUnitNormal Ω x, R, hR, hball, ?_, ?_⟩
    · rw [sub_add_cancel_left, norm_neg, norm_smul, hν1, mul_one, Real.norm_of_nonneg hR.le]
    · have := mul_pos hR (hp x hx)
      rw [inner_neg_right] at this
      rw [sub_add_cancel_left, inner_neg_right, real_inner_smul_right]
      linarith
  have hB : ∀ x ∈ frontier Ω, 0 ≤ Dw₁ x (p x) + p0 x * w x := fun x hx ↦ by
    have h := hBw x hx
    simp only [hDw₁, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply, proj_apply',
      smul_eq_mul]
    simpa only [mul_comm] using h
  have hL : ∀ᵐ x ∂(volume.restrict Ω), 0 ≤ StrongMax.bookOp a b c w Dw D2w x :=
    hLw.mono fun x hx ↦ by rwa [StrongMax.bookOp_eq_neg_strongOp]
  have h := StrongMax.eqOn_zero_of_bookOp_nonneg_of_oblique hn hΩo hΩc.isPreconnected
    hΩb.isBounded hne hlam hell' (fun x hx ↦ hK x (subset_closure hx)) hw hq.le hL hw_cont
    hw_nonneg (fun x hx ↦ (hfd x hx).differentiableAt.differentiableWithinAt) hDw₁c
    (fun x hx ↦ (hfd x hx).fderiv.symm) hsph hB hinf
  exact eq_zero_on_closure hw_cont h

end ReactionDiffusionLib.LamLou.Internal

end
