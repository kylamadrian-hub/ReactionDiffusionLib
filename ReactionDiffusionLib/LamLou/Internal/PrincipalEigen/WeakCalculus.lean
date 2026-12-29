/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# Products and reciprocals of `W^{2,p}` functions with continuous gradients

Weak-derivative calculus in the class of Gilbarg–Trudinger (`HasW2pWeakDerivs`, test functions
in `C¹_c(Ω)` and `C²_c(Ω)`), for functions that are continuous with continuous weak gradient on
`Ω̄` (the strong solutions of Lam–Lou, §1.3):

* `setIntegral_mul_eq_neg_of_hasWeakLineDerivOn`: a weak derivative in the sense of Tau Ceti
  (smooth test functions) satisfies the integration by parts identity for `C¹` test functions
  with compact support in `Ω` (Leibniz rule with the Lipschitz factor `φ` and a smooth cut-off);
* `hasW2pWeakDerivs_of_hasWeakLineDerivOn`: the converse of
  `GilbargTrudinger.hasWeakLineDerivOn_Du`/`_D2u`;
* `HasW2pWeakDerivs.mul_of_continuousOn`: `D(fg) = Df g + f Dg`,
  `D²(fg) = D²f g + Df ⊗ Dg + Dg ⊗ Df + f D²g`;
* `HasW2pWeakDerivs.inv_of_continuousOn`: `D(1/g) = −Dg/g²`,
  `D²(1/g) = −D²g/g² + 2 Dg ⊗ Dg/g³` for `g > 0` on `Ω̄`.

They are the calculus behind the computation (1.26)–(1.30) in the proof of Lam–Lou,
Theorem 1.3.6 (`v = φ/φ₁`, `|v|²`).

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer, §7.3 (weak derivatives, product rule).
* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, (1.26)–(1.30).
-/

public section

open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff Distributions Topology

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- **Weak derivatives against `C¹` test functions.** If `F'` is the weak derivative of `F` in
the direction `v` on the open set `Ω` (smooth test functions), then
`∫_Ω φ F' = −∫_Ω F ∂_v φ` for every `φ ∈ C¹` with compact support in `Ω`. -/
theorem setIntegral_mul_eq_neg_of_hasWeakLineDerivOn (hΩ : IsOpen Ω)
    {F F' : EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n)}
    (h : HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ F F' v) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    ∫ x in Ω, φ x * F' x = -∫ x in Ω, F x * fderiv ℝ φ x v := by
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ := exists_open_between_and_isCompact_closure hc hΩ hs
  obtain ⟨V₁, hV₁o, hKV₁, hV₁V, -⟩ := exists_open_between_and_isCompact_closure hc hVo hKV
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hVo isClosed_closure hV₁V
  have hχts : tsupport χ = closure V := by rw [tsupport, hχs]
  have hχc : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hχts]
    exact hVc
  have hχsub : tsupport χ ⊆ Ω := by rw [hχts]; exact hVΩ
  let χT : 𝓓(⟨Ω, hΩ⟩, ℝ) := TestFunction.mk χ hχ hχc hχsub
  obtain ⟨Kφ, hφL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hφ one_ne_zero
  have key := (hasWeakLineDerivOn_iff_testFunction.1 (h.lipschitzWith_smul hφL)).2.2.2 χT
  have hχT : ∀ x, (χT : EuclideanSpace ℝ (Fin n) → ℝ) x = χ x := fun _ => rfl
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hlφ : ∀ x, lineDeriv ℝ φ x v = fderiv ℝ φ x v := fun x =>
    (hφd x).lineDeriv_eq_fderiv
  -- the left side vanishes: `∂_v χ = 0` near `tsupport φ`, and `φ = 0` off it
  have hL : ∀ x, lineDeriv ℝ (χT : EuclideanSpace ℝ (Fin n) → ℝ) x v • (φ x • F x) = 0 := by
    intro x
    by_cases hx : x ∈ V₁
    · have heq : (χT : EuclideanSpace ℝ (Fin n) → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        eventually_of_mem (hV₁o.mem_nhds hx) fun y hy => (hχ1 y).1 (subset_closure hy)
      rw [heq.lineDeriv_eq]
      simp [lineDeriv]
    · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hKV₁ h'), zero_smul, smul_zero]
  -- the right side: `χ = 1` on `tsupport φ`
  have hR : ∀ x, (χT : EuclideanSpace ℝ (Fin n) → ℝ) x •
      (φ x • F' x + lineDeriv ℝ φ x v • F x) = φ x * F' x + F x * fderiv ℝ φ x v := by
    intro x
    rw [hχT, hlφ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [(hχ1 x).1 (subset_closure (hKV₁ hx))]; ring
    · rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]; simp
  simp only [hL, integral_zero, hR] at key
  have hi1 : Integrable fun x => φ x * F' x := by
    simpa only [smul_eq_mul] using
      h.locallyIntegrableOn_deriv.integrable_smul_left_of_hasCompactSupport hφ.continuous hc hs
  have hφv : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi2 : Integrable fun x => F x * fderiv ℝ φ x v := by
    have := h.locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport hφv
      (hc.fderiv_apply (𝕜 := ℝ) v) ((tsupport_fderiv_apply_subset ℝ v).trans hs)
    simpa only [smul_eq_mul, mul_comm] using this
  rw [integral_add hi1 hi2] at key
  rw [StrongMax.setIntegral_eq_integral_of_tsupport hs fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul],
    StrongMax.setIntegral_eq_integral_of_tsupport hs fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ hx]; simp]
  linarith

/-- **`W^{2,p}` from weak line derivatives.** If `f`, `Df i`, `D2f i j` are in `Lᵖ(Ω)`, `Df i` is
the weak derivative of `f` in the direction `eᵢ` and `D2f i j` that of `Df i` in the direction
`eⱼ` (Tau Ceti, smooth test functions), then `HasW2pWeakDerivs Ω p f Df D2f`. -/
theorem hasW2pWeakDerivs_of_hasWeakLineDerivOn (hΩ : IsOpen Ω) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2f : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (h0 : MemLp f p (volume.restrict Ω)) (h1 : ∀ i, MemLp (Df i) p (volume.restrict Ω))
    (h2 : ∀ i j, MemLp (D2f i j) p (volume.restrict Ω))
    (hD : ∀ i, HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ f (Df i) (EuclideanSpace.single i 1))
    (hD2 : ∀ i j, HasWeakLineDerivOn volume ⟨Ω, hΩ⟩ (Df i) (D2f i j)
      (EuclideanSpace.single j 1)) :
    HasW2pWeakDerivs Ω p f Df D2f := by
  refine ⟨hp, h0, h1, h2, fun φ hφ hc hs i =>
    setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ (hD i) hφ hc hs, fun φ hφ hc hs i j => ?_⟩
  set ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y => fderiv ℝ φ y (EuclideanSpace.single j 1)
  have hψ : ContDiff ℝ 1 ψ := (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hψc : HasCompactSupport ψ := hc.fderiv_apply (𝕜 := ℝ) _
  have hψs : tsupport ψ ⊆ Ω := (tsupport_fderiv_apply_subset ℝ _).trans hs
  have key : ∀ x, iteratedFDeriv ℝ 2 φ x
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    intro x
    have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    rw [iteratedFDeriv_two_apply, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  simp only [key]
  rw [setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ (hD2 i j) (hφ.of_le (by norm_num)) hc hs]
  have e := setIntegral_mul_eq_neg_of_hasWeakLineDerivOn hΩ (hD i) hψ hψc hψs
  have e' : ∫ x in Ω, Df i x * fderiv ℝ φ x (EuclideanSpace.single j 1) =
      ∫ x in Ω, ψ x * Df i x := by
    simp only [ψ, mul_comm]
  rw [e', e, neg_neg]

/-- A function continuous on `Ω` with continuous weak gradient on `Ω` is `C¹` on the open set
`Ω`, and its partial derivatives are the weak ones. -/
theorem contDiffOn_of_hasW2pWeakDerivs (hΩ : IsOpen Ω) {q : ℝ≥0∞}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Df : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2f : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hW : HasW2pWeakDerivs Ω q f Df D2f)
    (hfc : ContinuousOn f Ω) (hDc : ∀ i, ContinuousOn (Df i) Ω) :
    ContDiffOn ℝ 1 f Ω ∧ ∀ x ∈ Ω, ∀ i, fderiv ℝ f x (EuclideanSpace.single i 1) = Df i x := by
  have hF := hasFDerivAt_of_hasW2pWeakDerivs hΩ hW hfc hDc
  have hfd : ∀ x ∈ Ω, fderiv ℝ f x = ∑ i, Df i x • EuclideanSpace.proj (𝕜 := ℝ) i :=
    fun x hx => (hF x hx).fderiv
  refine ⟨?_, fun x hx i => ?_⟩
  · rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun x hx => (hF x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    refine ContinuousOn.congr (f := fun x => ∑ i, Df i x • EuclideanSpace.proj (𝕜 := ℝ) i)
      (continuousOn_finsetSum _ fun i _ => (hDc i).smul continuousOn_const) fun x hx => hfd x hx
  · rw [hfd x hx]
    simp

/-- A function continuous on the compact set `Ω̄` times an `Lᵖ(Ω)` function is in `Lᵖ(Ω)`. -/
theorem memLp_mul_of_continuousOn (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {p : ℝ≥0∞}
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} (hF : MemLp F p (volume.restrict Ω))
    (hG : ContinuousOn G (closure Ω)) : MemLp (fun x => G x * F x) p (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hG
  refine hF.of_le_mul (c := C)
    (((hG.mono subset_closure).aestronglyMeasurable hΩ.measurableSet).mul
      hF.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)

/-- **Product rule.** If `f, g ∈ W^{2,q}(Ω)` are continuous with continuous weak gradients on
`Ω̄` (`Ω` open and bounded), then `fg ∈ W^{2,q}(Ω)` with `D(fg) = Df g + f Dg` and
`D²(fg) = D²f g + Df ⊗ Dg + Dg ⊗ Df + f D²g`. -/
theorem HasW2pWeakDerivs.mul_of_continuousOn (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ≥0∞} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {Df Dg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2f D2g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : HasW2pWeakDerivs Ω q f Df D2f) (hg : HasW2pWeakDerivs Ω q g Dg D2g)
    (hfc : ContinuousOn f (closure Ω)) (hDfc : ∀ i, ContinuousOn (Df i) (closure Ω))
    (hgc : ContinuousOn g (closure Ω)) (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω)) :
    HasW2pWeakDerivs Ω q (fun x => f x * g x) (fun i x => Df i x * g x + f x * Dg i x)
      (fun i j x => D2f i j x * g x + Df i x * Dg j x + Df j x * Dg i x + f x * D2g i j x) := by
  set O : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hf' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin n))) q f Df D2f := hf
  have hg' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin n))) q g Dg D2g := hg
  obtain ⟨hfC, hfD⟩ := contDiffOn_of_hasW2pWeakDerivs hΩ hf (hfc.mono subset_closure)
    fun i => (hDfc i).mono subset_closure
  obtain ⟨hgC, hgD⟩ := contDiffOn_of_hasW2pWeakDerivs hΩ hg (hgc.mono subset_closure)
    fun i => (hDgc i).mono subset_closure
  have hq := hf.1
  obtain ⟨-, f0, f1, f2, -, -⟩ := hf
  obtain ⟨-, g0, g1, g2, -, -⟩ := hg
  have hm : ∀ {F G : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp F q (volume.restrict Ω) →
      ContinuousOn G (closure Ω) → MemLp (fun x => G x * F x) q (volume.restrict Ω) :=
    fun hF hG => memLp_mul_of_continuousOn hΩ hΩb hF hG
  refine hasW2pWeakDerivs_of_hasWeakLineDerivOn hΩ hq ?_ (fun i => ?_) (fun i j => ?_)
    (fun i => ?_) (fun i j => ?_)
  · simpa only [mul_comm] using hm f0 hgc
  · have e1 : MemLp (fun x => Df i x * g x) q (volume.restrict Ω) := by
      simpa only [mul_comm] using hm (f1 i) hgc
    exact e1.add (hm (g1 i) hfc)
  · have e1 : MemLp (fun x => D2f i j x * g x) q (volume.restrict Ω) := by
      simpa only [mul_comm] using hm (f2 i j) hgc
    have e2 : MemLp (fun x => Df i x * Dg j x) q (volume.restrict Ω) := by
      simpa only [mul_comm] using hm (f1 i) (hDgc j)
    have e3 : MemLp (fun x => Df j x * Dg i x) q (volume.restrict Ω) := by
      simpa only [mul_comm] using hm (f1 j) (hDgc i)
    exact ((e1.add e2).add e3).add (hm (g2 i j) hfc)
  · have h1 := (hasWeakLineDerivOn_Du hf' i).contDiffOn_smul_of_ne_zero hgC one_ne_zero
    have h2 := h1.congr_ae (w := fun x => f x * g x)
      (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
    refine h2.congr_ae_deriv ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    simp only [smul_eq_mul, hgD x hx i]
    ring
  · have h1 := (hasWeakLineDerivOn_D2u hf' i j).contDiffOn_smul_of_ne_zero hgC one_ne_zero
    have h2 := (hasWeakLineDerivOn_D2u hg' i j).contDiffOn_smul_of_ne_zero hfC one_ne_zero
    have h3 := (h1.add h2).congr_ae (w := fun x => Df i x * g x + f x * Dg i x)
      (Eventually.of_forall fun x => by simp only [Pi.add_apply, smul_eq_mul]; ring)
    refine h3.congr_ae_deriv ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    simp only [Pi.add_apply, smul_eq_mul, hgD x hx j, hfD x hx j]
    ring

/-- **Reciprocal rule.** If `g ∈ W^{2,q}(Ω)` is continuous with continuous weak gradient on `Ω̄`
and `g > 0` on `Ω̄` (`Ω` open and bounded), then `1/g ∈ W^{2,q}(Ω)` with `D(1/g) = −Dg/g²` and
`D²(1/g) = −D²g/g² + 2 Dg ⊗ Dg/g³`. -/
theorem HasW2pWeakDerivs.inv_of_continuousOn (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {q : ℝ≥0∞} {g : EuclideanSpace ℝ (Fin n) → ℝ} {Dg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2g : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasW2pWeakDerivs Ω q g Dg D2g)
    (hgc : ContinuousOn g (closure Ω)) (hDgc : ∀ i, ContinuousOn (Dg i) (closure Ω))
    (hpos : ∀ x ∈ closure Ω, 0 < g x) :
    HasW2pWeakDerivs Ω q (fun x => (g x)⁻¹) (fun i x => -Dg i x * (g x)⁻¹ ^ 2)
      (fun i j x => -D2g i j x * (g x)⁻¹ ^ 2 + 2 * Dg i x * Dg j x * (g x)⁻¹ ^ 3) := by
  set O : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Ω, hΩ⟩
  have hg' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin n))) q g Dg D2g := hg
  have hF := hasFDerivAt_of_hasW2pWeakDerivs hΩ hg (hgc.mono subset_closure)
    fun i => (hDgc i).mono subset_closure
  obtain ⟨hgC, hgD⟩ := contDiffOn_of_hasW2pWeakDerivs hΩ hg (hgc.mono subset_closure)
    fun i => (hDgc i).mono subset_closure
  have hne : ∀ x ∈ Ω, g x ≠ 0 := fun x hx => (hpos x (subset_closure hx)).ne'
  have hinvc : ContinuousOn (fun x => (g x)⁻¹) (closure Ω) :=
    hgc.inv₀ fun x hx => (hpos x hx).ne'
  have hhC : ContDiffOn ℝ 1 (fun x => (g x)⁻¹) Ω := hgC.inv hne
  have hψC : ContDiffOn ℝ 1 (fun x => -(g x)⁻¹ ^ 2) Ω := (hhC.pow 2).neg
  -- classical derivatives on `Ω`
  have hdh : ∀ x ∈ Ω, ∀ i, fderiv ℝ (fun x => (g x)⁻¹) x (EuclideanSpace.single i 1) =
      -Dg i x * (g x)⁻¹ ^ 2 := by
    intro x hx i
    have hg1 : HasFDerivAt g (fderiv ℝ g x) x := (hF x hx).differentiableAt.hasFDerivAt
    have h1 : HasFDerivAt (fun y => (g y)⁻¹) ((-(g x ^ 2)⁻¹) • fderiv ℝ g x) x :=
      (hasDerivAt_inv (hne x hx)).comp_hasFDerivAt x hg1
    rw [h1.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, hgD x hx i, smul_eq_mul]
    field_simp
  have hdψ : ∀ x ∈ Ω, ∀ j, fderiv ℝ (fun x => -(g x)⁻¹ ^ 2) x (EuclideanSpace.single j 1) =
      2 * Dg j x * (g x)⁻¹ ^ 3 := by
    intro x hx j
    have hg1 : HasFDerivAt g (fderiv ℝ g x) x := (hF x hx).differentiableAt.hasFDerivAt
    have hs := ((hasDerivAt_inv (hne x hx)).pow 2).neg
    have h2 : HasFDerivAt (fun x => -(g x)⁻¹ ^ 2) _ x := hs.comp_hasFDerivAt x hg1
    rw [h2.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, hgD x hx j, smul_eq_mul]
    norm_num
    ring
  have hq := hg.1
  obtain ⟨-, g0, g1, g2, -, -⟩ := hg
  have hm : ∀ {F G : EuclideanSpace ℝ (Fin n) → ℝ}, MemLp F q (volume.restrict Ω) →
      ContinuousOn G (closure Ω) → MemLp (fun x => G x * F x) q (volume.restrict Ω) :=
    fun hF hG => memLp_mul_of_continuousOn hΩ hΩb hF hG
  have hfin : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hc0 : ∀ {G : EuclideanSpace ℝ (Fin n) → ℝ}, ContinuousOn G (closure Ω) →
      MemLp G q (volume.restrict Ω) := fun hG => by
    simpa using hm (memLp_const (1 : ℝ)) hG
  refine hasW2pWeakDerivs_of_hasWeakLineDerivOn hΩ hq (hc0 hinvc)
    (fun i => hc0 (((hDgc i).neg).mul (hinvc.pow 2))) (fun i j => ?_) (fun i => ?_)
    (fun i j => ?_)
  · refine MemLp.add ?_ (hc0 ((((continuousOn_const.mul (hDgc i)).mul (hDgc j))).mul
      (hinvc.pow 3)))
    have := hm (g2 i j).neg (hinvc.pow 2)
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [Pi.pow_apply, Pi.neg_apply]
    ring
  · have h1 := (hhC.hasWeakFDerivOn_fderiv (Ω := O) (μ := volume)).hasWeakLineDerivOn
      (EuclideanSpace.single i 1)
    exact h1.congr_ae_deriv ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => hdh x hx i))
  · have h1 := (hasWeakLineDerivOn_D2u hg' i j).contDiffOn_smul_of_ne_zero hψC one_ne_zero
    have h2 := h1.congr_ae (w := fun x => -Dg i x * (g x)⁻¹ ^ 2)
      (Eventually.of_forall fun x => by simp only [smul_eq_mul]; ring)
    refine h2.congr_ae_deriv ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => ?_))
    simp only [smul_eq_mul, hdψ x hx j]
    ring

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
