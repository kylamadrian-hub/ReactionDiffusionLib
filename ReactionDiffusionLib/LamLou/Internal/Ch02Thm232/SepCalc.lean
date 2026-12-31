/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A product structure gives a separable time derivative (internal)

Lam–Lou Theorem 2.3.2, final step. If `m (x, t) = A x + B t + Z t * W x` on `Ω × ℝ`, with `Z`
differentiable with a continuous `1`-periodic derivative `Z'` and `m` of class `C²` on
`closure Ω × ℝ`, then the spatial gradient of `∂ₜ m` separates:
`∇ₓ ∂ₜ m (x, t) = g t • φ x` with `φ` continuous on `closure Ω` and `g` continuous and
`1`-periodic. This is the negation of the non-separability hypothesis of the theorem.

No regularity of `A`, `B`, `W` is used: with `t₀` such that `Z' t₀ ≠ 0` (if any),
`∂ₜ m (y, t) = ∂ₜ m (x, t) + (Z' t / Z' t₀) (∂ₜ m (y, t₀) - ∂ₜ m (x, t₀))`
on `Ω`. The main
statement is derived from `exists_sep_of_product_aux`, its version over a real Hilbert space.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.exists_sep_of_product`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `exists_sep_of_product` over a general real Hilbert space. -/
theorem exists_sep_of_product_aux {Ω : Set E} (hΩo : IsOpen Ω)
    (hu : UniqueDiffOn ℝ (closure Ω ×ˢ (Set.univ : Set ℝ)))
    {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    {A W : E → ℝ} {B Z Z' : ℝ → ℝ} (hZ : ∀ t, HasDerivAt Z (Z' t) t)
    (hZ'c : Continuous Z') (hZ'p : ∀ t, Z' (t + 1) = Z' t)
    (hprod : ∀ x ∈ Ω, ∀ t : ℝ, m (x, t) = A x + B t + Z t * W x) :
    ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ,
        gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x := by
  set S : Set (E × ℝ) := closure Ω ×ˢ Set.univ with hSdef
  -- the time profile `g` with `Z' t = g t * Z' t₀`
  obtain ⟨t₀, g, hgc, hgp, hg⟩ : ∃ (t₀ : ℝ) (g : ℝ → ℝ), Continuous g ∧
      (∀ t, g (t + 1) = g t) ∧ ∀ t, Z' t = g t * Z' t₀ := by
    by_cases h : ∃ t₀, Z' t₀ ≠ 0
    · obtain ⟨t₀, ht₀⟩ := h
      refine ⟨t₀, fun t => Z' t / Z' t₀, hZ'c.div_const _, fun t => by simp [hZ'p], ?_⟩
      intro t
      field_simp
    · push Not at h
      exact ⟨0, fun _ => 0, continuous_const, fun _ => rfl, fun t => by simp [h]⟩
  -- interior points of `S`
  have hS : ∀ y ∈ Ω, ∀ s : ℝ, S ∈ 𝓝 (y, s) := by
    intro y hy s
    refine mem_of_superset ((hΩo.prod isOpen_univ).mem_nhds ⟨hy, Set.mem_univ s⟩) ?_
    exact Set.prod_mono subset_closure le_rfl
  have hm1 : ContDiffOn ℝ 1 (fun p => fderivWithin ℝ m S p) S :=
    hm.fderivWithin hu (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  set D2 := fderivWithin ℝ (fderivWithin ℝ m S) S with hD2
  have hD2c : ContinuousOn D2 S := hm1.continuousOn_fderivWithin hu le_rfl
  -- the candidate `φ`
  let L : E → E →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).comp
      ((D2 (x, t₀)).comp (ContinuousLinearMap.inl ℝ E ℝ))
  refine ⟨fun x => (InnerProductSpace.toDual ℝ E).symm (L x), g, ?_, hgc, hgp, ?_⟩
  · have h1 : ContinuousOn (fun x : E => D2 (x, t₀)) (closure Ω) :=
      hD2c.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, Set.mem_univ _⟩)
    have h2 : ContinuousOn L (closure Ω) := by
      exact continuousOn_const.clm_comp (h1.clm_comp continuousOn_const)
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn h2
  -- time derivatives on `Ω`
  have hdiff : ∀ y ∈ Ω, ∀ s : ℝ,
      HasDerivAt (fun s => m (y, s)) (fderivWithin ℝ m S (y, s) ((0 : E), (1 : ℝ))) s := by
    intro y hy s
    have hda : DifferentiableAt ℝ m (y, s) :=
      (hm.differentiableOn (by norm_num)).differentiableAt (hS y hy s)
    have hf : HasFDerivAt m (fderivWithin ℝ m S (y, s)) (y, s) := by
      rw [fderivWithin_of_mem_nhds (hS y hy s)]
      exact hda.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt s hf ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
  have hF : ∀ y ∈ Ω, ∀ x ∈ Ω, ∀ t : ℝ, deriv (fun s => m (y, s)) t =
      deriv (fun s => m (x, s)) t + Z' t * (W y - W x) := by
    intro y hy x hx t
    have heq : (fun s => m (y, s)) =
        fun s => (m (x, s) + (A y - A x)) + Z s * (W y - W x) := by
      funext s
      rw [hprod y hy s, hprod x hx s]
      ring
    have hd : HasDerivAt (fun s => m (x, s) + (A y - A x) + Z s * (W y - W x))
        (fderivWithin ℝ m S (x, t) ((0 : E), (1 : ℝ)) + Z' t * (W y - W x)) t :=
      HasDerivAt.add ((hdiff x hx t).add_const (A y - A x)) ((hZ t).mul_const (W y - W x))
    rw [heq, hd.deriv, (hdiff x hx t).deriv]
  -- the spatial derivative of `∂ₜ m (·, t₀)`
  have hL : ∀ x ∈ Ω, HasFDerivAt (fun y => deriv (fun s => m (y, s)) t₀) (L x) x := by
    intro x hx
    have hev : (fun y => fderivWithin ℝ m S (y, t₀) ((0 : E), (1 : ℝ))) =ᶠ[𝓝 x]
        fun y => deriv (fun s => m (y, s)) t₀ := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact ((hdiff y hy t₀).deriv).symm
    refine HasFDerivAt.congr_of_eventuallyEq ?_ hev.symm
    have hdS : HasFDerivAt (fderivWithin ℝ m S) (D2 (x, t₀)) (x, t₀) := by
      have hda : DifferentiableAt ℝ (fderivWithin ℝ m S) (x, t₀) :=
        (hm1.differentiableOn one_ne_zero).differentiableAt (hS x hx t₀)
      rw [hD2, fderivWithin_of_mem_nhds (hS x hx t₀)]
      exact hda.hasFDerivAt
    have hp : HasFDerivAt (fun y : E => (y, t₀)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t₀ x)
    exact (ContinuousLinearMap.apply ℝ ℝ ((0 : E), (1 : ℝ))).hasFDerivAt.comp x
      (hdS.comp x hp)
  intro x hx t
  have hev : (fun y => deriv (fun s => m (x, s)) t +
      g t * (deriv (fun s => m (y, s)) t₀ - deriv (fun s => m (x, s)) t₀)) =ᶠ[𝓝 x]
      fun y => deriv (fun s => m (y, s)) t := by
    filter_upwards [hΩo.mem_nhds hx] with y hy
    rw [hF y hy x hx t, hF y hy x hx t₀, hg t]
    ring
  have hd : HasFDerivAt (fun y => deriv (fun s => m (y, s)) t) (g t • L x) x :=
    ((((hL x hx).sub_const _).const_mul (g t)).const_add _).congr_of_eventuallyEq hev.symm
  rw [gradient, hd.fderiv, map_smul]

/-- A product structure `m (x, t) = A x + B t + Z t * W x` on `Ω × ℝ` makes the spatial gradient
of `∂ₜ m` separable. -/
theorem exists_sep_of_product {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩo : IsOpen Ω)
    (hu : UniqueDiffOn ℝ (closure Ω ×ˢ (Set.univ : Set ℝ)))
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    {A W : EuclideanSpace ℝ (Fin N) → ℝ} {B Z Z' : ℝ → ℝ}
    (hZ : ∀ t, HasDerivAt Z (Z' t) t)
    (hZ'c : Continuous Z') (hZ'p : ∀ t, Z' (t + 1) = Z' t)
    (hprod : ∀ x ∈ Ω, ∀ t : ℝ, m (x, t) = A x + B t + Z t * W x) :
    ∃ (φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ,
        gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x := by
  exact exists_sep_of_product_aux hΩo hu hm hZ hZ'c hZ'p hprod

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232
