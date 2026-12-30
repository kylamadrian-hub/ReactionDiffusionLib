/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# Uniqueness, symmetry and congruence of Gilbarg–Trudinger weak derivatives

Gilbarg–Trudinger, §7.3 (p. 150): weak derivatives are unique up to sets of measure zero. For the
class `HasW2pWeakDerivs` (GT §7.5) this file records, on an open set `Ω : Set _`:
* two functions equal a.e. on `Ω` have a.e. equal weak derivatives (for possibly different
  exponents);
* the weak Hessian is a.e. symmetric, `Dᵢⱼu = Dⱼᵢu`;
* `HasW2pWeakDerivs` is invariant under a.e. changes of `u`, `Du`, `D2u`.
Uniqueness and symmetry are thin wrappers of the Tau Ceti forms in
`ReactionDiffusionLib.GilbargTrudinger` (`hasWeakLineDerivOn_Du`, `hasWeakLineDerivOn_D2u`,
`ae_D2u_symm_of_hasW2pWeakDerivs`, stated for `Ω : Opens _`). These are used to pass between
the solutions of the oblique problem for different exponents `q` and to replace `u` by its
continuous representative (Lam–Lou, p. 14: eigenfunctions in `∩_{p>1} W^{2,p}(Ω)`).

## Main statements

* `ae_eq_of_setIntegral_mul_eq`: fundamental lemma on `Ω` (`Lᵖ` data).
* `HasW2pWeakDerivs.ae_eq_grad`, `HasW2pWeakDerivs.ae_eq_hess`: uniqueness.
* `HasW2pWeakDerivs.hess_symm`: symmetry.
* `HasW2pWeakDerivs.congr_ae`: congruence.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal ContDiff

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou.StrongMax

variable {n : ℕ}

/-- **Fundamental lemma on `Ω`.** If `f ∈ Lᵖ(Ω)`, `g ∈ L^q(Ω)` (`p, q ≥ 1`) and
`∫_Ω φ f = ∫_Ω φ g` for every smooth `φ` with compact support in the open set `Ω`, then `f = g`
a.e. on `Ω`. -/
theorem ae_eq_of_setIntegral_mul_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f p (volume.restrict Ω)) (hg : MemLp g q (volume.restrict Ω))
    (h : ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → ∫ x in Ω, φ x * f x = ∫ x in Ω, φ x * g x) :
    f =ᵐ[volume.restrict Ω] g := by
  have hloc : LocallyIntegrableOn (f - g) Ω volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((hf.locallyIntegrable hp).sub (hg.locallyIntegrable hq))
  have hz := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hc hs => by
    have hφc : Continuous φ := hφ.continuous
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), zero_smul]]
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (integrable_mul_of_memLp hp hf hφc hc)
      (integrable_mul_of_memLp hq hg hφc hc), h φ hφ hc hs, sub_self]
  rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
  filter_upwards [hz] with x hx hxΩ
  exact sub_eq_zero.mp (hx hxΩ)

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {p q : ℝ≥0∞}
  {u u' : EuclideanSpace ℝ (Fin n) → ℝ} {Du Du' : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
  {D2u D2u' : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}

/-- **Uniqueness of the weak gradient** (possibly different exponents), from the Tau Ceti form
`GilbargTrudinger.hasWeakLineDerivOn_Du` and `TauCeti.HasWeakLineDerivOn.ae_eq`. -/
theorem HasW2pWeakDerivs.ae_eq_grad (hΩ : IsOpen Ω) (h : HasW2pWeakDerivs Ω p u Du D2u)
    (h' : HasW2pWeakDerivs Ω q u' Du' D2u') (huu : u =ᵐ[volume.restrict Ω] u') (i : Fin n) :
    Du i =ᵐ[volume.restrict Ω] Du' i :=
  (hasWeakLineDerivOn_Du (Ω := ⟨Ω, hΩ⟩) h i).ae_eq
    ((hasWeakLineDerivOn_Du (Ω := ⟨Ω, hΩ⟩) h' i).congr_ae huu.symm)

/-- **Uniqueness of the weak Hessian** (possibly different exponents), from
`GilbargTrudinger.hasWeakLineDerivOn_D2u`. -/
theorem HasW2pWeakDerivs.ae_eq_hess (hΩ : IsOpen Ω) (h : HasW2pWeakDerivs Ω p u Du D2u)
    (h' : HasW2pWeakDerivs Ω q u' Du' D2u') (huu : u =ᵐ[volume.restrict Ω] u') (i j : Fin n) :
    D2u i j =ᵐ[volume.restrict Ω] D2u' i j :=
  (hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩ⟩) h i j).ae_eq
    ((hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩ⟩) h' i j).congr_ae
      (HasW2pWeakDerivs.ae_eq_grad hΩ h h' huu i).symm)

/-- **Symmetry of the weak Hessian**: `Dᵢⱼu = Dⱼᵢu` a.e. on `Ω` (a wrapper of
`GilbargTrudinger.ae_D2u_symm_of_hasW2pWeakDerivs` for `Ω : Set`). -/
theorem HasW2pWeakDerivs.hess_symm (hΩ : IsOpen Ω) (h : HasW2pWeakDerivs Ω p u Du D2u)
    (i j : Fin n) : D2u i j =ᵐ[volume.restrict Ω] D2u j i :=
  ae_D2u_symm_of_hasW2pWeakDerivs (Ω := ⟨Ω, hΩ⟩) h i j

/-- **Congruence**: `HasW2pWeakDerivs` only depends on the a.e. classes of `u`, `Du`, `D2u`
on `Ω`. -/
theorem HasW2pWeakDerivs.congr_ae (h : HasW2pWeakDerivs Ω p u Du D2u)
    (hu : u' =ᵐ[volume.restrict Ω] u) (hDu : ∀ i, Du' i =ᵐ[volume.restrict Ω] Du i)
    (hD2u : ∀ i j, D2u' i j =ᵐ[volume.restrict Ω] D2u i j) :
    HasW2pWeakDerivs Ω p u' Du' D2u' := by
  obtain ⟨hp, h0, h1, h2, h3, h4⟩ := h
  refine ⟨hp, h0.ae_eq hu.symm, fun i => (h1 i).ae_eq (hDu i).symm,
    fun i j => (h2 i j).ae_eq (hD2u i j).symm, fun φ hφ hc hs i => ?_,
    fun φ hφ hc hs i j => ?_⟩
  · have e1 : ∫ x in Ω, φ x * Du' i x = ∫ x in Ω, φ x * Du i x :=
      integral_congr_ae ((hDu i).mono fun x hx => by simp only [hx])
    have e2 : ∫ x in Ω, u' x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (hu.mono fun x hx => by simp only [hx])
    rw [e1, e2, h3 φ hφ hc hs i]
  · have e1 : ∫ x in Ω, φ x * D2u' i j x = ∫ x in Ω, φ x * D2u i j x :=
      integral_congr_ae ((hD2u i j).mono fun x hx => by simp only [hx])
    have e2 : ∫ x in Ω, u' x *
          iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        ∫ x in Ω, u x *
          iteratedFDeriv ℝ 2 φ x ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
      integral_congr_ae (hu.mono fun x hx => by simp only [hx])
    rw [e1, e2, h4 φ hφ hc hs i j]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
