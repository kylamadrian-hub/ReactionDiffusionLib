/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue

/-!
# Lam–Lou, Theorem 1.3.6 in dimension zero

For `N = 0` the space `EuclideanSpace ℝ (Fin 0)` is a point, so the only nonempty domain is
`Ω = {0}` with empty boundary, which `IsObliqueEllipticSetting` allows. Strong solutions of
`L u = f` are then just `−c(0) u(0) = f(0)`, and the statement of Theorem 1.3.6 holds with
`μ₁ = −c(0)`, `φ₁ ≡ 1`; there are no other eigenvalues, so item 2 holds vacuously.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.lamlou_thm_1_3_6_dim_zero`
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger

variable {Ω : Set (EuclideanSpace ℝ (Fin 0))}
  {a : EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
  {b p : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)}
  {c p0 : EuclideanSpace ℝ (Fin 0) → ℝ}

theorem eq_zero_dim_zero (x : EuclideanSpace ℝ (Fin 0)) : x = 0 := Subsingleton.elim _ _

/-- In dimension zero a nonempty set is the whole (one-point) space. -/
theorem eq_univ_dim_zero (hne : Ω.Nonempty) : Ω = univ := by
  obtain ⟨y, hy⟩ := hne
  exact eq_univ_of_forall fun x => Subsingleton.elim y x ▸ hy

/-- Almost everywhere on the one-point space means at `0`. -/
theorem ae_iff_dim_zero {P : EuclideanSpace ℝ (Fin 0) → Prop} :
    (∀ᵐ x ∂(volume.restrict (univ : Set (EuclideanSpace ℝ (Fin 0)))), P x) ↔ P 0 := by
  rw [Measure.restrict_univ]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists
    exact eq_zero_dim_zero x ▸ hx
  · intro h
    exact Filter.Eventually.of_forall fun x => eq_zero_dim_zero x ▸ h

theorem strongOp_dim_zero (u : EuclideanSpace ℝ (Fin 0) → ℝ)
    (Du : Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ)
    (D2u : Fin 0 → Fin 0 → EuclideanSpace ℝ (Fin 0) → ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    strongOp a b c u Du D2u x = c x * u x := by
  simp [strongOp]

/-- Every function on the point is in `W^{2,q}` (no derivatives). -/
theorem hasW2pWeakDerivs_dim_zero {q : ℝ≥0∞} (hq : 1 ≤ q) (u : EuclideanSpace ℝ (Fin 0) → ℝ) :
    HasW2pWeakDerivs (univ : Set (EuclideanSpace ℝ (Fin 0))) q u (fun i => i.elim0)
      (fun i => i.elim0) := by
  have hu : u = fun _ => u 0 := funext fun x => by rw [eq_zero_dim_zero x]
  refine ⟨hq, ?_, fun i => i.elim0, fun i => i.elim0, fun _ _ _ _ i => i.elim0,
    fun _ _ _ _ i => i.elim0⟩
  rw [hu]
  exact memLp_const _

/-- **Strong solutions in dimension zero**: `L u = f` (with `Ω = {0}`) iff `−c(0) u(0) = f(0)`. -/
theorem isObliqueStrongSolution_dim_zero_iff (hΩ : Ω = univ) (u f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    IsObliqueStrongSolution Ω a b c p p0 u f ↔ -(c 0 * u 0) = f 0 := by
  subst hΩ
  constructor
  · rintro ⟨-, Du, D2u, -, -, hae, -⟩
    have := ae_iff_dim_zero.mp hae
    rwa [strongOp_dim_zero] at this
  · intro h
    refine ⟨continuousOn_of_forall_continuousAt fun x _ => ?_, fun i => i.elim0,
      fun i => i.elim0, fun q hq _ => hasW2pWeakDerivs_dim_zero hq.le u, fun i => i.elim0, ?_,
      fun x hx => ?_⟩
    · have : u = fun _ => u 0 := funext fun y => by rw [eq_zero_dim_zero y]
      rw [this]; exact continuousAt_const
    · rw [ae_iff_dim_zero, strongOp_dim_zero]; exact h
    · simp at hx

/-- **Lam–Lou, Theorem 1.3.6, for `N = 0`**, with `μ₁ = −c(0)` and `φ₁ ≡ 1`. -/
theorem lamlou_thm_1_3_6_dim_zero (hset : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω a b c p p0 μ1 := by
  have hΩ : Ω = univ := eq_univ_dim_zero
    (TauCeti.PDE.isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  have hsol := isObliqueStrongSolution_dim_zero_iff (a := a) (b := b) (c := c) (p := p)
    (p0 := p0) hΩ
  refine ⟨-c 0, fun _ => 1, (hsol _ _).2 (by ring), fun _ _ => one_pos, fun φ hφ => ?_, ?_, ?_,
    fun μ φ hφ _ hne => ?_⟩
  · refine ⟨φ 0, fun x _ => ?_⟩
    rw [eq_zero_dim_zero x, mul_one]
  · rintro ⟨ψ, hψ⟩
    have := (hsol _ _).1 hψ
    linarith
  · refine ⟨1, one_pos, fun μ hμ hne => ?_⟩
    exfalso
    obtain ⟨u, v, ⟨x, -, hx⟩, hu, hv⟩ := hμ
    have hu' := (hsol _ _).1 hu
    have hv' := (hsol _ _).1 hv
    rw [eq_zero_dim_zero x] at hx
    set s := -c 0 - μ.re
    have h1 : s * u 0 = -μ.im * v 0 := by simp only [s]; linarith
    have h2 : s * v 0 = μ.im * u 0 := by simp only [s]; linarith
    have hsum : s * (u 0 ^ 2 + v 0 ^ 2) = 0 := by linear_combination u 0 * h1 + v 0 * h2
    have hpos : 0 < u 0 ^ 2 + v 0 ^ 2 := by
      rcases hx with h | h
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
      · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; positivity
    have hs : s = 0 := (mul_eq_zero.mp hsum).resolve_right hpos.ne'
    have him : μ.im * (u 0 ^ 2 + v 0 ^ 2) = 0 := by
      rw [hs] at h1 h2; linear_combination v 0 * h1 - u 0 * h2
    have hi : μ.im = 0 := (mul_eq_zero.mp him).resolve_right hpos.ne'
    apply hne
    apply Complex.ext
    · simp only [Complex.ofReal_re]; simp only [s] at hs; linarith
    · simp [hi]
  · obtain ⟨x, -, hx⟩ := hne
    rw [eq_zero_dim_zero x] at hx
    have := (hsol _ _).1 hφ
    have h : (μ - -c 0) * φ 0 = 0 := by linarith
    linarith [(mul_eq_zero.mp h).resolve_right hx]

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
