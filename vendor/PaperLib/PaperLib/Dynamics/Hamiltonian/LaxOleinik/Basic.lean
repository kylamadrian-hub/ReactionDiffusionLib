module

public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Geometry.Symplectic.Hamiltonian.EulerLagrange

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Tonelli Duality, Backward Lax–Oleinik Operator, and Viscosity Definitions

This module develops the core definitions and Legendre–Fenchel duality for uniformly fiberwise
convex Lagrangians, Fathi's backward Lax–Oleinik action operator on piecewise-`C¹` curves, and
the Crandall–Lions viscosity framework for stationary Hamilton–Jacobi equations:

- Uniformly fiberwise convex Lagrangians (`Dynamics.IsUniformConvexLagrangian`), Lagrangian energy
  (`Dynamics.lagrangianEnergy`), and the Tonelli dual Hamiltonian
  (`Dynamics.tonelliDualHamiltonian`), with kinetic positive and zero negative witnesses on
  nontrivial spaces, quadratic energy coercivity, explicit upper bounds and the Young–Fenchel
  inequality, strict Legendre attainment, and compatibility with `TauCeti.legendreHamiltonian`.
- Piecewise-`C¹` action sets (`Dynamics.laxOleinikActionSet`), Fathi's backward Lax–Oleinik
  operator (`Dynamics.backwardLaxOleinik`), backward weak KAM solutions
  (`Dynamics.IsBackwardWeakKAM`), and Crandall–Lions viscosity subsolutions, supersolutions, and
  solutions (`Dynamics.IsHJViscositySubsolution`, `Dynamics.IsHJViscositySupersolution`,
  `Dynamics.IsHJViscositySolution`), together with non-degenerate positive and negative witnesses.

## Main declarations

- `Dynamics.IsUniformConvexLagrangian`, `Dynamics.lagrangianEnergy`,
  `Dynamics.tonelliDualHamiltonian`: fiberwise uniform convexity, energy, and Legendre–Fenchel
  dual Hamiltonian.
- `Dynamics.IsUniformConvexLagrangian.le_lagrangianEnergy`,
  `Dynamics.IsUniformConvexLagrangian.apply_le_add_tonelliDualHamiltonian`,
  `Dynamics.IsUniformConvexLagrangian.tonelliDualHamiltonian_fderiv_eq`,
  `Dynamics.IsUniformConvexLagrangian.tonelliDualHamiltonian_eq_legendreHamiltonian`: coercivity,
  Young–Fenchel duality, exact Legendre attainment, and bridge to `TauCeti.legendreHamiltonian`.
- `Dynamics.isUniformConvexLagrangian_half_norm_sq`,
  `Dynamics.not_isUniformConvexLagrangian_zero`,
  `Dynamics.exists_isUniformConvexLagrangian_and_not`: kinetic positive and zero negative
  non-vacuity witnesses on nontrivial spaces.
- `Dynamics.laxOleinikActionSet`, `Dynamics.backwardLaxOleinik`, `Dynamics.IsBackwardWeakKAM`:
  piecewise-`C¹` action sets, backward Lax–Oleinik operator, and backward weak KAM solutions.
- `Dynamics.IsHJViscositySubsolution`, `Dynamics.IsHJViscositySupersolution`,
  `Dynamics.IsHJViscositySolution`: Crandall–Lions viscosity subsolution, supersolution, and
  solution predicates, with nontrivial positive and negative witnesses.
-/

@[expose] public section

namespace Dynamics

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

/-! ### Uniformly convex Lagrangians and Legendre–Fenchel dual Hamiltonians -/

section TonelliDual

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Lagrangian `L : E × E → ℝ` on a real normed space `E` is **uniformly fiberwise convex**
with modulus `α₀ > 0` if each velocity fiber `v ↦ L (q, v)` is differentiable and satisfies the
global quadratic lower Taylor bound
`L (q, v) + ∂_v L (q, v) (w - v) + (α₀ / 2) ‖w - v‖² ≤ L (q, w)`. -/
def IsUniformConvexLagrangian (α₀ : ℝ) (L : E × E → ℝ) : Prop :=
  0 < α₀ ∧ (∀ q : E, Differentiable ℝ (fun v ↦ L (q, v))) ∧
    ∀ q v w : E,
      L (q, v) + fderiv ℝ (fun u ↦ L (q, u)) v (w - v) + (α₀ / 2) * ‖w - v‖ ^ 2 ≤ L (q, w)

/-- Definitional equality for `IsUniformConvexLagrangian`. -/
lemma isUniformConvexLagrangian_def (α₀ : ℝ) (L : E × E → ℝ) :
    IsUniformConvexLagrangian α₀ L =
      (0 < α₀ ∧ (∀ q : E, Differentiable ℝ (fun v ↦ L (q, v))) ∧
        ∀ q v w : E,
          L (q, v) + fderiv ℝ (fun u ↦ L (q, u)) v (w - v) + (α₀ / 2) * ‖w - v‖ ^ 2 ≤ L (q, w)) :=
  rfl

/-- Unfolding characterization of `IsUniformConvexLagrangian`. -/
@[simp, grind =]
lemma isUniformConvexLagrangian_iff {α₀ : ℝ} {L : E × E → ℝ} :
    IsUniformConvexLagrangian α₀ L ↔
      0 < α₀ ∧ (∀ q : E, Differentiable ℝ (fun v ↦ L (q, v))) ∧
        ∀ q v w : E,
          L (q, v) + fderiv ℝ (fun u ↦ L (q, u)) v (w - v) + (α₀ / 2) * ‖w - v‖ ^ 2 ≤ L (q, w) :=
  Iff.rfl

/-- The convexity modulus `α₀` of a uniformly convex Lagrangian is strictly positive. -/
lemma IsUniformConvexLagrangian.pos {α₀ : ℝ} {L : E × E → ℝ}
    (h : IsUniformConvexLagrangian α₀ L) : 0 < α₀ :=
  h.1

/-- Each velocity fiber `v ↦ L (q, v)` of a uniformly convex Lagrangian is differentiable. -/
lemma IsUniformConvexLagrangian.differentiable_snd {α₀ : ℝ} {L : E × E → ℝ}
    (h : IsUniformConvexLagrangian α₀ L) (q : E) :
    Differentiable ℝ (fun v ↦ L (q, v)) :=
  h.2.1 q

/-- Quadratic Taylor convexity inequality of a uniformly convex Lagrangian. -/
lemma IsUniformConvexLagrangian.convex_bound {α₀ : ℝ} {L : E × E → ℝ}
    (h : IsUniformConvexLagrangian α₀ L) (q v w : E) :
    L (q, v) + fderiv ℝ (fun u ↦ L (q, u)) v (w - v) + (α₀ / 2) * ‖w - v‖ ^ 2 ≤ L (q, w) :=
  h.2.2 q v w

/-- The **Lagrangian energy** `E_L (q, v) = ∂_v L (q, v) v - L (q, v)` of `L : E × E → ℝ`. -/
noncomputable def lagrangianEnergy (L : E × E → ℝ) (x : E × E) : ℝ :=
  fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x

/-- Definitional equality for `lagrangianEnergy`. -/
lemma lagrangianEnergy_def (L : E × E → ℝ) :
    lagrangianEnergy L = fun x ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x :=
  rfl

/-- Pointwise evaluation of `Dynamics.lagrangianEnergy`. -/
@[simp, grind =]
lemma lagrangianEnergy_apply (L : E × E → ℝ) (x : E × E) :
    lagrangianEnergy L x = fderiv ℝ (fun v ↦ L (x.1, v)) x.2 x.2 - L x :=
  rfl

/-- The **Tonelli dual Hamiltonian** (fiberwise Legendre–Fenchel transform)
`H (q, p) = sup_{v ∈ E} (p v - L (q, v))` on `E × StrongDual ℝ E`. -/
noncomputable def tonelliDualHamiltonian (L : E × E → ℝ) (q : E) (p : StrongDual ℝ E) : ℝ :=
  sSup (Set.range fun v : E ↦ p v - L (q, v))

/-- Definitional equality for `tonelliDualHamiltonian`. -/
lemma tonelliDualHamiltonian_def (L : E × E → ℝ) :
    tonelliDualHamiltonian L = fun q p ↦ sSup (Set.range fun v : E ↦ p v - L (q, v)) :=
  rfl

/-- Pointwise evaluation of `Dynamics.tonelliDualHamiltonian`. -/
@[simp, grind =]
lemma tonelliDualHamiltonian_apply (L : E × E → ℝ) (q : E) (p : StrongDual ℝ E) :
    tonelliDualHamiltonian L q p = sSup (Set.range fun v : E ↦ p v - L (q, v)) :=
  rfl

/-- **Quadratic energy coercivity.** For a uniformly convex Lagrangian of modulus `α₀`, the energy
satisfies `(α₀ / 2) ‖v‖² - L (q, 0) ≤ lagrangianEnergy L (q, v)`. -/
theorem IsUniformConvexLagrangian.le_lagrangianEnergy {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q v : E) :
    (α₀ / 2) * ‖v‖ ^ 2 - L (q, 0) ≤ lagrangianEnergy L (q, v) := by
  have h0 := hL.convex_bound q v 0
  rw [zero_sub, map_neg, norm_neg] at h0
  rw [lagrangianEnergy_apply]
  linarith

/-- **Explicit quadratic upper bound on the Fenchel integrand.** For every `q : E`,
`p : StrongDual ℝ E`, and `v : E`,
`p v - L (q, v) ≤ (‖p‖ + ‖∂_v L (q, 0)‖)² / (2 α₀) - L (q, 0)`. -/
theorem IsUniformConvexLagrangian.sub_apply_le {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q : E) (p : StrongDual ℝ E) (v : E) :
    p v - L (q, v) ≤
      (‖p‖ + ‖fderiv ℝ (fun u ↦ L (q, u)) 0‖) ^ 2 / (2 * α₀) - L (q, 0) := by
  have hα : 0 < α₀ := hL.pos
  set d₀ : StrongDual ℝ E := fderiv ℝ (fun u ↦ L (q, u)) 0
  set A : ℝ := ‖p‖ + ‖d₀‖
  have hconv := hL.convex_bound q 0 v
  rw [sub_zero] at hconv
  have hpv : p v - d₀ v ≤ A * ‖v‖ := by
    calc
      p v - d₀ v = (p - d₀) v := (sub_apply p d₀ v).symm
      _ ≤ ‖(p - d₀) v‖ := Real.le_norm_self _
      _ ≤ ‖p - d₀‖ * ‖v‖ := le_opNorm (p - d₀) v
      _ ≤ A * ‖v‖ := mul_le_mul_of_nonneg_right (norm_sub_le p d₀) (norm_nonneg v)
  have hsq : A * ‖v‖ - (α₀ / 2) * ‖v‖ ^ 2 ≤ A ^ 2 / (2 * α₀) := by
    have hpos : 0 < 2 * α₀ := by positivity
    rw [le_div_iff₀ hpos]
    have hnonneg : 0 ≤ (α₀ * ‖v‖ - A) ^ 2 := sq_nonneg _
    linarith
  linarith

/-- For a uniformly convex Lagrangian, the Fenchel range `v ↦ p v - L (q, v)` is bounded above. -/
theorem IsUniformConvexLagrangian.bddAbove_range_sub {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q : E) (p : StrongDual ℝ E) :
    BddAbove (Set.range fun v : E ↦ p v - L (q, v)) :=
  ⟨(‖p‖ + ‖fderiv ℝ (fun u ↦ L (q, u)) 0‖) ^ 2 / (2 * α₀) - L (q, 0), by
    rintro _ ⟨v, rfl⟩
    exact hL.sub_apply_le q p v⟩

/-- **Young–Fenchel inequality.** For a uniformly convex Lagrangian, every `q, v : E` and
`p : StrongDual ℝ E` satisfy `p v ≤ L (q, v) + tonelliDualHamiltonian L q p`. -/
theorem IsUniformConvexLagrangian.apply_le_add_tonelliDualHamiltonian {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q : E) (p : StrongDual ℝ E) (v : E) :
    p v ≤ L (q, v) + tonelliDualHamiltonian L q p := by
  have hle : p v - L (q, v) ≤ tonelliDualHamiltonian L q p := by
    rw [tonelliDualHamiltonian_apply]
    exact le_csSup (hL.bddAbove_range_sub q p) (Set.mem_range_self v)
  linarith

/-- **Strict Legendre maximality.** At momentum `p = ∂_v L (q, v)`, every velocity `w ≠ v`
satisfies `∂_v L (q, v) w - L (q, w) < lagrangianEnergy L (q, v)`. -/
theorem IsUniformConvexLagrangian.fderiv_apply_sub_lt_lagrangianEnergy {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q : E) {v w : E} (hw : w ≠ v) :
    fderiv ℝ (fun u ↦ L (q, u)) v w - L (q, w) < lagrangianEnergy L (q, v) := by
  have hconv := hL.convex_bound q v w
  rw [map_sub] at hconv
  have hnorm : 0 < ‖w - v‖ := norm_sub_pos_iff.mpr hw
  have hquad : 0 < (α₀ / 2) * ‖w - v‖ ^ 2 := by
    have hα := hL.pos
    positivity
  rw [lagrangianEnergy_apply]
  linarith

/-- **Exact Legendre attainment.** At the fiber derivative `p = ∂_v L (q, v)`, the Tonelli dual
Hamiltonian equals the Lagrangian energy `lagrangianEnergy L (q, v)`. -/
theorem IsUniformConvexLagrangian.tonelliDualHamiltonian_fderiv_eq {α₀ : ℝ} {L : E × E → ℝ}
    (hL : IsUniformConvexLagrangian α₀ L) (q v : E) :
    tonelliDualHamiltonian L q (fderiv ℝ (fun u ↦ L (q, u)) v) = lagrangianEnergy L (q, v) := by
  rw [tonelliDualHamiltonian_apply]
  apply le_antisymm
  · refine csSup_le ⟨_, ⟨v, rfl⟩⟩ ?_
    rintro _ ⟨w, rfl⟩
    have hconv := hL.convex_bound q v w
    rw [map_sub] at hconv
    have hquad : 0 ≤ (α₀ / 2) * ‖w - v‖ ^ 2 := by
      have hα := hL.pos
      positivity
    rw [lagrangianEnergy_apply]
    linarith
  · rw [lagrangianEnergy_apply]
    exact le_csSup (hL.bddAbove_range_sub q _) (Set.mem_range_self v)

/-- **Bridge to `TauCeti.legendreHamiltonian`.** Whenever `w : E × StrongDual ℝ E → E` solves
`∂_v L (z.1, w z) = z.2` at `z`, the Tonelli dual Hamiltonian agrees with
`TauCeti.legendreHamiltonian L w z`. -/
theorem IsUniformConvexLagrangian.tonelliDualHamiltonian_eq_legendreHamiltonian {α₀ : ℝ}
    {L : E × E → ℝ} (hL : IsUniformConvexLagrangian α₀ L) {w : E × StrongDual ℝ E → E}
    {z : E × StrongDual ℝ E} (hp : fderiv ℝ (fun u ↦ L (z.1, u)) (w z) = z.2) :
    tonelliDualHamiltonian L z.1 z.2 = TauCeti.legendreHamiltonian L w z := by
  rw [← hp, hL.tonelliDualHamiltonian_fderiv_eq, lagrangianEnergy_apply, hp,
    TauCeti.legendreHamiltonian_apply]

/-- On any nontrivial real normed space, the zero Lagrangian is not uniformly fiberwise convex for
any modulus `α₀ : ℝ`. -/
theorem not_isUniformConvexLagrangian_zero [Nontrivial E] (α₀ : ℝ) :
    ¬ IsUniformConvexLagrangian α₀ (fun _ : E × E ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hconv := h.convex_bound 0 0 w
  have hf0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) 0 = 0 := (hasFDerivAt_const (0 : ℝ) (0 : E)).fderiv
  rw [hf0, zero_apply, zero_add, zero_add, sub_zero] at hconv
  have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hpos : 0 < (α₀ / 2) * ‖w‖ ^ 2 := by
    have hα := h.pos
    positivity
  linarith

end TonelliDual

section TonelliInnerWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, the kinetic Lagrangian `L (q, v) = (1 / 2) ‖v‖²` is uniformly
fiberwise convex with modulus `1`. -/
theorem isUniformConvexLagrangian_half_norm_sq :
    IsUniformConvexLagrangian 1 (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2) := by
  refine ⟨one_pos, fun _ ↦ ((contDiff_norm_sq ℝ).differentiable one_ne_zero).const_mul _,
    fun _ v w ↦ ?_⟩
  have hfd : fderiv ℝ (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) v = innerSL ℝ v := by
    rw [((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv]
    ext u
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  rw [hfd, innerSL_apply_apply]
  have hnorm : ‖w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w - v⟫ + ‖w - v‖ ^ 2 := by
    simpa only [add_sub_cancel] using norm_add_sq_real v (w - v)
  linarith

/-- On any nontrivial real inner product space, there exist both a uniformly convex Lagrangian of
modulus `1` (the kinetic energy) and a smooth Lagrangian failing uniform convexity for every
modulus `α₀`. -/
theorem exists_isUniformConvexLagrangian_and_not [Nontrivial E] :
    ∃ L₁ L₂ : E × E → ℝ, IsUniformConvexLagrangian 1 L₁ ∧
      ∀ α₀ : ℝ, ¬ IsUniformConvexLagrangian α₀ L₂ :=
  ⟨fun x ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2, fun _ ↦ 0,
    isUniformConvexLagrangian_half_norm_sq, not_isUniformConvexLagrangian_zero⟩

end TonelliInnerWitness

/-! ### Backward Lax–Oleinik semigroup and viscosity definitions -/

section LaxOleinikDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **Lax–Oleinik action set** at time `t` and endpoint `x`: all values
`u (γ 0) + ∫₀ᵗ L (γ s, γ' s) ds` achieved along piecewise-`C¹` curves `γ` on `[0, t]` ending at
`γ t = x`. -/
noncomputable def laxOleinikActionSet (L : E × E → ℝ) (u : E → ℝ) (t : ℝ) (x : E) : Set ℝ :=
  {r : ℝ | ∃ γ : ℝ → E, TauCeti.IsPiecewiseC1On γ 0 t ∧ γ t = x ∧
    r = u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s)}

/-- Definitional equality for `laxOleinikActionSet`. -/
lemma laxOleinikActionSet_def (L : E × E → ℝ) (u : E → ℝ) (t : ℝ) (x : E) :
    laxOleinikActionSet L u t x =
      {r : ℝ | ∃ γ : ℝ → E, TauCeti.IsPiecewiseC1On γ 0 t ∧ γ t = x ∧
        r = u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s)} :=
  rfl

/-- Membership characterization for `Dynamics.laxOleinikActionSet`. -/
@[simp, grind =]
lemma mem_laxOleinikActionSet_iff {L : E × E → ℝ} {u : E → ℝ} {t : ℝ} {x : E} {r : ℝ} :
    r ∈ laxOleinikActionSet L u t x ↔
      ∃ γ : ℝ → E, TauCeti.IsPiecewiseC1On γ 0 t ∧ γ t = x ∧
        r = u (γ 0) + ∫ s in (0 : ℝ)..t, L (γ s, deriv γ s) :=
  Iff.rfl

/-- **Fathi's backward Lax–Oleinik operator** `(T_t⁻ u) x`, equal to
`sInf (laxOleinikActionSet L u t x)` for `0 < t` and `u x` for `t ≤ 0`. -/
noncomputable def backwardLaxOleinik (L : E × E → ℝ) (t : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  if 0 < t then sInf (laxOleinikActionSet L u t x) else u x

/-- Definitional equality for `backwardLaxOleinik`. -/
lemma backwardLaxOleinik_def (L : E × E → ℝ) (t : ℝ) (u : E → ℝ) (x : E) :
    backwardLaxOleinik L t u x = if 0 < t then sInf (laxOleinikActionSet L u t x) else u x :=
  rfl

/-- For `0 < t`, `backwardLaxOleinik L t u x` is the infimum of `laxOleinikActionSet L u t x`. -/
lemma backwardLaxOleinik_of_pos {L : E × E → ℝ} {t : ℝ} (ht : 0 < t) (u : E → ℝ) (x : E) :
    backwardLaxOleinik L t u x = sInf (laxOleinikActionSet L u t x) :=
  ite_eq_left ht

/-- For `t ≤ 0`, `backwardLaxOleinik L t u x = u x`. -/
lemma backwardLaxOleinik_of_nonpos {L : E × E → ℝ} {t : ℝ} (ht : t ≤ 0) (u : E → ℝ) (x : E) :
    backwardLaxOleinik L t u x = u x :=
  ite_eq_right (not_lt.mpr ht)

/-- At time `t = 0`, the backward Lax–Oleinik operator is the identity on `u`. -/
@[simp, grind =]
lemma backwardLaxOleinik_zero (L : E × E → ℝ) (u : E → ℝ) (x : E) :
    backwardLaxOleinik L 0 u x = u x :=
  ite_eq_right (lt_irrefl 0)

/-- A function `u : E → ℝ` is a **backward weak KAM solution** at critical level `c : ℝ` if `u`
is bounded below and `backwardLaxOleinik L t u x + c * t = u x` for all `0 ≤ t` and `x : E`. -/
def IsBackwardWeakKAM (L : E × E → ℝ) (u : E → ℝ) (c : ℝ) : Prop :=
  BddBelow (Set.range u) ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : E, backwardLaxOleinik L t u x + c * t = u x

/-- Definitional equality for `IsBackwardWeakKAM`. -/
lemma isBackwardWeakKAM_def (L : E × E → ℝ) (u : E → ℝ) (c : ℝ) :
    IsBackwardWeakKAM L u c =
      (BddBelow (Set.range u) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : E, backwardLaxOleinik L t u x + c * t = u x) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsBackwardWeakKAM`. -/
@[simp, grind =]
lemma isBackwardWeakKAM_iff {L : E × E → ℝ} {u : E → ℝ} {c : ℝ} :
    IsBackwardWeakKAM L u c ↔
      BddBelow (Set.range u) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ x : E, backwardLaxOleinik L t u x + c * t = u x :=
  Iff.rfl

/-- A backward weak KAM solution is bounded below. -/
lemma IsBackwardWeakKAM.bddBelow {L : E × E → ℝ} {u : E → ℝ} {c : ℝ}
    (h : IsBackwardWeakKAM L u c) : BddBelow (Set.range u) :=
  h.1

/-- The semigroup fixed-point identity `backwardLaxOleinik L t u x + c * t = u x` for `0 ≤ t`. -/
lemma IsBackwardWeakKAM.apply_add_mul_eq {L : E × E → ℝ} {u : E → ℝ} {c : ℝ}
    (h : IsBackwardWeakKAM L u c) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    backwardLaxOleinik L t u x + c * t = u x :=
  h.2 t ht x

/-- Equivalent solved form `backwardLaxOleinik L t u x = u x - c * t` for `0 ≤ t`. -/
lemma IsBackwardWeakKAM.backwardLaxOleinik_eq {L : E × E → ℝ} {u : E → ℝ} {c : ℝ}
    (h : IsBackwardWeakKAM L u c) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    backwardLaxOleinik L t u x = u x - c * t :=
  eq_sub_of_add_eq (h.2 t ht x)

/-- Positive witness for `Dynamics.IsBackwardWeakKAM`: for the kinetic Lagrangian
`L (q, v) = (1 / 2) ‖v‖²`, every constant function is a backward weak KAM solution at critical
level `c = 0`. -/
theorem isBackwardWeakKAM_kinetic_const (a : ℝ) :
    IsBackwardWeakKAM (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2) (fun _ ↦ a) 0 := by
  refine ⟨⟨a, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩, fun t ht x ↦ ?_⟩
  rw [zero_mul, add_zero]
  rcases ht.eq_or_lt with rfl | hpos
  · exact backwardLaxOleinik_zero _ _ _
  · rw [backwardLaxOleinik_of_pos hpos]
    have hmem : a ∈ laxOleinikActionSet (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        (fun _ ↦ a) t x := by
      refine ⟨fun _ ↦ x, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl, ?_⟩
      simp [deriv_const]
    have hlow : ∀ r ∈ laxOleinikActionSet (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        (fun _ ↦ a) t x, a ≤ r := by
      rintro r ⟨γ, -, -, rfl⟩
      have hint : 0 ≤ ∫ s in (0 : ℝ)..t, (1 / 2 : ℝ) * ‖deriv γ s‖ ^ 2 :=
        intervalIntegral.integral_nonneg hpos.le fun s _ ↦ by positivity
      linarith
    exact le_antisymm (csInf_le ⟨a, hlow⟩ hmem) (le_csInf ⟨a, hmem⟩ hlow)

/-- Negative witness for `Dynamics.IsBackwardWeakKAM`: on any nontrivial real normed space, the
bounded-below norm function `x ↦ ‖x‖` is not a backward weak KAM solution for the kinetic
Lagrangian `L (q, v) = (1 / 2) ‖v‖²` at any critical level `c : ℝ`. -/
theorem not_isBackwardWeakKAM_kinetic_norm [Nontrivial E] (c : ℝ) :
    ¬ IsBackwardWeakKAM (fun x : E × E ↦ (1 / 2 : ℝ) * ‖x.2‖ ^ 2) (fun x : E ↦ ‖x‖) c := by
  intro hKAM
  have hlow_zero : ∀ x : E, ∀ r ∈ laxOleinikActionSet (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (fun y : E ↦ ‖y‖) 1 x, 0 ≤ r := by
    rintro x r ⟨γ, -, -, rfl⟩
    have hint : 0 ≤ ∫ s in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖deriv γ s‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ by positivity
    linarith [norm_nonneg (γ 0)]
  have hc0 : c = 0 := by
    have hmem0 : (0 : ℝ) ∈ laxOleinikActionSet (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        (fun y : E ↦ ‖y‖) 1 0 := by
      refine ⟨fun _ ↦ 0, TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, rfl, ?_⟩
      simp [deriv_const]
    have hinf0 : backwardLaxOleinik (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
        1 (fun y : E ↦ ‖y‖) 0 = 0 := by
      rw [backwardLaxOleinik_of_pos one_pos]
      exact le_antisymm (csInf_le ⟨0, hlow_zero 0⟩ hmem0) (le_csInf ⟨0, hmem0⟩ (hlow_zero 0))
    have h0 := hKAM.apply_add_mul_eq zero_le_one 0
    rw [hinf0, norm_zero] at h0
    linarith
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  set e : E := ‖v₀‖⁻¹ • v₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  set γ : ℝ → E := fun s ↦ s • e
  have hγ_pw : TauCeti.IsPiecewiseC1On γ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_id.smul contDiff_const).contDiffOn
  have hγ_deriv : ∀ s : ℝ, deriv γ s = e := fun s ↦ by
    have hfun : γ = ContinuousLinearMap.toSpanSingleton ℝ e := funext fun _ ↦ rfl
    have hd : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℝ e) e s := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        ((ContinuousLinearMap.toSpanSingleton ℝ e).hasFDerivAt (x := s)).hasDerivAt
    rw [hfun]
    exact hd.deriv
  have hmem_e : (1 / 2 : ℝ) ∈ laxOleinikActionSet (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      (fun y : E ↦ ‖y‖) 1 e := by
    refine ⟨γ, hγ_pw, by simp [γ], ?_⟩
    simp_rw [hγ_deriv, he_norm]
    simp [γ]
  have hle : backwardLaxOleinik (fun z : E × E ↦ (1 / 2 : ℝ) * ‖z.2‖ ^ 2)
      1 (fun y : E ↦ ‖y‖) e ≤ 1 / 2 := by
    rw [backwardLaxOleinik_of_pos one_pos]
    exact csInf_le ⟨0, hlow_zero e⟩ hmem_e
  have heq := hKAM.apply_add_mul_eq zero_le_one e
  rw [hc0, zero_mul, add_zero, he_norm] at heq
  linarith

/-- Crandall–Lions **viscosity subsolution** of `H (x, d_x u) = c` on `Ω : Set E`: whenever
`x₀ ∈ Ω`, `φ` is differentiable at `x₀`, and `u - φ` has a local maximum at `x₀`,
`H x₀ (fderiv ℝ φ x₀) ≤ c`. -/
def IsHJViscositySubsolution (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) : Prop :=
  ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
    H x₀ (fderiv ℝ φ x₀) ≤ c

/-- Definitional equality for `IsHJViscositySubsolution`. -/
lemma isHJViscositySubsolution_def
    (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) :
    IsHJViscositySubsolution H Ω u c =
      (∀ x₀ ∈ Ω, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        H x₀ (fderiv ℝ φ x₀) ≤ c) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsHJViscositySubsolution`. -/
@[simp, grind =]
lemma isHJViscositySubsolution_iff
    {H : E → StrongDual ℝ E → ℝ} {Ω : Set E} {u : E → ℝ} {c : ℝ} :
    IsHJViscositySubsolution H Ω u c ↔
      ∀ x₀ ∈ Ω, ∀ φ : E → ℝ, DifferentiableAt ℝ φ x₀ → IsLocalMax (fun x ↦ u x - φ x) x₀ →
        H x₀ (fderiv ℝ φ x₀) ≤ c :=
  Iff.rfl

/-- Positive witness for `Dynamics.IsHJViscositySubsolution`: the zero function is a global
viscosity subsolution of the kinetic Hamiltonian `(q, p) ↦ (1 / 2) ‖p‖²` at critical level `0`. -/
theorem isHJViscositySubsolution_kinetic_zero :
    IsHJViscositySubsolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      Set.univ (fun _ : E ↦ (0 : ℝ)) 0 := by
  intro x₀ _ φ _ hmax
  have hmin : IsLocalMin φ x₀ := by
    have hneg : IsLocalMin (fun x ↦ -(0 - φ x)) x₀ := hmax.neg
    simpa only [zero_sub, neg_neg] using hneg
  dsimp only
  rw [hmin.fderiv_eq_zero, norm_zero]
  norm_num

/-- Negative witness for `Dynamics.IsHJViscositySubsolution`: on any nontrivial real normed space,
for any nonzero bounded linear functional `p₀ : StrongDual ℝ E`, `x ↦ p₀ x` fails to be a global
viscosity subsolution of `(q, p) ↦ (1 / 2) ‖p‖²` at critical level `0`. -/
theorem not_isHJViscositySubsolution_kinetic_dual {p₀ : StrongDual ℝ E} (hp₀ : p₀ ≠ 0) :
    ¬ IsHJViscositySubsolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      Set.univ (fun x : E ↦ p₀ x) 0 := by
  intro hsub
  have hmax : IsLocalMax (fun x : E ↦ p₀ x - p₀ x) 0 :=
    Filter.Eventually.of_forall fun x ↦ by simp
  have hle := hsub 0 (Set.mem_univ 0) p₀ p₀.differentiableAt hmax
  dsimp only at hle
  rw [p₀.fderiv] at hle
  have hpos : 0 < (1 / 2 : ℝ) * ‖p₀‖ ^ 2 := by
    have hn : 0 < ‖p₀‖ := norm_pos_iff.mpr hp₀
    positivity
  linarith

/-- On any nontrivial real normed space, there exist both a global viscosity subsolution and a
global smooth non-subsolution of the kinetic Hamiltonian `(q, p) ↦ (1 / 2) ‖p‖²` at level `0`. -/
theorem exists_isHJViscositySubsolution_and_not [Nontrivial E] :
    ∃ u₁ u₂ : E → ℝ,
      IsHJViscositySubsolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
        Set.univ u₁ 0 ∧
      ¬ IsHJViscositySubsolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
        Set.univ u₂ 0 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨p₀, hp₀_norm, -⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  have hp₀ : p₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hp₀_norm
    exact zero_ne_one hp₀_norm
  exact ⟨fun _ ↦ 0, fun y ↦ p₀ y, isHJViscositySubsolution_kinetic_zero,
    not_isHJViscositySubsolution_kinetic_dual hp₀⟩

/-- Crandall–Lions **viscosity supersolution** of `H (x, d_x u) = c` on `Ω : Set E`: whenever
`x₀ ∈ Ω`, `ψ` is differentiable at `x₀`, and `u - ψ` has a local minimum at `x₀`,
`c ≤ H x₀ (fderiv ℝ ψ x₀)`. -/
def IsHJViscositySupersolution (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) :
    Prop :=
  ∀ x₀ ∈ Ω, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
    c ≤ H x₀ (fderiv ℝ ψ x₀)

/-- Definitional equality for `IsHJViscositySupersolution`. -/
lemma isHJViscositySupersolution_def
    (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) :
    IsHJViscositySupersolution H Ω u c =
      (∀ x₀ ∈ Ω, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        c ≤ H x₀ (fderiv ℝ ψ x₀)) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsHJViscositySupersolution`. -/
@[simp, grind =]
lemma isHJViscositySupersolution_iff
    {H : E → StrongDual ℝ E → ℝ} {Ω : Set E} {u : E → ℝ} {c : ℝ} :
    IsHJViscositySupersolution H Ω u c ↔
      ∀ x₀ ∈ Ω, ∀ ψ : E → ℝ, DifferentiableAt ℝ ψ x₀ → IsLocalMin (fun x ↦ u x - ψ x) x₀ →
        c ≤ H x₀ (fderiv ℝ ψ x₀) :=
  Iff.rfl

/-- Positive witness for `Dynamics.IsHJViscositySupersolution`: the zero function is a global
viscosity supersolution of the kinetic Hamiltonian `(q, p) ↦ (1 / 2) ‖p‖²` at critical level
`0`. -/
theorem isHJViscositySupersolution_kinetic_zero :
    IsHJViscositySupersolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      Set.univ (fun _ : E ↦ (0 : ℝ)) 0 :=
  fun _ _ _ _ _ ↦ by positivity

/-- Negative witness for `Dynamics.IsHJViscositySupersolution`: for any `c > 0`, the norm function
`x ↦ ‖x‖` fails to be a global viscosity supersolution of `(q, p) ↦ (1 / 2) ‖p‖²` at level `c`
because `0` is a global minimum where `ψ = 0` touches from below. -/
theorem not_isHJViscositySupersolution_kinetic_norm {c : ℝ} (hc : 0 < c) :
    ¬ IsHJViscositySupersolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
      Set.univ (fun x : E ↦ ‖x‖) c := by
  intro hsup
  have hmin : IsLocalMin (fun x : E ↦ ‖x‖ - (0 : ℝ)) 0 :=
    Filter.Eventually.of_forall fun x ↦ by simp
  have hle := hsup 0 (Set.mem_univ 0) (fun _ ↦ 0) (differentiableAt_const 0) hmin
  have hf0 : fderiv ℝ (fun _ : E ↦ (0 : ℝ)) 0 = 0 := (hasFDerivAt_const (0 : ℝ) (0 : E)).fderiv
  dsimp only at hle
  rw [hf0, norm_zero] at hle
  linarith

/-- On any nontrivial real normed space, there exist both a global viscosity supersolution and a
global continuous non-supersolution of `(q, p) ↦ (1 / 2) ‖p‖²` at level `1 / 2`. -/
theorem exists_isHJViscositySupersolution_and_not [Nontrivial E] :
    ∃ u₁ u₂ : E → ℝ,
      IsHJViscositySupersolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
        Set.univ u₁ (1 / 2) ∧
      ¬ IsHJViscositySupersolution (fun (_ : E) (p : StrongDual ℝ E) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2)
        Set.univ u₂ (1 / 2) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  obtain ⟨p₀, hp₀_norm, -⟩ := exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)
  refine ⟨fun y ↦ p₀ y, fun y ↦ ‖y‖, fun x₀ _ ψ hψ hmin ↦ ?_,
    not_isHJViscositySupersolution_kinetic_norm (by norm_num)⟩
  have hfd : fderiv ℝ (fun y : E ↦ p₀ y - ψ y) x₀ = 0 := hmin.fderiv_eq_zero
  have hsub : fderiv ℝ (fun y : E ↦ p₀ y - ψ y) x₀ = p₀ - fderiv ℝ ψ x₀ :=
    (p₀.hasFDerivAt.sub hψ.hasFDerivAt).fderiv
  have heq : fderiv ℝ ψ x₀ = p₀ := (sub_eq_zero.mp (hsub.symm.trans hfd)).symm
  dsimp only
  rw [heq, hp₀_norm]
  norm_num

/-- Crandall–Lions **viscosity solution** of `H (x, d_x u) = c` on `Ω : Set E`, combining the
viscosity subsolution and supersolution conditions. -/
def IsHJViscositySolution (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) : Prop :=
  IsHJViscositySubsolution H Ω u c ∧ IsHJViscositySupersolution H Ω u c

/-- Definitional equality for `IsHJViscositySolution`. -/
lemma isHJViscositySolution_def (H : E → StrongDual ℝ E → ℝ) (Ω : Set E) (u : E → ℝ) (c : ℝ) :
    IsHJViscositySolution H Ω u c =
      (IsHJViscositySubsolution H Ω u c ∧ IsHJViscositySupersolution H Ω u c) :=
  rfl

/-- Unfolding characterization of `Dynamics.IsHJViscositySolution`. -/
@[simp, grind =]
lemma isHJViscositySolution_iff {H : E → StrongDual ℝ E → ℝ} {Ω : Set E} {u : E → ℝ} {c : ℝ} :
    IsHJViscositySolution H Ω u c ↔
      IsHJViscositySubsolution H Ω u c ∧ IsHJViscositySupersolution H Ω u c :=
  Iff.rfl

/-- Extract the viscosity subsolution half of a viscosity solution. -/
lemma IsHJViscositySolution.subsolution {H : E → StrongDual ℝ E → ℝ} {Ω : Set E} {u : E → ℝ}
    {c : ℝ} (h : IsHJViscositySolution H Ω u c) : IsHJViscositySubsolution H Ω u c :=
  h.1

/-- Extract the viscosity supersolution half of a viscosity solution. -/
lemma IsHJViscositySolution.supersolution {H : E → StrongDual ℝ E → ℝ} {Ω : Set E} {u : E → ℝ}
    {c : ℝ} (h : IsHJViscositySolution H Ω u c) : IsHJViscositySupersolution H Ω u c :=
  h.2

end LaxOleinikDefs

end Dynamics
