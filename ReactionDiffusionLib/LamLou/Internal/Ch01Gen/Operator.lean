/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Algebra of the parabolic operator `θ_t + L θ` on `C^{2,1}` functions

Identities for `ReactionDiffusionLib.LamLou.parabolicOp` (Lam–Lou, (1.1)):

* `parabolicOp_neg`, `parabolicOp_const_mul` (no regularity needed);
* `parabolicOp_add`, `parabolicOp_sub` (both functions `C^{2,1}` near the point);
* `parabolicOp_time_mul`: `(g θ)_t + L(g θ) = g (θ_t + L θ) + g' θ` for a function `g(t)`;
* `parabolicOp_add_c`: replacing `c` by `c + μ` subtracts `μ θ`;
* `parabolicOp_congr`: the operator only depends on the germ of `θ`;
* `parabolicOp_comp_fst`: time-independent functions and coefficients;
* gradients of space slices: `gradient_slice_neg`, `gradient_slice_add`,
  `gradient_slice_const_mul`, `fderiv_slice_neg`, `fderiv_slice_add`;
* the carrier adapter `timeFirst` (`u : ℝ^N × ℝ → ℝ` to `ℝ → ℝ^N → ℝ`, the carrier of the
  TauCeti parabolic maximum principles) and `parabolicOp_eq_timeFirst`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Gen

open Filter Set Topology TauCeti.PDE

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
  {V : Set (E × ℝ)} {θ ψ : E × ℝ → ℝ} {X : E × ℝ}

/-- Unfolding of `parabolicOp`. -/
theorem parabolicOp_apply' (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (θ : E × ℝ → ℝ) (X : E × ℝ) :
    parabolicOp a b c θ X = deriv (fun s => θ (X.1, s)) X.2 -
      (∑ i, ∑ j, a X i j * fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (fun y => θ (y, X.2)) X.1 (b X) + c X * θ X) := by
  simp only [parabolicOp, nonDivergenceOp_apply]

theorem fderiv_slice_neg (θ : E × ℝ → ℝ) (t : ℝ) (x : E) :
    fderiv ℝ (fun y => -θ (y, t)) x = -fderiv ℝ (fun y => θ (y, t)) x :=
  fderiv_neg (f := fun y => θ (y, t))

theorem gradient_slice_neg (θ : E × ℝ → ℝ) (t : ℝ) (x : E) :
    gradient (fun y => -θ (y, t)) x = -gradient (fun y => θ (y, t)) x := by
  simp only [gradient, fderiv_slice_neg, map_neg]

theorem gradient_slice_const_mul (θ : E × ℝ → ℝ) (r t : ℝ) (x : E) :
    gradient (fun y => r * θ (y, t)) x = r • gradient (fun y => θ (y, t)) x := by
  have h : fderiv ℝ (fun y => r * θ (y, t)) x = r • fderiv ℝ (fun y => θ (y, t)) x :=
    congrFun (fderiv_const_smul_field (R := ℝ) (f := fun y => θ (y, t)) r) x
  simp only [gradient, h, map_smul]

theorem fderiv_slice_add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) (hX : X ∈ V) :
    fderiv ℝ (fun y => θ (y, X.2) + ψ (y, X.2)) X.1 =
      fderiv ℝ (fun y => θ (y, X.2)) X.1 + fderiv ℝ (fun y => ψ (y, X.2)) X.1 :=
  fderiv_add (IsC21On.differentiableAt_slice hθ hX) (IsC21On.differentiableAt_slice hψ hX)

theorem gradient_slice_add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) (hX : X ∈ V) :
    gradient (fun y => θ (y, X.2) + ψ (y, X.2)) X.1 =
      gradient (fun y => θ (y, X.2)) X.1 + gradient (fun y => ψ (y, X.2)) X.1 := by
  simp only [gradient, fderiv_slice_add hθ hψ hX, map_add]

/-- `(−θ)_t + L(−θ) = −(θ_t + L θ)`. -/
theorem parabolicOp_neg (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (θ : E × ℝ → ℝ) (X : E × ℝ) :
    parabolicOp a b c (fun Y => -θ Y) X = -parabolicOp a b c θ X := by
  have h1 : deriv (fun s => -θ (X.1, s)) X.2 = -deriv (fun s => θ (X.1, s)) X.2 :=
    deriv.neg (f := fun s => θ (X.1, s))
  have h2 := nonDivergenceOp_neg (fun y => a (y, X.2)) (fun y => b (y, X.2))
    (fun y => c (y, X.2)) (fun y => θ (y, X.2)) X.1
  simp only [parabolicOp]
  rw [h1]
  change _ - nonDivergenceOp _ _ _ (-fun y => θ (y, X.2)) X.1 = _
  rw [h2]
  ring

/-- `(rθ)_t + L(rθ) = r (θ_t + L θ)`. -/
theorem parabolicOp_const_mul (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (θ : E × ℝ → ℝ) (r : ℝ) (X : E × ℝ) :
    parabolicOp a b c (fun Y => r * θ Y) X = r * parabolicOp a b c θ X := by
  have h1 : deriv (fun s => r * θ (X.1, s)) X.2 = r * deriv (fun s => θ (X.1, s)) X.2 :=
    congrFun (deriv_const_mul_field' (v := fun s => θ (X.1, s)) r) X.2
  have h2 := nonDivergenceOp_smul (fun y => a (y, X.2)) (fun y => b (y, X.2))
    (fun y => c (y, X.2)) r (fun y => θ (y, X.2)) X.1
  simp only [parabolicOp]
  rw [h1]
  change _ - nonDivergenceOp _ _ _ (r • fun y => θ (y, X.2)) X.1 = _
  rw [h2]
  ring

/-- Additivity of `θ_t + L θ` on `C^{2,1}` functions. -/
theorem parabolicOp_add (hθ : IsC21On V θ) (hψ : IsC21On V ψ) (hX : X ∈ V) :
    parabolicOp a b c (fun Y => θ Y + ψ Y) X = parabolicOp a b c θ X + parabolicOp a b c ψ X := by
  have h1 : deriv (fun s => θ (X.1, s) + ψ (X.1, s)) X.2 =
      deriv (fun s => θ (X.1, s)) X.2 + deriv (fun s => ψ (X.1, s)) X.2 :=
    deriv_add (IsC21On.differentiableAt_time hθ hX) (IsC21On.differentiableAt_time hψ hX)
  have h2 := nonDivergenceOp_add (fun y => a (y, X.2)) (fun y => b (y, X.2))
    (fun y => c (y, X.2)) (IsC21On.contDiffAt_slice hθ hX) (IsC21On.contDiffAt_slice hψ hX)
  simp only [parabolicOp]
  rw [h1]
  change _ - nonDivergenceOp _ _ _ ((fun y => θ (y, X.2)) + fun y => ψ (y, X.2)) X.1 = _
  rw [h2]
  ring

/-- Subtractivity of `θ_t + L θ` on `C^{2,1}` functions. -/
theorem parabolicOp_sub (hθ : IsC21On V θ) (hψ : IsC21On V ψ) (hX : X ∈ V) :
    parabolicOp a b c (fun Y => θ Y - ψ Y) X = parabolicOp a b c θ X - parabolicOp a b c ψ X := by
  have h := parabolicOp_add (a := a) (b := b) (c := c) hθ (IsC21On.neg hψ) hX
  simp only [← sub_eq_add_neg] at h
  rw [h, parabolicOp_neg]
  ring

/-- **Time weights.** `(g θ)_t + L(g θ) = g (θ_t + L θ) + g' θ` for a function `g` of `t`
differentiable at `t`. With `g = e^{-λ t}` this is the transformation `w = e^{-λ t} u`. -/
theorem parabolicOp_time_mul (hθ : IsC21On V θ) (hX : X ∈ V) {g : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g X.2) :
    parabolicOp a b c (fun Y => g Y.2 * θ Y) X =
      g X.2 * parabolicOp a b c θ X + deriv g X.2 * θ X := by
  have h1 : deriv (fun s => g s * θ (X.1, s)) X.2 =
      deriv g X.2 * θ (X.1, X.2) + g X.2 * deriv (fun s => θ (X.1, s)) X.2 :=
    deriv_mul hg (IsC21On.differentiableAt_time hθ hX)
  have h2 := nonDivergenceOp_smul (fun y => a (y, X.2)) (fun y => b (y, X.2))
    (fun y => c (y, X.2)) (g X.2) (fun y => θ (y, X.2)) X.1
  simp only [parabolicOp]
  rw [h1]
  change _ - nonDivergenceOp _ _ _ (g X.2 • fun y => θ (y, X.2)) X.1 = _
  rw [h2]
  ring

/-- Replacing `c` by `c + μ` subtracts `μ θ`. -/
theorem parabolicOp_add_c (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c μ : E × ℝ → ℝ) (θ : E × ℝ → ℝ) (X : E × ℝ) :
    parabolicOp a b (fun Y => c Y + μ Y) θ X = parabolicOp a b c θ X - μ X * θ X := by
  simp only [parabolicOp_apply']
  ring

/-- The operator only depends on the germ of `θ` at `X`. -/
theorem parabolicOp_congr (h : θ =ᶠ[𝓝 X] ψ) : parabolicOp a b c θ X = parabolicOp a b c ψ X := by
  have ht : (fun s => θ (X.1, s)) =ᶠ[𝓝 X.2] fun s => ψ (X.1, s) :=
    ((continuous_const.prodMk continuous_id).tendsto' X.2 X rfl).eventually h
  have hs : (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun y => ψ (y, X.2) :=
    ((continuous_id.prodMk continuous_const).tendsto' X.1 X rfl).eventually h
  simp only [parabolicOp_apply', ht.deriv_eq, hs.fderiv_eq, hs.fderiv.fderiv_eq, h.eq_of_nhds]

/-- **Time-independent functions.** For `θ(x, t) = φ(x)` and coefficients independent of `t`,
`θ_t + L θ = −L φ` (the elliptic operator `L = −aⁱʲDᵢⱼ − bⁱDᵢ − c`). -/
theorem parabolicOp_comp_fst (a : E → Matrix (Fin N) (Fin N) ℝ) (b : E → E) (c : E → ℝ)
    (φ : E → ℝ) (X : E × ℝ) :
    parabolicOp (fun Y => a Y.1) (fun Y => b Y.1) (fun Y => c Y.1) (fun Y => φ Y.1) X =
      -nonDivergenceOp a b c φ X.1 := by
  simp only [parabolicOp, deriv_const', zero_sub]

/-- **Carrier adapter.** A function of `(x, t)` as a function of `t` with values functions of
`x`, the carrier of the TauCeti parabolic maximum principles. -/
@[expose] def timeFirst (u : E × ℝ → ℝ) : ℝ → E → ℝ := fun t x => u (x, t)

@[simp] theorem timeFirst_apply (u : E × ℝ → ℝ) (t : ℝ) (x : E) : timeFirst u t x = u (x, t) :=
  rfl

/-- `parabolicOp` in the time-first carrier. -/
theorem parabolicOp_eq_timeFirst (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (θ : E × ℝ → ℝ) (x : E) (t : ℝ) :
    parabolicOp a b c θ (x, t) = deriv (fun s => timeFirst θ s x) t -
      (∑ i, ∑ j, timeFirst (fun X => a X i j) t x *
          fderiv ℝ (fderiv ℝ (timeFirst θ t)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ (timeFirst θ t) x (b (x, t)) + c (x, t) * timeFirst θ t x) :=
  parabolicOp_apply' a b c θ (x, t)

theorem continuousOn_uncurry_timeFirst {u : E × ℝ → ℝ} {K : Set E} {I : Set ℝ}
    (hu : ContinuousOn u (K ×ˢ I)) : ContinuousOn (Function.uncurry (timeFirst u)) (I ×ˢ K) :=
  hu.comp continuous_swap.continuousOn fun _ hX => ⟨hX.2, hX.1⟩

theorem IsC21On.contDiffAt_timeFirst (hθ : IsC21On V θ) {x : E} {t : ℝ} (hX : (x, t) ∈ V) :
    ContDiffAt ℝ 2 (timeFirst θ t) x :=
  IsC21On.contDiffAt_slice hθ hX

theorem IsC21On.differentiableAt_timeFirst (hθ : IsC21On V θ) {x : E} {t : ℝ}
    (hX : (x, t) ∈ V) : DifferentiableAt ℝ (fun s => timeFirst θ s x) t :=
  IsC21On.differentiableAt_time hθ hX

end ReactionDiffusionLib.LamLou.Internal.Ch01Gen

end
