/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs

/-!
# Definitions for competitive systems

For constant diffusion `a ≥ 0`, a drift `b(t,x)` and a reaction `f(t,x,z)` we write
`𝓛_a[w] = w_t − a w_xx − b w_x − f(t,x,w)` (`parabolicOpD`; for `a = 1` this is the operator
`parabolicOp` of module `GenSuperSubDefs`), and define classical and
generalized sub/supersolutions of `𝓛_a[w] = 0` exactly as in that module, now with the
diffusion `a`. The setting follows Lam–Lou, *Introduction to Reaction-Diffusion Equations*,
Springer 2022, Chapter 3 (Definition 3.1.1, Theorem 3.3.4).

For the competitive system

    u_t − d₁ u_xx − b₁ u_x = f₁(t,x,u,v),   v_t − d₂ v_xx − b₂ v_x = f₂(t,x,u,v),

with `f₁` nonincreasing in `v` and `f₂` nonincreasing in `u` (`IsCompetitive`), Lam–Lou,
Theorem 3.3.4, orders a sub-pair `(u₁, v₁)` below a super-pair `(u₂, v₂)` in the sense
`u₁ ≤ u₂`, `v₁ ≥ v₂`. Through `(u, v) ↦ (u, −v)` a super-pair is a supersolution of the
cooperative system, so (Definition 3.1.1, componentwise) a **super-pair** `(U, V)` is

* `U` a generalized supersolution of the `u`-equation with `V` frozen in the reaction, and
* `V` a generalized subsolution of the `v`-equation with `U` frozen in the reaction,

and a **sub-pair** is the mirror (`IsGenSuperPair`, `IsGenSubPair`).
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

/-- The operator `𝓛_a[w](p) = w_t(p) − a w_xx(p) − b(p) w_x(p) − f(p, w(p))`. -/
@[expose] def parabolicOpD (a : ℝ) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ)
    (w wt wx wxx : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  wt p - a * wxx p - b p * wx p - f p (w p)

/-- Classical subsolution of `𝓛_a[w] = 0` on `O`. -/
@[expose] def IsClassicalSubD (a : ℝ) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (O : Set (ℝ × ℝ)) : Prop :=
  ∃ wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
    ∀ p ∈ O, parabolicOpD a b f w wt wx wxx p ≤ 0

/-- Classical supersolution of `𝓛_a[w] = 0` on `O`. -/
@[expose] def IsClassicalSuperD (a : ℝ) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (O : Set (ℝ × ℝ)) : Prop :=
  ∃ wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
    ∀ p ∈ O, 0 ≤ parabolicOpD a b f w wt wx wxx p

/-- **Generalized subsolution** [Lam–Lou, Def. 1.1.1, Def. 3.1.1], with diffusion `a`:
"`u ∈ C(Ω_T)` satisfies `u_t + L_k u ≤ f` in the generalized sense if for each `(x₀, t₀)`
there exist a neighborhood `U` of `(x₀, t₀)` and a function `ũ ∈ C^{2,1}` such that" `ũ`
touches `u` from below at `(x₀, t₀)` and satisfies the inequality there. (In Lam–Lou's
Def. 3.1.1, written for subsolutions of a system, the touching function lies above; we keep
the convention of `IsGenSub`: a subsolution is touched from below.) -/
@[expose] def IsGenSubD (a : ℝ) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn u U ∧
    ∀ p ∈ U, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∃ w wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
        (∀ q ∈ O, w q ≤ u q) ∧ w p = u p ∧ parabolicOpD a b f w wt wx wxx p ≤ 0

/-- **Generalized supersolution** with diffusion `a`: touched from above at every point by a
`C^{2,1}` function satisfying `𝓛_a ≥ 0` there. -/
@[expose] def IsGenSuperD (a : ℝ) (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn v U ∧
    ∀ p ∈ U, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∃ w wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
        (∀ q ∈ O, v q ≤ w q) ∧ w p = v p ∧ 0 ≤ parabolicOpD a b f w wt wx wxx p

/-- The reaction of the `u`-equation with `V` frozen: `z ↦ f₁(p, z, V(p))`. -/
@[expose] def frozenV (f₁ : ℝ × ℝ → ℝ → ℝ → ℝ) (V : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ → ℝ :=
  fun p z => f₁ p z (V p)

/-- The reaction of the `v`-equation with `U` frozen: `z ↦ f₂(p, U(p), z)`. -/
@[expose] def frozenU (f₂ : ℝ × ℝ → ℝ → ℝ → ℝ) (U : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ → ℝ :=
  fun p z => f₂ p (U p) z

/-- **Generalized super-pair** of the competitive system [Lam–Lou, Def. 3.1.1 componentwise,
Thm. 3.3.4]: `U` is a generalized supersolution of the `u`-equation and `V` a generalized
subsolution of the `v`-equation, each with the other component frozen in its reaction. -/
@[expose] def IsGenSuperPair (d₁ d₂ : ℝ) (b₁ b₂ : ℝ × ℝ → ℝ) (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ)
    (U V : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsGenSuperD d₁ b₁ (frozenV f₁ V) U D ∧ IsGenSubD d₂ b₂ (frozenU f₂ U) V D

/-- **Generalized sub-pair** of the competitive system: `U` a generalized subsolution of the
`u`-equation and `V` a generalized supersolution of the `v`-equation, each with the other
component frozen in its reaction. -/
@[expose] def IsGenSubPair (d₁ d₂ : ℝ) (b₁ b₂ : ℝ × ℝ → ℝ) (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ)
    (U V : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsGenSubD d₁ b₁ (frozenV f₁ V) U D ∧ IsGenSuperD d₂ b₂ (frozenU f₂ U) V D

/-- **Classical super-pair**: both inequalities hold classically on `D`. -/
@[expose] def IsClassicalSuperPair (d₁ d₂ : ℝ) (b₁ b₂ : ℝ × ℝ → ℝ)
    (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ) (U V : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsClassicalSuperD d₁ b₁ (frozenV f₁ V) U D ∧ IsClassicalSubD d₂ b₂ (frozenU f₂ U) V D

/-- **Classical sub-pair**. -/
@[expose] def IsClassicalSubPair (d₁ d₂ : ℝ) (b₁ b₂ : ℝ × ℝ → ℝ)
    (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ) (U V : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  IsClassicalSubD d₁ b₁ (frozenV f₁ V) U D ∧ IsClassicalSuperD d₂ b₂ (frozenU f₂ U) V D

/-- **Competitive structure** on `D` [Lam–Lou, (3.22)]: "`u ↦ f₂(x,t,u,v)` and
`v ↦ f₁(x,t,u,v)` are nonincreasing." -/
@[expose] def IsCompetitive (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  (∀ p ∈ D, ∀ z w w' : ℝ, w ≤ w' → f₁ p z w' ≤ f₁ p z w) ∧
    ∀ p ∈ D, ∀ z z' w : ℝ, z ≤ z' → f₂ p z' w ≤ f₂ p z w

/-- **Standing hypotheses** for the system on `D`: the drifts are bounded on each
`D ∩ {t ≤ T}`, and the reactions are locally Lipschitz in `(z, w)`, uniformly over `D`. -/
structure PairCoeffHyp (b₁ b₂ : ℝ × ℝ → ℝ) (f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ)
    (D : Set (ℝ × ℝ)) : Prop where
  /-- `b₁` is bounded on each `D ∩ {t ≤ T}`. -/
  bdd_b₁ : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ D, p.1 ≤ T → |b₁ p| ≤ B
  /-- `b₂` is bounded on each `D ∩ {t ≤ T}`. -/
  bdd_b₂ : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ D, p.1 ≤ T → |b₂ p| ≤ B
  /-- `f₁` is locally Lipschitz in `(z, w)`, uniformly over `D`. -/
  lip_f₁ : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M →
    |w| ≤ M → |w'| ≤ M → |f₁ p z w - f₁ p z' w'| ≤ L * (|z - z'| + |w - w'|)
  /-- `f₂` is locally Lipschitz in `(z, w)`, uniformly over `D`. -/
  lip_f₂ : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' w w' : ℝ, |z| ≤ M → |z'| ≤ M →
    |w| ≤ M → |w'| ≤ M → |f₂ p z w - f₂ p z' w'| ≤ L * (|z - z'| + |w - w'|)

/-! ### Basic facts -/

theorem parabolicOpD_one (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w wt wx wxx : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : parabolicOpD 1 b f w wt wx wxx p = parabolicOp b f w wt wx wxx p := by
  simp [parabolicOpD, parabolicOp]

/-- With diffusion `1` the definitions agree with the scalar ones (`IsGenSub`, `IsGenSuper`). -/
theorem isGenSubD_one_iff {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} : IsGenSubD 1 b f u U ↔ IsGenSub b f u U := by
  simp only [IsGenSubD, IsGenSub, parabolicOpD_one]

theorem isGenSuperD_one_iff {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} : IsGenSuperD 1 b f v U ↔ IsGenSuper b f v U := by
  simp only [IsGenSuperD, IsGenSuper, parabolicOpD_one]

end ReactionDiffusionLib.Comparison

end
