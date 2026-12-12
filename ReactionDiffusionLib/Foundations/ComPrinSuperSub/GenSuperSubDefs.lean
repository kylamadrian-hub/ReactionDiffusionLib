/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Definitions: classical and generalized sub/supersolutions

Sections 1–5 of the note *Comparison principle for generalized sub- and supersolutions in
general space-time domains* (K.-Y. Lam), following Lam–Lou, *Introduction to Reaction-Diffusion
Equations*, Springer 2022, Definition 1.1.1. For the operator
`𝓛[w] = w_t − w_xx − b(t,x) w_x − f(t,x,w)`:

* `HasC21`: `C^{2,1}` on an open set, with the partial derivatives given as functions;
* `IsClassicalSub`, `IsClassicalSuper`: `𝓛[w] ≤ 0` (resp. `≥ 0`) pointwise;
* `IsGenSub`, `IsGenSuper`: touched from below (resp. above) at every point by a `C^{2,1}`
  classical sub- (super-)solution at that point;
* `CoeffHyp`: (H1) `b` continuous and locally bounded in time, (H2) `f` locally Lipschitz in
  its last variable, uniformly;
* `glueMin`, `glueMax`: the gluing of Lemma 3 of the note;
* moving strips and half-lines.

Conventions.
* A space-time point is `p : ℝ × ℝ` with `p.1 = t` (time) and `p.2 = x` (space).
* Partial derivatives are never written with `deriv`. Each one is a separate function
  tied to `w` by `HasDerivAt`, so a statement cannot hold because a derivative silently
  defaults to `0`.
* The coefficients `b : ℝ × ℝ → ℝ` and `f : ℝ × ℝ → ℝ → ℝ` are total functions. Only
  their values on the domain under consideration enter any hypothesis.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

/-- **Definition 1 ($C^{2,1}$)** of the note: "For an open set `O ⊆ ℝ²`, `w ∈ C^{2,1}(O)`
means that the partial derivatives `w_t, w_x, w_xx` exist at every point of `O` and are
continuous on `O`."

`HasC21 w wt wx wxx O` says that `wt`, `wx`, `wxx` are these partial derivatives on `O`:
`∂ₜ w = wt`, `∂ₓ w = wx`, `∂ₓ wx = wxx` at every point of `O`, and all three are
continuous on `O`. -/
structure HasC21 (w wt wx wxx : ℝ × ℝ → ℝ) (O : Set (ℝ × ℝ)) : Prop where
  /-- `w_t = wt` on `O` (derivative in time at fixed space point). HasDerivAt
  from Mathlib's `Analysis` library. -/
  hasDerivAt_t : ∀ p ∈ O, HasDerivAt (fun s => w (s, p.2)) (wt p) p.1
  /-- `w_x = wx` on `O` (derivative in space at fixed time). -/
  hasDerivAt_x : ∀ p ∈ O, HasDerivAt (fun y => w (p.1, y)) (wx p) p.2
  /-- `w_xx = wxx` on `O`, i.e. `wxx` is the space derivative of `wx`. -/
  hasDerivAt_xx : ∀ p ∈ O, HasDerivAt (fun y => wx (p.1, y)) (wxx p) p.2
  /-- `w_t` is continuous on `O`.  ContinuousOn comes from Mathlib's `Topology` library. -/
  continuousOn_t : ContinuousOn wt O
  /-- `w_x` is continuous on `O`. -/
  continuousOn_x : ContinuousOn wx O
  /-- `w_xx` is continuous on `O`. ContinuousOn comes from Mathlib's `Topology` library. -/
  continuousOn_xx : ContinuousOn wxx O

/-- The parabolic operator of Section 1 of the note,
"`𝓛[w](t,x) = w_t(t,x) − w_xx(t,x) − b(t,x) w_x(t,x) − f(t,x,w(t,x))`",
evaluated at `p` when `wt, wx, wxx` are the partial derivatives of `w`. -/
@[expose] def parabolicOp (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w wt wx wxx : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  wt p - wxx p - b p * wx p - f p (w p)

/-- **Definition 2 (classical subsolution)** of the note, [Lam–Lou, Def. 1.1.1(1)]:
"A function `w ∈ C^{2,1}(O)` is a classical subsolution in `O` if `𝓛[w] ≤ 0` at every
point of `O`." -/
@[expose] def IsClassicalSub (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (O : Set (ℝ × ℝ)) : Prop :=
  ∃ wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
    ∀ p ∈ O, parabolicOp b f w wt wx wxx p ≤ 0

/-- **Definition 2 (classical supersolution)** of the note, [Lam–Lou, Def. 1.1.1(1)]:
"... and a classical supersolution in `O` if `𝓛[w] ≥ 0` at every point of `O`." -/
@[expose] def IsClassicalSuper (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (O : Set (ℝ × ℝ)) : Prop :=
  ∃ wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
    ∀ p ∈ O, 0 ≤ parabolicOp b f w wt wx wxx p

/-- **Definition 3(a) (generalized subsolution)** of the note, [Lam–Lou, Def. 1.1.1(3)]:
"`u` [continuous on `U`] is a generalized subsolution in `U` if for every `p ∈ U` there
are an open set `O` with `p ∈ O ⊆ U` and a function `ũ ∈ C^{2,1}(O)` with
`ũ ≤ u on O, ũ(p) = u(p), 𝓛[ũ](p) ≤ 0`." -/
@[expose] def IsGenSub (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn u U ∧
    ∀ p ∈ U, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∃ w wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
        (∀ q ∈ O, w q ≤ u q) ∧ w p = u p ∧ parabolicOp b f w wt wx wxx p ≤ 0

/-- **Definition 3(b) (generalized supersolution)** of the note, [Lam–Lou, Def. 1.1.1(4)]:
"`v` [continuous on `U`] is a generalized supersolution in `U` if for every `p ∈ U` there
are an open set `O` with `p ∈ O ⊆ U` and a function `ṽ ∈ C^{2,1}(O)` with
`ṽ ≥ v on O, ṽ(p) = v(p), 𝓛[ṽ](p) ≥ 0`." -/
@[expose] def IsGenSuper (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn v U ∧
    ∀ p ∈ U, ∃ O : Set (ℝ × ℝ), IsOpen O ∧ p ∈ O ∧ O ⊆ U ∧
      ∃ w wt wx wxx : ℝ × ℝ → ℝ, HasC21 w wt wx wxx O ∧
        (∀ q ∈ O, v q ≤ w q) ∧ w p = v p ∧ 0 ≤ parabolicOp b f w wt wx wxx p

/-- **Standing hypotheses (H1)–(H2)** of the note, on the domain `D`:

* (H1) "`b` is continuous on `D` and bounded on each `D_T`", where `D_T = D ∩ {t ≤ T}`;
* (H2) "`f` is locally Lipschitz in its last variable, uniformly in `(t,x)`: for every
  `M > 0` there is `L_M < ∞` with `|f(t,x,z) − f(t,x,z')| ≤ L_M |z − z'|` for all
  `(t,x) ∈ D` and `|z|, |z'| ≤ M`." -/
structure CoeffHyp (b : ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop where
  /-- (H1), continuity: `b` is continuous on `D`. -/
  continuousOn_b : ContinuousOn b D
  /-- (H1), boundedness: `b` is bounded on each `D ∩ {t ≤ T}`. -/
  bdd_b : ∀ T : ℝ, ∃ B : ℝ, ∀ p ∈ D, p.1 ≤ T → |b p| ≤ B
  /-- (H2): `f` is locally Lipschitz in `z`, uniformly over `D`. -/
  lip_f : ∀ M > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ D, ∀ z z' : ℝ, |z| ≤ M → |z'| ≤ M →
    |f p z - f p z'| ≤ L * |z - z'|

open Classical in
/-- The glued function of **Lemma 3** of the note (supersolution case): "`v = v₁` on
`A₁ \ A₂`, `v = v₂` on `A₂ \ A₁`, and `v = min{v₁, v₂}` on `A₁ ∩ A₂`." (Off `A₁ ∪ A₂`
the value is `v₂`; it is never used.) -/
@[expose] noncomputable def glueMin (A₁ A₂ : Set (ℝ × ℝ)) (v₁ v₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ A₁ ∩ A₂ then min (v₁ p) (v₂ p) else if p ∈ A₁ then v₁ p else v₂ p

open Classical in
/-- The glued function for the subsolution side of **Lemma 3** of the note ("the mirror
statements, for max of generalized subsolutions"): `u₁` on `A₁ \ A₂`, `u₂` on
`A₂ \ A₁`, and `max{u₁, u₂}` on `A₁ ∩ A₂`. -/
@[expose] noncomputable def glueMax (A₁ A₂ : Set (ℝ × ℝ)) (u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if p ∈ A₁ ∩ A₂ then max (u₁ p) (u₂ p) else if p ∈ A₁ then u₁ p else u₂ p

/-- The moving strip of **Corollary 2** of the note,
"`D = {t > t₀, r₁(t) < x < r₂(t)}`". -/
@[expose] def openStrip (t₀ : ℝ) (r₁ r₂ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ < p.1 ∧ r₁ p.1 < p.2 ∧ p.2 < r₂ p.1}

/-- The closed moving strip `{t ≥ t₀, r₁(t) ≤ x ≤ r₂(t)}`, which is the closure of
`openStrip t₀ r₁ r₂` when `r₁ < r₂` are continuous on `[t₀, ∞)`. -/
@[expose] def closedStrip (t₀ : ℝ) (r₁ r₂ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ ≤ p.1 ∧ r₁ p.1 ≤ p.2 ∧ p.2 ≤ r₂ p.1}

/-- The moving right half-line of **Corollary 3** of the note, "`D = {t > t₀, x > r₁(t)}`". -/
@[expose] def openRightHalf (t₀ : ℝ) (r₁ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ < p.1 ∧ r₁ p.1 < p.2}

/-- The closed moving right half-line `{t ≥ t₀, x ≥ r₁(t)}`. -/
@[expose] def closedRightHalf (t₀ : ℝ) (r₁ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ ≤ p.1 ∧ r₁ p.1 ≤ p.2}

/-- The moving left half-line of **Corollary 3** of the note, "`D = {t > t₀, x < r₂(t)}`". -/
@[expose] def openLeftHalf (t₀ : ℝ) (r₂ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ < p.1 ∧ p.2 < r₂ p.1}

/-- The closed moving left half-line `{t ≥ t₀, x ≤ r₂(t)}`. -/
@[expose] def closedLeftHalf (t₀ : ℝ) (r₂ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | t₀ ≤ p.1 ∧ p.2 ≤ r₂ p.1}

end ReactionDiffusionLib.Comparison

end
