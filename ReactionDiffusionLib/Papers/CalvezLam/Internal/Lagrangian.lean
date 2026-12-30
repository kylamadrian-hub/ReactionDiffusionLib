/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ParametricLegendre
public import ReactionDiffusionLib.Papers.CalvezLam.Lagrangian
public import ReactionDiffusionLib.Papers.CalvezLam.SatisfiesH1
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The Lagrangian of Calvez–Lam under (H1)

Calvez–Lam (arXiv:1809.05317v1), p. 3–4: "We restrict to `C²` Hamiltonian functions
`H(I, x, p)` which are convex and super-linear with respect to the third variable `p`" (H1), and
(1.5) "`L(I, x, v) = sup_p {p · v − H(I, x, p)}`. It is such that `dₚH` and `dᵥL` are reciprocal
functions."

For `H` of class `C²` jointly in `(I, x, p)` and satisfying (H1) we prove: the supremum in (1.5)
is attained at a unique point `momentum H I x v` (so the real-valued supremum has no junk value);
the Fenchel–Young inequality with its equality case; `L` is of class `C²` jointly in `(I, x, v)`
and the maximiser is `C¹`; `dᵥL = p*`, `dₓL = −dₓH(I, x, p*)`, `∂_I L = −∂_I H(I, x, p*)`;
`H = L*`; `L` is convex and superlinear in `v`.

## Main results

* `CalvezLam.Internal.lagrangian_eq_inner_sub`, `CalvezLam.Internal.inner_le_add_lagrangian`
* `CalvezLam.Internal.contDiff_lagrangian`, `CalvezLam.Internal.contDiff_momentum`
* `CalvezLam.Internal.hasFDerivAt_lagrangian_v`, `CalvezLam.Internal.hasFDerivAt_lagrangian_x`,
  `CalvezLam.Internal.hasDerivAt_lagrangian_I`
* `CalvezLam.Internal.legendreTransform_lagrangian`
-/

@[expose] public section

namespace CalvezLam.Internal

open ContinuousLinearMap InnerProductSpace Dynamics Filter ReactionDiffusionLib.Viscosity
open scoped RealInnerProductSpace

/-! ### General facts -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A `C²` function with pointwise positive definite second derivative on a finite-dimensional
space is locally uniformly convex. -/
theorem isLocallyUniformlyConvex_of_pos [FiniteDimensional ℝ E] {f : E → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hpos : ∀ p w : E, w ≠ 0 → 0 < fderiv ℝ (fderiv ℝ f) p w w) :
    IsLocallyUniformlyConvex f := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  refine ⟨hf, fun R _ ↦ ?_⟩
  have hcont : Continuous (fun q : E × E ↦ fderiv ℝ (fderiv ℝ f) q.1 q.2 q.2) := by
    have h1 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
      (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    exact ((h1.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hK : IsCompact (Metric.closedBall (0 : E) R ×ˢ Metric.sphere (0 : E) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have key : ∃ α > (0 : ℝ), ∀ p w : E, ‖p‖ ≤ R → ‖w‖ = 1 →
      α ≤ fderiv ℝ (fderiv ℝ f) p w w := by
    by_cases hne : (Metric.closedBall (0 : E) R ×ˢ Metric.sphere (0 : E) 1).Nonempty
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne hcont.continuousOn
      have hq2 : q.2 ≠ 0 := by
        intro h
        have h1 : ‖q.2‖ = 1 := by simpa using hq.2
        simp [h] at h1
      exact ⟨_, hpos q.1 q.2 hq2, fun p w hp hw ↦
        hmin (show (p, w) ∈ _ from ⟨by simpa using hp, by simpa using hw⟩)⟩
    · exact ⟨1, one_pos, fun p w hp hw ↦
        absurd ⟨(p, w), by simpa using hp, by simpa using hw⟩ hne⟩
  obtain ⟨α, hα, hαb⟩ := key
  refine ⟨α, hα, fun p h hp ↦ ?_⟩
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hh : h = 0
  · simp [hh]
  · have hn : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have h1 := hαb p (‖h‖⁻¹ • h) hp
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    have h2 : α * ‖h‖ ^ 2 ≤
        (‖h‖⁻¹ * (‖h‖⁻¹ * fderiv ℝ (fderiv ℝ f) p h h)) * ‖h‖ ^ 2 := by gcongr
    have h3 : (‖h‖⁻¹ * (‖h‖⁻¹ * fderiv ℝ (fderiv ℝ f) p h h)) * ‖h‖ ^ 2 =
        fderiv ℝ (fderiv ℝ f) p h h := by field_simp
    linarith

omit [NormedSpace ℝ E] in
/-- `f(p)/|p| → +∞` as `|p| → ∞` implies superlinearity in the sense of
`Dynamics.IsSuperlinear`. -/
theorem isSuperlinear_of_tendsto {f : E → ℝ}
    (h : Tendsto (fun p ↦ f p / ‖p‖) (cocompact E) atTop) : IsSuperlinear f := by
  intro M
  obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.mp (h.eventually_ge_atTop M)
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall (0 : E)
  refine ⟨max r 0 + 1, by positivity, fun p hp ↦ ?_⟩
  have hpt : p ∉ t := fun hpt ↦ by
    have h1 : ‖p‖ ≤ r := by simpa using hr hpt
    linarith [le_max_left r 0]
  have hM : M ≤ f p / ‖p‖ := by simpa using hts hpt
  have hpos : 0 < ‖p‖ := by linarith [le_max_right r 0]
  rwa [le_div_iff₀ hpos] at hM

/-- If `g ≤ f` with equality at `x` (`g` touches `f` from below at `x`), `f` is differentiable
at `x` and `g` has derivative `g'` at `x`, then `f` has derivative `g'` at `x`. -/
theorem hasFDerivAt_of_touching {f g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : HasFDerivAt g g' x) (hle : ∀ y, g y ≤ f y)
    (heq : g x = f x) : HasFDerivAt f g' x := by
  have hmin : IsLocalMin (fun y ↦ f y - g y) x := Filter.Eventually.of_forall fun y ↦ by
    change f x - g x ≤ f y - g y
    linarith [hle y]
  have hd := hmin.fderiv_eq_zero
  rw [(hf.hasFDerivAt.fun_sub hg).fderiv, sub_eq_zero] at hd
  rw [← hd]
  exact hf.hasFDerivAt

end General

/-! ### The Lagrangian of a Hamiltonian satisfying (H1) -/

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {H : ℝ → 𝔼 → 𝔼 → ℝ}

/-- The Hamiltonian as a function on `(ℝ × ℝᵈ) × ℝᵈ` (parameter `(I, x)`, fibre variable `p`). -/
def uncurriedH (H : ℝ → 𝔼 → 𝔼 → ℝ) (w : (ℝ × 𝔼) × 𝔼) : ℝ := H w.1.1 w.1.2 w.2

/-- The maximiser `p*` in (1.5): the unique `p` with `dₚH(I, x, p) = v`. -/
noncomputable def momentum (H : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ) (x v : 𝔼) : 𝔼 :=
  legendreInv (H I x) v

theorem contDiff_uncurriedH
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) :
    ContDiff ℝ 2 (uncurriedH H) :=
  hH.comp (by fun_prop : ContDiff ℝ 2 (fun w : (ℝ × 𝔼) × 𝔼 ↦ (w.1.1, w.1.2, w.2)))

theorem contDiff_fiber (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (I : ℝ) (x : 𝔼) : ContDiff ℝ 2 (H I x) :=
  hH.comp (by fun_prop : ContDiff ℝ 2 (fun p : 𝔼 ↦ (I, x, p)))

theorem isLocallyUniformlyConvex_fiber
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (I : ℝ) (x : 𝔼) : IsLocallyUniformlyConvex (H I x) :=
  isLocallyUniformlyConvex_of_pos (contDiff_fiber hH I x) (hH1.1 I x)

theorem isSuperlinear_fiber (hH1 : SatisfiesH1 H) (I : ℝ) (x : 𝔼) : IsSuperlinear (H I x) :=
  isSuperlinear_of_tendsto (hH1.2 I x)

theorem fiber_uncurriedH
    (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)
    (a : ℝ × 𝔼) :
    IsLocallyUniformlyConvex (fun p ↦ uncurriedH H (a, p)) ∧
      IsSuperlinear (fun p ↦ uncurriedH H (a, p)) :=
  ⟨isLocallyUniformlyConvex_fiber hH hH1 a.1 a.2, isSuperlinear_fiber hH1 a.1 a.2⟩

/-- The Lagrangian `lagrangian H` (a real `iSup`) is the Fenchel conjugate of the fibre. -/
theorem lagrangian_eq_fenchelDual (H : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ) (x v : 𝔼) :
    lagrangian H I x v = fenchelDual (H I x) v := rfl

theorem lagrangian_eq_paramDual (H : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ) (x v : 𝔼) :
    lagrangian H I x v = paramDual (uncurriedH H) ((I, x), v) := rfl

theorem momentum_eq_paramMomentum (H : ℝ → 𝔼 → 𝔼 → ℝ) (I : ℝ) (x v : 𝔼) :
    momentum H I x v = paramMomentum (uncurriedH H) ((I, x), v) := rfl

section H1

variable (hH : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2)) (hH1 : SatisfiesH1 H)

include hH hH1

/-- `dₚH(I, x, p*(I, x, v)) = v`. -/
theorem gradient_momentum (I : ℝ) (x v : 𝔼) : gradient (H I x) (momentum H I x v) = v :=
  gradient_legendreInv (isLocallyUniformlyConvex_fiber hH hH1 I x) (isSuperlinear_fiber hH1 I x) v

/-- `p*(I, x, dₚH(I, x, p)) = p`. -/
theorem momentum_gradient (I : ℝ) (x p : 𝔼) : momentum H I x (gradient (H I x) p) = p :=
  legendreInv_gradient (isLocallyUniformlyConvex_fiber hH hH1 I x) p

/-- The supremum in (1.5) is attained at `p*`: `L(I, x, v) = p* · v − H(I, x, p*)`. -/
theorem lagrangian_eq_inner_sub (I : ℝ) (x v : 𝔼) :
    lagrangian H I x v = ⟪momentum H I x v, v⟫_ℝ - H I x (momentum H I x v) :=
  fenchelDual_eq_inner_sub (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x) v

/-- **Fenchel–Young inequality** for (1.5): `p · v ≤ H(I, x, p) + L(I, x, v)`. -/
theorem inner_le_add_lagrangian (I : ℝ) (x p v : 𝔼) :
    ⟪p, v⟫_ℝ ≤ H I x p + lagrangian H I x v :=
  inner_le_add_fenchelDual (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x) p v

/-- Equality in the Fenchel–Young inequality holds exactly when `v = dₚH(I, x, p)`. -/
theorem inner_eq_add_lagrangian_iff (I : ℝ) (x p v : 𝔼) :
    ⟪p, v⟫_ℝ = H I x p + lagrangian H I x v ↔ gradient (H I x) p = v :=
  inner_eq_add_fenchelDual_iff (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x) p v

/-- `L` is of class `C²` jointly in `(I, x, v)`. -/
theorem contDiff_lagrangian :
    ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) := by
  have h : ContDiff ℝ 2
      (fun z : ℝ × 𝔼 × 𝔼 ↦ paramDual (uncurriedH H) ((z.1, z.2.1), z.2.2)) :=
    (contDiff_paramDual (contDiff_uncurriedH hH) (fiber_uncurriedH hH hH1)).comp
      (by fun_prop : ContDiff ℝ 2 (fun z : ℝ × 𝔼 × 𝔼 ↦ ((z.1, z.2.1), z.2.2)))
  exact h

/-- The maximiser `p*` is of class `C¹` jointly in `(I, x, v)`. -/
theorem contDiff_momentum :
    ContDiff ℝ 1 (fun z : ℝ × 𝔼 × 𝔼 ↦ momentum H z.1 z.2.1 z.2.2) := by
  have h : ContDiff ℝ 1
      (fun z : ℝ × 𝔼 × 𝔼 ↦ paramMomentum (uncurriedH H) ((z.1, z.2.1), z.2.2)) :=
    (contDiff_paramMomentum (contDiff_uncurriedH hH) (fiber_uncurriedH hH hH1)).comp
      (by fun_prop : ContDiff ℝ 1 (fun z : ℝ × 𝔼 × 𝔼 ↦ ((z.1, z.2.1), z.2.2)))
  exact h

theorem continuous_lagrangian :
    Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ lagrangian H z.1 z.2.1 z.2.2) :=
  (contDiff_lagrangian hH hH1).continuous

/-- `dᵥL(I, x, v) = p*(I, x, v)`. -/
theorem hasFDerivAt_lagrangian_v (I : ℝ) (x v : 𝔼) :
    HasFDerivAt (lagrangian H I x) (toDual ℝ 𝔼 (momentum H I x v)) v :=
  hasFDerivAt_fenchelDual (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x) v

/-- `dₓL(I, x, v) = −dₓH(I, x, p*(I, x, v))`. -/
theorem hasFDerivAt_lagrangian_x (I : ℝ) (x v : 𝔼) :
    HasFDerivAt (fun y ↦ lagrangian H I y v)
      (-fderiv ℝ (fun y ↦ H I y (momentum H I x v)) x) x := by
  set p := momentum H I x v with hp
  have hf : DifferentiableAt ℝ (fun y ↦ lagrangian H I y v) x :=
    ((contDiff_lagrangian hH hH1).comp
      (by fun_prop : ContDiff ℝ 2 (fun y : 𝔼 ↦ (I, y, v)))).differentiable (by norm_num) x
  have hHd : DifferentiableAt ℝ (fun y ↦ H I y p) x :=
    (hH.comp (by fun_prop : ContDiff ℝ 2 (fun y : 𝔼 ↦ (I, y, p)))).differentiable
      (by norm_num) x
  have hg : HasFDerivAt (fun y ↦ ⟪p, v⟫_ℝ - H I y p) (-fderiv ℝ (fun y ↦ H I y p) x) x :=
    hHd.hasFDerivAt.const_sub _
  refine hasFDerivAt_of_touching hf hg (fun y ↦ ?_) ?_
  · linarith [inner_le_add_lagrangian hH hH1 I y p v]
  · rw [lagrangian_eq_inner_sub hH hH1 I x v]

/-- `∂L/∂I (I, x, v) = −∂H/∂I (I, x, p*(I, x, v))`. -/
theorem hasDerivAt_lagrangian_I (I : ℝ) (x v : 𝔼) :
    HasDerivAt (fun J ↦ lagrangian H J x v)
      (-deriv (fun J ↦ H J x (momentum H I x v)) I) I := by
  set p := momentum H I x v with hp
  have hf : DifferentiableAt ℝ (fun J ↦ lagrangian H J x v) I :=
    ((contDiff_lagrangian hH hH1).comp
      (by fun_prop : ContDiff ℝ 2 (fun J : ℝ ↦ (J, x, v)))).differentiable (by norm_num) I
  have hHd : DifferentiableAt ℝ (fun J ↦ H J x p) I :=
    (hH.comp (by fun_prop : ContDiff ℝ 2 (fun J : ℝ ↦ (J, x, p)))).differentiable
      (by norm_num) I
  have hg : HasDerivAt (fun J ↦ ⟪p, v⟫_ℝ - H J x p) (-deriv (fun J ↦ H J x p) I) I :=
    hHd.hasDerivAt.const_sub _
  have h := hasFDerivAt_of_touching hf hg.hasFDerivAt
    (fun J ↦ by linarith [inner_le_add_lagrangian hH hH1 J x p v])
    (by rw [lagrangian_eq_inner_sub hH hH1 I x v])
  simpa using h.hasDerivAt

/-- **Biconjugacy**: `H(I, x, ·)` is the Legendre transform of `L(I, x, ·)`. -/
theorem legendreTransform_lagrangian (I : ℝ) (x p : 𝔼) :
    legendreTransform (lagrangian H I x) p = H I x p :=
  fenchelDual_fenchelDual_apply (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x) p

/-- `L(I, x, ·)` is convex. -/
theorem convexOn_lagrangian (I : ℝ) (x : 𝔼) : ConvexOn ℝ Set.univ (lagrangian H I x) := by
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab ↦ ?_⟩
  set p := momentum H I x (a • v + b • w) with hp
  have h1 := inner_le_add_lagrangian hH hH1 I x p v
  have h2 := inner_le_add_lagrangian hH hH1 I x p w
  rw [lagrangian_eq_inner_sub hH hH1 I x (a • v + b • w), ← hp, inner_add_right,
    inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- `L(I, x, ·)` is superlinear (pointwise in `(I, x)`; cf. Remark 1 of Calvez–Lam). -/
theorem isSuperlinear_lagrangian (I : ℝ) (x : 𝔼) : IsSuperlinear (lagrangian H I x) :=
  isSuperlinear_fenchelDual (isLocallyUniformlyConvex_fiber hH hH1 I x)
    (isSuperlinear_fiber hH1 I x)

/-- Lower bound of `L` by one competitor in (1.5): `R|v| − H(I, x, R v/|v|) ≤ L(I, x, v)`. -/
theorem mul_norm_sub_le_lagrangian (I : ℝ) (x v : 𝔼) (R : ℝ) :
    R * ‖v‖ - H I x ((R / ‖v‖) • v) ≤ lagrangian H I x v := by
  have h := inner_le_add_lagrangian hH hH1 I x ((R / ‖v‖) • v) v
  have hinner : ⟪(R / ‖v‖) • v, v⟫_ℝ = R * ‖v‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    by_cases hv : ‖v‖ = 0
    · simp [hv]
    · field_simp
  linarith

end H1

end CalvezLam.Internal
