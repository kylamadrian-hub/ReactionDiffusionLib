/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.SmallDiff
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness

/-!
# Barriers `A + K (q⁺)³` for the logistic equation (towards Lam–Lou, Thm 5.2.5(1))

For a `C²` function `q : ℝᴺ → ℝ`, the function `(q⁺)³` is `C²` with
`Δ (q⁺)³ = 3 (q⁺)² Δq + 6 q⁺ |∇q|²`. If `∇q · ν ≥ 0` on `∂Ω ∩ {q > 0}` (`ν` the inward unit
normal), then `s (q⁺)³` (`s ≥ 0`) satisfies the Neumann subsolution condition and `C₀ − K (q⁺)³`
(`K ≥ 0`) the supersolution condition. With the interior inequalities as hypotheses, the
comparison principle for the logistic equation gives `s (q⁺)³ ≤ θ` and `θ ≤ C₀ − K (q⁺)³` for
the positive equilibrium `θ` of (5.11).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.nonDivergenceOp_const_add_mul_cubePos`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.cubePos_le_equilibrium`
* `ReactionDiffusionLib.LamLou.Internal.Ch05b.equilibrium_le_const_sub_cubePos`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.LamLou
open ReactionDiffusionLib.LamLou.Internal.SmallDiffusion
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The function `(q⁺)³`. -/
@[expose] def cubePos (q : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  max (q x) 0 ^ 3

/-- The Laplacian of `(q⁺)³`: `3 (q⁺)² Δq + 6 q⁺ |∇q|²`. -/
@[expose] noncomputable def lapCubePos (q : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  3 * max (q x) 0 ^ 2 * ∑ i, fderiv ℝ (fderiv ℝ q) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) +
    6 * max (q x) 0 * ∑ i, (fderiv ℝ q x (EuclideanSpace.single i 1)) ^ 2

theorem contDiff_cubePos {q : E → ℝ} (hq : ContDiff ℝ 2 q) : ContDiff ℝ 2 (cubePos q) :=
  contDiff_posPart_cube.comp hq

theorem cubePos_nonneg (q : E → ℝ) (x : E) : 0 ≤ cubePos q x := by
  unfold cubePos; positivity

theorem hasFDerivAt_cubePos {q : E → ℝ} (hq : Differentiable ℝ q) (x : E) :
    HasFDerivAt (cubePos q) ((3 * max (q x) 0 ^ 2) • fderiv ℝ q x) x := by
  have h := (hasDerivAt_posPart_pow (k := 3) (by norm_num) (q x)).comp_hasFDerivAt x
    (hq x).hasFDerivAt
  have e : cubePos q = (fun s : ℝ => max s 0 ^ 3) ∘ q := rfl
  rw [e]
  convert h using 2

theorem fderiv_cubePos {q : E → ℝ} (hq : Differentiable ℝ q) :
    fderiv ℝ (cubePos q) = fun x => (3 * max (q x) 0 ^ 2) • fderiv ℝ q x :=
  funext fun x => (hasFDerivAt_cubePos hq x).fderiv

theorem fderiv_fderiv_cubePos_apply {q : E → ℝ} (hq : ContDiff ℝ 2 q) (x u v : E) :
    fderiv ℝ (fderiv ℝ (cubePos q)) x u v =
      3 * max (q x) 0 ^ 2 * fderiv ℝ (fderiv ℝ q) x u v +
        6 * max (q x) 0 * fderiv ℝ q x u * fderiv ℝ q x v := by
  have hq1 : Differentiable ℝ q := hq.differentiable two_ne_zero
  have hd : Differentiable ℝ (fderiv ℝ q) :=
    (hq.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hc : HasFDerivAt (fun y => 3 * max (q y) 0 ^ 2)
      ((3 : ℝ) • (((2 : ℕ) : ℝ) * max (q x) 0 ^ (2 - 1)) • fderiv ℝ q x) x :=
    ((hasDerivAt_posPart_pow (k := 2) le_rfl (q x)).comp_hasFDerivAt x
      (hq1 x).hasFDerivAt).const_mul 3
  have h2 : HasFDerivAt (fun y => (3 * max (q y) 0 ^ 2) • fderiv ℝ q y)
      ((3 * max (q x) 0 ^ 2) • fderiv ℝ (fderiv ℝ q) x +
        ((3 : ℝ) • (((2 : ℕ) : ℝ) * max (q x) 0 ^ (2 - 1)) • fderiv ℝ q x).smulRight
          (fderiv ℝ q x)) x :=
    hc.smul (hd x).hasFDerivAt
  rw [fderiv_cubePos hq1, h2.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  push_cast
  ring

/-- `d Δ(A + K (q⁺)³) + c (A + K (q⁺)³)`. -/
theorem nonDivergenceOp_const_add_mul_cubePos {q : E → ℝ} (hq : ContDiff ℝ 2 q) (d A K : ℝ)
    (c : E → ℝ) (x : E) :
    nonDivergenceOp (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun z => A + K * cubePos q z) x =
      d * K * lapCubePos q x + c x * (A + K * cubePos q x) := by
  have hb := contDiff_cubePos hq
  have hbd : Differentiable ℝ (cubePos q) := hb.differentiable two_ne_zero
  have hd : Differentiable ℝ (fderiv ℝ (cubePos q)) :=
    (hb.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have e1 : fderiv ℝ (fun z => A + K * cubePos q z) = fun z => K • fderiv ℝ (cubePos q) z := by
    funext z
    rw [fderiv_const_add, fderiv_const_mul (hbd z)]
  have e2 : fderiv ℝ (fderiv ℝ (fun z => A + K * cubePos q z)) x =
      K • fderiv ℝ (fderiv ℝ (cubePos q)) x := by
    rw [e1]
    exact ((hd x).hasFDerivAt.const_smul K).fderiv
  rw [nonDivergenceOp_def]
  dsimp only
  rw [e2]
  simp only [Pi.zero_apply, map_zero, add_zero, smul_apply, smul_eq_mul,
    fderiv_fderiv_cubePos_apply hq, Matrix.smul_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, add_left_inj, lapCubePos, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem lapCubePos_of_nonpos {q : E → ℝ} {x : E} (hx : q x ≤ 0) : lapCubePos q x = 0 := by
  simp [lapCubePos, max_eq_right hx]

theorem cubePos_of_nonpos {q : E → ℝ} {x : E} (hx : q x ≤ 0) : cubePos q x = 0 := by
  simp [cubePos, max_eq_right hx]

/-- The boundary term of `A + K (q⁺)³` in a direction `v`. -/
theorem fderiv_const_add_mul_cubePos_apply {q : E → ℝ} (hq : Differentiable ℝ q) (A K : ℝ)
    (z v : E) :
    fderiv ℝ (fun x => A + K * cubePos q x) z v =
      K * (3 * max (q z) 0 ^ 2 * fderiv ℝ q z v) := by
  rw [fderiv_const_add, fderiv_const_mul ((hasFDerivAt_cubePos hq z).differentiableAt),
    fderiv_cubePos hq]
  simp

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {m m' θ : EuclideanSpace ℝ (Fin N) → ℝ} {d : ℝ}

theorem boundary_term_nonneg {q : E → ℝ} (hbd : ∀ z ∈ frontier Ω, 0 < q z →
    0 ≤ fderiv ℝ q z (inwardUnitNormal Ω z)) {z : E} (hz : z ∈ frontier Ω) :
    0 ≤ 3 * max (q z) 0 ^ 2 * fderiv ℝ q z (inwardUnitNormal Ω z) := by
  by_cases hqz : 0 < q z
  · exact mul_nonneg (by positivity) (hbd z hz hqz)
  · rw [max_eq_right (not_lt.1 hqz)]
    simp

/-- **Lower barrier** `s (q⁺)³ ≤ θ`. -/
theorem cubePos_le_equilibrium (hΩ : IsSmoothConnectedDomain Ω)
    (hm'c : ContinuousOn m' (closure Ω)) (hm'm : EqOn m' m Ω) (hd : 0 < d)
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) {q : E → ℝ} (hq : ContDiff ℝ 2 q) {s : ℝ}
    (hs : 0 ≤ s)
    (hbd : ∀ z ∈ frontier Ω, 0 < q z → 0 ≤ fderiv ℝ q z (inwardUnitNormal Ω z))
    (hint : ∀ x ∈ Ω, 0 ≤ d * s * lapCubePos q x + (m x - s * cubePos q x) * (s * cubePos q x)) :
    ∀ x ∈ closure Ω, s * cubePos q x ≤ θ x := by
  obtain ⟨hθcl, hθpos'⟩ := equilibrium_classical hm'm hθ hθpos
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  have hq1 : Differentiable ℝ q := hq.differentiable two_ne_zero
  set w : E → ℝ := fun z => 0 + s * cubePos q z with hw
  have hwC : ContDiff ℝ 2 w := contDiff_const.add (contDiff_const.mul (contDiff_cubePos hq))
  have hsub : Ch05.IsClassicalSub Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => m' x - (fun _ => (1 : ℝ)) x * w x) (fun x => -inwardUnitNormal Ω x) 0 w := by
    refine ⟨hwC.contDiffOn, hwC.continuous.continuousOn, fderiv ℝ w,
      (hwC.continuous_fderiv two_ne_zero).continuousOn, fun _ _ => rfl, fun x hx => ?_,
      fun z hz => ?_⟩
    · rw [hw, nonDivergenceOp_const_add_mul_cubePos hq, hm'm hx]
      have := hint x hx
      simp only [one_mul, zero_add]
      linarith
    · rw [hw, fderiv_const_add_mul_cubePos_apply hq1]
      have h := mul_nonneg hs (boundary_term_nonneg hbd hz)
      simp only [Pi.zero_apply, zero_mul, add_zero, map_neg]
      linarith
  have key := Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
    continuousOn_const (fun _ _ => one_pos) hsub (Ch05.isClassicalSuper_of_classical hθcl)
    hθpos'
  intro x hx
  simpa [hw] using key x hx

/-- **Upper barrier** `θ ≤ C₀ − K (q⁺)³`. -/
theorem equilibrium_le_const_sub_cubePos (hΩ : IsSmoothConnectedDomain Ω)
    (hm'c : ContinuousOn m' (closure Ω)) (hm'm : EqOn m' m Ω) (hd : 0 < d)
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) {q : E → ℝ} (hq : ContDiff ℝ 2 q) {C₀ K : ℝ}
    (hK : 0 ≤ K)
    (hbd : ∀ z ∈ frontier Ω, 0 < q z → 0 ≤ fderiv ℝ q z (inwardUnitNormal Ω z))
    (hpos : ∀ x ∈ closure Ω, 0 < C₀ + -K * cubePos q x)
    (hint : ∀ x ∈ Ω, (m x - (C₀ + -K * cubePos q x)) * (C₀ + -K * cubePos q x) ≤
      d * K * lapCubePos q x) :
    ∀ x ∈ closure Ω, θ x ≤ C₀ + -K * cubePos q x := by
  obtain ⟨hθcl, -⟩ := equilibrium_classical hm'm hθ hθpos
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  have hq1 : Differentiable ℝ q := hq.differentiable two_ne_zero
  set W : E → ℝ := fun z => C₀ + -K * cubePos q z with hW
  have hWC : ContDiff ℝ 2 W := contDiff_const.add (contDiff_const.mul (contDiff_cubePos hq))
  have hsup : Ch05.IsClassicalSuper Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => m' x - (fun _ => (1 : ℝ)) x * W x) (fun x => -inwardUnitNormal Ω x) 0 W := by
    refine ⟨hWC.contDiffOn, hWC.continuous.continuousOn, fderiv ℝ W,
      (hWC.continuous_fderiv two_ne_zero).continuousOn, fun _ _ => rfl, fun x hx => ?_,
      fun z hz => ?_⟩
    · rw [hW, nonDivergenceOp_const_add_mul_cubePos hq, hm'm hx]
      have := hint x hx
      simp only [one_mul]
      linarith
    · rw [hW, fderiv_const_add_mul_cubePos_apply hq1]
      have h := mul_nonneg hK (boundary_term_nonneg hbd hz)
      simp only [Pi.zero_apply, zero_mul, add_zero, map_neg]
      linarith
  exact Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
    continuousOn_const (fun _ _ => one_pos) (Ch05.isClassicalSub_of_classical hθcl) hsup hpos

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
