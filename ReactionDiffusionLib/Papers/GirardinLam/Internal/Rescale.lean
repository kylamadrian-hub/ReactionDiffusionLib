/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Order.Field

/-!
# Rescaling of the perturbed Lotka–Volterra systems `F_δ`

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), §4.1.4: "`F_δ : (u, v) ↦ (u(1 + δ − u − av), rv(1 − 2δ − v − bu))`. Notice
that `(u, v)` is a solution of `P(u, v) = F_δ(u, v)` if and only if
`(U, V) : (t, x) ↦ (u/(1 + δ), v/(1 − 2δ))(t/(1 + δ), x/√(1 + δ))` is a solution of
`P(U, V) = (U(1 − U − ((1 − 2δ)a/(1 + δ))V), ((1 − 2δ)r/(1 + δ))V(1 − V − ((1 + δ)b/(1 − 2δ))U))`."

Here this is proved for traveling waves, for every `δ ∈ (−1, 1/2)` (both signs of `δ`).

## Main definitions

* `GirardinLam.Internal.deltaR`, `deltaA`, `deltaB`: the parameters of the rescaled system.
* `GirardinLam.Internal.rescaleU`, `rescaleV`, `unrescaleU`, `unrescaleV`: the change of variables
  for wave profiles and its inverse.
* `GirardinLam.Internal.IsLVDeltaWave`: traveling waves of the `F_δ` system.

## Main statements

* `GirardinLam.Internal.isLVWave_rescale_iff`
-/

@[expose] public section

namespace GirardinLam.Internal

open Filter Topology ReactionDiffusionLib

/-- `r_δ = (1 − 2δ)r/(1 + δ)`, the growth rate of the rescaled `F_δ` system (§4.1.4). -/
noncomputable def deltaR (r δ : ℝ) : ℝ := (1 - 2 * δ) * r / (1 + δ)

/-- `a_δ = (1 − 2δ)a/(1 + δ)` (§4.1.2). -/
noncomputable def deltaA (a δ : ℝ) : ℝ := (1 - 2 * δ) * a / (1 + δ)

/-- `b_δ = (1 + δ)b/(1 − 2δ)`, the second competition rate of the rescaled `F_δ` system
(§4.1.4). -/
noncomputable def deltaB (b δ : ℝ) : ℝ := (1 + δ) * b / (1 - 2 * δ)

/-- The first profile in the variables of §4.1.4: `ξ ↦ U(ξ/√(1 + δ))/(1 + δ)`. -/
noncomputable def rescaleU (δ : ℝ) (U : ℝ → ℝ) : ℝ → ℝ :=
  fun ξ => U (ξ / Real.sqrt (1 + δ)) / (1 + δ)

/-- The second profile in the variables of §4.1.4: `ξ ↦ V(ξ/√(1 + δ))/(1 − 2δ)`. -/
noncomputable def rescaleV (δ : ℝ) (V : ℝ → ℝ) : ℝ → ℝ :=
  fun ξ => V (ξ / Real.sqrt (1 + δ)) / (1 - 2 * δ)

/-- Inverse of `rescaleU δ`: `x ↦ (1 + δ)U(√(1 + δ)x)`. -/
noncomputable def unrescaleU (δ : ℝ) (U : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (1 + δ) * U (Real.sqrt (1 + δ) * x)

/-- Inverse of `rescaleV δ`: `x ↦ (1 − 2δ)V(√(1 + δ)x)`. -/
noncomputable def unrescaleV (δ : ℝ) (V : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (1 - 2 * δ) * V (Real.sqrt (1 + δ) * x)

/-- A `C²` traveling wave of speed `c` of the system `F_δ`:
`U'' + cU' + U(1 + δ − U − aV) = 0`, `dV'' + cV' + rV(1 − 2δ − V − bU) = 0`, connecting
`((1 + δ)u⋆, (1 − 2δ)v⋆)` at `−∞` to `(0, 1 − 2δ)` at `+∞`, where `(u⋆, v⋆)` is the state
`(lvUStar, lvVStar)` of the rescaled parameters `(a_δ, b_δ)`; this is `(1 + δ, 0)` if
`b_δ ≥ 1`. -/
def IsLVDeltaWave (d r a b δ c : ℝ) (U V : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
    (∀ ξ, deriv (deriv U) ξ + c * deriv U ξ + U ξ * (1 + δ - U ξ - a * V ξ) = 0) ∧
    (∀ ξ, d * deriv (deriv V) ξ + c * deriv V ξ + r * V ξ * (1 - 2 * δ - V ξ - b * U ξ) = 0) ∧
    Tendsto U atBot (𝓝 ((1 + δ) * lvUStar (deltaA a δ) (deltaB b δ))) ∧
    Tendsto V atBot (𝓝 ((1 - 2 * δ) * lvVStar (deltaA a δ) (deltaB b δ))) ∧
    Tendsto U atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 (1 - 2 * δ))

/-! ### The parameters -/

@[simp] theorem deltaR_zero (r : ℝ) : deltaR r 0 = r := by simp [deltaR]

@[simp] theorem deltaA_zero (a : ℝ) : deltaA a 0 = a := by simp [deltaA]

@[simp] theorem deltaB_zero (b : ℝ) : deltaB b 0 = b := by simp [deltaB]

theorem deltaR_pos {r δ : ℝ} (hr : 0 < r) (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) : 0 < deltaR r δ :=
  div_pos (mul_pos (by linarith) hr) (by linarith)

theorem deltaA_pos {a δ : ℝ} (ha : 0 < a) (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) : 0 < deltaA a δ :=
  div_pos (mul_pos (by linarith) ha) (by linarith)

theorem deltaB_pos {b δ : ℝ} (hb : 0 < b) (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) : 0 < deltaB b δ :=
  div_pos (mul_pos (by linarith) hb) (by linarith)

theorem deltaA_lt_one_iff {a δ : ℝ} (hδ₁ : -1 < δ) :
    deltaA a δ < 1 ↔ (1 - 2 * δ) * a < 1 + δ := by
  rw [deltaA, div_lt_one (by linarith)]

theorem deltaA_lt_one {a δ : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (hδ₀ : 0 ≤ δ) : deltaA a δ < 1 := by
  rw [deltaA_lt_one_iff (by linarith)]
  nlinarith [mul_nonneg hδ₀ ha₀.le]

theorem deltaA_le {a δ : ℝ} (ha₀ : 0 ≤ a) (hδ₀ : 0 ≤ δ) : deltaA a δ ≤ a := by
  rw [deltaA, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hδ₀ ha₀]

theorem one_lt_deltaB_iff {b δ : ℝ} (hδ₂ : δ < 1 / 2) :
    1 < deltaB b δ ↔ 1 - 2 * δ < (1 + δ) * b := by
  rw [deltaB, one_lt_div (by linarith)]

theorem one_lt_deltaB {b δ : ℝ} (hb : 1 < b) (hδ₀ : 0 ≤ δ) (hδ₂ : δ < 1 / 2) :
    1 < deltaB b δ := by
  rw [one_lt_deltaB_iff hδ₂]
  nlinarith [mul_nonneg hδ₀ (by linarith : (0 : ℝ) ≤ b)]

theorem deltaR_mul_deltaB {r b δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) :
    deltaR r δ * deltaB b δ = r * b := by
  have h1 : (1 + δ) ≠ 0 := by linarith
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  rw [deltaR, deltaB]
  field_simp

theorem tendsto_deltaR (r : ℝ) : Tendsto (deltaR r) (𝓝 0) (𝓝 r) := by
  have h : ContinuousAt (deltaR r) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using h.tendsto

theorem tendsto_deltaA (a : ℝ) : Tendsto (deltaA a) (𝓝 0) (𝓝 a) := by
  have h : ContinuousAt (deltaA a) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using h.tendsto

theorem tendsto_deltaB (b : ℝ) : Tendsto (deltaB b) (𝓝 0) (𝓝 b) := by
  have h : ContinuousAt (deltaB b) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  simpa using h.tendsto

/-- The rescaled parameters are as close to `(r, a, b)` as we wish for small `|δ|`. -/
theorem eventually_delta_params_near (r a b : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), |deltaR r δ - r| < ρ ∧ |deltaA a δ - a| < ρ ∧ |deltaB b δ - b| < ρ := by
  have h (f : ℝ → ℝ) (x : ℝ) (hf : Tendsto f (𝓝 0) (𝓝 x)) : ∀ᶠ δ in 𝓝 (0 : ℝ), |f δ - x| < ρ := by
    have := hf.eventually (Metric.ball_mem_nhds x hρ)
    simpa [Real.dist_eq] using this
  exact (h _ _ (tendsto_deltaR r)).and ((h _ _ (tendsto_deltaA a)).and (h _ _ (tendsto_deltaB b)))

/-! ### The change of variables -/

theorem sqrt_one_add_pos {δ : ℝ} (hδ₁ : -1 < δ) : 0 < Real.sqrt (1 + δ) :=
  Real.sqrt_pos.2 (by linarith)

theorem rescaleU_unrescaleU {δ : ℝ} (hδ₁ : -1 < δ) (U : ℝ → ℝ) :
    rescaleU δ (unrescaleU δ U) = U := by
  funext ξ
  have h1 : (1 + δ) ≠ 0 := by linarith
  simp only [rescaleU, unrescaleU, mul_div_cancel₀ _ (sqrt_one_add_pos hδ₁).ne',
    mul_div_cancel_left₀ _ h1]

theorem rescaleV_unrescaleV {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (V : ℝ → ℝ) :
    rescaleV δ (unrescaleV δ V) = V := by
  funext ξ
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  simp only [rescaleV, unrescaleV, mul_div_cancel₀ _ (sqrt_one_add_pos hδ₁).ne',
    mul_div_cancel_left₀ _ h2]

theorem unrescaleU_rescaleU {δ : ℝ} (hδ₁ : -1 < δ) (U : ℝ → ℝ) :
    unrescaleU δ (rescaleU δ U) = U := by
  funext ξ
  have h1 : (1 + δ) ≠ 0 := by linarith
  simp only [rescaleU, unrescaleU, mul_div_cancel_left₀ _ (sqrt_one_add_pos hδ₁).ne',
    mul_div_cancel₀ _ h1]

theorem unrescaleV_rescaleV {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (V : ℝ → ℝ) :
    unrescaleV δ (rescaleV δ V) = V := by
  funext ξ
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  simp only [rescaleV, unrescaleV, mul_div_cancel_left₀ _ (sqrt_one_add_pos hδ₁).ne',
    mul_div_cancel₀ _ h2]

/-- Derivative of `ξ ↦ f(ξ/s)/m` (no differentiability is needed). -/
theorem deriv_comp_div_div (f : ℝ → ℝ) (s m : ℝ) :
    deriv (fun ξ => f (ξ / s) / m) = fun ξ => deriv f (ξ / s) / (m * s) := by
  funext ξ
  have h : (fun ξ => f (ξ / s)) = fun ξ => f (s⁻¹ * ξ) := by
    funext ξ
    rw [div_eq_inv_mul]
  rw [deriv_div_const, h, deriv_comp_mul_left, smul_eq_mul, div_eq_inv_mul ξ s, div_eq_mul_inv,
    div_eq_mul_inv, mul_inv]
  ring

theorem deriv_rescaleU (δ : ℝ) (U : ℝ → ℝ) (ξ : ℝ) :
    deriv (rescaleU δ U) ξ =
      deriv U (ξ / Real.sqrt (1 + δ)) / ((1 + δ) * Real.sqrt (1 + δ)) :=
  congrFun (deriv_comp_div_div U _ _) ξ

theorem deriv_rescaleV (δ : ℝ) (V : ℝ → ℝ) (ξ : ℝ) :
    deriv (rescaleV δ V) ξ =
      deriv V (ξ / Real.sqrt (1 + δ)) / ((1 - 2 * δ) * Real.sqrt (1 + δ)) :=
  congrFun (deriv_comp_div_div V _ _) ξ

theorem deriv_deriv_rescaleU {δ : ℝ} (hδ₁ : -1 < δ) (U : ℝ → ℝ) (ξ : ℝ) :
    deriv (deriv (rescaleU δ U)) ξ =
      deriv (deriv U) (ξ / Real.sqrt (1 + δ)) / ((1 + δ) * (1 + δ)) := by
  have h : deriv (rescaleU δ U) =
      fun ξ => deriv U (ξ / Real.sqrt (1 + δ)) / ((1 + δ) * Real.sqrt (1 + δ)) :=
    deriv_comp_div_div U _ _
  rw [h, deriv_comp_div_div, mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem deriv_deriv_rescaleV {δ : ℝ} (hδ₁ : -1 < δ) (V : ℝ → ℝ) (ξ : ℝ) :
    deriv (deriv (rescaleV δ V)) ξ =
      deriv (deriv V) (ξ / Real.sqrt (1 + δ)) / ((1 - 2 * δ) * (1 + δ)) := by
  have h : deriv (rescaleV δ V) =
      fun ξ => deriv V (ξ / Real.sqrt (1 + δ)) / ((1 - 2 * δ) * Real.sqrt (1 + δ)) :=
    deriv_comp_div_div V _ _
  rw [h, deriv_comp_div_div, mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem div_nonneg_iff_of_pos {x m : ℝ} (hm : 0 < m) : 0 ≤ x / m ↔ 0 ≤ x := by
  rw [le_div_iff₀ hm, zero_mul]

theorem div_pos_iff_of_pos {x m : ℝ} (hm : 0 < m) : 0 < x / m ↔ 0 < x := by
  rw [lt_div_iff₀ hm, zero_mul]

theorem div_neg_iff_of_pos {x m : ℝ} (hm : 0 < m) : x / m < 0 ↔ x < 0 := by
  rw [div_lt_iff₀ hm, zero_mul]

/-- A statement for all points holds for `ξ ↦ g(ξ/s)` iff it holds for `g`. -/
theorem forall_comp_div_iff {p : ℝ → Prop} {s : ℝ} (hs : s ≠ 0) :
    (∀ ξ, p (ξ / s)) ↔ ∀ x, p x :=
  ⟨fun h x => by simpa [mul_div_cancel_left₀ _ hs] using h (s * x), fun h ξ => h _⟩

theorem rescaleU_nonneg_iff {δ : ℝ} (hδ₁ : -1 < δ) {U : ℝ → ℝ} :
    (∀ ξ, 0 ≤ rescaleU δ U ξ) ↔ ∀ x, 0 ≤ U x := by
  have h1 : 0 < 1 + δ := by linarith
  simp only [rescaleU, div_nonneg_iff_of_pos h1]
  exact forall_comp_div_iff (p := fun x => 0 ≤ U x) (sqrt_one_add_pos hδ₁).ne'

theorem rescaleV_nonneg_iff {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) {V : ℝ → ℝ} :
    (∀ ξ, 0 ≤ rescaleV δ V ξ) ↔ ∀ x, 0 ≤ V x := by
  have h2 : 0 < 1 - 2 * δ := by linarith
  simp only [rescaleV, div_nonneg_iff_of_pos h2]
  exact forall_comp_div_iff (p := fun x => 0 ≤ V x) (sqrt_one_add_pos hδ₁).ne'

theorem deriv_rescaleU_neg_iff {δ : ℝ} (hδ₁ : -1 < δ) {U : ℝ → ℝ} :
    (∀ ξ, deriv (rescaleU δ U) ξ < 0) ↔ ∀ x, deriv U x < 0 := by
  have h1 : 0 < (1 + δ) * Real.sqrt (1 + δ) := mul_pos (by linarith) (sqrt_one_add_pos hδ₁)
  simp only [deriv_rescaleU, div_neg_iff_of_pos h1]
  exact forall_comp_div_iff (p := fun x => deriv U x < 0) (sqrt_one_add_pos hδ₁).ne'

theorem deriv_rescaleV_pos_iff {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) {V : ℝ → ℝ} :
    (∀ ξ, 0 < deriv (rescaleV δ V) ξ) ↔ ∀ x, 0 < deriv V x := by
  have h2 : 0 < (1 - 2 * δ) * Real.sqrt (1 + δ) := mul_pos (by linarith) (sqrt_one_add_pos hδ₁)
  simp only [deriv_rescaleV, div_pos_iff_of_pos h2]
  exact forall_comp_div_iff (p := fun x => 0 < deriv V x) (sqrt_one_add_pos hδ₁).ne'

/-- `ξ ↦ f(ξ/s)/m` is `C²` iff `f` is. -/
theorem contDiff_comp_div_div_iff {f : ℝ → ℝ} {s m : ℝ} (hs : s ≠ 0) (hm : m ≠ 0) :
    ContDiff ℝ 2 (fun ξ => f (ξ / s) / m) ↔ ContDiff ℝ 2 f := by
  refine ⟨fun h => ?_, fun h => (h.comp (contDiff_id.div_const s)).div_const m⟩
  have hf : f = fun x => m * (fun ξ => f (ξ / s) / m) (s * x) := by
    funext x
    simp only [mul_div_cancel_left₀ _ hs, mul_div_cancel₀ _ hm]
  rw [hf]
  exact contDiff_const.mul (h.comp (contDiff_const.mul contDiff_id))

/-- Limits of `ξ ↦ f(ξ/s)/m` along a filter which is invariant under the scaling. -/
theorem tendsto_comp_div_div_iff {f : ℝ → ℝ} {s m L : ℝ} {l : Filter ℝ} (hs : s ≠ 0)
    (hm : m ≠ 0) (h₁ : Tendsto (fun ξ : ℝ => ξ / s) l l) (h₂ : Tendsto (fun x : ℝ => s * x) l l) :
    Tendsto (fun ξ => f (ξ / s) / m) l (𝓝 (L / m)) ↔ Tendsto f l (𝓝 L) := by
  refine ⟨fun h => ?_, fun h => (h.comp h₁).div_const m⟩
  have hf : f = fun x => m * (fun ξ => f (ξ / s) / m) (s * x) := by
    funext x
    simp only [mul_div_cancel_left₀ _ hs, mul_div_cancel₀ _ hm]
  rw [hf]
  have := (h.comp h₂).const_mul m
  rwa [mul_div_cancel₀ _ hm] at this

theorem tendsto_comp_div_div_atBot_iff {f : ℝ → ℝ} {s m L : ℝ} (hs : 0 < s) (hm : m ≠ 0) :
    Tendsto (fun ξ => f (ξ / s) / m) atBot (𝓝 (L / m)) ↔ Tendsto f atBot (𝓝 L) :=
  tendsto_comp_div_div_iff hs.ne' hm (tendsto_id.atBot_div_const hs)
    (tendsto_id.const_mul_atBot hs)

theorem tendsto_comp_div_div_atTop_iff {f : ℝ → ℝ} {s m L : ℝ} (hs : 0 < s) (hm : m ≠ 0) :
    Tendsto (fun ξ => f (ξ / s) / m) atTop (𝓝 (L / m)) ↔ Tendsto f atTop (𝓝 L) :=
  tendsto_comp_div_div_iff hs.ne' hm (tendsto_id.atTop_div_const hs)
    (tendsto_id.const_mul_atTop hs)

private theorem rescale_alg_U (s σ τ a c u v u1 u2 : ℝ) (hs : s ≠ 0) (hσ : s ^ 2 = σ)
    (hτ : τ ≠ 0) :
    u2 / (σ * σ) + c / s * (u1 / (σ * s)) + u / σ * (1 - u / σ - τ * a / σ * (v / τ)) =
      (u2 + c * u1 + u * (σ - u - a * v)) / (σ * σ) := by
  subst hσ
  field_simp

private theorem rescale_alg_V (s σ τ d r b c u v v1 v2 : ℝ) (hs : s ≠ 0) (hσ : s ^ 2 = σ)
    (hτ : τ ≠ 0) :
    d * (v2 / (τ * σ)) + c / s * (v1 / (τ * s)) +
        τ * r / σ * (v / τ) * (1 - v / τ - σ * b / τ * (u / σ)) =
      (d * v2 + c * v1 + r * v * (τ - v - b * u)) / (τ * σ) := by
  subst hσ
  field_simp

/-- The first wave equation in the rescaled variables. -/
theorem rescale_eq_U {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (a c : ℝ) (U V : ℝ → ℝ)
    (ξ : ℝ) :
    deriv (deriv (rescaleU δ U)) ξ + c / Real.sqrt (1 + δ) * deriv (rescaleU δ U) ξ +
        rescaleU δ U ξ * (1 - rescaleU δ U ξ - deltaA a δ * rescaleV δ V ξ) =
      (fun x => deriv (deriv U) x + c * deriv U x + U x * (1 + δ - U x - a * V x))
        (ξ / Real.sqrt (1 + δ)) / ((1 + δ) * (1 + δ)) := by
  have hs := (sqrt_one_add_pos hδ₁).ne'
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  have hss : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  rw [deriv_deriv_rescaleU hδ₁, deriv_rescaleU]
  exact rescale_alg_U _ _ _ _ _ _ _ _ _ hs hss h2

/-- The second wave equation in the rescaled variables. -/
theorem rescale_eq_V {δ : ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) (d r b c : ℝ) (U V : ℝ → ℝ)
    (ξ : ℝ) :
    d * deriv (deriv (rescaleV δ V)) ξ + c / Real.sqrt (1 + δ) * deriv (rescaleV δ V) ξ +
        deltaR r δ * rescaleV δ V ξ * (1 - rescaleV δ V ξ - deltaB b δ * rescaleU δ U ξ) =
      (fun x => d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - 2 * δ - V x - b * U x))
        (ξ / Real.sqrt (1 + δ)) / ((1 - 2 * δ) * (1 + δ)) := by
  have hs := (sqrt_one_add_pos hδ₁).ne'
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  have hss : Real.sqrt (1 + δ) ^ 2 = 1 + δ := Real.sq_sqrt (by linarith)
  rw [deriv_deriv_rescaleV hδ₁, deriv_rescaleV]
  exact rescale_alg_V _ _ _ _ _ _ _ _ _ _ _ hs hss h2

/-- **Rescaling of the `F_δ` system** (§4.1.4), for waves: `(U, V)` is a wave of the `F_δ`
system at speed `c` iff `ξ ↦ (U(ξ/√(1 + δ))/(1 + δ), V(ξ/√(1 + δ))/(1 − 2δ))` is a wave of the
Lotka–Volterra system with parameters `(r_δ, a_δ, b_δ)` at speed `c/√(1 + δ)`. -/
theorem isLVWave_rescale_iff {d r a b δ c : ℝ} {U V : ℝ → ℝ} (hδ₁ : -1 < δ) (hδ₂ : δ < 1 / 2) :
    IsLVDeltaWave d r a b δ c U V ↔
      IsLVTravelingWave d (deltaR r δ) (deltaA a δ) (deltaB b δ) (c / Real.sqrt (1 + δ))
        (rescaleU δ U) (rescaleV δ V) := by
  have hs := sqrt_one_add_pos hδ₁
  have h1 : (1 + δ) ≠ 0 := by linarith
  have h2 : (1 - 2 * δ) ≠ 0 := by linarith
  have e1 : (∀ ξ, deriv (deriv (rescaleU δ U)) ξ + c / Real.sqrt (1 + δ) * deriv (rescaleU δ U) ξ +
        rescaleU δ U ξ * (1 - rescaleU δ U ξ - deltaA a δ * rescaleV δ V ξ) = 0) ↔
      ∀ x, deriv (deriv U) x + c * deriv U x + U x * (1 + δ - U x - a * V x) = 0 := by
    simp only [rescale_eq_U hδ₁ hδ₂, div_eq_zero_iff, mul_self_eq_zero, h1, or_false]
    exact forall_comp_div_iff
      (p := fun x => deriv (deriv U) x + c * deriv U x + U x * (1 + δ - U x - a * V x) = 0) hs.ne'
  have e2 : (∀ ξ, d * deriv (deriv (rescaleV δ V)) ξ +
        c / Real.sqrt (1 + δ) * deriv (rescaleV δ V) ξ +
        deltaR r δ * rescaleV δ V ξ * (1 - rescaleV δ V ξ - deltaB b δ * rescaleU δ U ξ) = 0) ↔
      ∀ x, d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - 2 * δ - V x - b * U x) = 0 := by
    simp only [rescale_eq_V hδ₁ hδ₂, div_eq_zero_iff, mul_eq_zero, h1, h2, or_false]
    exact forall_comp_div_iff (p := fun x =>
      d * deriv (deriv V) x + c * deriv V x + r * V x * (1 - 2 * δ - V x - b * U x) = 0) hs.ne'
  have l1 : Tendsto (rescaleU δ U) atBot (𝓝 (lvUStar (deltaA a δ) (deltaB b δ))) ↔
      Tendsto U atBot (𝓝 ((1 + δ) * lvUStar (deltaA a δ) (deltaB b δ))) := by
    have h := tendsto_comp_div_div_atBot_iff (f := U)
      (L := (1 + δ) * lvUStar (deltaA a δ) (deltaB b δ)) hs h1
    rw [mul_div_cancel_left₀ _ h1] at h
    exact h
  have l2 : Tendsto (rescaleV δ V) atBot (𝓝 (lvVStar (deltaA a δ) (deltaB b δ))) ↔
      Tendsto V atBot (𝓝 ((1 - 2 * δ) * lvVStar (deltaA a δ) (deltaB b δ))) := by
    have h := tendsto_comp_div_div_atBot_iff (f := V)
      (L := (1 - 2 * δ) * lvVStar (deltaA a δ) (deltaB b δ)) hs h2
    rw [mul_div_cancel_left₀ _ h2] at h
    exact h
  have l3 : Tendsto (rescaleU δ U) atTop (𝓝 0) ↔ Tendsto U atTop (𝓝 0) := by
    have h := tendsto_comp_div_div_atTop_iff (f := U) (L := 0) hs h1
    rw [zero_div] at h
    exact h
  have l4 : Tendsto (rescaleV δ V) atTop (𝓝 1) ↔ Tendsto V atTop (𝓝 (1 - 2 * δ)) := by
    have h := tendsto_comp_div_div_atTop_iff (f := V) (L := 1 - 2 * δ) hs h2
    rw [div_self h2] at h
    exact h
  have c1 : ContDiff ℝ 2 (rescaleU δ U) ↔ ContDiff ℝ 2 U := contDiff_comp_div_div_iff hs.ne' h1
  have c2 : ContDiff ℝ 2 (rescaleV δ V) ↔ ContDiff ℝ 2 V := contDiff_comp_div_div_iff hs.ne' h2
  rw [IsLVDeltaWave, IsLVTravelingWave, e1, e2, l1, l2, l3, l4, c1, c2]

/-- For `δ = 0` the `F_δ` waves are the Lotka–Volterra waves. -/
theorem isLVDeltaWave_zero {d r a b c : ℝ} {U V : ℝ → ℝ} :
    IsLVDeltaWave d r a b 0 c U V ↔ IsLVTravelingWave d r a b c U V := by
  simp [IsLVDeltaWave, IsLVTravelingWave]

/-- If `b_δ ≥ 1`, the `F_δ` waves connect `(1 + δ, 0)` to `(0, 1 − 2δ)`. -/
theorem IsLVDeltaWave.tendsto_atBot {d r a b δ c : ℝ} {U V : ℝ → ℝ}
    (h : IsLVDeltaWave d r a b δ c U V) (hb : 1 ≤ deltaB b δ) :
    Tendsto U atBot (𝓝 (1 + δ)) ∧ Tendsto V atBot (𝓝 0) := by
  have h5 := h.2.2.2.2.1
  have h6 := h.2.2.2.2.2.1
  simp only [lvUStar, lvVStar, hb, ↓reduceIte, mul_one, mul_zero] at h5 h6
  exact ⟨h5, h6⟩

end GirardinLam.Internal

end
