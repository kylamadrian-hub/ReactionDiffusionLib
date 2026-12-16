/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Oblique
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul

/-!
# The flattened boundary coefficients on the boundary slice

Flattening layer of the bounded-domain assembly. In dimension `d = n + 1` with flat coordinate
`0`, the boundary slice `{y_0 = 0}` of `Fin (n + 1) → ℝ` is identified with
`EuclideanSpace ℝ (Fin n)` by `slice y′ = (0, y′)` (`Fin.cons 0 y′`; it is `1`-Lipschitz from
the Euclidean norm to the sup norm, and `splitMap 0 (t, slice y′) = (t, 0, y′)`).

For a boundary vector `β` and a chart `Ψ` with coefficient matrix `R`, the slice coefficients are
`f_i(t, y′) = Σ_k β^k(t, Ψ(0, y′)) R(0, y′) k i` (`sliceCoeff`), and for a scalar coefficient
`γ` the slice values are `γ(t, Ψ(0, y′))` (`sliceVal`). If `β` is bounded by `K`, Lipschitz in
`x ∈ Ω̄` (Euclidean distance) and `θ`-Hölder in `t` (the hypotheses of the target theorem), `Ψ` is
`M`-Lipschitz and `R` is bounded and Lipschitz on the slice, then `f_i` is bounded, Lipschitz in
`y′` and `θ`-Hölder in `t` with explicit constants (`sliceCoeff_bounds`). For
`R = invCoeff DΨ = DΦ ∘ Ψ` and a flattening chart pair these hypotheses hold
(`sliceCoeff_invCoeff_bounds`). The same for `γ` (`sliceVal_bounds`). These are the inputs of
`isBoundaryCoeff_ballBlend`.

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening) and Section 6.7 (oblique derivative
  problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open Set Metric ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped NNReal

variable {n : ℕ}

/-! ### The boundary slice -/

/-- The boundary slice point `(0, y′)`. -/
def slice (y' : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  Fin.cons 0 (WithLp.ofLp y')

@[simp] theorem slice_zero (y' : EuclideanSpace ℝ (Fin n)) : slice y' ⟨0, n.succ_pos⟩ = 0 :=
  rfl

@[simp] theorem slice_succ (y' : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    slice y' j.succ = y' j :=
  rfl

theorem splitMap_slice (t : ℝ) (y' : EuclideanSpace ℝ (Fin n)) :
    splitMap 0 (t, slice y') = (t, 0, WithLp.ofLp y') := by
  rw [splitMap_apply]
  simp only [Fin.succAbove_zero]
  rfl

theorem norm_slice_sub_le (a b : EuclideanSpace ℝ (Fin n)) : ‖slice a - slice b‖ ≤ ‖a - b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [slice]
  · change ‖a j - b j‖ ≤ _
    rw [← PiLp.sub_apply]
    exact PiLp.norm_apply_le (a - b) j

theorem lipschitzWith_slice : LipschitzWith 1 (slice (n := n)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact norm_slice_sub_le a b

/-- The norm constant `√d` of `ℝ^d → EuclideanSpace` (sup norm to Euclidean norm). -/
noncomputable def eucC (d : ℕ) : ℝ≥0 :=
  (Fintype.card (Fin d) : ℝ≥0) ^ (1 / (2 : ENNReal)).toReal

theorem dist_toLp_le {d : ℕ} (u v : Fin d → ℝ) :
    dist (WithLp.toLp 2 u) (WithLp.toLp 2 v) ≤ eucC d * dist u v :=
  (PiLp.lipschitzWith_toLp 2 fun _ : Fin d => ℝ).dist_le_mul u v

/-- A map with derivative bounded by `M` is `M`-Lipschitz. -/
theorem norm_sub_le_of_fderiv_le {d : ℕ} {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M) (a b : Fin d → ℝ) : ‖Ψ a - Ψ b‖ ≤ M * ‖a - b‖ :=
  convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hΨ y).hasFDerivWithinAt) (fun y _ => hM y) (mem_univ b) (mem_univ a)

theorem sum_abs_le_card_mul {m : ℕ} {g : Fin m → ℝ} {c : ℝ} (h : ∀ k, |g k| ≤ c) :
    |∑ k, g k| ≤ m * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => h k).trans ?_
  simp

/-! ### The slice coefficients -/

/-- `f_i(t, y′) = Σ_k β^k(t, Ψ(0, y′)) R(0, y′) k i`. -/
noncomputable def sliceCoeff (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (R : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k, β k (q.1, Ψ (slice q.2)) * R (slice q.2) k i

/-- `γ(t, Ψ(0, y′))`. -/
def sliceVal (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  γ (q.1, Ψ (slice q.2))

variable {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {S : Set (EuclideanSpace ℝ (Fin n))} {MΨ Lc : ℝ} {θ K H : ℝ}

/-- A coefficient Lipschitz in `x ∈ Ω̄` (Euclidean distance) is Lipschitz in `y′` on the slice
after composing with an `MΨ`-Lipschitz chart. -/
theorem abs_sub_slice_le (hM0 : 0 ≤ MΨ) (hΨL : ∀ a b, ‖Ψ a - Ψ b‖ ≤ MΨ * ‖a - b‖)
    (hΩS : ∀ y' ∈ S, WithLp.toLp 2 (Ψ (slice y')) ∈ closure Ω) {g : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hL0 : 0 ≤ Lc) (hgL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |g (t, WithLp.ofLp x) - g (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (t : ℝ) {a b : EuclideanSpace ℝ (Fin n)} (ha : a ∈ S) (hb : b ∈ S) :
    |g (t, Ψ (slice a)) - g (t, Ψ (slice b))| ≤ Lc * eucC (n + 1) * MΨ * ‖a - b‖ := by
  have h := hgL t _ (hΩS a ha) _ (hΩS b hb)
  refine h.trans ?_
  have h1 := dist_toLp_le (Ψ (slice a)) (Ψ (slice b))
  rw [dist_eq_norm] at h1
  have h2 := (hΨL (slice a) (slice b)).trans
    (mul_le_mul_of_nonneg_left (norm_slice_sub_le a b) hM0)
  calc Lc * dist (WithLp.toLp 2 (Ψ (slice a))) (WithLp.toLp 2 (Ψ (slice b)))
      ≤ Lc * (eucC (n + 1) * (MΨ * ‖a - b‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hL0
    _ = Lc * eucC (n + 1) * MΨ * ‖a - b‖ := by ring

/-- **Bounds of the slice coefficients.** `β` bounded by `K`, `Lc`-Lipschitz in `x ∈ Ω̄`
(Euclidean distance) and `H`-`θ`-Hölder in `t`; `Ψ` `MΨ`-Lipschitz with `Ψ(0, y′) ∈ Ω̄` for
`y′ ∈ S`; `R` bounded by `LR` and `KR`-Lipschitz on the slice over `S`. Then on `S`:
`|f_i| ≤ (n+1) K LR`, `f_i` is `(n+1)(Lβ √(n+1) MΨ LR + K KR)`-Lipschitz in `y′` and
`(n+1) H LR`-`θ`-Hölder in `t`. -/
theorem sliceCoeff_bounds {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {R : (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {LR KR : ℝ}
    (hM0 : 0 ≤ MΨ) (hΨL : ∀ a b, ‖Ψ a - Ψ b‖ ≤ MΨ * ‖a - b‖)
    (hΩS : ∀ y' ∈ S, WithLp.toLp 2 (Ψ (slice y')) ∈ closure Ω)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K) (hL0 : 0 ≤ Lc)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hRK : ∀ y' ∈ S, ∀ k i, |R (slice y') k i| ≤ LR)
    (hRL : ∀ y' ∈ S, ∀ z' ∈ S, ∀ k i, |R (slice y') k i - R (slice z') k i| ≤ KR * ‖y' - z'‖)
    (i : Fin (n + 1)) :
    (∀ t, ∀ y' ∈ S, |sliceCoeff β Ψ R i (t, y')| ≤ (n + 1) * (K * LR)) ∧
      (∀ t, ∀ y' ∈ S, ∀ z' ∈ S, |sliceCoeff β Ψ R i (t, y') - sliceCoeff β Ψ R i (t, z')| ≤
        (n + 1) * (Lc * eucC (n + 1) * MΨ * LR + K * KR) * ‖y' - z'‖) ∧
      ∀ t s, ∀ y' ∈ S, |sliceCoeff β Ψ R i (t, y') - sliceCoeff β Ψ R i (s, y')| ≤
        (n + 1) * (H * LR) * |t - s| ^ θ := by
  have hβK' : ∀ k t, ∀ y' ∈ S, |β k (t, Ψ (slice y'))| ≤ K := fun k t y' hy => by
    simpa using hβK k t _ (hΩS y' hy)
  refine ⟨fun t y' hy => ?_, fun t y' hy z' hz => ?_, fun t s y' hy => ?_⟩
  · unfold sliceCoeff
    have := sum_abs_le_card_mul (m := n + 1) (c := K * LR)
      (g := fun k => β k (t, Ψ (slice y')) * R (slice y') k i) fun k => by
        rw [abs_mul]
        exact mul_le_mul (hβK' k t y' hy) (hRK y' hy k i) (abs_nonneg _)
          ((abs_nonneg _).trans (hβK' k t y' hy))
    simpa using this
  · unfold sliceCoeff
    rw [← Finset.sum_sub_distrib]
    have hLR : 0 ≤ LR := (abs_nonneg _).trans (hRK y' hy 0 i)
    have hK : 0 ≤ K := (abs_nonneg _).trans (hβK' 0 t y' hy)
    have := sum_abs_le_card_mul (m := n + 1)
      (c := (Lc * eucC (n + 1) * MΨ * LR + K * KR) * ‖y' - z'‖)
      (g := fun k => β k (t, Ψ (slice y')) * R (slice y') k i -
        β k (t, Ψ (slice z')) * R (slice z') k i) fun k => by
        have e : β k (t, Ψ (slice y')) * R (slice y') k i -
            β k (t, Ψ (slice z')) * R (slice z') k i =
            (β k (t, Ψ (slice y')) - β k (t, Ψ (slice z'))) * R (slice y') k i +
              β k (t, Ψ (slice z')) * (R (slice y') k i - R (slice z') k i) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := abs_sub_slice_le hM0 hΨL hΩS hL0 (hβL k) t hy hz
        have h2 := hRL y' hy z' hz k i
        calc |β k (t, Ψ (slice y')) - β k (t, Ψ (slice z'))| * |R (slice y') k i| +
              |β k (t, Ψ (slice z'))| * |R (slice y') k i - R (slice z') k i|
            ≤ Lc * eucC (n + 1) * MΨ * ‖y' - z'‖ * LR + K * (KR * ‖y' - z'‖) :=
              add_le_add (mul_le_mul h1 (hRK y' hy k i) (abs_nonneg _)
                  ((abs_nonneg _).trans h1))
                (mul_le_mul (hβK' k t z' hz) h2 (abs_nonneg _) hK)
          _ = (Lc * eucC (n + 1) * MΨ * LR + K * KR) * ‖y' - z'‖ := by ring
    simpa [mul_assoc] using this
  · unfold sliceCoeff
    rw [← Finset.sum_sub_distrib]
    have := sum_abs_le_card_mul (m := n + 1) (c := H * LR * |t - s| ^ θ)
      (g := fun k => β k (t, Ψ (slice y')) * R (slice y') k i -
        β k (s, Ψ (slice y')) * R (slice y') k i) fun k => by
        rw [← sub_mul, abs_mul]
        have h1 : |β k (t, Ψ (slice y')) - β k (s, Ψ (slice y'))| ≤ H * |t - s| ^ θ := by
          simpa using hβH k t s _ (hΩS y' hy)
        calc |β k (t, Ψ (slice y')) - β k (s, Ψ (slice y'))| * |R (slice y') k i|
            ≤ H * |t - s| ^ θ * LR :=
              mul_le_mul h1 (hRK y' hy k i) (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = H * LR * |t - s| ^ θ := by ring
    simpa [mul_assoc] using this

/-- **Bounds of the slice values of `γ`.** -/
theorem sliceVal_bounds {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hM0 : 0 ≤ MΨ)
    (hΨL : ∀ a b, ‖Ψ a - Ψ b‖ ≤ MΨ * ‖a - b‖)
    (hΩS : ∀ y' ∈ S, WithLp.toLp 2 (Ψ (slice y')) ∈ closure Ω)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K) (hL0 : 0 ≤ Lc)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) :
    (∀ t, ∀ y' ∈ S, |sliceVal γ Ψ (t, y')| ≤ K) ∧
      (∀ t, ∀ y' ∈ S, ∀ z' ∈ S, |sliceVal γ Ψ (t, y') - sliceVal γ Ψ (t, z')| ≤
        Lc * eucC (n + 1) * MΨ * ‖y' - z'‖) ∧
      ∀ t s, ∀ y' ∈ S, |sliceVal γ Ψ (t, y') - sliceVal γ Ψ (s, y')| ≤ H * |t - s| ^ θ :=
  ⟨fun t y' hy => by simpa [sliceVal] using hγK t _ (hΩS y' hy),
    fun t _ hy _ hz => abs_sub_slice_le hM0 hΨL hΩS hL0 hγL t hy hz,
    fun t s y' hy => by simpa [sliceVal] using hγH t s _ (hΩS y' hy)⟩

/-! ### The chart-pair case `R = invCoeff DΨ = DΦ ∘ Ψ` -/

/-- Over the flat slice of the chart ball, `Ψ(0, y′) ∈ Ω̄`. -/
theorem mem_closure_of_slice (hΩo : IsOpen Ω) (hΨc : Continuous Ψ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    {y' : EuclideanSpace ℝ (Fin n)} (hy : slice y' ∈ ball y₀ r) :
    WithLp.toLp 2 (Ψ (slice y')) ∈ closure Ω :=
  frontier_subset_closure (mem_frontier_of_flat n.succ_pos hΩo hΨc hflat hy (slice_zero y'))

/-- **Bounds of the slice coefficients for a flattening chart pair.** With `R = invCoeff DΨ`
(`= DΦ ∘ Ψ` on the chart ball) and `S` mapped into the chart ball by `slice`, the slice
coefficients are bounded by `(n+1) K LΨ`, `(n+1)(Lβ √(n+1) MΨ LΨ + K KΦ MΨ)`-Lipschitz in
`y′` and `(n+1) H LΨ`-`θ`-Hölder in `t` on `S`. -/
theorem sliceCoeff_invCoeff_bounds (hΩo : IsOpen Ω)
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {LΨ KΦ : ℝ≥0}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hS : ∀ y' ∈ S, slice y' ∈ ball y₀ r)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K) (hL0 : 0 ≤ Lc)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (i : Fin (n + 1)) :
    (∀ t, ∀ y' ∈ S, |sliceCoeff β Ψ (invCoeff DΨ) i (t, y')| ≤ (n + 1) * (K * LΨ)) ∧
      (∀ t, ∀ y' ∈ S, ∀ z' ∈ S,
        |sliceCoeff β Ψ (invCoeff DΨ) i (t, y') - sliceCoeff β Ψ (invCoeff DΨ) i (t, z')| ≤
          (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ)) * ‖y' - z'‖) ∧
      ∀ t s, ∀ y' ∈ S,
        |sliceCoeff β Ψ (invCoeff DΨ) i (t, y') - sliceCoeff β Ψ (invCoeff DΨ) i (s, y')| ≤
          (n + 1) * (H * LΨ) * |t - s| ^ θ := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hΨL := norm_sub_le_of_fderiv_le hΨ hM
  have hA : ∀ y v, ‖v‖ ≤ LΨ * ‖DΨ y v‖ := fun y v =>
    norm_le_mul_norm_fderiv_of_antilipschitz (hΨ y) hanti v
  have hR : ∀ y' ∈ S, invCoeff DΨ (slice y') =
      Matrix.of fun m i => dPhi DΦ m i (Ψ (slice y')) := fun y' hy =>
    invCoeff_eq_of_comp (comp_eq_id_of_eventually hΨ hΦ
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hS y' hy)) hΦΨ))
  refine sliceCoeff_bounds hM0 hΨL (fun y' hy => mem_closure_of_slice hΩo hΨc hflat (hS y' hy))
    hβK hL0 hβL hβH (fun y' _ k i => abs_invCoeff_le (hA _) k i)
    (fun y' hy z' hz k i => ?_) i
  rw [hR y' hy, hR z' hz]
  simp only [Matrix.of_apply, dPhi]
  have e : DΦ (Ψ (slice y')) (Pi.single k 1) i - DΦ (Ψ (slice z')) (Pi.single k 1) i =
      (DΦ (Ψ (slice y')) - DΦ (Ψ (slice z'))) (Pi.single k 1) i := by simp
  rw [e, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ?_
  refine ((DΦ _ - DΦ _).le_opNorm _).trans ?_
  have h1 : ‖DΦ (Ψ (slice y')) - DΦ (Ψ (slice z'))‖ ≤ KΦ * ‖Ψ (slice y') - Ψ (slice z')‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hDΦ.dist_le_mul _ _
  have h2 := (hΨL (slice y') (slice z')).trans
    (mul_le_mul_of_nonneg_left (norm_slice_sub_le y' z') hM0)
  calc ‖DΦ (Ψ (slice y')) - DΦ (Ψ (slice z'))‖ * ‖(Pi.single k 1 : Fin (n + 1) → ℝ)‖
      ≤ (KΦ * (MΨ * ‖y' - z'‖)) * 1 :=
        mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left h2 KΦ.2)) (norm_single_le k)
          (norm_nonneg _) (by positivity)
    _ = KΦ * MΨ * ‖y' - z'‖ := by ring

/-- Non-vacuity: for the identity chart of the half-space, `β = (1, 0, …, 0)` constant and
`S = univ`, the slice coefficient `f_0` is bounded by `1`, Lipschitz with constant `0` and
Hölder with constant `0`. -/
example (n : ℕ) :
    (∀ t, ∀ y' ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |sliceCoeff (fun k _ => if k = 0 then 1 else 0) id (fun _ => 1) 0 (t, y')| ≤
        (n + 1) * (1 * 1)) ∧
    ∀ t s, ∀ y' ∈ (univ : Set (EuclideanSpace ℝ (Fin n))),
      |sliceCoeff (fun k _ => if k = 0 then 1 else 0) id (fun _ => 1) 0 (t, y') -
        sliceCoeff (fun k _ => if k = 0 then 1 else 0) id (fun _ => 1) 0 (s, y')| ≤
        (n + 1) * (0 * 1) * |t - s| ^ (1 : ℝ) := by
  obtain ⟨h1, -, h3⟩ := sliceCoeff_bounds (n := n) (Ω := univ) (S := univ) (MΨ := 1) (Lc := 0)
    (θ := 1) (K := 1) (H := 0) (KR := 0) (LR := 1) (Ψ := id)
    (β := fun k _ => if k = 0 then 1 else 0) (R := fun _ => 1) zero_le_one
    (fun a b => by simp) (fun _ _ => by simp) (fun k _ _ _ => by split_ifs <;> simp) le_rfl
    (fun _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ => by simp)
    (fun _ _ k i => by rw [Matrix.one_apply]; split_ifs <;> simp)
    (fun _ _ _ _ _ _ => by simp) 0
  exact ⟨h1, h3⟩

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
