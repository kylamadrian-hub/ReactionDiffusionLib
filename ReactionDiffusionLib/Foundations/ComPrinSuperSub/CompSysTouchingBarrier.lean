/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.CompSysGenSuperSubDefs
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.TouchingAtMax

/-!
# Touching with diffusion, and the barrier

The diffusion versions of the touching lemma and the barrier of
`ReactionDiffusionLib.Foundations.ComPrinSuperSub.TouchingAtMax` and
`ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinGenSuperSub`.

* `touching_maxD`: the touching inequality of `touching_max` for the operator
  `w_t − a w_xx − b w_x` with diffusion `a ≥ 0`, where the subsolution and the supersolution
  may have different reactions (needed for systems, where the other component is frozen).
* `compBarrier`: the barrier `Φ(t, x) = e^{κ(t−T₀)} ε (1 + x²)`, with `Φₜ − aΦₓₓ − bΦₓ > 0`
  for `κ ≥ 2a + B + 1`, `|b| ≤ B`.
-/

public section

namespace ReactionDiffusionLib.Comparison
open Set Filter Topology

/-- Touching at a maximum, with diffusion `a ≥ 0` and possibly different reactions `f` (for the
subsolution `u`) and `fv` (for the supersolution `v`): if `e^{-k t}(u - v) - Φ` attains at
`p ∈ D` its maximum over the points of `D ∩ O` with `t ≤ p.1`, then
`Φₜ − a Φₓₓ − b Φₓ ≤ e^{-k t}(f(u) − fv(v) − k (u − v))` at `p`. -/
theorem touching_maxD {a : ℝ} {b : ℝ × ℝ → ℝ} {f fv : ℝ × ℝ → ℝ → ℝ}
    {u v Φ Φt Φx Φxx : ℝ × ℝ → ℝ} {D O : Set (ℝ × ℝ)} {p : ℝ × ℝ} (k : ℝ) (ha : 0 ≤ a)
    (hu : IsGenSubD a b f u D) (hv : IsGenSuperD a b fv v D) (hp : p ∈ D)
    (hO : IsOpen O) (hpO : p ∈ O) (hΦ : HasC21 Φ Φt Φx Φxx O)
    (hmax : ∀ q ∈ D ∩ O, q.1 ≤ p.1 →
      Real.exp (-k * q.1) * (u q - v q) - Φ q ≤ Real.exp (-k * p.1) * (u p - v p) - Φ p) :
    Φt p - a * Φxx p - b p * Φx p ≤
      Real.exp (-k * p.1) * (f p (u p) - fv p (v p) - k * (u p - v p)) := by
  obtain ⟨O₁, hO₁, hpO₁, hO₁D, U, Ut, Ux, Uxx, hU, hUu, hUp, hUop⟩ := hu.2 p hp
  obtain ⟨O₂, hO₂, hpO₂, hO₂D, V, Vt, Vx, Vxx, hV, hVv, hVp, hVop⟩ := hv.2 p hp
  obtain ⟨t₀, x₀⟩ := p
  simp only [parabolicOpD] at hUop hVop
  simp only at hmax ⊢
  set N := O ∩ O₁ ∩ O₂ with hN
  have hNo : IsOpen N := (hO.inter hO₁).inter hO₂
  have hpN : (t₀, x₀) ∈ N := ⟨⟨hpO, hpO₁⟩, hpO₂⟩
  set E : ℝ → ℝ := fun s => Real.exp (-k * s) with hE
  have hEpos : 0 < E t₀ := Real.exp_pos _
  let g : ℝ × ℝ → ℝ := fun q => E q.1 * (U q - V q) - Φ q
  -- the touching inequality on the past part of `N`
  have hg : ∀ q ∈ N, q.1 ≤ t₀ → g q ≤ g (t₀, x₀) := by
    intro q hq hqt
    have h1 := hmax q ⟨hO₁D hq.1.2, hq.1.1⟩ hqt
    have h2 : U q - V q ≤ u q - v q := by
      linarith [hUu q hq.1.2, hVv q hq.2]
    have h3 : E q.1 * (U q - V q) ≤ E q.1 * (u q - v q) :=
      mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    change E q.1 * (U q - V q) - Φ q ≤ E t₀ * (U (t₀, x₀) - V (t₀, x₀)) - Φ (t₀, x₀)
    rw [hUp, hVp]
    simp only [hE] at h3 ⊢
    linarith
  -- space
  have hNx : ∀ᶠ y in 𝓝 x₀, ((t₀, y) : ℝ × ℝ) ∈ N :=
    (Continuous.prodMk_right t₀).continuousAt.preimage_mem_nhds (hNo.mem_nhds hpN)
  have hlocx : IsLocalMax (fun y => g (t₀, y)) x₀ := by
    filter_upwards [hNx] with y hy using hg _ hy le_rfl
  have hdx : ∀ᶠ y in 𝓝 x₀, HasDerivAt (fun y => g (t₀, y))
      (E t₀ * (Ux (t₀, y) - Vx (t₀, y)) - Φx (t₀, y)) y := by
    filter_upwards [hNx] with y hy
    exact (((hU.hasDerivAt_x _ hy.1.2).sub (hV.hasDerivAt_x _ hy.2)).const_mul (E t₀)).sub
      (hΦ.hasDerivAt_x _ hy.1.1)
  have hdxx : HasDerivAt (fun y => E t₀ * (Ux (t₀, y) - Vx (t₀, y)) - Φx (t₀, y))
      (E t₀ * (Uxx (t₀, x₀) - Vxx (t₀, x₀)) - Φxx (t₀, x₀)) x₀ :=
    (((hU.hasDerivAt_xx _ hpO₁).sub (hV.hasDerivAt_xx _ hpO₂)).const_mul (E t₀)).sub
      (hΦ.hasDerivAt_xx _ hpO)
  have hs1 : E t₀ * (Ux (t₀, x₀) - Vx (t₀, x₀)) - Φx (t₀, x₀) = 0 :=
    hlocx.hasDerivAt_eq_zero hdx.self_of_nhds
  have hs2 : E t₀ * (Uxx (t₀, x₀) - Vxx (t₀, x₀)) - Φxx (t₀, x₀) ≤ 0 :=
    second_deriv_nonpos_of_isLocalMax hlocx hdx hdxx
  -- time
  have hNt : ∀ᶠ s in 𝓝 t₀, ((s, x₀) : ℝ × ℝ) ∈ N :=
    (Continuous.prodMk_left x₀).continuousAt.preimage_mem_nhds (hNo.mem_nhds hpN)
  have hEd : HasDerivAt E (E t₀ * (-k)) t₀ := by
    have := ((hasDerivAt_id t₀).const_mul (-k)).exp
    simpa [hE] using this
  have hdt : HasDerivAt (fun s => g (s, x₀))
      (E t₀ * (-k) * (U (t₀, x₀) - V (t₀, x₀)) + E t₀ * (Ut (t₀, x₀) - Vt (t₀, x₀))
        - Φt (t₀, x₀)) t₀ :=
    (hEd.mul ((hU.hasDerivAt_t _ hpO₁).sub (hV.hasDerivAt_t _ hpO₂))).sub
      (hΦ.hasDerivAt_t _ hpO)
  have ht : 0 ≤ E t₀ * (-k) * (U (t₀, x₀) - V (t₀, x₀)) + E t₀ * (Ut (t₀, x₀) - Vt (t₀, x₀))
        - Φt (t₀, x₀) := by
    refine deriv_nonneg_of_left_max hdt ?_
    filter_upwards [nhdsWithin_le_nhds hNt, self_mem_nhdsWithin] with s hs hlt
    exact hg _ hs (le_of_lt hlt)
  -- combine
  rw [hUp, hVp] at ht
  rw [hUp] at hUop
  rw [hVp] at hVop
  have key : E t₀ * ((Ut (t₀, x₀) - a * Uxx (t₀, x₀) - b (t₀, x₀) * Ux (t₀, x₀) -
      f (t₀, x₀) (u (t₀, x₀))) - (Vt (t₀, x₀) - a * Vxx (t₀, x₀) - b (t₀, x₀) * Vx (t₀, x₀) -
      fv (t₀, x₀) (v (t₀, x₀)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hEpos.le (by linarith)
  have hb : b (t₀, x₀) * (E t₀ * (Ux (t₀, x₀) - Vx (t₀, x₀)) - Φx (t₀, x₀)) = 0 := by
    rw [hs1, mul_zero]
  have hs2a : a * (E t₀ * (Uxx (t₀, x₀) - Vxx (t₀, x₀)) - Φxx (t₀, x₀)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos ha hs2
  change Φt (t₀, x₀) - a * Φxx (t₀, x₀) - b (t₀, x₀) * Φx (t₀, x₀) ≤
    E t₀ * (f (t₀, x₀) (u (t₀, x₀)) - fv (t₀, x₀) (v (t₀, x₀)) - k * (u (t₀, x₀) - v (t₀, x₀)))
  linear_combination ht + key + hs2a + hb

/-- The barrier `Φ(t, x) = e^{κ(t − T₀)} ε (1 + x²)`. -/
@[expose] noncomputable def compBarrier (T₀ κ ε : ℝ) (q : ℝ × ℝ) : ℝ :=
  Real.exp (κ * (q.1 - T₀)) * (ε * (1 + q.2 ^ 2))

theorem continuous_compBarrier (T₀ κ ε : ℝ) : Continuous (compBarrier T₀ κ ε) := by
  unfold compBarrier; fun_prop

/-- `Φₜ = κΦ`, `Φₓ = e^{κ(t−T₀)} 2εx`, `Φₓₓ = e^{κ(t−T₀)} 2ε`. -/
theorem hasC21_compBarrier (T₀ κ ε : ℝ) :
    HasC21 (compBarrier T₀ κ ε) (fun q => κ * compBarrier T₀ κ ε q)
      (fun q => Real.exp (κ * (q.1 - T₀)) * (2 * ε * q.2))
      (fun q => Real.exp (κ * (q.1 - T₀)) * (2 * ε)) univ where
  hasDerivAt_t p _ := by
    unfold compBarrier
    have h := (((hasDerivAt_id' p.1).sub_const T₀).const_mul κ).exp.mul_const
      (ε * (1 + p.2 ^ 2))
    convert h using 1; ring
  hasDerivAt_x p _ := by
    unfold compBarrier
    have h := (((hasDerivAt_pow 2 p.2).const_add 1).const_mul ε).const_mul
      (Real.exp (κ * (p.1 - T₀)))
    convert h using 1; ring
  hasDerivAt_xx p _ := by
    have h := ((hasDerivAt_id' p.2).const_mul (2 * ε)).const_mul (Real.exp (κ * (p.1 - T₀)))
    convert h using 1; ring
  continuousOn_t := by unfold compBarrier; exact Continuous.continuousOn (by fun_prop)
  continuousOn_x := Continuous.continuousOn (by fun_prop)
  continuousOn_xx := Continuous.continuousOn (by fun_prop)

theorem compBarrier_ge {T₀ κ ε : ℝ} {q : ℝ × ℝ} (hκ : 0 ≤ κ) (ht : T₀ ≤ q.1) (hε : 0 ≤ ε) :
    ε * (1 + q.2 ^ 2) ≤ compBarrier T₀ κ ε q := by
  unfold compBarrier
  have h1 : 1 ≤ Real.exp (κ * (q.1 - T₀)) :=
    Real.one_le_exp (mul_nonneg hκ (sub_nonneg.2 ht))
  have h2 : 0 ≤ ε * (1 + q.2 ^ 2) := by positivity
  nlinarith

theorem compBarrier_pos {T₀ κ ε : ℝ} (q : ℝ × ℝ) (hε : 0 < ε) : 0 < compBarrier T₀ κ ε q := by
  unfold compBarrier
  have := Real.exp_pos (κ * (q.1 - T₀))
  positivity

/-- Barrier inequality: for `a ≥ 0`, `|b| ≤ B`, `κ ≥ 2a + B + 1` and `ε > 0`,
`Φₜ − aΦₓₓ − bΦₓ > 0`. -/
theorem compBarrier_ineq {T₀ κ ε a B bq : ℝ} (q : ℝ × ℝ) (hε : 0 < ε) (ha : 0 ≤ a)
    (hB : |bq| ≤ B) (hκ : 2 * a + B + 1 ≤ κ) :
    0 < κ * compBarrier T₀ κ ε q - a * (Real.exp (κ * (q.1 - T₀)) * (2 * ε))
      - bq * (Real.exp (κ * (q.1 - T₀)) * (2 * ε * q.2)) := by
  have he := Real.exp_pos (κ * (q.1 - T₀))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have h1 : bq * q.2 ≤ B * |q.2| := by
    calc bq * q.2 ≤ |bq * q.2| := le_abs_self _
      _ = |bq| * |q.2| := abs_mul _ _
      _ ≤ B * |q.2| := mul_le_mul_of_nonneg_right hB (abs_nonneg _)
  have h2 : 2 * |q.2| ≤ 1 + q.2 ^ 2 := by
    nlinarith [sq_nonneg (|q.2| - 1), sq_abs q.2]
  have hk : (2 * a + B + 1) * (ε * (1 + q.2 ^ 2)) ≤ κ * (ε * (1 + q.2 ^ 2)) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  have inner : 0 < κ * (ε * (1 + q.2 ^ 2)) - a * (2 * ε) - bq * (2 * ε * q.2) := by
    nlinarith [hk, mul_le_mul_of_nonneg_left h1 hε.le, mul_le_mul_of_nonneg_left h2
      (mul_nonneg hε.le hB0), mul_pos hε (show (0:ℝ) < 1 + q.2 ^ 2 by positivity),
      mul_nonneg (mul_nonneg ha hε.le) (sq_nonneg q.2)]
  unfold compBarrier
  nlinarith [mul_pos he inner]

end ReactionDiffusionLib.Comparison

end
