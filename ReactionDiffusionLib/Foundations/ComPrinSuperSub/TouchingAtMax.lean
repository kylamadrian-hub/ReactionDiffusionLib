/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Touching at a maximum

If `e^{-k t}(u - v) - Φ` attains at `p` its maximum over the points of
`D ∩ O` lying in the past `t ≤ p.1`, where `u` is a generalized subsolution, `v` a
generalized supersolution and `Φ ∈ C^{2,1}(O)`, then
`Φₜ − Φₓₓ − b Φₓ ≤ e^{-k t}(f(u) − f(v) − k (u − v))` at `p`.

The proof replaces `u`, `v` by their smooth touching functions `ũ ≤ u`, `ṽ ≥ v` at `p`, and
applies a first and second derivative test in space and a one-sided first derivative
test in time.
-/

public section

namespace ReactionDiffusionLib.Comparison
open Set Filter Topology

/-- One-sided first derivative test: if `φ` has derivative `d` at `x₀` and
`φ s ≤ φ x₀` for `s < x₀` close to `x₀`, then `0 ≤ d`. -/
theorem deriv_nonneg_of_left_max {φ : ℝ → ℝ} {x₀ d : ℝ} (hd : HasDerivAt φ d x₀)
    (hmax : ∀ᶠ s in 𝓝[<] x₀, φ s ≤ φ x₀) : 0 ≤ d := by
  have ht : Tendsto (slope φ x₀) (𝓝[<] x₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun x (hx : x < x₀) => ne_of_lt hx))
  have : (𝓝[<] x₀).NeBot := inferInstance
  refine ge_of_tendsto ht ?_
  filter_upwards [hmax, self_mem_nhdsWithin] with s hs hlt
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith) (by linarith [show s < x₀ from hlt])

/-- Second derivative test: if `φ` has a local maximum at `x₀`, has derivative `φ' x` at
every `x` near `x₀`, and `φ'` has derivative `c` at `x₀`, then `c ≤ 0`. -/
theorem second_deriv_nonpos_of_isLocalMax {φ φ' : ℝ → ℝ} {x₀ c : ℝ}
    (hmax : IsLocalMax φ x₀) (hd : ∀ᶠ x in 𝓝 x₀, HasDerivAt φ (φ' x) x)
    (hdd : HasDerivAt φ' c x₀) : c ≤ 0 := by
  by_contra hc
  push Not at hc
  have h0 : φ' x₀ = 0 := hmax.hasDerivAt_eq_zero hd.self_of_nhds
  have ht : Tendsto (slope φ' x₀) (𝓝[>] x₀) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp hdd).mono_left
      (nhdsWithin_mono _ (fun x (hx : x₀ < x) => ne_of_gt hx))
  have hpos : ∀ᶠ x in 𝓝[>] x₀, 0 < φ' x := by
    filter_upwards [ht.eventually (lt_mem_nhds hc), self_mem_nhdsWithin] with x hx hlt
    rw [slope_def_field, h0, sub_zero] at hx
    have hlt' : 0 < x - x₀ := sub_pos.mpr hlt
    exact (div_pos_iff_of_pos_right hlt').mp hx
  have hall : ∀ᶠ x in 𝓝[>] x₀, 0 < φ' x ∧ HasDerivAt φ (φ' x) x ∧ φ x ≤ φ x₀ :=
    hpos.and (Filter.Eventually.and (nhdsWithin_le_nhds hd)
      (nhdsWithin_le_nhds (hmax : ∀ᶠ x in 𝓝 x₀, φ x ≤ φ x₀)))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  have hu' : x₀ < u := hu
  set x₁ := (x₀ + u) / 2 with hx₁
  have hx₀₁ : x₀ < x₁ := by rw [hx₁]; linarith
  have hx₁u : x₁ < u := by rw [hx₁]; linarith
  have hcont : ContinuousOn φ (Icc x₀ x₁) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst h; exact hd.self_of_nhds.continuousAt.continuousWithinAt
    · exact (hsub ⟨h, lt_of_le_of_lt hx.2 hx₁u⟩).2.1.continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ φ' hx₀₁ hcont
    (fun x hx => (hsub ⟨hx.1, hx.2.trans hx₁u⟩).2.1)
  have hξpos : 0 < φ' ξ := (hsub ⟨hξ.1, hξ.2.trans hx₁u⟩).1
  have hle : φ x₁ ≤ φ x₀ := (hsub ⟨hx₀₁, hx₁u⟩).2.2
  rw [hξeq] at hξpos
  have : 0 < φ x₁ - φ x₀ := (div_pos_iff_of_pos_right (sub_pos.mpr hx₀₁)).mp hξpos
  linarith

/-- Touching at a maximum: if `e^{-k t}(u - v) - Φ` attains at `p ∈ D` its maximum over the
points of `D ∩ O` with `t ≤ p.1`, then `Φₜ − Φₓₓ − b Φₓ ≤ e^{-k t}(f(u) − f(v) − k (u − v))`
at `p`. -/
theorem touching_max {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u v Φ Φt Φx Φxx : ℝ × ℝ → ℝ}
    {D O : Set (ℝ × ℝ)} {p : ℝ × ℝ} (k : ℝ)
    (hu : IsGenSub b f u D) (hv : IsGenSuper b f v D) (hp : p ∈ D)
    (hO : IsOpen O) (hpO : p ∈ O) (hΦ : HasC21 Φ Φt Φx Φxx O)
    (hmax : ∀ q ∈ D ∩ O, q.1 ≤ p.1 →
      Real.exp (-k * q.1) * (u q - v q) - Φ q ≤ Real.exp (-k * p.1) * (u p - v p) - Φ p) :
    Φt p - Φxx p - b p * Φx p ≤
      Real.exp (-k * p.1) * (f p (u p) - f p (v p) - k * (u p - v p)) := by
  obtain ⟨O₁, hO₁, hpO₁, hO₁D, U, Ut, Ux, Uxx, hU, hUu, hUp, hUop⟩ := hu.2 p hp
  obtain ⟨O₂, hO₂, hpO₂, hO₂D, V, Vt, Vx, Vxx, hV, hVv, hVp, hVop⟩ := hv.2 p hp
  obtain ⟨t₀, x₀⟩ := p
  simp only [parabolicOp] at hUop hVop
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
  have key : E t₀ * ((Ut (t₀, x₀) - Uxx (t₀, x₀) - b (t₀, x₀) * Ux (t₀, x₀) -
      f (t₀, x₀) (u (t₀, x₀))) - (Vt (t₀, x₀) - Vxx (t₀, x₀) - b (t₀, x₀) * Vx (t₀, x₀) -
      f (t₀, x₀) (v (t₀, x₀)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hEpos.le (by linarith)
  have hb : b (t₀, x₀) * (E t₀ * (Ux (t₀, x₀) - Vx (t₀, x₀)) - Φx (t₀, x₀)) = 0 := by
    rw [hs1, mul_zero]
  change Φt (t₀, x₀) - Φxx (t₀, x₀) - b (t₀, x₀) * Φx (t₀, x₀) ≤
    E t₀ * (f (t₀, x₀) (u (t₀, x₀)) - f (t₀, x₀) (v (t₀, x₀)) - k * (u (t₀, x₀) - v (t₀, x₀)))
  linear_combination ht + key + hs2 + hb

end ReactionDiffusionLib.Comparison

end
