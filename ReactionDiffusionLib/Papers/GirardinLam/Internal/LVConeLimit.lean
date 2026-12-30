/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVTranslates

/-!
# Convergence to `(1, 0)` on cones where `u` is bounded below

`tendsto_one_zero_of_cone_lower`: if `u ≥ κ > 0` on
`{αt − x₁ ≤ x ≤ βt − x₁}` for `t ≥ T`, then `(u, v) → (1, 0)` uniformly on
`{(α + ε)t ≤ x ≤ (β − ε)t}` (`b > 1`). Otherwise there are `tₙ → ∞`, `xₙ` in the smaller cone with
`|u − 1| + |v| > η`; a subsequence of the translates converges to an entire solution
(`exists_entire_limit`) with `U ≥ κ` everywhere, which is `(1, 0)` by the library's Liouville
theorem `Liouville.eq_lvUStar_lvVStar_of_entire`, a contradiction at the origin.

## Main statements

* `tendsto_one_zero_of_cone_lower`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Convergence on cones.** Convergence to `(1, 0)` inside a cone where `u` is bounded below
(`b > 1`). -/
theorem tendsto_one_zero_of_cone_lower (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {κ α β T x₁ : ℝ} (hκ : 0 < κ)
    (h : ∀ t, T ≤ t → ∀ x, α * t - x₁ ≤ x → x ≤ β * t - x₁ → κ ≤ u t x) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (α + ε) * t ≤ x → x ≤ (β - ε) * t →
      |u t x - 1| + |v t x| ≤ η := by
  intro ε hε η hη
  have hb0 : 0 < b := by linarith
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  by_contra hcon
  rw [not_eventually, frequently_atTop] at hcon
  have hex : ∀ n : ℕ, ∃ t x : ℝ, (n : ℝ) ≤ t ∧ (α + ε) * t ≤ x ∧ x ≤ (β - ε) * t ∧
      η < |u t x - 1| + |v t x| := by
    intro n
    obtain ⟨t, ht, hx⟩ := hcon n
    push Not at hx
    obtain ⟨x, h1, h2, h3⟩ := hx
    exact ⟨t, x, ht, h1, h2, h3⟩
  choose t x ht hx1 hx2 hbad using hex
  set s : ℕ → ℝ × ℝ := fun n => (t n, x n)
  have hs : Tendsto (fun n => (s n).1) atTop atTop :=
    tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨φ, hφ, U, V, hUV, hU, hV⟩ :=
    exists_entire_limit hd hr ha₀.le hb0.le hu₀I hv₀I hsol hs
  have htφ : Tendsto (fun n => t (φ n)) atTop atTop := hs.comp hφ.tendsto_atTop
  -- bounds of the limit
  have hev0 : ∀ p : ℝ × ℝ, ∀ᶠ n in atTop, 0 ≤ p.1 + t (φ n) :=
    fun p => htφ.eventually_ge_atTop (-p.1) |>.mono fun n hn => by linarith
  have hU01 : ∀ p, 0 ≤ U p ∧ U p ≤ 1 := fun p =>
    ⟨ge_of_tendsto (hU p) ((hev0 p).mono fun n hn => (hmem _ hn _).1.1),
      le_of_tendsto (hU p) ((hev0 p).mono fun n hn => (hmem _ hn _).1.2)⟩
  have hV01 : ∀ p, 0 ≤ V p ∧ V p ≤ 1 := fun p =>
    ⟨ge_of_tendsto (hV p) ((hev0 p).mono fun n hn => (hmem _ hn _).2.1),
      le_of_tendsto (hV p) ((hev0 p).mono fun n hn => (hmem _ hn _).2.2)⟩
  -- `U ≥ κ`
  have hUκ : ∀ p, κ ≤ U p := by
    intro p
    refine ge_of_tendsto (hU p) ?_
    have h1 := htφ.eventually_ge_atTop (T - p.1)
    have h2 := htφ.eventually_ge_atTop ((α * p.1 - x₁ - p.2) / ε)
    have h3 := htφ.eventually_ge_atTop ((p.2 + x₁ - β * p.1) / ε)
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    have hx1' := hx1 (φ n)
    have hx2' := hx2 (φ n)
    have e2 : α * p.1 - x₁ - p.2 ≤ ε * t (φ n) := by
      rw [div_le_iff₀ hε] at hn2; linarith
    have e3 : p.2 + x₁ - β * p.1 ≤ ε * t (φ n) := by
      rw [div_le_iff₀ hε] at hn3; linarith
    refine h (p.1 + t (φ n)) (by linarith) (p.2 + x (φ n)) ?_ ?_
    · nlinarith
    · nlinarith
  -- Liouville
  have hL := Liouville.eq_lvUStar_lvVStar_of_entire hd hr ha₀ ha₁ hb0 hb.ne' hUV
    (fun p => (hU01 p).1) (fun p => (hV01 p).1) (fun p => (hU01 p).2) (fun p => (hV01 p).2)
    ⟨κ, hκ, hUκ⟩ (fun hb' => absurd hb' (not_lt.2 hb.le))
  have hus : lvUStar a b = 1 := by simp [lvUStar, hb.le]
  have hvs : lvVStar a b = 0 := by simp [lvVStar, hb.le]
  have hU0 := (hL 0).1
  have hV0 := (hL 0).2
  rw [hus] at hU0
  rw [hvs] at hV0
  have hlim : Tendsto (fun n => |u (t (φ n)) (x (φ n)) - 1| + |v (t (φ n)) (x (φ n))|) atTop
      (𝓝 (|U 0 - 1| + |V 0|)) := by
    have h1 := hU 0
    have h2 := hV 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add] at h1 h2
    exact ((h1.sub_const 1).abs).add h2.abs
  rw [hU0, hV0, sub_self, abs_zero, add_zero] at hlim
  have := ge_of_tendsto hlim (Eventually.of_forall fun n => (hbad (φ n)).le)
  linarith

end GirardinLam.Internal

end
