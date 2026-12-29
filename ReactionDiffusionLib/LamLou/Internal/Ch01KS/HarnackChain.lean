/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.Chain
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# From a local forward Harnack inequality to compact sets (internal)

Abstract form of the chaining step in the proof of Lam–Lou, Theorem 1.2.5, (1.17): "For each
compact set `K ⊂ Ω` and `δ > 0`, there exists a `C_1 = C_1(K)` such that (1.17)
`sup_K u(·, s) ≤ C_1 inf_K u(·, t)` for every `s, t ∈ [0, T]` satisfying `s ≥ δ`, `t − s ≥ δ`."

The local input is a forward Harnack inequality at one scale `r`: `u(x, s) ≤ H u(y, t)` whenever
`x, y` lie in a fixed compact `C ⊆ Ω`, `dist y x ≤ r`, `s ≥ δ`, `t ≤ T` and
`a r² ≤ t − s ≤ b r²` (`0 < a < b`). The PDE part (the parabolic Krylov–Safonov Harnack
inequality on cylinders of radius `≈ r` inside `Ω × (0, T]`) is not used here.

* `le_pow_mul_of_chainIn`: along an `r`-chain with `m` equal time steps,
  `u(x, s) ≤ H^m u(y, t)`.
* `exists_harnack_chain`: for `Ω` open and preconnected and `K ⊆ Ω` compact there are a compact
  `C` with `K ⊆ C ⊆ Ω` and `r₀ > 0` such that for every `r ∈ (0, r₀]` some `M` gives
  `u(x, s) ≤ H^M u(y, t)` for all `x, y ∈ K`, `s ≥ δ`, `t − s ≥ δ`, `t ≤ T` (with `u(y, t) ≥ 0`),
  uniformly in `u` and `H ≥ 1`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.5, (1.17), pp. 11–12.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open Set Metric

variable {E : Type*} [NormedAddCommGroup E]

/-- **One chain.** Along an `r`-chain in `C` from `x` to `y` reaching `y` by step `L ≤ m`, with
`m` equal time steps of length `(t − s) / m ∈ [a r², b r²]`, the local forward Harnack inequality
gives `u(x, s) ≤ H^m u(y, t)`. -/
theorem le_pow_mul_of_chainIn {C : Set E} {u : E × ℝ → ℝ} {r H a b δ T s t : ℝ} {L m : ℕ}
    {x y : E} (hr : 0 < r) (hH : 1 ≤ H) (ha : 0 < a)
    (hloc : ∀ x ∈ C, ∀ y ∈ C, dist y x ≤ r → ∀ s t : ℝ, δ ≤ s → a * r ^ 2 ≤ t - s →
      t - s ≤ b * r ^ 2 → t ≤ T → u (x, s) ≤ H * u (y, t))
    (hch : ChainIn C r L x y) (hLm : L ≤ m) (hm : 0 < m) (hs : δ ≤ s) (htT : t ≤ T)
    (hstep₁ : a * r ^ 2 ≤ (t - s) / m) (hstep₂ : (t - s) / m ≤ b * r ^ 2) :
    u (x, s) ≤ H ^ m * u (y, t) := by
  obtain ⟨w, hw0, hwL, hwC, hwd⟩ := hch
  set h : ℝ := (t - s) / m with hhdef
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hh : 0 ≤ h := le_trans (by positivity) hstep₁
  have hmh : (m : ℝ) * h = t - s := by rw [hhdef]; field_simp
  have key : ∀ k : ℕ, k ≤ m → u (x, s) ≤ H ^ k * u (w k, s + k * h) := by
    intro k
    induction k with
    | zero => intro _; simp [hw0]
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hstep := hloc (w k) (hwC k) (w (k + 1)) (hwC (k + 1)) (hwd k) (s + k * h)
        (s + ((k + 1 : ℕ) : ℝ) * h)
        (by nlinarith [show (0 : ℝ) ≤ k by positivity])
        (by push_cast; nlinarith) (by push_cast; nlinarith)
        (by
          have : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
          nlinarith)
      calc u (x, s) ≤ H ^ k * u (w k, s + k * h) := ih'
        _ ≤ H ^ k * (H * u (w (k + 1), s + ((k + 1 : ℕ) : ℝ) * h)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = H ^ (k + 1) * u (w (k + 1), s + ((k + 1 : ℕ) : ℝ) * h) := by ring
  have := key m le_rfl
  rwa [hwL m hLm, hmh, add_sub_cancel] at this

/-- **Harnack chains on compact sets.** Let `Ω` be open and preconnected in a proper real normed
space, `K ⊆ Ω` compact, `δ > 0` and `0 < a < b`. There are a compact `C` with `K ⊆ C ⊆ Ω` and
`r₀ > 0` such that for every `r ∈ (0, r₀]` there is `M`: whenever `H ≥ 1` and
`u(x', s') ≤ H u(y', t')` for all `x', y' ∈ C` with `dist y' x' ≤ r`, `s' ≥ δ`, `t' ≤ T`,
`a r² ≤ t' − s' ≤ b r²`, then `u(x, s) ≤ H^M u(y, t)` for all `x, y ∈ K`, `s ≥ δ`,
`t − s ≥ δ`, `t ≤ T` with `u(y, t) ≥ 0`. -/
theorem exists_harnack_chain [NormedSpace ℝ E] [ProperSpace E] {Ω K : Set E} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) {δ T a b : ℝ} (hδ : 0 < δ)
    (ha : 0 < a) (hab : a < b) :
    ∃ C : Set E, IsCompact C ∧ K ⊆ C ∧ C ⊆ Ω ∧ ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∃ M : ℕ,
      ∀ (u : E × ℝ → ℝ) (H : ℝ), 1 ≤ H →
      (∀ x ∈ C, ∀ y ∈ C, dist y x ≤ r → ∀ s t : ℝ, δ ≤ s → a * r ^ 2 ≤ t - s →
        t - s ≤ b * r ^ 2 → t ≤ T → u (x, s) ≤ H * u (y, t)) →
      ∀ x ∈ K, ∀ y ∈ K, ∀ s t : ℝ, δ ≤ s → δ ≤ t - s → t ≤ T → 0 ≤ u (y, t) →
        u (x, s) ≤ H ^ M * u (y, t) := by
  obtain ⟨C, hC, hKC, hCΩ, ℓ, S, hch⟩ := exists_uniform_chainIn hΩ hΩc hK hKΩ
  have hb : 0 < b := ha.trans hab
  set A : ℝ := max ℓ 0 + max S 0 + 1 with hAdef
  have hA : 0 < A := by positivity
  set r₀ : ℝ := min 1 (min (δ / (b * A)) (δ * (b - a) / (a * b))) with hr₀def
  have hr₀ : 0 < r₀ := lt_min one_pos (lt_min (by positivity)
    (div_pos (mul_pos hδ (sub_pos.mpr hab)) (mul_pos ha hb)))
  refine ⟨C, hC, hKC, hCΩ, r₀, hr₀, fun r hr hrr₀ => ?_⟩
  have hr1 : r ≤ 1 := hrr₀.trans (min_le_left _ _)
  have hr2 : r ≤ δ / (b * A) := hrr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr3 : r ≤ δ * (b - a) / (a * b) := hrr₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr2' : r * (b * A) ≤ δ := (le_div_iff₀ (by positivity)).mp hr2
  have hr3' : r * (a * b) ≤ δ * (b - a) := (le_div_iff₀ (by positivity)).mp hr3
  have hrsq : r ^ 2 ≤ r := by nlinarith
  have hbr : 0 < b * r ^ 2 := by positivity
  have har : 0 < a * r ^ 2 := by positivity
  refine ⟨⌊T / (a * r ^ 2)⌋₊, fun u H hH hloc x hx y hy s t hs hts htT hu => ?_⟩
  obtain ⟨L, hL, hchL⟩ := hch r hr x hx y hy
  set m : ℕ := ⌈(t - s) / (b * r ^ 2)⌉₊ with hmdef
  have hts' : 0 < t - s := hδ.trans_le hts
  have hm_ge : (t - s) / (b * r ^ 2) ≤ m := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (t - s) / (b * r ^ 2) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm_pos' : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm_ge
  have hm_pos : 0 < m := by exact_mod_cast hm_pos'
  -- the chain is short enough: `L ≤ A / r ≤ δ / (b r²) ≤ m`
  have hLA : (L : ℝ) ≤ A / r := by
    have h1 : ℓ / r ≤ max ℓ 0 / r := div_le_div_of_nonneg_right (le_max_left _ _) hr.le
    have h2 : S ≤ max S 0 / r := by
      rw [le_div_iff₀ hr]
      nlinarith [le_max_left S 0, le_max_right S 0]
    have h3 : 0 ≤ 1 / r := by positivity
    rw [hAdef, add_div, add_div]
    linarith
  have hAδ : A / r ≤ (t - s) / (b * r ^ 2) := by
    rw [div_le_div_iff₀ hr hbr]
    nlinarith
  have hLm : L ≤ m := by exact_mod_cast hLA.trans (hAδ.trans hm_ge)
  -- the time steps have length in `[a r², b r²]`
  have hstep₂ : (t - s) / m ≤ b * r ^ 2 := by
    rw [div_le_iff₀ hm_pos']
    rw [div_le_iff₀ hbr] at hm_ge
    linarith
  have hmle : (m : ℝ) * (a * r ^ 2) ≤ t - s := by
    have h1 : (m : ℝ) * (a * r ^ 2) < ((t - s) / (b * r ^ 2) + 1) * (a * r ^ 2) :=
      mul_lt_mul_of_pos_right hm_lt har
    have h2 : ((t - s) / (b * r ^ 2) + 1) * (a * r ^ 2) = a * (t - s) / b + a * r ^ 2 := by
      field_simp
    have h3 : a * r ^ 2 ≤ (t - s) * (b - a) / b := by
      rw [le_div_iff₀ hb]
      have e1 : a * r ^ 2 * b ≤ r * (a * b) := by
        have := mul_le_mul_of_nonneg_left hrsq (le_of_lt (mul_pos ha hb))
        linarith
      have e2 : δ * (b - a) ≤ (t - s) * (b - a) :=
        mul_le_mul_of_nonneg_right hts (sub_pos.mpr hab).le
      linarith
    have h4 : a * (t - s) / b + (t - s) * (b - a) / b = t - s := by
      field_simp
      ring
    linarith
  have hstep₁ : a * r ^ 2 ≤ (t - s) / m := by
    rw [le_div_iff₀ hm_pos']
    linarith
  have hmain := le_pow_mul_of_chainIn hr hH ha hloc hchL hLm hm_pos hs htT hstep₁ hstep₂
  -- `m ≤ M`
  have hmM : m ≤ ⌊T / (a * r ^ 2)⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ har]
    linarith
  calc u (x, s) ≤ H ^ m * u (y, t) := hmain
    _ ≤ H ^ ⌊T / (a * r ^ 2)⌋₊ * u (y, t) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hH hmM) hu

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
