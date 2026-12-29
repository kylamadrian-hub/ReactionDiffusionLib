/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Wave.WholeLineLimit
import ReactionDiffusionLib.Competition.Internal.LVStarIdent
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The limit at `−∞` of the solution of the half-line problem

A solution `(U, V)` of the half-line problem for the Lotka–Volterra wave system on `(−∞, β]`
with boundary values `(s, 1 − sb)`, `s > 0`, tends to `(u⋆, v⋆)` at `−∞`: the limit exists by
monotonicity, a limit of the translates `(U, V)(· − n)` is a constant solution, so the limit is a
zero of the kinetics, and its first component is at least `s > 0`.

## Main statements

* `IsLVHalfLineSol.tendsto_atBot`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal.Wave

open Set Filter Topology

variable {d r a b c C : ℝ}

/-- **The limit at `−∞` of the solution of the half-line problem** is `(u⋆, v⋆)`. -/
theorem IsLVHalfLineSol.tendsto_atBot {β s : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b) (hs : 0 < s)
    (h : IsLVHalfLineSol d r a b c C β s U V) :
    Tendsto U atBot (𝓝 (lvUStar a b)) ∧ Tendsto V atBot (𝓝 (lvVStar a b)) := by
  obtain ⟨-, hu1, hv0, -, hvpos⟩ := lvStar_bounds ha₀ ha₁ hb₀
  have h7 := h.2.2.2.2.2.2.1
  have h8 := h.2.2.2.2.2.2.2.1
  have h9 := h.2.2.2.2.2.2.2.2.1
  have h10 := h.2.2.2.2.2.2.2.2.2.1
  have hsb : 0 < s * b := mul_pos hs hb₀
  -- the limits exist
  have hmin : ∀ᶠ x in atBot, min x β = x := (eventually_le_atBot β).mono fun x hx =>
    min_eq_left hx
  obtain ⟨ub, hub⟩ : ∃ ub, Tendsto U atBot (𝓝 ub) := by
    have hanti : Antitone fun x => U (min x β) := fun x y hxy =>
      h9 (min_le_right _ _) (min_le_right _ _) (min_le_min_right β hxy)
    have hbdd : BddAbove (range fun x => U (min x β)) :=
      ⟨lvUStar a b, by rintro _ ⟨x, rfl⟩; exact (h7 _ (min_le_right _ _)).2⟩
    exact ⟨_, (tendsto_atBot_ciSup hanti hbdd).congr' (hmin.mono fun x hx => by simp [hx])⟩
  obtain ⟨vb, hvb⟩ : ∃ vb, Tendsto V atBot (𝓝 vb) := by
    have hmono : Monotone fun x => V (min x β) := fun x y hxy =>
      h10 (min_le_right _ _) (min_le_right _ _) (min_le_min_right β hxy)
    have hbdd : BddBelow (range fun x => V (min x β)) :=
      ⟨lvVStar a b, by rintro _ ⟨x, rfl⟩; exact (h8 _ (min_le_right _ _)).1⟩
    exact ⟨_, (tendsto_atBot_ciInf hmono hbdd).congr' (hmin.mono fun x hx => by simp [hx])⟩
  have hev : ∀ᶠ x in atBot, x ≤ β := eventually_le_atBot β
  have hub_s : s ≤ ub := ge_of_tendsto hub (hev.mono fun x hx => (h7 x hx).1)
  have hvb_lo : lvVStar a b ≤ vb := ge_of_tendsto hvb (hev.mono fun x hx => (h8 x hx).1)
  have hvb_hi : vb ≤ 1 := le_of_tendsto hvb (hev.mono fun x hx => by linarith [(h8 x hx).2])
  -- a limit of the translates by `−n` is the constant `(ub, vb)`
  have hT : ∀ n : ℕ, IsLVHalfLineSol d r a b c C ((fun n : ℕ => β - -(n : ℝ)) n)
      ((fun _ : ℕ => s) n) (fun y => U (y + -(n : ℝ))) fun y => V (y + -(n : ℝ)) :=
    fun n => h.translate (-(n : ℝ))
  obtain ⟨φ, hφ, UL, P, VL, Q, -, -, -, -, hlim⟩ :=
    exists_limit_of_isLVHalfLineSol hd ha₀ ha₁ hb₀ (fun _ => hs) hT
  obtain ⟨hconv, hODE, -⟩ := hlim β (Eventually.of_forall fun n => by
    have : (0 : ℝ) ≤ (φ n : ℝ) := Nat.cast_nonneg _
    change β ≤ β - -(φ n : ℝ)
    linarith)
  have hshift : ∀ x : ℝ, Tendsto (fun n : ℕ => x + -(φ n : ℝ)) atTop atBot := fun x =>
    tendsto_atBot_add_const_left _ x (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hUL : ∀ x ≤ β, UL x = ub := fun x hx =>
    tendsto_nhds_unique (hconv x hx).1 (hub.comp (hshift x))
  have hVL : ∀ x ≤ β, VL x = vb := fun x hx =>
    tendsto_nhds_unique (hconv x hx).2.2.1 (hvb.comp (hshift x))
  have hnhds : ∀ x < β, Iio β ∈ 𝓝 x := fun x hx => Iio_mem_nhds hx
  have hP : ∀ x < β, P x = 0 := fun x hx =>
    (hODE x hx).1.unique ((hasDerivAt_const x ub).congr_of_eventuallyEq
      (by filter_upwards [hnhds x hx] with y hy using hUL y hy.le))
  have hQ : ∀ x < β, Q x = 0 := fun x hx =>
    (hODE x hx).2.2.1.unique ((hasDerivAt_const x vb).congr_of_eventuallyEq
      (by filter_upwards [hnhds x hx] with y hy using hVL y hy.le))
  have hx : β - 1 < β := by linarith
  have hF₁ : ub * (1 - ub - a * vb) = 0 := by
    have h1 := (hODE _ hx).2.1.unique ((hasDerivAt_const (β - 1) (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [hnhds _ hx] with y hy using hP y hy))
    rw [hP _ hx, hUL _ hx.le, hVL _ hx.le] at h1
    linarith
  have hF₂ : r * vb * (1 - vb - b * ub) = 0 := by
    have h1 := (hODE _ hx).2.2.2.unique
      ((hasDerivAt_const (β - 1) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [hnhds _ hx] with y hy using hQ y hy))
    rw [hQ _ hx, hUL _ hx.le, hVL _ hx.le, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · linarith
    · exact absurd h1 hd.ne'
  -- identification of the zero
  obtain ⟨e1, e2⟩ := Internal.eq_lvStar_of_reaction_eq_zero (β := b) (L₁ := ub)
    (L₂ := 1 - vb) ha₀ ha₁ hr (hs.trans_le hub_s) (by linarith)
    (by rw [Internal.lvF₁]; linear_combination hF₁)
    (by rw [Internal.lvF₂]; linear_combination -hF₂)
    (fun hb => by linarith [hvpos hb])
  rw [e1] at hub
  rw [show vb = lvVStar a b by linarith] at hvb
  exact ⟨hub, hvb⟩

end ReactionDiffusionLib.Competition.Internal.Wave

end
