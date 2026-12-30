/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Coexist
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.SatisfiesHInfty
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IHalfLine

/-!
# Bounds towards the coexistence state behind the front of `u`

Tools for Q. Liu, S. Liu, K.-Y. Lam I, Theorems 1.3 and 1.4. For a classical solution of
`u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with `0 < a, b < 1`:
* `goodLower_union`: lower bounds on two overlapping families of cones combine;
* `coexist_bounds`: if `u ≥ m₀ > 0` on the cones inside `α₀t ≤ x ≤ β₀t`, then
  `u ≥ k₁ − ε` and `v ≤ k₂ + ε` there (iteration `m ↦ 1 − a(1 − bm)`, fixed point `k₁`);
* `cone_coexist_bounds`: under `(H_∞)`, `v ≤ k₂ + ε` and `u ≥ k₁ − ε` on every cone
  `−σt ≤ x ≤ 0`.
-/

public section

namespace LiuLiuLam.Internal.PartI

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.Internal.ThmB

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- Lower bounds on the cones inside `(α₀, β₀)` and inside `(α₁, β₁)` with `α₁ < β₀` give the
lower bound on the cones inside `(α₀, β₁)`. -/
theorem goodLower_union {w : ℝ → ℝ → ℝ} {m α₀ β₀ α₁ β₁ : ℝ} (h₀ : GoodLower w m α₀ β₀)
    (h₁ : GoodLower w m α₁ β₁) (h : α₁ < β₀) : GoodLower w m α₀ β₁ := by
  intro α β hα hβ
  set γ := (α₁ + β₀) / 2 with hγ
  obtain ⟨T₀, hT₀⟩ := h₀ α γ hα (by linarith)
  obtain ⟨T₁, hT₁⟩ := h₁ γ β (by linarith) hβ
  refine ⟨max T₀ T₁, fun t ht x hx1 hx2 => ?_⟩
  rcases le_total x (γ * t) with hx | hx
  · exact hT₀ t ((le_max_left _ _).trans ht) x hx1 hx
  · exact hT₁ t ((le_max_right _ _).trans ht) x hx hx2

/-- Monotonicity of `GoodLower` in the cone family. -/
theorem GoodLower.anti {w : ℝ → ℝ → ℝ} {m α₀ β₀ α₁ β₁ : ℝ} (h : GoodLower w m α₀ β₀)
    (hα : α₀ ≤ α₁) (hβ : β₁ ≤ β₀) : GoodLower w m α₁ β₁ := fun α β h1 h2 =>
  h α β (lt_of_le_of_lt hα h1) (lt_of_lt_of_le h2 hβ)

/-- **Bounds towards `(k₁, k₂)`** where `u` is bounded below by a positive constant. -/
theorem coexist_bounds (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb₀ : 0 < b)
    (hb₁ : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {m₀ α₀ β₀ : ℝ} (hm₀ : 0 < m₀)
    (hgu : GoodLower u m₀ α₀ β₀) :
    ∀ ε > (0 : ℝ), GoodLower u ((1 - a) / (1 - a * b) - ε) α₀ β₀ ∧
      GoodUpper1 v ((1 - b) / (1 - a * b) + ε) α₀ β₀ := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  have hmu : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x ∧ u t x ≤ 1 := fun t ht x => (hmem t ht x).1
  have hmv : ∀ t, 0 ≤ t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1 := fun t ht x => (hmem t ht x).2
  set k₁ := (1 - a) / (1 - a * b) with hk₁
  set k₂ := (1 - b) / (1 - a * b) with hk₂
  have hab : 0 < 1 - a * b := by nlinarith
  have habne : 1 - a * b ≠ 0 := hab.ne'
  have habne' : 1 - b * a ≠ 0 := by rw [mul_comm]; exact habne
  have hk₁e : 1 - a * k₂ = k₁ := by rw [hk₁, hk₂]; field_simp; ring
  have hk₂e : 1 - b * k₁ = k₂ := by rw [hk₁, hk₂]; field_simp; ring
  have hk₁1 : k₁ ≤ 1 := by rw [hk₁, div_le_one hab]; nlinarith
  have hk₁0 : 0 ≤ k₁ := div_nonneg (by linarith) hab.le
  have hzero : GoodUpper1 (fun _ _ => (0 : ℝ)) 0 α₀ β₀ := fun _ _ _ _ =>
    ⟨0, fun _ _ _ _ _ => le_rfl⟩
  -- upper bound of `v` from a lower bound of `u`
  have hvup : ∀ m ε, 0 < ε → GoodLower u m α₀ β₀ →
      GoodUpper1 v (max (1 - b * m) 0 + ε) α₀ β₀ := fun m ε hε hg =>
    upper_of_good (D := d) (ρ := r) (a := b) hd hr hb₀.le hε hV hsol.2.1 hmv
      (fun p hp => le_of_eq (by rw [hVeq p hp]; ring)) hg
  -- lower bound of `u` from an upper bound of `v`
  have hulo : ∀ M ε, 0 < ε → GoodUpper1 v M α₀ β₀ →
      GoodLower u (1 - a * M - ε) α₀ β₀ := fun M ε hε hg => by
    have := lower_of_good2 (D := 1) (ρ := 1) (a₁ := a) (a₂ := 0) (M₁ := M) (M₂ := 0)
      (m₀ := m₀) (ε := ε) one_pos one_pos ha₀.le le_rfl hm₀ hε (w := u) (v₁ := v)
      (v₂ := fun _ _ => 0) hU hsol.1 hmu (fun p hp => le_of_eq (by
        rw [hUeq p hp]; ring)) hgu hg hzero
    exact this.mono (by linarith)
  have hθ0 : 0 ≤ a * b := by positivity
  have hθ1 : a * b < 1 := by nlinarith
  have hind : ∀ n : ℕ, ∀ ε > (0 : ℝ), GoodLower u (k₁ - (a * b) ^ n * k₁ - ε) α₀ β₀ := by
    intro n
    induction n with
    | zero =>
      intro ε hε
      exact (goodLower_zero (fun t ht x => (hmu t ht x).1) α₀ β₀).mono (by simp; linarith)
    | succ n ih =>
      intro ε hε
      set D := (a * b) ^ n * k₁ with hD
      have hD0 : 0 ≤ D := mul_nonneg (pow_nonneg hθ0 n) hk₁0
      have hg := ih (ε / 4) (by positivity)
      have hv := hvup _ (ε / 4) (by positivity) hg
      have harg : 0 ≤ 1 - b * (k₁ - D - ε / 4) := by
        have : b * (k₁ - D - ε / 4) ≤ b * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) hb₀.le
        linarith
      rw [max_eq_left harg] at hv
      have hu := hulo _ (ε / 4) (by positivity) hv
      refine hu.mono ?_
      have e : 1 - a * (1 - b * (k₁ - D - ε / 4) + ε / 4) - ε / 4 =
          k₁ - a * b * D - (a * b + a + 1) * (ε / 4) := by
        linear_combination hk₁e - a * hk₂e
      rw [e, pow_succ]
      have : (a * b + a + 1) * (ε / 4) ≤ 3 * (ε / 4) := by
        have : a * b + a + 1 ≤ 3 := by nlinarith
        nlinarith
      have e2 : (a * b) ^ n * (a * b) * k₁ = a * b * D := by rw [hD]; ring
      rw [e2]; linarith
  have hfin : ∀ ε > (0 : ℝ), GoodLower u (k₁ - ε) α₀ β₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) hθ1
    refine (hind n (ε / 2) (by positivity)).mono ?_
    have : (a * b) ^ n * k₁ ≤ (a * b) ^ n := by
      have := pow_nonneg hθ0 n
      nlinarith
    linarith
  intro ε hε
  refine ⟨hfin ε hε, ?_⟩
  have hv := hvup _ (ε / 2) (by positivity) (hfin (ε / 2) (by positivity))
  have harg : 0 ≤ 1 - b * (k₁ - ε / 2) := by
    have : b * (k₁ - ε / 2) ≤ b * 1 := mul_le_mul_of_nonneg_left (by linarith) hb₀.le
    linarith
  rw [max_eq_left harg] at hv
  refine goodUpper1_mono hv ?_
  have : b * (ε / 2) ≤ ε / 2 := by nlinarith
  have e : 1 - b * (k₁ - ε / 2) + ε / 2 = k₂ + b * (ε / 2) + ε / 2 := by
    linear_combination hk₂e
  rw [e]; linarith

/-- **`(u, v)` near `(k₁, k₂)` on the cones `−σt ≤ x ≤ 0`** under `(H_∞)`. -/
theorem cone_coexist_bounds (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hH : LiuLiuLam.I.SatisfiesHInfty u₀ v₀)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) :
    ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, -(σ * t) ≤ x → x ≤ 0 →
      v t x ≤ (1 - b) / (1 - a * b) + ε ∧ (1 - a) / (1 - a * b) - ε ≤ u t x := by
  intro σ hσ ε hε
  obtain ⟨θ₀, hθ₀, x₀, -, hθ, -⟩ := hH.2.2.2.2.1
  have hs : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨κ, hκ, T, hT⟩ := half_line_lower hd hr ha₀ ha₁ hb₀.le hH.2.1 hH.2.2.2.1 hsol hθ₀
    (fun x hx => (hθ x hx).1) (β := Real.sqrt (1 - a)) (by linarith)
  have hg : GoodLower u κ (-(σ + 1)) (Real.sqrt (1 - a)) := fun α β _ hβ =>
    ⟨max T 0, fun t ht x _ hx2 => hT t ((le_max_left _ _).trans ht) x (hx2.trans
      (mul_le_mul_of_nonneg_right hβ.le ((le_max_right _ _).trans ht)))⟩
  obtain ⟨hlu, huv⟩ := coexist_bounds hd hr ha₀ ha₁ hb₀ hb₁ hH.2.1 hH.2.2.2.1 hsol hκ hg ε hε
  obtain ⟨T₁, hT₁⟩ := hlu (-σ) 0 (by linarith) hs
  obtain ⟨T₂, hT₂⟩ := huv (-σ) 0 (by linarith) hs
  refine ⟨max T₁ T₂, fun t ht x hx1 hx2 => ⟨?_, ?_⟩⟩
  · exact hT₂ t ((le_max_right _ _).trans ht) x (by linarith) (by linarith)
  · exact hT₁ t ((le_max_left _ _).trans ht) x (by linarith) (by linarith)

end LiuLiuLam.Internal.PartI

end
