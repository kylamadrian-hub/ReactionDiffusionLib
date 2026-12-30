/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SatisfiesHLambda
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma1
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Sigma2
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison

/-!
# Part II: the solution vanishes ahead of `σ₁`

Tool for Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple
fronts II: exponentially decaying initial data* (arXiv:1908.05026v3). Under `(H_λ)` and
`σ₂ ≤ σ₁`, for every classical solution of `u_t − u_xx = u(1 − u − av)`,
`v_t − dv_xx = rv(1 − v − bu)`: `(u, v) → (0, 0)` uniformly on `x > (σ₁ + ε)t` (`ii_ahead`).
Exponential barriers: `v ≤ Ce^{−μ(x − σ₁t)}` with `μ = λ_v⁺ ∧ √(r/d)`, and
`u ≤ Ce^{−μ'(x − σ₂t)}` with `μ' = λ_u ∧ 1`.
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  GirardinLam.Internal LiuLiuLam.II

variable {d r a b lu lvp lvm : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **`(u, v) → (0, 0)` ahead of `σ₁`** (`σ₂ ≤ σ₁`, data satisfying `(H_λ)`). -/
theorem ii_ahead (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hH : SatisfiesHLambda lu lvp lvm u₀ v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hσ : sigma2 lu ≤ sigma1 d r lvp) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (sigma1 d r lvp + ε) * t < x →
      |u t x| + |v t x| ≤ η := by
  obtain ⟨-, hu₀I, -, hv₀I, -, hlu, hlvp, -, -, hsu, -, hsv⟩ := hH
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  have hinit := hsol.2.2.2.2.2.1
  intro ε hε η hη
  -- `v`
  set μ := min lvp (Real.sqrt (r / d)) with hμ
  have hμ0 : 0 < μ := lt_min hlvp (Real.sqrt_pos.2 (by positivity))
  obtain ⟨C, hC, hgC⟩ := LiuLiuLam.Internal.ThmB.init_le_of_simExp hμ0 (min_le_left _ _)
    (fun x => (hv₀I x).2) hsv
  have hbv := LiuLiuLam.Internal.ThmB.exp_ahead (w := v) (D := d) (ρ := r) hd hr hμ0 hC hV
    hsol.2.1 (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩)
    (fun p hp => by
      have e := hVeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ r * v p.1 p.2 * (b * u p.1 p.2) := by
        have := h0.1.1; have := h0.2.1; positivity
      linarith)
    (fun y => by rw [(hinit y).2]; exact hgC y)
  -- `u`
  set μ' := min lu 1 with hμ'
  have hμ'0 : 0 < μ' := lt_min hlu one_pos
  obtain ⟨C', hC', hgC'⟩ := LiuLiuLam.Internal.ThmB.init_le_of_simExp hμ'0 (min_le_left _ _)
    (fun x => (hu₀I x).2) hsu
  have hbu := LiuLiuLam.Internal.ThmB.exp_ahead (w := u) (D := 1) (ρ := 1) one_pos one_pos hμ'0
    hC' hU hsol.1 (fun t ht x => ⟨(hmem t ht x).1.1, (hmem t ht x).1.2⟩)
    (fun p hp => by
      have e := hUeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ u p.1 p.2 * (a * v p.1 p.2) := by
        have := h0.1.1; have := h0.2.1; positivity
      nlinarith)
    (fun y => by rw [(hinit y).1]; exact hgC' y)
  have e2 : 1 * μ' + 1 / μ' = sigma2 lu := by rw [sigma2, ← hμ', one_mul]
  rw [e2] at hbu
  filter_upwards [LiuLiuLam.Internal.ThmB.eventually_le_of_exp hμ0 hC
      (by linarith : sigma1 d r lvp < sigma1 d r lvp + ε) (half_pos hη) hbv,
    LiuLiuLam.Internal.ThmB.eventually_le_of_exp hμ'0 hC'
      (by linarith : sigma2 lu < sigma1 d r lvp + ε) (half_pos hη) hbu,
    eventually_ge_atTop 0] with t h1 h2 ht x hx
  rw [abs_of_nonneg (hmem t ht x).1.1, abs_of_nonneg (hmem t ht x).2.1]
  linarith [h1 x hx, h2 x hx]

end LiuLiuLam.Internal.PartII

end
