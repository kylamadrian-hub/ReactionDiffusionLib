/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The constant-coefficient Neumann setting of the periodic resolvent (internal)

For the periodic resolvent
`(∂_t − d₀Δ + k)⁻¹` the coefficients are `a = d₀ I`, `b = 0`, `c = −k`, the boundary operator
is Neumann (`p = −inwardUnitNormal Ω`, `p⁰ = 0`). `exists_evolSetting_const` gives Krylov-side
coefficients and `1`-periodic boundary coefficients `β, γ` (equal to `p, p⁰` on `∂Ω × ℝ`) with
`EvolSetting … q T' …` for every `q > N + 2` and every `T' > 0`; `symmT` of `d₀ I` is `d₀ I`
itself (`symmT_constA`), so the Lam–Lou side coefficient is literally `d₀ I`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.constA`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.neumann_setting_const`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_evolSetting_const`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped NNReal

variable {N : ℕ}

/-- The constant diffusion matrix `d₀ I`. -/
def constA (N : ℕ) (d₀ : ℝ) : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ :=
  fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)

theorem constA_apply (d₀ : ℝ) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    constA N d₀ X = d₀ • (1 : Matrix (Fin N) (Fin N) ℝ) := rfl

/-- `d₀ I` is symmetric: its symmetric part is itself. -/
theorem symmT_constA (d₀ : ℝ) : symmT (constA N d₀) = constA N d₀ := by
  funext X
  ext i j
  rw [symmT_apply]
  simp only [constA_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; ring
  · simp [h, Ne.symm h]

variable {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- The standing setting of the constant-coefficient Neumann problem on `(0, T)`. -/
theorem neumann_setting_const (hΩ : IsSmoothConnectedDomain Ω) {d₀ T : ℝ} (hd₀ : 0 < d₀)
    (hT : 0 < T) (k : ℝ) :
    LamLou.IsParabolicObliqueSetting Ω T (constA N d₀) 0 (fun _ => -k)
      (fun X => -inwardUnitNormal Ω X.1) 0 := by
  obtain ⟨l, hl, hell⟩ := SmallDiffusion.ell_smul_one (Ω := Ω) hd₀
  exact ⟨⟨hΩ, hT, continuousOn_const, continuousOn_const, continuousOn_const, l, hl,
    fun X hX ξ => hell X.1 hX.1 ξ⟩,
    fun X hX => SmallDiffusion.inner_normal_pos hΩ X.1 hX.1, fun _ _ => le_rfl⟩

/-- **The constant-coefficient Neumann `EvolSetting`.** For `N ≥ 1`, `d₀ > 0` and any `k`, there
are Krylov-side data and `1`-periodic `β, γ`, equal to the Neumann data on `∂Ω × ℝ`, such that
`EvolSetting … q T' …` holds with `a = d₀ I`, `b = 0`, `c = −k` for every `q > N + 2` and every
`T' > 0`. -/
theorem exists_evolSetting_const (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (k : ℝ) :
    ∃ (κ K δ θ lam Λ k' : ℝ) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ),
      (∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + 1, y) = β i (s, y)) ∧
      (∀ (s : ℝ) (y : Fin N → ℝ), γ (s + 1, y) = γ (s, y)) ∧
      (∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
        ptOf β X = -inwardUnitNormal Ω X.1 ∧ p0Of γ X = 0) ∧
      ∀ q T' : ℝ, (N : ℝ) + 2 < q → 0 < T' →
        EvolSetting hN Ω 1 κ K δ θ (aKOf (constA N d₀)) (bKOf 0) (cKOf fun _ => -k) β γ q T'
          lam Λ k' (constA N d₀) 0 (ptOf β) (fun _ => -k) (p0Of γ) := by
  obtain ⟨L, hL⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖(fun X : EuclideanSpace ℝ (Fin N) × ℝ => -inwardUnitNormal Ω X.1) (x, t) -
          (fun X : EuclideanSpace ℝ (Fin N) × ℝ => -inwardUnitNormal Ω X.1) (y, s)‖ ≤
        L * (dist x y + |t - s| ^ θ) ∧
      |(0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (x, t) - (0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
          (y, s)| ≤ L * (dist x y + |t - s| ^ θ) := by
    refine ⟨1, L, by norm_num, le_rfl, fun x hx y hy t s => ⟨?_, ?_⟩⟩
    · have h1 := hL.norm_sub_le hx hy
      have h2 : 0 ≤ |t - s| ^ (1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
      calc _ ≤ (L : ℝ) * dist x y := by simpa [dist_eq_norm] using h1
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) L.2
    · simp only [Pi.zero_apply, sub_zero, abs_zero]
      exact mul_nonneg L.2 (add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
  obtain ⟨κ, K, δ, θ, lam, Λ, k', β, γ, hβ, hγ, heq, hS⟩ :=
    exists_evolSetting hN (neumann_setting_const hΩ hd₀ one_pos k)
      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) hp
  refine ⟨κ, K, δ, θ, lam, Λ, k', β, γ, hβ, hγ, heq, fun q T' hq hT' => ?_⟩
  have h := hS q T' hq hT'
  rw [symmT_constA] at h
  exact h

end ReactionDiffusionLib.LamLou.Internal.Ch02Param
