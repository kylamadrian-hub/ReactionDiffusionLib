/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PertBranch

/-!
# Smoothness of an eigenvalue function from resolvent data (internal)

Abstract assembly. The PDE obligations for the smoothness of
`d ↦ λ₁(d, c)` (or of `τ ↦ λ(τ)`) are reduced to:

* a compact `R₀ : X → X` (for the periodic problem: `(∂_t − d₀Δ + k)⁻¹` on `X = L^q`), a bounded
  `B : X → X` (`Δ R₀`), a bounded `R_Y : X → Y` (`R₀` followed by the embedding into
  `C(Ω̄ × [0, 1])`), and the multiplier family `A` (`M_c`, or `τ⁻¹ M_c`);
* geometric and algebraic simplicity of `λ₀` at `s₀` in the resolvent form (from item 1 of
  `IsPeriodicParabolicPrincipalEigenvalue` and uniqueness for `∂_t − d₀Δ + k`);
* a neighbourhood `P` of the `Y`-representative of `φ₀` (positive functions near `φ₁ > 0`);
* identification (`hid`): if `u = R₀ g` solves the "`g`-equation"
  `g − (σ(s) − d₀) B g = (μ + k) R₀ g + A(s) R₀ g` (for the periodic problem: `u` is a periodic
  strong eigenfunction for `σ(s)` and `μ`, since `(∂_t − σ(s)Δ + k) u = g − (σ(s) − d₀) Δ u`)
  and `R_Y g ∈ P`, then `lam s = μ` (item 4 of the principal eigenvalue at `σ(s)`).

Then `lam` is `C^n` at `s₀` and agrees near `s₀` with the first component of the branch of
`exists_branch_pertRes` (`contDiffAt_eigen_of_pertRes`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.contDiffAt_eigen_of_pertRes`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open Filter
open scoped ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Smoothness of the eigenvalue function from resolvent data.** Under the hypotheses of
`exists_branch_pertRes`, a neighbourhood `P` of `R_Y((λ₀ + k)φ₀ + A(s₀)φ₀)` and the
identification `hid`, the function `lam` is `C^n` at `s₀`; it is the eigenvalue component of a
`C^n` branch `Ψ` near `s₀`. -/
theorem contDiffAt_eigen_of_pertRes {R0 B : X →L[ℝ] X} (hR0 : IsCompactOperator R0)
    (RY : X →L[ℝ] Y) {σ : ℝ → ℝ} {A : ℝ → X →L[ℝ] X} {s0 d0 : ℝ} (hσ0 : σ s0 = d0)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hσ : ContDiffAt ℝ n σ s0) (hA : ContDiffAt ℝ n A s0)
    {ℓ : X →L[ℝ] ℝ} {k lam0 : ℝ} {φ0 : X}
    (heq : φ0 - R0 ((lam0 + k) • φ0 + A s0 φ0) = 0) (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) ≠ R0 φ0)
    {P : Set Y} (hP : P ∈ 𝓝 (RY ((lam0 + k) • φ0 + A s0 φ0))) {lam : ℝ → ℝ}
    (hid : ∀ᶠ s in 𝓝 s0, ∀ (μ : ℝ) (g : X),
      g - (σ s - d0) • B g = (μ + k) • R0 g + A s (R0 g) → RY g ∈ P → lam s = μ) :
    ContDiffAt ℝ n lam s0 ∧ ∃ Ψ : ℝ → ℝ × X, ContDiffAt ℝ n Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      ∀ᶠ s in 𝓝 s0, lam s = (Ψ s).1 ∧
        (Ψ s).2 = pertRes R0 B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) := by
  obtain ⟨Ψ, hΨ, hΨ0, hbr, hlim⟩ :=
    exists_branch_pertRes (B := B) hR0 RY hσ0 hn hσ hA heq hnorm hker hv
  have hev : ∀ᶠ s in 𝓝 s0, lam s = (Ψ s).1 ∧
      (Ψ s).2 = pertRes R0 B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) := by
    filter_upwards [hbr, hlim hP, hid] with s hb hPs hids
    obtain ⟨hs, hφ, -⟩ := hb
    refine ⟨?_, hφ⟩
    obtain ⟨g, hg0, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hs
      (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2)
    have hφg : (Ψ s).2 = R0 g := hφ.trans hg0
    refine hids (Ψ s).1 g ?_ ?_
    · rw [hgf, hφg]
    · rw [← hgY]
      exact hPs
  refine ⟨?_, Ψ, hΨ, hΨ0, hev⟩
  have h1 : ContDiffAt ℝ n (fun s => (Ψ s).1) s0 := contDiffAt_fst.comp s0 hΨ
  exact h1.congr_of_eventuallyEq (hev.mono fun s hs => hs.1)

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
