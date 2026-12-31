/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.Branch
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ResolventPert

/-!
# The eigenvalue branch for the perturbed resolvent family (internal)

Abstract part. With `R(d) = R₀ (1 − (d − d₀) B)⁻¹` (`pertRes`; for the
periodic problem `R₀ = (∂_t − d₀Δ + k)⁻¹` on `X = L^q(Ω × (0, 1))` and `B = Δ R₀`), the
eigen-equation `φ = R(σ(s))((λ + k)φ + A(s)φ)` has a `C^n` branch `s ↦ (λ(s), φ(s))` through
a simple eigenpair at `s₀` (`exists_branch_pertRes`; `σ = id` for the diffusion rate,
`σ(τ) = 1/τ` and `A(τ) = τ⁻¹ M_c` for the frequency after the time rescaling). A second bounded
map `R_Y : X → Y` (for the periodic problem: `R₀` followed by the Sobolev embedding into
`C(Ω̄ × [0, 1])`) gives the `Y`-valued representatives `R_Y(σ(s))((λ(s) + k)φ(s) + A(s)φ(s))`,
which converge in `Y` to the one of `φ₀` as `s → s₀`: this is where positivity of `φ(s)` near
`s₀`, hence the identification of `λ(s)` with the principal eigenvalue (item 4 of
`IsPeriodicParabolicPrincipalEigenvalue`), comes from. The derivative of `λ` at `d₀` for
`σ = id` and a constant `A` (`hasDerivAt_branch_pertRes`):
`λ'(d₀) ψ(R₀φ₀) = −ψ(R₀ B ((λ₀ + k)φ₀ + Aφ₀))`, `ψ` annihilating the range of `I − K`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_branch_pertRes`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.hasDerivAt_branch_pertRes`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open Filter
open scoped ContDiff Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The branch for the perturbed resolvent family.** Under the simplicity hypotheses of
`exists_branch` at `s₀` for `R₀ = R(d₀)` (compact), with the diffusion rate `d = σ(s)` a `C^n`
function of the parameter (`σ(s₀) = d₀`; `σ = id` for `d`, `σ(τ) = 1/τ` for the frequency), there
is a `C^n` branch `s ↦ (λ(s), φ(s))` with `φ(s) = R(σ(s))((λ(s) + k)φ(s) + A(s)φ(s))`,
`ℓ φ(s) = 1` near `s₀`, `R(d) = pertRes R₀ B d₀ d`, and the `Y`-valued representatives converge
to that of `φ₀`. -/
theorem exists_branch_pertRes {R0 B : X →L[ℝ] X} (hR0 : IsCompactOperator R0) (RY : X →L[ℝ] Y)
    {σ : ℝ → ℝ} {A : ℝ → X →L[ℝ] X} {s0 d0 : ℝ} (hσ0 : σ s0 = d0) {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hσ : ContDiffAt ℝ n σ s0) (hA : ContDiffAt ℝ n A s0)
    {ℓ : X →L[ℝ] ℝ} {k lam0 : ℝ} {φ0 : X}
    (heq : φ0 - R0 ((lam0 + k) • φ0 + A s0 φ0) = 0) (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) ≠ R0 φ0) :
    ∃ Ψ : ℝ → ℝ × X, ContDiffAt ℝ n Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      (∀ᶠ s in 𝓝 s0, |σ s - d0| * ‖B‖ < 1 ∧
        (Ψ s).2 = pertRes R0 B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) ∧
        ℓ (Ψ s).2 = 1) ∧
      Tendsto (fun s => pertRes RY B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2))
        (𝓝 s0) (𝓝 (RY ((lam0 + k) • φ0 + A s0 φ0))) := by
  have hR : ContDiffAt ℝ n (fun s => pertRes R0 B d0 (σ s)) s0 :=
    (contDiffAt_pertRes R0 B (s := σ s0) (by simp [hσ0])).comp s0 hσ
  have hRs0 : pertRes R0 B d0 (σ s0) = R0 := by rw [hσ0, pertRes_self]
  obtain ⟨Ψ, hΨ, hΨ0, hbr, -⟩ := exists_branch (R := fun s => pertRes R0 B d0 (σ s)) hn hR hA
    (by rwa [hRs0]) (ℓ := ℓ) (k := k) (lam0 := lam0) (φ0 := φ0)
    (by rwa [hRs0]) hnorm (by rwa [hRs0]) (by rwa [hRs0])
  have hsmall : ∀ᶠ s in 𝓝 s0, |σ s - d0| * ‖B‖ < 1 := by
    have hc : ContinuousAt (fun s : ℝ => |σ s - d0| * ‖B‖) s0 :=
      ((hσ.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
    exact hc.eventually_lt continuousAt_const (by simp [hσ0])
  refine ⟨Ψ, hΨ, hΨ0, ?_, ?_⟩
  · filter_upwards [hsmall, hbr] with s hs hb
    exact ⟨hs, (famMap_eq_zero_iff.1 hb).1, (famMap_eq_zero_iff.1 hb).2⟩
  · have hRY : ContinuousAt (fun s => pertRes RY B d0 (σ s)) s0 :=
      ((contDiffAt_pertRes RY B (s := σ s0) (by simp [hσ0]) (n := 0)).comp s0
        (hσ.of_le bot_le)).continuousAt
    have hΨc := hΨ.continuousAt
    have hg : ContinuousAt (fun s => ((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) s0 :=
      (((continuous_fst.continuousAt.comp hΨc).add continuousAt_const).smul
        (continuous_snd.continuousAt.comp hΨc)).add
        (hA.continuousAt.clm_apply (continuous_snd.continuousAt.comp hΨc))
    have := hRY.clm_apply hg
    rw [ContinuousAt, hσ0, pertRes_self, hΨ0] at this
    exact this

/-- **The derivative of the eigenvalue along the branch** (constant `A = M`): if `ψ` annihilates
the range of `w ↦ w − R₀((λ₀ + k)w + Mw)`, then `λ'(d₀) ψ(R₀φ₀) = −ψ(R₀ B ((λ₀ + k)φ₀ + Mφ₀))`.
For `R₀ = (∂_t − d₀Δ + k)⁻¹`, `B = ΔR₀`: `R₀ B ((λ₀ + k)φ₀ + Mφ₀) = R₀ Δ φ₀`. -/
theorem hasDerivAt_branch_pertRes {R0 B M : X →L[ℝ] X} {d0 k : ℝ} {Ψ : ℝ → ℝ × X}
    (hΨ : DifferentiableAt ℝ Ψ d0)
    (hbr : ∀ᶠ d in 𝓝 d0, (Ψ d).2 = pertRes R0 B d0 d (((Ψ d).1 + k) • (Ψ d).2 + M (Ψ d).2))
    {ψ : X →L[ℝ] ℝ} (hψ : ∀ w, ψ (w - R0 (((Ψ d0).1 + k) • w + M w)) = 0) :
    ∃ μ : ℝ, HasDerivAt (fun d => (Ψ d).1) μ d0 ∧
      μ * ψ (R0 (Ψ d0).2) = -ψ (R0 (B (((Ψ d0).1 + k) • (Ψ d0).2 + M (Ψ d0).2))) := by
  have hR := (hasDerivAt_pertRes_self R0 B d0).hasFDerivAt
  have hA : HasFDerivAt (fun _ : ℝ => M) (0 : ℝ →L[ℝ] X →L[ℝ] X) d0 := hasFDerivAt_const M d0
  have hΨ' := hΨ.hasFDerivAt
  have key := branch_deriv_eq hR hA hΨ' (k := k) hbr (ψ := ψ)
    (by intro w; rw [pertRes_self]; exact hψ w) 1
  refine ⟨(fderiv ℝ Ψ d0 1).1, ?_, ?_⟩
  · exact (hasFDerivAt_fst.comp d0 hΨ').hasDerivAt
  · rw [pertRes_self] at key
    simpa using key

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
