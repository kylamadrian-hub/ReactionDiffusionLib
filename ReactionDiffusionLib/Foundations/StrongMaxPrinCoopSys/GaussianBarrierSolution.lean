/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A Gaussian solution of `z_t = z_xx + β z_x − K z`

With `τ = t − t₁`, `S = τ + s₀`, `ξ = x − x₁ + β τ` and
`E = exp(−ξ²/(4S) − (log S)/2 + (log s₀)/2)` (a heat kernel, `E_τ = E_ξξ`), the function

    z(t, x) = ε e^{−Kτ} (E − κ)

solves `z_t − z_xx − β z_x + K z = 0` where `S > 0`. This file gives its partial derivatives
(`hasDerivAt_gaussBarrier_t`, `hasDerivAt_gaussBarrier_x`, `hasDerivAt_gaussBarrierX_x`), the
equation (`gaussBarrier_eq`), and the values used by the strong maximum principle.
-/

public section

namespace ReactionDiffusionLib.MaxPrin

open Real

/-- The exponent of the heat kernel. -/
@[expose] noncomputable def gaussExponent (s₀ β t₁ x₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  -((p.2 - x₁ + β * (p.1 - t₁)) ^ 2 / (4 * (p.1 - t₁ + s₀))) - log (p.1 - t₁ + s₀) / 2 +
    log s₀ / 2

/-- The Gaussian barrier `z = ε e^{−Kτ}(E − κ)`. -/
@[expose] noncomputable def gaussBarrier (s₀ ε κ K β t₁ x₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * exp (-(K * (p.1 - t₁))) * (exp (gaussExponent s₀ β t₁ x₁ p) - κ)

/-- `z_t`. -/
@[expose] noncomputable def gaussBarrierT (s₀ ε κ K β t₁ x₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * exp (-(K * (p.1 - t₁))) *
    (-K * (exp (gaussExponent s₀ β t₁ x₁ p) - κ) + exp (gaussExponent s₀ β t₁ x₁ p) *
      (-((p.2 - x₁ + β * (p.1 - t₁)) * β / (2 * (p.1 - t₁ + s₀))) +
        (p.2 - x₁ + β * (p.1 - t₁)) ^ 2 / (4 * (p.1 - t₁ + s₀) ^ 2) -
          1 / (2 * (p.1 - t₁ + s₀))))

/-- `z_x`. -/
@[expose] noncomputable def gaussBarrierX (s₀ ε K β t₁ x₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * exp (-(K * (p.1 - t₁))) *
    (exp (gaussExponent s₀ β t₁ x₁ p) * (-((p.2 - x₁ + β * (p.1 - t₁)) / (2 * (p.1 - t₁ + s₀)))))

/-- `z_xx`. -/
@[expose] noncomputable def gaussBarrierXX (s₀ ε K β t₁ x₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ε * exp (-(K * (p.1 - t₁))) *
    (exp (gaussExponent s₀ β t₁ x₁ p) *
        ((p.2 - x₁ + β * (p.1 - t₁)) ^ 2 / (4 * (p.1 - t₁ + s₀) ^ 2) -
      1 / (2 * (p.1 - t₁ + s₀))))

variable {s₀ ε κ K β t₁ x₁ : ℝ}

private theorem gPhi_hasDerivAt_t {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    HasDerivAt (fun s => gaussExponent s₀ β t₁ x₁ (s, p.2))
      (-((p.2 - x₁ + β * (p.1 - t₁)) * β / (2 * (p.1 - t₁ + s₀))) +
        (p.2 - x₁ + β * (p.1 - t₁)) ^ 2 / (4 * (p.1 - t₁ + s₀) ^ 2) -
          1 / (2 * (p.1 - t₁ + s₀))) p.1 := by
  have hξ : HasDerivAt (fun s => p.2 - x₁ + β * (s - t₁)) β p.1 := by
    have := ((hasDerivAt_id p.1).sub_const t₁).const_mul β
    simpa using this.const_add (p.2 - x₁)
  have hS' : HasDerivAt (fun s => s - t₁ + s₀) 1 p.1 := by
    simpa using ((hasDerivAt_id p.1).sub_const t₁).add_const s₀
  have h4 : HasDerivAt (fun s => 4 * (s - t₁ + s₀)) (4 * 1) p.1 := hS'.const_mul 4
  have hq := (hξ.pow 2).div h4 (by positivity)
  have hl := (hS'.log hS.ne').div_const 2
  have := ((hq.neg).sub hl).add_const (log s₀ / 2)
  unfold gaussExponent
  convert this using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem gPhi_hasDerivAt_x {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    HasDerivAt (fun y => gaussExponent s₀ β t₁ x₁ (p.1, y))
      (-((p.2 - x₁ + β * (p.1 - t₁)) / (2 * (p.1 - t₁ + s₀)))) p.2 := by
  have hξ : HasDerivAt (fun y => y - x₁ + β * (p.1 - t₁)) 1 p.2 := by
    simpa using ((hasDerivAt_id p.2).sub_const x₁).add_const (β * (p.1 - t₁))
  have hq := (hξ.pow 2).div_const (4 * (p.1 - t₁ + s₀))
  have := (hq.neg.sub_const (log (p.1 - t₁ + s₀) / 2)).add_const (log s₀ / 2)
  unfold gaussExponent
  convert this using 1
  field_simp
  ring

theorem hasDerivAt_gaussBarrier_t {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    HasDerivAt (fun s => gaussBarrier s₀ ε κ K β t₁ x₁ (s, p.2))
    (gaussBarrierT s₀ ε κ K β t₁ x₁ p) p.1 := by
  have he : HasDerivAt (fun s => exp (-(K * (s - t₁)))) (exp (-(K * (p.1 - t₁))) * -K) p.1 := by
    have := (((hasDerivAt_id p.1).sub_const t₁).const_mul K).neg.exp
    simpa using this
  have hE := (gPhi_hasDerivAt_t (β := β) (x₁ := x₁) hS).exp
  have := (he.const_mul ε).mul (hE.sub_const κ)
  unfold gaussBarrier gaussBarrierT
  convert this using 1
  ring

theorem hasDerivAt_gaussBarrier_x {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    HasDerivAt (fun y => gaussBarrier s₀ ε κ K β t₁ x₁ (p.1, y))
    (gaussBarrierX s₀ ε K β t₁ x₁ p) p.2 := by
  have hE := (gPhi_hasDerivAt_x (β := β) (x₁ := x₁) hS).exp
  have := (hE.sub_const κ).const_mul (ε * exp (-(K * (p.1 - t₁))))
  unfold gaussBarrier gaussBarrierX
  convert this using 1

theorem hasDerivAt_gaussBarrierX_x {p : ℝ × ℝ} (hS : 0 < p.1 - t₁ + s₀) :
    HasDerivAt (fun y => gaussBarrierX s₀ ε K β t₁ x₁ (p.1, y))
    (gaussBarrierXX s₀ ε K β t₁ x₁ p) p.2 := by
  have hE := (gPhi_hasDerivAt_x (β := β) (x₁ := x₁) hS).exp
  have hξ : HasDerivAt (fun y => -((y - x₁ + β * (p.1 - t₁)) / (2 * (p.1 - t₁ + s₀))))
      (-(1 / (2 * (p.1 - t₁ + s₀)))) p.2 := by
    have h1 : HasDerivAt (fun y => y - x₁ + β * (p.1 - t₁)) 1 p.2 := by
      simpa using ((hasDerivAt_id p.2).sub_const x₁).add_const (β * (p.1 - t₁))
    exact (h1.div_const _).neg
  have := (hE.mul hξ).const_mul (ε * exp (-(K * (p.1 - t₁))))
  unfold gaussBarrierX gaussBarrierXX
  convert this using 1
  field_simp
  ring

/-- **The equation** `z_t − z_xx − β z_x + K z = 0`. -/
theorem gaussBarrier_eq (p : ℝ × ℝ) (hS : 0 < p.1 - t₁ + s₀) :
    gaussBarrierT s₀ ε κ K β t₁ x₁ p - gaussBarrierXX s₀ ε K β t₁ x₁ p - β *
    gaussBarrierX s₀ ε K β t₁ x₁ p -
      -(K * gaussBarrier s₀ ε κ K β t₁ x₁ p) = 0 := by
  have hS0 := hS.ne'
  unfold gaussBarrierT gaussBarrierXX gaussBarrierX gaussBarrier
  field_simp
  ring

end ReactionDiffusionLib.MaxPrin
