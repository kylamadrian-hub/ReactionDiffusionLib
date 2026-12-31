/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.SolAlg
public import ReactionDiffusionLib.LamLou.Ch04.AdjointDivParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsDivAdjointBundle
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Time translates of the adjoint bundle (time-independent coefficients)

* `adjointDivParabolicOp_shift`: for coefficients `a, b` independent of `t` on `Ω̄`, the adjoint
  operator commutes with time translation at points of `Ω`;
* `shift_adjointBundle`: if moreover `p⁰` is independent of `t`, `φ(·, t + s) = φ(·, t)` on `Ω̄`
  and `H` is constant, then `ψ(·, · + s)` is again an adjoint bundle of `(φ, H)`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Time translates** of the adjoint operator for time-independent coefficients. -/
theorem adjointDivParabolicOp_shift {Ω : Set E} (hΩo : IsOpen Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (θ : E × ℝ → ℝ) (s : ℝ) {X : E × ℝ} (hX : X.1 ∈ Ω) :
    adjointDivParabolicOp a b (fun Y => θ (Y.1, Y.2 + s)) X =
      adjointDivParabolicOp a b θ (X.1, X.2 + s) := by
  have hab : ∀ y ∈ closure Ω, a (y, X.2) = a (y, X.2 + s) ∧ b (y, X.2) = b (y, X.2 + s) :=
    fun y hy => by
      obtain ⟨h1, h2, -⟩ := hat y hy X.2
      obtain ⟨h1', h2', -⟩ := hat y hy (X.2 + s)
      exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩
  have hd : deriv (fun r => θ (X.1, r + s)) X.2 = deriv (fun r => θ (X.1, r)) (X.2 + s) :=
    deriv_comp_add_const (fun r => θ (X.1, r)) s X.2
  have h1 : ∀ j, fderiv ℝ (fun y => ∑ i, a (y, X.2) i j *
      fderiv ℝ (fun z => θ (z, X.2 + s)) y (EuclideanSpace.single i 1)) X.1 =
      fderiv ℝ (fun y => ∑ i, a (y, X.2 + s) i j *
        fderiv ℝ (fun z => θ (z, X.2 + s)) y (EuclideanSpace.single i 1)) X.1 := fun j => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hΩo.mem_nhds hX] with y hy
    simp only [(hab y (subset_closure hy)).1]
  have hb : b X = b (X.1, X.2 + s) := (hab X.1 (subset_closure hX)).2
  simp only [adjointDivParabolicOp]
  rw [hd]
  simp only [h1, hb]

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}

/-- **Time translates of the adjoint bundle** are adjoint bundles of the same `(φ, H)` when the
coefficients are time-independent, `φ` is time-independent on `Ω̄` and `H` is constant. -/
theorem shift_adjointBundle (hΩ : IsSmoothConnectedDomain Ω)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    (hφt : ∀ s t : ℝ, ∀ x ∈ closure Ω, φ (x, t + s) = φ (x, t)) (hHc : ∀ t, H t = H 0)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) (s : ℝ) :
    IsDivAdjointBundle Ω a b c p0 φ H (fun X => ψ (X.1, X.2 + s)) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨hC, heq, ⟨Dψ, hDψc, hDψ, hbc⟩, hnorm, hpos⟩ := h419
  have hsh : Continuous fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ) := by fun_prop
  have hm : MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ)) (closure Ω ×ˢ univ)
      (closure Ω ×ˢ univ) := fun X hX => ⟨hX.1, mem_univ _⟩
  refine ⟨isC21UpToBoundary_shift hC s, fun X hX => ?_,
    ⟨fun X => Dψ (X.1, X.2 + s), hDψc.comp hsh.continuousOn hm,
      fun X hX => hDψ (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩, fun X hX => ?_⟩, fun t => ?_,
    fun X hX => hpos (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩⟩
  · rw [adjointDivParabolicOp_shift hΩo hat ψ s hX.1, heq (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩]
    have hc : c (X.1, X.2 + s) = c X := by
      rw [(hat X.1 (subset_closure hX.1) (X.2 + s)).2.2, (hat X.1 (subset_closure hX.1) X.2).2.2]
    rw [hc, hHc (X.2 + s), hHc X.2]
  · have h := hbc (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩
    have hx : X.1 ∈ closure Ω := frontier_subset_closure hX.1
    have ha : a (X.1, X.2 + s) = a X := by
      rw [(hat X.1 hx (X.2 + s)).1, (hat X.1 hx X.2).1]
    have hp : p0 (X.1, X.2 + s) = p0 X := by
      rw [hp0t X.1 hX.1 (X.2 + s), hp0t X.1 hX.1 X.2]
    rw [ha, hp] at h
    exact h
  · rw [← hnorm (t + s)]
    refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
    simp only [hφt s t x (subset_closure hx)]

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
