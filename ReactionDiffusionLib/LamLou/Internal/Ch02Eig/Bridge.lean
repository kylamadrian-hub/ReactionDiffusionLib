/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.NoMax
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Periodic strong solutions as class solutions of the evolution operator (internal)

* `strongSol_symmT`: on a set `Q` with `volume.restrict (interior Q) = volume.restrict Q`, a
  strong solution for `a` is one for the symmetric part `symmT a` (the weak Hessian is
  symmetric).
* `exists_bc_eq_zero`: the boundary sub- and supersolution conditions of
  `IsPeriodicParabolicStrongSolution` give one continuous gradient with `B u = 0`.
* `isEvolSol_timeComb`: if `u₁, u₂` are periodic strong solutions with right sides `f₁, f₂` and
  `m₁, m₂ ∈ C^∞(ℝ)` satisfy `m₁ f₁ + m₁' u₁ + m₂ f₂ + m₂' u₂ = 0` on `Ω × (0, T]`, then
  `m₁(t) u₁ + m₂(t) u₂` is a class solution (`IsEvolSol`, right side `0`) on `[0, T]` for
  `symmT a, b, c` and any boundary coefficients equal to `p, p⁰` on `∂Ω × ℝ`. Applied with
  `m₁ = e^{−μ t}`, `m₂ = 0` to eigenfunctions, and with `m₂ = −t e^{−λ t}` to generalised
  eigenfunctions.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Symmetric part in the equation** (see the module docstring). -/
theorem strongSol_symmT {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hQ : volume.restrict (interior Q) = volume.restrict Q) {f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q (symmT a) b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, ?_⟩
  have hs : ∀ᵐ X ∂(volume.restrict Q), ∀ i j, uxx i j X = uxx j i X := by
    rw [← hQ]
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    filter_upwards [hW.uxx_symm_interior i j] with X hX
    simpa using hX
  filter_upwards [heq, hs] with X hX hsX
  rw [sum_symmT_mul a X (M := fun i j => uxx i j X) hsX]
  exact hX

/-- The sum of two strong solutions. -/
theorem strongSol_add {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {f₁ f₂ u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h₁ : LamLou.IsParabolicStrongSolution q Q a b c f₁ u₁)
    (h₂ : LamLou.IsParabolicStrongSolution q Q a b c f₂ u₂) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun X => f₁ X + f₂ X) (fun X => u₁ X + u₂ X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h₁
  obtain ⟨vt, vx, vxx, hW', heq'⟩ := h₂
  refine ⟨fun X => ut X + vt X, fun i X => ux i X + vx i X, fun i j X => uxx i j X + vxx i j X,
    Ch01Huska.isW21pSobolev_add hW hW', ?_⟩
  filter_upwards [heq, heq'] with X hX hX'
  rw [← hX, ← hX']
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- A strong solution with right side `f` is one with any right side equal to `f` on `Q`. -/
theorem strongSol_congr_rhs {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)} (hQ : MeasurableSet Q)
    {f g u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hfg : ∀ X ∈ Q, f X = g X)
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b c g u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [heq, ae_restrict_mem hQ] with X hX hXQ
  rw [hX, hfg X hXQ]

/-- **One gradient with `B u = 0`**: from the boundary sub- and supersolution conditions. -/
theorem exists_bc_eq_zero {I J : Set ℝ} {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hsub : LamLou.IsParabolicClassicalBoundarySubsolution Ω I J p p0 (fun _ => 0) u)
    (hsup : LamLou.IsParabolicClassicalBoundarySupersolution Ω I J p p0 (fun _ => 0) u)
    (hJI : J ⊆ I) :
    ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
      ContinuousOn Du (closure Ω ×ˢ I) ∧
      (∀ X ∈ Ω ×ˢ I, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
      ∀ X ∈ frontier Ω ×ˢ J, Du X (p X) + p0 X * u X = 0 := by
  obtain ⟨-, Du, hDc, hDd, hBle⟩ := hsub
  obtain ⟨-, Du', hDc', hDd', hBge⟩ := hsup
  have heq : EqOn Du Du' (closure Ω ×ˢ I) := by
    have h1 : EqOn Du Du' (Ω ×ˢ I) := fun X hX => (hDd X hX).unique (hDd' X hX)
    have hcl : closure Ω ×ˢ I ⊆ closure (Ω ×ˢ I) := by
      intro X hX
      rw [closure_prod_eq]
      exact ⟨hX.1, subset_closure hX.2⟩
    exact h1.of_subset_closure hDc hDc' (prod_mono subset_closure subset_rfl) hcl
  refine ⟨Du, hDc, hDd, fun X hX => le_antisymm (hBle X hX) ?_⟩
  have hXI : X ∈ closure Ω ×ˢ I := ⟨frontier_subset_closure hX.1, hJI hX.2⟩
  have := hBge X hX
  rwa [← heq hXI] at this

/-- **Combinations of periodic strong solutions are class solutions** (see the module
docstring). -/
theorem isEvolSol_timeComb
    {pt : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X)
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h₁ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 u₁ f₁)
    (h₂ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 u₂ f₂)
    {m₁ m₂ : ℝ → ℝ} (hm₁ : ContDiff ℝ ∞ m₁) (hm₂ : ContDiff ℝ ∞ m₂)
    (hrel : ∀ X ∈ Ω ×ˢ Ioc 0 T, m₁ X.2 * f₁ X + deriv m₁ X.2 * u₁ X +
      (m₂ X.2 * f₂ X + deriv m₂ X.2 * u₂ X) = 0) :
    IsEvolSol Ω (symmT a) b pt c p0t 0 T (fun X => m₁ X.2 * u₁ X + m₂ X.2 * u₂ X) := by
  obtain ⟨hs₁, hsub₁, hsup₁, -⟩ := h₁
  obtain ⟨hs₂, hsub₂, hsup₂, -⟩ := h₂
  have hc₁ := hsub₁.1
  have hc₂ := hsub₂.1
  obtain ⟨D₁, hD₁c, hD₁d, hB₁⟩ := exists_bc_eq_zero hsub₁ hsup₁ Ioc_subset_Icc_self
  obtain ⟨D₂, hD₂c, hD₂d, hB₂⟩ := exists_bc_eq_zero hsub₂ hsup₂ Ioc_subset_Icc_self
  have hm₁c := hm₁.continuous
  have hm₂c := hm₂.continuous
  refine ⟨?_, fun Q' hQ'o hQ'c hQ'sub => ?_, ?_⟩
  · exact ((hm₁c.comp continuous_snd).continuousOn.mul hc₁).add
      ((hm₂c.comp continuous_snd).continuousOn.mul hc₂)
  · have hQ'Q : Q' ⊆ Ω ×ˢ Ioc 0 T := fun X hX => by
      have := hQ'sub (subset_closure hX)
      exact ⟨this.1, this.2.1, this.2.2.le⟩
    have hQ'I : Q' ⊆ univ ×ˢ Icc 0 T := fun X hX =>
      ⟨trivial, (hQ'Q hX).2.1.le, (hQ'Q hX).2.2⟩
    have hfin : volume Q' ≠ ⊤ :=
      (hQ'c.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    have hq : (1 : ℝ) < (N : ℝ) + 2 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hr : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
    have e₁ := strongSol_timeMul hQ'I hm₁ (strongSol_restrict hQ'Q hfin hr (hs₁ _ hq))
    have e₂ := strongSol_timeMul hQ'I hm₂ (strongSol_restrict hQ'Q hfin hr (hs₂ _ hq))
    have e := strongSol_add e₁ e₂
    have e' := strongSol_congr_rhs hQ'o.measurableSet (g := fun _ => 0)
      (fun X hX => hrel X (hQ'Q hX)) e
    exact strongSol_symmT (by rw [hQ'o.interior_eq]) e'
  · refine ⟨fun X => m₁ X.2 • D₁ X + m₂ X.2 • D₂ X, ?_, fun X hX => ?_, fun X hX => ?_⟩
    · have hI : closure Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T :=
        prod_mono subset_rfl Ioc_subset_Icc_self
      exact (((hm₁c.comp continuous_snd).continuousOn.smul (hD₁c.mono hI))).add
        ((hm₂c.comp continuous_snd).continuousOn.smul (hD₂c.mono hI))
    · have hX' : X ∈ Ω ×ˢ Icc 0 T := ⟨hX.1, Ioc_subset_Icc_self hX.2⟩
      exact ((hD₁d X hX').const_mul (m₁ X.2)).add ((hD₂d X hX').const_mul (m₂ X.2))
    · obtain ⟨hp1, hp2⟩ := hpt X ⟨hX.1, trivial⟩
      have h1 := hB₁ X hX
      have h2 := hB₂ X hX
      simp only [add_apply, smul_apply, smul_eq_mul,
        hp1, hp2]
      linear_combination m₁ X.2 * h1 + m₂ X.2 * h2

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
