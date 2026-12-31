/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.Upper
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.LowerSmall
import ReactionDiffusionLib.LamLou.Internal.Ch02Cor.LowerLarge
import ReactionDiffusionLib.LamLou.Internal.Ch02Param.EigenSmooth

/-!
# Lam–Lou, Corollary 2.2.11 (internal)

Lam–Lou, Corollary 2.2.11 (p. 44): if `c ∈ C(Ω̄ × ℝ)` is nonconstant in `x` and `ĉ` is constant,
then (i) `∂_d λ(d₁, c) < 0` for some `d₁ > 0`, (ii) `λ(d₁, c) = λ(d₂, c)` for some `0 < d₁ < d₂`.

As in the book: with `L = −(1/|Ω|) ∫_Ω ĉ` (`= −max ĉ`, since `ĉ` is constant),
* `λ(d) < L` for every `d > 0` (Lemma 2.2.5 and Proposition 1.3.19; `lt_of_hat_const`);
* `liminf_{d→0} λ(d) ≥ L` (Lemma 2.2.8; `lower_eventually_cont`) and `liminf_{d→∞} λ(d) ≥ L`
  (Lemma 2.2.10; `lower_atTop_cont`), for continuous `c`;
* `d ↦ λ(d)` is `C^∞` on `(0, ∞)` (`Ch02Param.contDiffAt_lam`).
Then the intermediate value theorem on both sides of `d = 1` gives (ii), and the mean value
theorem on `[d_a, 1]`, with `λ(d_a) > λ(1)`, gives (i). The case `N = 0` is vacuous (`Ω` is a
point, so `c` cannot be nonconstant in `x`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Cor

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal

/-- **Lam–Lou, Corollary 2.2.11** (internal form of the statement). -/
theorem cor_2_2_11 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    (hx : ∃ t : ℝ, ∃ x ∈ Ω, ∃ y ∈ Ω, c (x, t) ≠ c (y, t))
    (hhat : ∀ x ∈ Ω, ∀ y ∈ Ω, (∫ t in (0 : ℝ)..1, c (x, t)) = ∫ t in (0 : ℝ)..1, c (y, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d)) :
    (∃ d₁ : ℝ, 0 < d₁ ∧ ∃ D : ℝ, D < 0 ∧ HasDerivAt lam D d₁) ∧
      ∃ d₁ d₂ : ℝ, 0 < d₁ ∧ d₁ < d₂ ∧ lam d₁ = lam d₂ := by
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      obtain ⟨t, x, -, y, -, hne⟩ := hx
      exact absurd (by rw [Subsingleton.elim x y]) hne
    · exact h
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  set L : ℝ := -(⨍ x in Ω, ∫ t in (0 : ℝ)..1, c (x, t)) with hL
  have hlt : ∀ d : ℝ, 0 < d → lam d < L := fun d hd =>
    lt_of_hat_const hΩ hc hcper hx hhat hd (hlam d hd)
  have hdiff : ∀ d : ℝ, 0 < d → DifferentiableAt ℝ lam d := fun d hd =>
    (Ch02Param.contDiffAt_lam hN hΩ hcc hlam hd 1).differentiableAt one_ne_zero
  have hcont : ∀ a b : ℝ, 0 < a → ContinuousOn lam (Icc a b) := fun a b ha d hd =>
    (hdiff d (ha.trans_le hd.1)).continuousAt.continuousWithinAt
  have hm : lam 1 < L := hlt 1 one_pos
  set v : ℝ := (lam 1 + L) / 2 with hv
  have hsup : -sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω) = L := by
    rw [sSup_eq_average_of_const hΩ hhat]
  -- a point `d_a ∈ (0, 1)` with `v ≤ λ(d_a)`
  obtain ⟨d₀, hd₀, hsmall⟩ := lower_eventually_cont hN hΩ hc hcper hlam
    (ε := (L - lam 1) / 2) (by linarith)
  set da : ℝ := min (d₀ / 2) (1 / 2) with hda
  have hda0 : 0 < da := lt_min (by linarith) (by norm_num)
  have hda1 : da < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hdav : v ≤ lam da := by
    have h := hsmall da hda0 ((min_le_left _ _).trans_lt (by linarith))
    rw [hsup] at h
    linarith
  -- a point `d_b > 1` with `v < λ(d_b)`
  obtain ⟨db, hdb1, hdbv⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    (lower_atTop_cont hΩ hc hcper hlam (fun d hd => (hlt d hd).le)
      (δ := (L - lam 1) / 2) (by linarith))).exists
  have hdbv' : v < lam db := by
    rw [← hL] at hdbv
    linarith
  refine ⟨?_, ?_⟩
  · -- (i): the mean value theorem on `[d_a, 1]`
    obtain ⟨d₁, hd₁, hD⟩ := exists_deriv_eq_slope lam hda1 (hcont da 1 hda0)
      fun d hd => (hdiff d (hda0.trans hd.1)).differentiableWithinAt
    refine ⟨d₁, hda0.trans hd₁.1, deriv lam d₁, ?_,
      (hdiff d₁ (hda0.trans hd₁.1)).hasDerivAt⟩
    rw [hD]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  · -- (ii): the intermediate value theorem on `[d_a, 1]` and `[1, d_b]`
    obtain ⟨d₁, hd₁, hd₁v⟩ := intermediate_value_Icc' hda1.le (hcont da 1 hda0)
      ⟨by linarith, hdav⟩
    obtain ⟨d₂, hd₂, hd₂v⟩ := intermediate_value_Icc hdb1.le (hcont 1 db one_pos)
      ⟨by linarith, hdbv'.le⟩
    have hd₁ne : d₁ ≠ 1 := by
      rintro rfl
      linarith
    exact ⟨d₁, d₂, hda0.trans_le hd₁.1, (lt_of_le_of_ne hd₁.2 hd₁ne).trans_le hd₂.1,
      hd₁v.trans hd₂v.symm⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Cor

end
