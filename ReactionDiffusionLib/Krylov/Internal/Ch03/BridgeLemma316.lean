/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.BridgeFiltration
public import ReactionDiffusionLib.Krylov.Internal.Ch03.Stopping

/-!
# Krylov, Lemma 3.1.6 for the public (complex) filtration of partitions

For `f : Ω → ℂ` with `f ≥ 0` (the order of `ℂ`) the averages `f|_n`, `f|_τ` are the real
averages of `Re f`, and `|f| = Re f`. This reduces the public form of Lemma 3.1.6 to the internal
real one (`IsFiltrationOfPartitionsR.lemma_3_1_6_i`, `lemma_3_1_6_ii`), with
`τ = firstExceed μ C |g| λ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ComplexOrder

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : ℤ → Set (Set Ω)}

omit [MeasurableSpace Ω] in
/-- A complex function `f ≥ 0` is the complex form of its real part. -/
theorem eq_ofReal_re_of_nonneg {f : Ω → ℂ} (hf0 : 0 ≤ f) :
    f = fun y => ((f y).re : ℂ) :=
  funext fun y => Complex.ext rfl (by simpa using ((Complex.nonneg_iff.1 (hf0 y)).2).symm)

omit [MeasurableSpace Ω] in
theorem re_nonneg_of_nonneg {f : Ω → ℂ} (hf0 : 0 ≤ f) : 0 ≤ fun y => (f y).re :=
  fun y => (Complex.nonneg_iff.1 (hf0 y)).1

theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

theorem condAvgR_nonneg {f : Ω → ℝ} (hf0 : 0 ≤ f) (n : ℤ) (x : Ω) :
    0 ≤ condAvgR μ C f n x :=
  average_nonneg hf0

theorem stopAvgR_nonneg {f : Ω → ℝ} (hf0 : 0 ≤ f) (τ : Ω → WithTop ℤ) (x : Ω) :
    0 ≤ stopAvgR μ C f τ x := by
  unfold stopAvgR
  split_ifs
  · exact hf0 x
  · exact condAvgR_nonneg hf0 _ x

/-- For `f ≥ 0`, `f|_τ = (Re f)|_τ`. -/
theorem stopAvg_eq_ofReal {f : Ω → ℂ} (hf0 : 0 ≤ f) (τ : Ω → WithTop ℤ) (x : Ω) :
    stopAvg μ C f τ x = (stopAvgR μ C (fun y => (f y).re) τ x : ℂ) := by
  rw [stopAvg_eq_stopAvgV, ← stopAvgV_ofReal, ← eq_ofReal_re_of_nonneg hf0]

/-- For `g ≥ 0`, `g|_n = (Re g)|_n`. -/
theorem condAvg_eq_ofReal {g : Ω → ℂ} (hg0 : 0 ≤ g) (n : ℤ) (x : Ω) :
    condAvg μ C g n x = (condAvgR μ C (fun y => (g y).re) n x : ℂ) := by
  rw [condAvg_eq_condAvgV, ← condAvgV_ofReal, ← eq_ofReal_re_of_nonneg hg0]

omit [MeasurableSpace Ω] in
theorem enorm_eq_ofReal_re {g : Ω → ℂ} (hg0 : 0 ≤ g) :
    (fun y => ‖g y‖ₑ) = fun y => ENNReal.ofReal (g y).re := by
  funext y
  conv_lhs => rw [eq_ofReal_re_of_nonneg hg0]
  exact enorm_ofReal_of_nonneg (re_nonneg_of_nonneg hg0 y)

variable {L : Set (Ω → ℂ)} {N₀ : ℝ≥0}

/-- **Krylov, Lemma 3.1.6 (i), (ii) (pp. 75–76)** for the public filtration of partitions. -/
theorem IsFiltrationOfPartitions.lemma_3_1_6 (hC : IsFiltrationOfPartitions μ L C N₀) :
    (∀ f : Ω → ℂ, (∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn f A μ) → 0 ≤ f →
      ∀ τ : Ω → WithTop ℤ, IsStoppingTime C τ →
        ∫⁻ x in {x | τ x ≠ ⊤}, ‖stopAvg μ C f τ x‖ₑ ∂μ =
            ∫⁻ x in {x | τ x ≠ ⊤}, ‖f x‖ₑ ∂μ ∧
          ∫⁻ x, ‖stopAvg μ C f τ x‖ₑ ∂μ = ∫⁻ x, ‖f x‖ₑ ∂μ) ∧
    ∀ g : Ω → ℂ, Integrable g μ → 0 ≤ g → ∀ lam : ℝ, 0 < lam →
      ∃ τ : Ω → WithTop ℤ,
        (∀ x, (τ x = ⊤ ∧ ∀ n : ℤ, ¬ (lam : ℂ) < condAvg μ C g n x) ∨
          ∃ n : ℤ, τ x = n ∧ IsLeast {m : ℤ | (lam : ℂ) < condAvg μ C g m x} n) ∧
        IsStoppingTime C τ ∧
        (∀ x, τ x ≠ ⊤ → 0 ≤ stopAvg μ C g τ x ∧ stopAvg μ C g τ x ≤ ((N₀ * lam : ℝ) : ℂ)) ∧
        μ {x | τ x ≠ ⊤} ≤ (ENNReal.ofReal lam)⁻¹ * ∫⁻ x in {x | τ x ≠ ⊤}, ‖g x‖ₑ ∂μ := by
  have h := hC.toR
  refine ⟨fun f hf hf0 τ hτ => ?_, fun g hg hg0 lam hlam => ?_⟩
  · have hfr : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn (fun y => (f y).re) A μ :=
      fun A hA hA' => (hf A hA hA').re
    have hst : ∀ x, ‖stopAvg μ C f τ x‖ₑ =
        ENNReal.ofReal (stopAvgR μ C (fun y => (f y).re) τ x) := fun x => by
      rw [stopAvg_eq_ofReal hf0]
      exact enorm_ofReal_of_nonneg (stopAvgR_nonneg (re_nonneg_of_nonneg hf0) τ x)
    simp_rw [hst]
    rw [enorm_eq_ofReal_re hf0]
    exact h.lemma_3_1_6_i hτ hfr (re_nonneg_of_nonneg hf0)
  · set gr : Ω → ℝ := fun y => (g y).re with hgr
    have hgr0 : 0 ≤ gr := re_nonneg_of_nonneg hg0
    have hgri : ∀ A, MeasurableSet A → μ A < ∞ → IntegrableOn gr A μ :=
      fun A _ _ => hg.re.integrableOn
    have hgE := enorm_eq_ofReal_re hg0
    have hl0 : ENNReal.ofReal lam ≠ 0 := (ENNReal.ofReal_pos.2 hlam).ne'
    set τ := firstExceed μ C (fun y => ‖g y‖ₑ) (ENNReal.ofReal lam) with hτdef
    -- `λ < g|_m(x)` in `ℂ` iff `λ < |g||_m(x)` in `[0, ∞]`.
    have hiff : ∀ m x, (lam : ℂ) < condAvg μ C g m x ↔
        ENNReal.ofReal lam < cellLAvg μ C (fun y => ‖g y‖ₑ) m x := fun m x => by
      rw [condAvg_eq_ofReal hg0, Complex.real_lt_real, hgE, ← h.ofReal_condAvg hgri hgr0,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le]
    have hbdd : ∀ x, ∃ N : ℤ, ∀ m ≤ N,
        cellLAvg μ C (fun y => ‖g y‖ₑ) m x ≤ ENNReal.ofReal lam := fun x =>
      exists_bdd_of_tendsto (h.tendsto_cellLAvg_of_lintegral_ne_top hg.2.ne x) hl0
    obtain ⟨hstop, hle, hmeas⟩ := h.lemma_3_1_6_ii (g := fun y => ‖g y‖ₑ) hl0
      ENNReal.ofReal_ne_top
    refine ⟨τ, fun x => ?_, hstop, fun x hx => ?_, hmeas⟩
    · by_cases hx : τ x = ⊤
      · refine Or.inl ⟨hx, fun n hn => ?_⟩
        exact ((firstExceed_ne_top_iff (hbdd x)).2 ⟨n, (hiff n x).1 hn⟩) hx
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hx
        obtain ⟨h1, h2⟩ := firstExceed_eq_coe_iff.1 hn.symm
        refine Or.inr ⟨n, hn.symm, (hiff n x).2 h1, fun m hm => ?_⟩
        by_contra hlt
        exact (h2 m (lt_of_not_ge hlt)).not_gt ((hiff m x).1 hm)
    · have hr0 : 0 ≤ stopAvgR μ C gr τ x := stopAvgR_nonneg hgr0 τ x
      rw [stopAvg_eq_ofReal hg0, Complex.zero_le_real, Complex.real_le_real]
      refine ⟨hr0, ?_⟩
      have hb : cellLAvgAt μ C (fun y => ‖g y‖ₑ) (τ x) x ≤ N₀ * ENNReal.ofReal lam := hle x hx
      have e2 : cellLAvgAt μ C (fun y => ‖g y‖ₑ) (τ x) x =
          cellLAvgAt μ C (fun y => ENNReal.ofReal (gr y)) (τ x) x :=
        congrArg (fun G => cellLAvgAt μ C G (τ x) x) hgE
      rw [e2, ← h.ofReal_stopAvg hgri hgr0 τ x] at hb
      rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_coe_nnreal]
      exact hb

end ReactionDiffusionLib.Krylov

end
