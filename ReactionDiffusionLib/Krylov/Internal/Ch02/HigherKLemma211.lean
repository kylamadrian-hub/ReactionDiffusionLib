/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKBasic

/-!
# Krylov, Lemma 2.1.1 (p. 46) for every `k ≥ 0`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 46:

"**1. Lemma.** Let `k ≥ 0`, `u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` satisfy (1) in `ℝ^{d+1}_T`. Then for any
`n ∈ {0, 1, ..., k}`
`‖D^n u_t‖_{L_2(ℝ^{d+1}_T)} + ‖D^n u_xx‖_{L_2(ℝ^{d+1}_T)} + √λ ‖D^n u_x‖_{L_2(ℝ^{d+1}_T)}`
`+ λ ‖D^n u‖_{L_2(ℝ^{d+1}_T)} ≤ N(d, κ, k) ‖D^n f‖_{L_2(ℝ^{d+1}_T)}`.

Proof. One can apply the operator `D^n` to both parts of (1) and then one sees that we need only
prove the lemma for `k = 0`."

The statement is exactly that of `krylov_lemma_2_1_1`, with the definitions
`IsC1k2Witness`, `dnNorm`. Following the proof,
the `k = 0` case (`ReactionDiffusionLib.Krylov.krylov_lemma_2_1_1_c12`) is applied to each `D^α u`,
`|α| = n` (`IsC1k2Witness.isC12Witness`), and the bounds are summed in `ℓ²`; the constant is
`4 N(d, κ)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

/-- **Krylov, Lemma 2.1.1 (p. 46), every `k ≥ 0`** (the statement of
`krylov_lemma_2_1_1`). Let `κ > 0` and `k ≥ 0`. There is `N = N(d,κ,k)` such that for every
coefficient `a = a(t)` as in §2.1, every `λ > 0`, `T ∈ [−∞,∞)` and every
`u ∈ C_0^{1,k+2}(ℝ^{d+1}_T)` (derivatives `D α = D^α u`, `Dt α = ∂_t D^α u`) with
`f = u_t + Lu − λu`, and every `n ∈ {0,...,k}`:
`‖D^n u_t‖ + ‖D^n u_xx‖ + √λ‖D^n u_x‖ + λ‖D^n u‖ ≤ N‖D^n f‖` in `L_2(ℝ^{d+1}_T)`. -/
theorem krylov_lemma_2_1_1_all_k (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 < lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsC1k2Witness k (halfSpace d T) D Dt →
        (∃ R : ℝ, ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → D 0 z = 0) →
        ∀ n : ℕ, n ≤ k →
          eLpNorm (dnNorm n fun α (_ : Unit) => Dt α) 2 (volume.restrict (halfSpace d T)) +
              eLpNorm (dnNorm n fun α (c : Fin d × Fin d) =>
                D (α + Pi.single c.1 1 + Pi.single c.2 1)) 2
                (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal (Real.sqrt lam) *
                eLpNorm (dnNorm n fun α (i : Fin d) => D (α + Pi.single i 1)) 2
                  (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam *
                eLpNorm (dnNorm n fun α (_ : Unit) => D α) 2 (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) z =>
                Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
                  (lam : ℂ) * D α z) 2 (volume.restrict (halfSpace d T)) := by
  obtain ⟨N, hN⟩ := ReactionDiffusionLib.Krylov.krylov_lemma_2_1_1_c12 d hκ
  refine ⟨4 * N, fun a ha lam hlam T D Dt hD ⟨R, hR⟩ n hn => ?_⟩
  set ν := volume.restrict (halfSpace d T)
  have hms := (isOpen_halfSpace d T).measurableSet
  set A := Finset.Nat.antidiagonalTuple d n
  have hl : ∀ α ∈ A, ∑ i, α i ≤ k := fun α hα => by
    rw [Finset.Nat.mem_antidiagonalTuple.1 hα]; exact hn
  set F : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ := fun α z =>
    Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
      (lam : ℂ) * D α z with hF
  have hC0 := fun α (hα : α ∈ A) => hD.isC0On hR (hl α hα)
  have hw : ∀ α ∈ A, eLpNorm (Dt α) 2 ν +
      eLpNorm (hessNorm fun i j => D (α + Pi.single i 1 + Pi.single j 1)) 2 ν +
      ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm fun i => D (α + Pi.single i 1)) 2 ν +
      ENNReal.ofReal lam * eLpNorm (D α) 2 ν ≤ (N : ℝ≥0∞) * eLpNorm (F α) 2 ν := fun α hα =>
    hN a ha lam hlam T _ _ _ _ (hD.isC12Witness (hl α hα))
      ⟨R, hD.eq_zero_of_large hR α (by have := hl α hα; omega)⟩
  have m1 : ∀ α ∈ A, AEStronglyMeasurable (Dt α) ν := fun α hα =>
    (hC0 α hα).2.1.1.aestronglyMeasurable hms
  have m2 : ∀ α ∈ A, AEStronglyMeasurable (D α) ν := fun α hα =>
    (hC0 α hα).1.1.aestronglyMeasurable hms
  have m3 : ∀ α ∈ A, ∀ i : Fin d, AEStronglyMeasurable (D (α + Pi.single i 1)) ν :=
    fun α hα i => ((hC0 α hα).2.2.1 i).1.aestronglyMeasurable hms
  have m4 : ∀ α ∈ A, ∀ c : Fin d × Fin d,
      AEStronglyMeasurable (D (α + Pi.single c.1 1 + Pi.single c.2 1)) ν :=
    fun α hα c => ((hC0 α hα).2.2.2 c.1 c.2).1.aestronglyMeasurable hms
  have m5 : ∀ α ∈ A, AEStronglyMeasurable (F α) ν := fun α hα =>
    (aestronglyMeasurable_parabolic (lam := lam) ha (hC0 α hα).1 (hC0 α hα).2.1
      (hC0 α hα).2.2.2).2
  have eF := eLpNorm_dnNorm_sq (μ := ν) (V := fun α (_ : Unit) => F α) n
    fun α hα _ => m5 α hα
  have eU : ∀ α ∈ A, eLpNorm (fun z => Real.sqrt (∑ _c : Unit, ‖F α z‖ ^ 2)) 2 ν =
      eLpNorm (F α) 2 ν := fun α hα => eLpNorm_sqrt_sum_unit (m5 α hα)
  rw [Finset.sum_congr rfl fun α hα => by rw [eU α hα]] at eF
  have b1 : 1 * eLpNorm (dnNorm n fun α (_ : Unit) => Dt α) 2 ν ≤
      (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν := by
    refine mul_le_mul_of_sq_sum (X := fun α => eLpNorm (Dt α) 2 ν) ?_ eF fun α hα => ?_
    · rw [eLpNorm_dnNorm_sq n fun α hα _ => m1 α hα]
      exact Finset.sum_congr rfl fun α hα => by rw [eLpNorm_sqrt_sum_unit (m1 α hα)]
    · rw [one_mul]; exact (le_self_add.trans le_self_add).trans (le_self_add.trans (hw α hα))
  have hh : ∀ α : Fin d → ℕ, hessNorm (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) = fun z =>
      Real.sqrt (∑ c : Fin d × Fin d, ‖D (α + Pi.single c.1 1 + Pi.single c.2 1) z‖ ^ 2) :=
    fun α => by funext z; simp only [hessNorm, Fintype.sum_prod_type]
  have b2 : 1 * eLpNorm (dnNorm n fun α (c : Fin d × Fin d) =>
        D (α + Pi.single c.1 1 + Pi.single c.2 1)) 2 ν ≤
      (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν := by
    refine mul_le_mul_of_sq_sum (eLpNorm_dnNorm_sq n fun α hα c => m4 α hα c) eF
      fun α hα => ?_
    rw [one_mul, ← hh α]
    exact (le_add_self.trans le_self_add).trans (le_self_add.trans (hw α hα))
  have b3 : ENNReal.ofReal (Real.sqrt lam) *
      eLpNorm (dnNorm n fun α (i : Fin d) => D (α + Pi.single i 1)) 2 ν ≤
      (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν :=
    mul_le_mul_of_sq_sum (X := fun α => eLpNorm (gradNorm fun i => D (α + Pi.single i 1)) 2 ν)
      (eLpNorm_dnNorm_sq n fun α hα i => m3 α hα i) eF
      fun α hα => le_add_self.trans (le_self_add.trans (hw α hα))
  have b4 : ENNReal.ofReal lam * eLpNorm (dnNorm n fun α (_ : Unit) => D α) 2 ν ≤
      (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν := by
    refine mul_le_mul_of_sq_sum (X := fun α => eLpNorm (D α) 2 ν) ?_ eF
      fun α hα => le_add_self.trans (hw α hα)
    rw [eLpNorm_dnNorm_sq n fun α hα _ => m2 α hα]
    exact Finset.sum_congr rfl fun α hα => by rw [eLpNorm_sqrt_sum_unit (m2 α hα)]
  rw [one_mul] at b1 b2
  calc _ ≤ (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν +
        (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν +
        (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν +
        (N : ℝ≥0∞) * eLpNorm (dnNorm n fun α (_ : Unit) => F α) 2 ν :=
        add_le_add (add_le_add (add_le_add b1 b2) b3) b4
    _ = _ := by push_cast; ring

end ReactionDiffusionLib.Krylov.HigherK

end
