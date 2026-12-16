/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKBasic
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_2_12Solv

/-!
# Krylov, Theorem 2.2.12 for every `k ≥ 0`: estimate (10) and uniqueness

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §2, p. 56:

"**12. Theorem.** Let `λ > 0` and let `L` be the operator from Section 1, `k ≥ 0`,
`f ∈ W^{0,k}_2(ℝ^{d+1}_T)`. Then there exists a unique solution `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` of
equation (1.1). Furthermore, for any `u ∈ W^{1,k+2}_2(ℝ^{d+1}_T)` and `λ ≥ 0` we have
`‖u_t‖_{W^{0,k}_2(ℝ^{d+1}_T)} + ‖u_xx‖_{W^{0,k}_2(ℝ^{d+1}_T)} + λ‖u‖_{W^{0,k}_2(ℝ^{d+1}_T)}`
`≤ N(d, κ, k) ‖u_t + Lu − λu‖_{W^{0,k}_2(ℝ^{d+1}_T)}`. (10)

Proof. Estimate (10) follows immediately for `λ > 0` from Lemma 1.1 and the definition of
`W^{0,k}_2(ℝ^{d+1}_T)`. For `λ = 0` we get it by continuity."

The statements are those of part (ii) and of the uniqueness in part (i) of
`krylov_thm_2_2_12`, with the definitions `IsW1k2pSobolev`, `w0kNorm`.
(10) is proved by applying the `k = 0` estimate
(`krylov_thm_2_2_12_estimate`, which includes `λ = 0`) to `D^α u ∈ W^{1,2}_2` for each
`|α| ≤ k` (`IsW1k2pSobolev.isW12pSobolev`) and summing; the constant is `N(d, κ)`. Uniqueness
follows from the `k = 0` case. The existence part for `k ≥ 1` is not proved here.

Theorem 2.2.8 (p. 54) is printed for `W^{1,2}_2` only; its `k ≥ 0` estimate is the case `L = Δ`
(`krylov_thm_2_2_8_estimate_all_k`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Krylov, Theorem 2.2.12 (p. 56), estimate (10), every `k ≥ 0`** (part (ii) of
`krylov_thm_2_2_12`). There is `N = N(d, κ, k)` such that (10) holds for every coefficient `a`
as in §2.1, every `λ ≥ 0`, `T ∈ [−∞, ∞)` and `u = D 0 ∈ W^{1,k+2}_2(ℝ^{d+1}_T)`. -/
theorem krylov_thm_2_2_12_estimate_all_k (d : ℕ) {κ : ℝ} (hκ : 0 < κ) (k : ℕ) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ lam : ℝ, 0 ≤ lam →
      ∀ (T : WithBot ℝ) (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
        IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
        w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => Dt α) +
            w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (c : Fin d × Fin d) =>
              D (α + Pi.single c.1 1 + Pi.single c.2 1)) +
            ENNReal.ofReal lam *
              w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => D α) ≤
          (N : ℝ≥0∞) * w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) z =>
            Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (α + Pi.single i 1 + Pi.single j 1) z -
              (lam : ℂ) * D α z) := by
  obtain ⟨N, hN⟩ := ReactionDiffusionLib.Krylov.krylov_thm_2_2_12_estimate d hκ
  refine ⟨N, fun a ha lam hlam T D Dt hU => ?_⟩
  set ν := volume.restrict (halfSpace d T)
  simp only [w0kNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun α hα => ?_
  have hαk : ∑ i, α i ≤ k := by
    rw [Finset.Nat.mem_antidiagonalTuple.1 hα]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hw := hN a ha lam hlam T _ _ _ _ (hU.isW12pSobolev hαk)
  have h1 := hU.isW12pSobolev hαk
  have mD : AEStronglyMeasurable (D α) ν := h1.1.aestronglyMeasurable
  have mDt : AEStronglyMeasurable (Dt α) ν := h1.2.1.aestronglyMeasurable
  have mF : AEStronglyMeasurable (fun z => Dt α z + ∑ i, ∑ j, (a z.1 i j : ℂ) *
      D (α + Pi.single i 1 + Pi.single j 1) z - (lam : ℂ) * D α z) ν :=
    (mDt.add (aestronglyMeasurable_modelOp ha fun i j =>
      (h1.2.2.2.1 i j).aestronglyMeasurable)).sub (aestronglyMeasurable_const.mul mD)
  have hh : hessNorm (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) = fun z =>
      Real.sqrt (∑ c : Fin d × Fin d, ‖D (α + Pi.single c.1 1 + Pi.single c.2 1) z‖ ^ 2) := by
    funext z; simp only [hessNorm, Fintype.sum_prod_type]
  rw [eLpNorm_sqrt_sum_unit mD, eLpNorm_sqrt_sum_unit mDt, eLpNorm_sqrt_sum_unit mF, ← hh]
  exact hw

/-- **Krylov, Theorem 2.2.12 (p. 56), uniqueness, every `k ≥ 0`** (the uniqueness in part (i)
of `krylov_thm_2_2_12`): for `λ > 0`, two solutions `D 0, D' 0 ∈ W^{1,k+2}_2` of
`u_t + Lu − λu = f` coincide almost everywhere. -/
theorem krylov_thm_2_2_12_unique_all_k {κ : ℝ} (hκ : 0 < κ) (k : ℕ)
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {lam : ℝ} (hlam : 0 < lam)
    {T : WithBot ℝ} {f : ℝ × (Fin d → ℝ) → ℂ}
    (D Dt D' Dt' : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ)
    (hU : IsW1k2pSobolev 2 k (halfSpace d T) D Dt)
    (hU' : IsW1k2pSobolev 2 k (halfSpace d T) D' Dt')
    (hf : ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      Dt 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D (Pi.single i 1 + Pi.single j 1) z -
        (lam : ℂ) * D 0 z = f z)
    (hf' : ∀ᵐ z ∂(volume.restrict (halfSpace d T)),
      Dt' 0 z + ∑ i, ∑ j, (a z.1 i j : ℂ) * D' (Pi.single i 1 + Pi.single j 1) z -
        (lam : ℂ) * D' 0 z = f z) :
    D' 0 =ᵐ[volume.restrict (halfSpace d T)] D 0 := by
  have h0 : ∑ i, (0 : Fin d → ℕ) i ≤ k := by simp
  have e : ∀ i j : Fin d, (0 : Fin d → ℕ) + Pi.single i 1 + Pi.single j 1 =
      Pi.single i 1 + Pi.single j 1 := fun i j => by rw [zero_add]
  have hW := hU.isW12pSobolev h0
  have hW' := hU'.isW12pSobolev h0
  simp only [e] at hW hW'
  exact (ae_eq_of_solutions hκ ha hlam hW' hW hf' hf)

/-- **Krylov, Theorem 2.2.8 (p. 54), estimate (5), in `W^{1,k+2}_2` for every `k ≥ 0`** (the
case `L = Δ` of Theorem 2.2.12 (10)); `N` is independent of `λ` and `u`. -/
theorem krylov_thm_2_2_8_estimate_all_k (d k : ℕ) :
    ∃ N : ℝ≥0, ∀ lam : ℝ, 0 ≤ lam → ∀ (T : WithBot ℝ)
      (D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ),
      IsW1k2pSobolev 2 k (halfSpace d T) D Dt →
      w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => Dt α) +
          w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (c : Fin d × Fin d) =>
            D (α + Pi.single c.1 1 + Pi.single c.2 1)) +
          ENNReal.ofReal lam *
            w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) => D α) ≤
        (N : ℝ≥0∞) * w0kNorm 2 k (volume.restrict (halfSpace d T)) (fun α (_ : Unit) z =>
          Dt α z + ∑ i, D (α + Pi.single i 1 + Pi.single i 1) z - (lam : ℂ) * D α z) := by
  obtain ⟨N, hN⟩ := krylov_thm_2_2_12_estimate_all_k d (by norm_num : (0 : ℝ) < 1 / 2) k
  refine ⟨N, fun lam hlam T D Dt hU => ?_⟩
  have h := hN _ isCh4Coeff_one lam hlam T D Dt hU
  have e : ∀ (α : Fin d → ℕ) (z : ℝ × (Fin d → ℝ)), ∑ i, ∑ j,
      (((fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) z.1 i j : ℝ) : ℂ) *
        D (α + Pi.single i 1 + Pi.single j 1) z = ∑ i, D (α + Pi.single i 1 + Pi.single i 1) z :=
    fun α z => modelOp_one (fun i j => D (α + Pi.single i 1 + Pi.single j 1)) z
  simp only [e] at h
  exact h

end ReactionDiffusionLib.Krylov.HigherK

end
