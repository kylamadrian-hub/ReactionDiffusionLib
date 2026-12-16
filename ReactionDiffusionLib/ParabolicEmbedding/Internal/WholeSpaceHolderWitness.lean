/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsC12BarWitness
public import ReactionDiffusionLib.ParabolicSobolev.Internal.Box
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ReactionDiffusionLib.ParabolicEmbedding.Internal.WholeSpaceHolderBox
import ReactionDiffusionLib.ParabolicSobolev.Internal.GradHolder
import ReactionDiffusionLib.ParabolicSobolev.Internal.HolderValue

/-!
# Parabolic Hölder estimate of order `m = 2 − (d+2)/p < 1` for `C^{1,2}` functions (internal)

For `(d+2)/2 < p < d+2` and `m = 2 − (d+2)/p ∈ (0, 1)`, every `v ∈ C^{1,2}(ℝ̄^{d+1})` (Krylov's
class, time first) whose derivatives `∂_t v`, `D_i v`, `D_i D_k v` have `L_p` norms at most `S`
satisfies `|v z − v w| ≤ C(d, p) S r^m` for `z, w` in a box `B(c, r)`, `r ≤ 1`
(`exists_witness_holder_bound`).

Proof (`β = m − 1 < 0`):
* the mean oscillation of `D_j v` over `B(c, r)` is at most `C S r^β` (Krylov, Lemma 4.2.2 (3);
  `setAverage_osc_pbox_grad_le`, which holds for every `p ≥ 1`);
* comparison of averages over `B(c, ρ) ⊆ B(c, 2ρ) ⊆ …` (`norm_setAverage_pbox_le_of_osc`)
  gives the Morrey bound `∫_{B(c,ρ)} |D_j v| ≤ C S ρ^{d+2+β}` for `ρ ≤ 1`;
* the Poincaré inequality on boxes (Krylov, Lemma 4.2.2 (4)) and Hölder's inequality for
  `∂_t v` give the mean oscillation bound `⨍_{B(c,ρ)} |v − v_B| ≤ C S ρ^m`;
* the Campanato estimate (Krylov, Exercise 10.1.9) gives the pointwise bound.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Lemma 4.2.2, Exercises 10.1.9, 10.1.14.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set ReactionDiffusionLib.ParabolicSobolev ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- The exponent algebra of the value oscillation: with `e = (ρ^{d+2})^{−1/p}`, the explicit
Poincaré bound equals `ρ² e (S + 2 |B_1| d ℓ S)`. -/
private theorem value_osc_bound_eq {p ρ B S ℓ : ℝ} (hρ : 0 < ρ) :
    (ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (ρ ^ 2 * ρ ^ 2 *
        ((ρ ^ (d + 2)) ^ (1 - 1 / p) * S)) + ρ ^ 2 * (2 * ρ ^ d * (B * ρ *
        (d * (ρ ^ (d + 2) * (ℓ * S * (ρ ^ (1 - (d + 2 : ℝ) / p))))))))) =
      ρ ^ (2 - (d + 2 : ℝ) / p) * ((1 + 2 * B * d * ℓ) * S) := by
  have hA : 0 < ρ ^ (d + 2) := by positivity
  set e := (ρ ^ (d + 2)) ^ (-1 / p) with hedef
  have he : (ρ ^ (d + 2)) ^ (1 - 1 / p) = ρ ^ (d + 2) * e := by
    rw [hedef, show (1 - 1 / p) = 1 + (-1 / p) by ring, Real.rpow_add hA, Real.rpow_one]
  have hβ : ρ ^ (1 - (d + 2 : ℝ) / p) = ρ * e := by
    rw [show (1 - (d + 2 : ℝ) / p) = 1 + ((d + 2 : ℕ) : ℝ) * (-1 / p) by push_cast; ring,
      Real.rpow_add hρ, Real.rpow_one, Real.rpow_mul hρ.le, Real.rpow_natCast]
  have hm : ρ ^ (2 - (d + 2 : ℝ) / p) = ρ ^ 2 * e := by
    rw [show (2 - (d + 2 : ℝ) / p) = (2 : ℕ) + ((d + 2 : ℕ) : ℝ) * (-1 / p) by push_cast; ring,
      Real.rpow_add hρ, Real.rpow_natCast, Real.rpow_mul hρ.le, Real.rpow_natCast]
  rw [he, hβ, hm]
  field_simp
  ring

/-- **Hölder estimate of order `m = 2 − (d+2)/p ∈ (0, 1)` for `C^{1,2}(ℝ̄^{d+1})`.** For
`(d+2)/2 < p < d+2` there is `C = C(d, p)` such that for every `v ∈ C^{1,2}(ℝ̄^{d+1})` whose
derivatives `∂_t v`, `D_i v`, `D_i D_k v` lie in `L_p` with norms at most `S`,
`|v z − v w| ≤ C S r^m` for `z, w ∈ B(c, r)`, `0 < r ≤ 1`. -/
theorem exists_witness_holder_bound {p : ℝ} (hpl : ((d : ℝ) + 2) / 2 < p)
    (hpu : p < (d : ℝ) + 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v vt : ℝ × (Fin d → ℝ) → ℂ) (vx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ), IsC12BarWitness univ v vt vx vxx →
      MemLp vt (ENNReal.ofReal p) volume → (∀ i, MemLp (vx i) (ENNReal.ofReal p) volume) →
      (∀ i k, MemLp (vxx i k) (ENNReal.ofReal p) volume) → ∀ S : ℝ,
      (eLpNorm vt (ENNReal.ofReal p) volume).toReal ≤ S →
      (∀ i, (eLpNorm (vx i) (ENNReal.ofReal p) volume).toReal ≤ S) →
      (∀ i k, (eLpNorm (vxx i k) (ENNReal.ofReal p) volume).toReal ≤ S) →
      ∀ (c z w : ℝ × (Fin d → ℝ)) (r : ℝ), 0 < r → r ≤ 1 → z ∈ pbox c r → w ∈ pbox c r →
        ‖v z - v w‖ ≤ C * S * r ^ (2 - (d + 2 : ℝ) / p) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hpl
  have hp1 : 1 ≤ p := by linarith
  set β : ℝ := 1 - (d + 2 : ℝ) / p with hβdef
  set m : ℝ := 2 - (d + 2 : ℝ) / p with hmdef
  have hβ : β < 0 := by
    rw [hβdef, sub_neg, lt_div_iff₀ hp0]; linarith
  have hm : 0 < m := by
    rw [hmdef, sub_pos, div_lt_iff₀ hp0]; linarith
  have hq1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  set B := unitBallVol d with hBdef
  have hB : 0 ≤ B := unitBallVol_nonneg d
  set k₁ : ℝ := 2 ^ (d + 1) * 2 + 2 * B * d with hk₁def
  have hk₁ : 0 ≤ k₁ := by positivity
  set γ : ℝ := 2 ^ (d + 2) / (1 - (2 : ℝ) ^ β) with hγdef
  have hγ : 0 ≤ γ := div_nonneg (by positivity) (by linarith)
  set ℓ : ℝ := 1 + γ * k₁ + k₁ with hℓdef
  have hℓ : 0 ≤ ℓ := by positivity
  set Kv : ℝ := 1 + 2 * B * d * ℓ with hKvdef
  have hKv : 0 ≤ Kv := by positivity
  set Nm := campanatoConst d m
  have hNm : 0 ≤ Nm := campanatoConst_nonneg d hm
  refine ⟨2 * Nm * Kv, by positivity, fun v vt vx vxx hv hvt hvx hvxx S hSt hSx hSxx => ?_⟩
  obtain ⟨ht, hx, hxx, hbv, hbvt, hbvx, hbvxx⟩ := hv
  have hcv : Continuous v := continuousOn_univ.1 hbv.2.1
  have hcvt : Continuous vt := continuousOn_univ.1 hbvt.2.1
  have hcvx : ∀ i, Continuous (vx i) := fun i => continuousOn_univ.1 (hbvx i).2.1
  have hcvxx : ∀ i k, Continuous (vxx i k) := fun i k => continuousOn_univ.1 (hbvxx i k).2.1
  have hS : 0 ≤ S := ENNReal.toReal_nonneg.trans hSt
  -- the mean oscillation of `D_j v`
  have hosc : ∀ j c r, 0 < r → ⨍ y in pbox c r, ‖vx j y - ⨍ w in pbox c r, vx j w‖ ≤
      k₁ * S * r ^ β := by
    intro j c r hr
    have h1 := setAverage_osc_pbox_grad_le (v := v) (vt := vt) (g := vx j)
      (gx := fun i => vxx j i) (j := j) (fun z => ht z (mem_univ z))
      (fun z => hx j z (mem_univ z)) (fun i z => hxx j i z (mem_univ z)) hcvt (hcvx j)
      (fun i => hcvxx j i) hp1 hvt (fun i => hvxx j i) c hr
    refine (h1.trans (grad_osc_bound_le hp1 hr ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      _)).trans ?_
    rw [mul_comm k₁ S, mul_comm (S * k₁), mul_comm S k₁]
    gcongr
    have hs : ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal ≤ d * S := by
      calc _ ≤ ∑ _i : Fin d, S := Finset.sum_le_sum fun i _ => hSxx j i
        _ = d * S := by simp
    calc 2 ^ (d + 1) * ((eLpNorm (vxx j j) (ENNReal.ofReal p) volume).toReal +
          (eLpNorm vt (ENNReal.ofReal p) volume).toReal) +
          2 * unitBallVol d * ∑ i, (eLpNorm (vxx j i) (ENNReal.ofReal p) volume).toReal
        ≤ 2 ^ (d + 1) * (S + S) + 2 * B * (d * S) := by
          gcongr
          · exact hSxx j j
    _ = k₁ * S := by rw [hk₁def]; ring
  -- the Morrey bound for `D_j v`
  have hmor : ∀ j c ρ, 0 < ρ → ρ ≤ 1 →
      ∫⁻ y in pbox c ρ, ‖vx j y‖ₑ ≤
        ENNReal.ofReal (ρ ^ (d + 2) * (ℓ * S * ρ ^ β)) := by
    intro j c ρ hρ hρ1
    have hA := norm_setAverage_pbox_le_of_osc (hcvx j) hβ (by positivity)
      (fun c ρ hρ => (norm_setAverage_pbox_le_eLpNorm hp1 (hvx j) c hρ).trans (hSx j))
      (hosc j) c hρ hρ1
    have hI := integral_norm_pbox_le (hcvx j) c hρ
    have hint : Integrable (vx j) (volume.restrict (pbox c ρ)) :=
      (hcvx j).continuousOn.integrableOn_compact (isCompact_pbox c ρ)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hint]
    refine ENNReal.ofReal_le_ofReal (hI.trans ?_)
    gcongr
    calc _ ≤ (S + 2 ^ (d + 2) * (k₁ * S) / (1 - (2 : ℝ) ^ β)) * ρ ^ β +
          k₁ * S * ρ ^ β := add_le_add hA (hosc j c ρ hρ)
      _ = ℓ * S * ρ ^ β := by rw [hℓdef, hγdef]; ring
  -- the mean oscillation of `v`
  have hval : ∀ c ρ, 0 < ρ → ρ ≤ 1 →
      ⨍ y in pbox c ρ, ‖v y - ⨍ w in pbox c ρ, v w‖ ≤ Kv * S * ρ ^ m := by
    intro c ρ hρ hρ1
    have hfI : IntegrableOn v (pbox c ρ) volume :=
      hcv.continuousOn.integrableOn_compact (isCompact_pbox c ρ)
    have h1 := ofReal_setAverage_norm_sub_le (volume_pbox_pos c hρ)
      (volume_pbox_ne_top c hρ.le) hfI
    have h2 := lintegral_lintegral_pbox_le (Ω := univ) isOpen_univ (fun z hz => ht z hz)
      (fun i z hz => hx i z hz) hcvt.continuousOn (fun i => (hcvx i).continuousOn)
      hcv.measurable hcvt.measurable (fun i => (hcvx i).measurable) hρ (subset_univ _)
      (c := c)
    have htt := lintegral_pbox_eNorm_le (Ω := univ) hp1 (by rwa [Measure.restrict_univ])
      hρ (subset_univ _) (c := c)
    rw [Measure.restrict_univ] at htt
    have htt' : ∫⁻ z in pbox c ρ, ‖vt z‖ₑ ≤
        ENNReal.ofReal ((ρ ^ (d + 2)) ^ (1 - 1 / p) * S) :=
      htt.trans (ENNReal.ofReal_le_ofReal (by gcongr))
    have hsum : ∑ i, ∫⁻ z in pbox c ρ, ‖vx i z‖ₑ ≤
        ENNReal.ofReal (d * (ρ ^ (d + 2) * (ℓ * S * ρ ^ β))) := by
      refine (Finset.sum_le_sum fun i _ => hmor i c ρ hρ hρ1).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0]
    rw [volume_pbox c hρ.le] at h1
    have hR : 0 ≤ Kv * S * ρ ^ m := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hR]
    refine h1.trans ?_
    calc (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
          ∫⁻ y in pbox c ρ, ∫⁻ q in pbox c ρ, ‖v y - v q‖ₑ)
        ≤ (ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ * ((ENNReal.ofReal (ρ ^ (d + 2)))⁻¹ *
          (ENNReal.ofReal (ρ ^ d) * (ENNReal.ofReal (ρ ^ 2) * ENNReal.ofReal (ρ ^ 2) *
            ENNReal.ofReal ((ρ ^ (d + 2)) ^ (1 - 1 / p) * S)) +
          ENNReal.ofReal (ρ ^ 2) * (2 * ENNReal.ofReal (ρ ^ d) *
            (ENNReal.ofReal (unitBallVol d * ρ) *
              ENNReal.ofReal (d * (ρ ^ (d + 2) * (ℓ * S * ρ ^ β))))))) := by
          refine mul_le_mul_right (mul_le_mul_right (h2.trans ?_) _) _
          unfold unitBallVol
          gcongr
      _ = ENNReal.ofReal ((ρ ^ (d + 2))⁻¹ * ((ρ ^ (d + 2))⁻¹ * (ρ ^ d * (ρ ^ 2 * ρ ^ 2 *
            ((ρ ^ (d + 2)) ^ (1 - 1 / p) * S)) + ρ ^ 2 * (2 * ρ ^ d * (B * ρ *
            (d * (ρ ^ (d + 2) * (ℓ * S * ρ ^ β)))))))) := by
          rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
          simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add,
            ← ENNReal.ofReal_ofNat 2]
          rfl
      _ = ENNReal.ofReal (Kv * S * ρ ^ m) := by
          rw [hβdef, value_osc_bound_eq hρ, hmdef, hKvdef]
          ring_nf
  intro c z w r hr hr1 hz hw
  have h := norm_sub_le_of_campanato (S := univ) hm (by positivity : 0 ≤ Kv * S)
    hcv.continuousOn (fun c' ρ hρ hρr _ => hval c' ρ hρ (hρr.trans hr1)) hr (subset_univ _)
    hz hw
  calc ‖v z - v w‖ ≤ 2 * Nm * (Kv * S) * r ^ m := h
    _ = 2 * Nm * Kv * S * r ^ m := by ring

end ReactionDiffusionLib.ParabolicEmbedding

end
