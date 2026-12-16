/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.W21Norm
import ReactionDiffusionLib.ParabolicEmbedding.Internal.SupBound
import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound
import ReactionDiffusionLib.ParabolicSobolev.Internal.Embedding
import ReactionDiffusionLib.ParabolicSobolev.Internal.SobolevValue
import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.HessSymm
import Mathlib.Analysis.Calculus.Deriv.Shift
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic

/-!
# The parabolic Sobolev embedding on the whole space: norm form (internal)

`exists_holderNormOnePlus_le_w21Norm`: for `p > d + 2`, `α = 1 − (d+2)/p`, every
`u ∈ W^{1,2}_p(ℝ^{d+1})` (Krylov's class, time first) has a continuous representative
`U(x, t) = u(t, x)` (space first, as in Chen) with classical spatial derivatives `G j = D_j U`
and `|U|_{1+α;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`.

Proof. The box estimates of `IsW12pSobolev.exists_holder_representative` (gradient Hölder
bound on boxes `B(c, r)` and time Hölder bound of order `(1+α)/2`) and
`IsW12pSobolev.exists_continuous_holder` (oscillation of `U` on boxes) are transferred to
Chen's layout `(x, t)`:
* two points at sup-norm parabolic distance `δ` lie in one box `B(c, δ)`, which gives
  `[D_j U]_α`;
* the sup norms of `U` and `D_j U` follow by averaging over a unit box
  (`norm_le_add_eLpNorm_of_oscillation_pbox`);
* every `L_p` norm entering these bounds is at most `‖u‖_{W^{2,1}_p}`, using
  `D_j D_i u = D_i D_j u` a.e. for the pairs `i > j` absent from (1.3).

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  Exercise 10.1.14.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicEmbedding

open MeasureTheory Set ReactionDiffusionLib.ParabolicSobolev
open scoped ENNReal NNReal

/-- **Parabolic Sobolev embedding on the whole space, norm form.** For `p > d + 2` and
`α = 1 − (d+2)/p`, every `u ∈ W^{1,2}_p(ℝ^{d+1})` has a continuous representative
`U(x, t) = u(t, x)` a.e. with classical spatial derivatives `G j = D_j U` and
`|U|_{1+α;ℝ^{d+1}} ≤ C(d, p) ‖u‖_{W^{2,1}_p(ℝ^{d+1})}`. -/
theorem exists_holderNormOnePlus_le_w21Norm {d : ℕ} {p : ℝ} (hp : (d : ℝ) + 2 < p) :
    ∃ C : ℝ≥0, ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      Krylov.IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx →
      ∃ (U : (Fin d → ℝ) × ℝ → ℂ) (G : Fin d → (Fin d → ℝ) × ℝ → ℂ),
        Continuous U ∧ (∀ᵐ z ∂volume, U (z.2, z.1) = u z) ∧
        (∀ j (X : (Fin d → ℝ) × ℝ),
          HasDerivAt (fun s : ℝ => U (X.1 + s • Pi.single j 1, X.2)) (G j X) 0) ∧
        holderNormOnePlus (1 - (d + 2 : ℝ) / p) univ univ univ U G ≤
          C * w21Norm volume p u ut ux uxx := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  set α : ℝ := 1 - (d + 2 : ℝ) / p with hα
  have hα0 : 0 < α := by rw [hα, sub_pos, div_lt_one hp0]; exact hp
  set Nα := campanatoConst d α with hNαdef
  have hNα : 0 ≤ Nα := campanatoConst_nonneg d hα0
  set B := unitBallVol d with hBdef
  have hB : 0 ≤ B := unitBallVol_nonneg d
  set KG : ℝ := 2 * Nα * (2 ^ (d + 1) * 2 + 2 * B * d) with hKGdef
  have hKG : 0 ≤ KG := mul_nonneg (mul_nonneg zero_le_two hNα) (by positivity)
  set KU : ℝ := 2 * Nα * (1 + 2 * B * d) + 1 with hKUdef
  have hKU : 0 ≤ KU :=
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two hNα) (by positivity)) zero_le_one
  set KT : ℝ := 2 ^ d + d * KG with hKTdef
  have hKT : 0 ≤ KT := by positivity
  set K : ℝ := KU + d * (KG + 1) + d * KG + KT with hKdef
  have hK : 0 < K := by
    have : 0 ≤ 2 * Nα * (1 + 2 * B * d) := mul_nonneg (mul_nonneg zero_le_two hNα) (by positivity)
    positivity
  refine ⟨Real.toNNReal K, fun u ut ux uxx hu => ?_⟩
  obtain ⟨U₁, hU₁c, hU₁u, hU₁⟩ := hu.exists_continuous_holder hp
  obtain ⟨U, G, hUc, hUu, hG, hder, hGhol, htime⟩ := hu.exists_holder_representative hp
  have hUU : U₁ = U := (hU₁c.ae_eq_iff_eq volume hUc).1 (hU₁u.trans hUu.symm)
  rw [hUU] at hU₁
  have hsymm : ∀ i j, uxx i j =ᵐ[volume] uxx j i := fun i j => by
    simpa using ParabolicOblique.HalfSpaceOblique.IsW12pSobolev.uxx_symm hp1 isOpen_univ hu i j
  obtain ⟨hu0, hut, hux, -, -⟩ := hu
  simp only [Measure.restrict_univ] at hu0 hut hux
  refine ⟨fun X => U (X.2, X.1), fun j X => G j (X.2, X.1), hUc.comp continuous_swap,
    hUu.mono fun z hz => hz, fun j X => ?_, ?_⟩
  · -- the classical derivative, in Chen's layout
    have h2 : HasDerivAt (fun s : ℝ => U (X.2, Function.update X.1 j (s + X.1 j)))
        (G j (X.2, X.1)) 0 :=
      HasDerivAt.comp_add_const (f := fun s => U (X.2, Function.update X.1 j s)) 0 (X.1 j)
        (by rw [zero_add]; exact hder j (X.2, X.1))
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp only
    congr 2
    funext i
    rcases eq_or_ne i j with rfl | h
    · simp [add_comm]
    · simp [h]
  -- the norm bound
  rcases eq_or_ne (w21Norm volume p u ut ux uxx) ⊤ with hW | hW
  · rw [hW, ENNReal.mul_top (by simpa using hK)]
    exact le_top
  set N := (w21Norm volume p u ut ux uxx).toReal with hNdef
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have nu : (eLpNorm u (ENNReal.ofReal p) volume).toReal ≤ N :=
    ENNReal.toReal_mono hW (eLpNorm_le_w21Norm hp0)
  have nut : (eLpNorm ut (ENNReal.ofReal p) volume).toReal ≤ N :=
    ENNReal.toReal_mono hW (eLpNorm_ut_le_w21Norm hp0)
  have nux : ∀ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal ≤ N := fun i =>
    ENNReal.toReal_mono hW (eLpNorm_ux_le_w21Norm hp0 i)
  have nuxx : ∀ i j, (eLpNorm (uxx i j) (ENNReal.ofReal p) volume).toReal ≤ N := fun i j =>
    ENNReal.toReal_mono hW (eLpNorm_uxx_le_w21Norm hp0 hsymm i j)
  have hgHC : ∀ j, gradHolderConst p ut uxx j ≤ KG * N := by
    intro j
    have hs : ∑ i, (eLpNorm (uxx j i) (ENNReal.ofReal p) volume).toReal ≤ d * N := by
      calc _ ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => nuxx j i
        _ = d * N := by simp
    calc gradHolderConst p ut uxx j
        ≤ 2 * Nα * (2 ^ (d + 1) * (N + N) + 2 * B * (d * N)) := by
          unfold gradHolderConst
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg zero_le_two hNα)
          · exact mul_le_mul_of_nonneg_left (add_le_add (nuxx j j) nut) (by positivity)
          · exact mul_le_mul_of_nonneg_left hs (mul_nonneg zero_le_two hB)
      _ = KG * N := by rw [hKGdef]; ring
  have hsumux : ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal ≤ d * N := by
    calc _ ≤ ∑ _i : Fin d, N := Finset.sum_le_sum fun i _ => nux i
      _ = d * N := by simp
  -- sup bound for `U`
  have hsupU : ∀ X : (Fin d → ℝ) × ℝ, ‖U (X.2, X.1)‖ ≤ KU * N := by
    intro X
    have h := norm_le_add_eLpNorm_of_oscillation_pbox hUc hUu hp1 hu0 (X.2, X.1)
      fun w hw => hU₁ 1 (X.2, X.1) (X.2, X.1) w 1 one_pos le_rfl
        (self_mem_pbox _ zero_le_one) hw
    refine h.trans ?_
    rw [Real.one_rpow, mul_one, one_mul]
    calc 2 * Nα * ((eLpNorm ut (ENNReal.ofReal p) volume).toReal + 2 * B *
          ∑ i, (eLpNorm (ux i) (ENNReal.ofReal p) volume).toReal) +
          (eLpNorm u (ENNReal.ofReal p) volume).toReal
        ≤ 2 * Nα * (N + 2 * B * (d * N)) + N := by
          refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add nut ?_)
            (mul_nonneg zero_le_two hNα)) nu
          exact mul_le_mul_of_nonneg_left hsumux (mul_nonneg zero_le_two hB)
      _ = KU * N := by rw [hKUdef]; ring
  -- sup bound for `G j`
  have hsupG : ∀ j (X : (Fin d → ℝ) × ℝ), ‖G j (X.2, X.1)‖ ≤ (KG + 1) * N := by
    intro j X
    have h := norm_le_add_eLpNorm_of_oscillation_pbox (hG j).1 (hG j).2 hp1 (hux j) (X.2, X.1)
      fun w hw => hGhol j (X.2, X.1) (X.2, X.1) w 1 one_pos
        (self_mem_pbox _ zero_le_one) hw
    rw [Real.one_rpow, mul_one] at h
    linarith [hgHC j, nux j]
  -- the Hölder seminorm of `G j` in the sup-norm parabolic distance
  have hhol : ∀ j, holderSeminormOn α (univ ×ˢ univ) (fun X => G j (X.2, X.1)) ≤
      ENNReal.ofReal (KG * N) := by
    intro j
    refine iSup₂_le fun X _ => iSup₂_le fun Y _ => iSup_le fun hXY =>
      ENNReal.ofReal_le_ofReal ?_
    have hδ := parabolicDist_pos hXY
    obtain ⟨c, hX, hY⟩ := swap_mem_pbox_parabolicDist X Y
    have h := hGhol j c _ _ _ hδ hX hY
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hδ _)]
    exact h.trans (mul_le_mul_of_nonneg_right (hgHC j) (Real.rpow_nonneg hδ.le _))
  -- the time Hölder seminorm of `U`
  have hKtN : 2 ^ d * (eLpNorm ut (ENNReal.ofReal p) volume).toReal +
      ∑ j, gradHolderConst p ut uxx j ≤ KT * N := by
    calc _ ≤ 2 ^ d * N + ∑ _j : Fin d, KG * N :=
          add_le_add (mul_le_mul_of_nonneg_left nut (by positivity))
            (Finset.sum_le_sum fun j _ => hgHC j)
      _ = KT * N := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; rw [hKTdef]; ring
  have htimeB : timeHolderSeminormOn ((1 + α) / 2) univ univ (fun X => U (X.2, X.1)) ≤
      ENNReal.ofReal (KT * N) := by
    refine iSup₂_le fun x _ => iSup₂_le fun t _ => iSup₂_le fun τ _ => iSup_le fun htτ =>
      ENNReal.ofReal_le_ofReal ?_
    have hpos : 0 < |t - τ| := abs_pos.2 (sub_ne_zero.2 htτ)
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos _)]
    exact (htime t τ x).trans (mul_le_mul_of_nonneg_right hKtN (Real.rpow_nonneg hpos.le _))
  have hsup : ∀ (M : ℝ) (f : (Fin d → ℝ) × ℝ → ℂ), (∀ X, ‖f X‖ ≤ M) →
      supNormOn (univ ×ˢ univ) f ≤ ENNReal.ofReal M := fun M f hf =>
    iSup₂_le fun X _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hf X)
  calc holderNormOnePlus α univ univ univ (fun X => U (X.2, X.1))
        (fun j X => G j (X.2, X.1))
      ≤ ENNReal.ofReal (KU * N) + ∑ _i : Fin d, ENNReal.ofReal ((KG + 1) * N) +
          ∑ _i : Fin d, ENNReal.ofReal (KG * N) + ENNReal.ofReal (KT * N) := by
        unfold holderNormOnePlus
        refine add_le_add (add_le_add (add_le_add (hsup _ _ hsupU) ?_) ?_) htimeB
        · exact Finset.sum_le_sum fun j _ => hsup _ _ (hsupG j)
        · exact Finset.sum_le_sum fun j _ => hhol j
    _ = ENNReal.ofReal (K * N) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hd0, ← ENNReal.ofReal_mul hd0,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), hKdef]
        congr 1
        ring
    _ = (Real.toNNReal K : ℝ≥0∞) * w21Norm volume p u ut ux uxx := by
        rw [ENNReal.ofReal_mul hK.le, ENNReal.ofReal_toReal hW]
        rfl

/-- **Non-vacuity witness**: the hypotheses of `exists_holderNormOnePlus_le_w21Norm` are
satisfiable in every dimension (`p = d + 3`, `u = 0`). -/
theorem exists_holderNormOnePlus_le_w21Norm_hyp_satisfiable (d : ℕ) :
    ∃ (p : ℝ) (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (d : ℝ) + 2 < p ∧ Krylov.IsW12pSobolev (ENNReal.ofReal p) univ u ut ux uxx :=
  ⟨d + 3, 0, 0, 0, 0, by linarith, Krylov.IsW12pSobolev.zero _ _⟩

end ReactionDiffusionLib.ParabolicEmbedding

end
