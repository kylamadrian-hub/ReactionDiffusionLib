/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch04.IsParabolicHolderOnePlus
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.LocalLipschitz
import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries

/-!
# Bounds and moduli of continuity from `C^{1+β,(1+β)/2}` norms (Lam–Lou, Theorem 4.2.2(1))

For `f ∈ C^{1+β,(1+β)/2}(Ω̄ × ℝ)` (`IsParabolicHolderOnePlus β Ω univ f`):

* `IsParabolicHolderOnePlus.exists_bounds`: `|f| ≤ B` on `Ω̄ × ℝ`, `‖D_x f‖ ≤ L` in `Ω × ℝ`,
  `|f(x, t) − f(x, s)| ≤ H |t − s|^{(1+β)/2}` on `Ω̄`;
* `IsParabolicHolderOnePlus.exists_modulus`: on a smooth bounded connected domain,
  `|f(X) − f(Y)| ≤ K (|x − y| + |t − s|^{(1+β)/2})` on `Ω̄ × ℝ` (spatial part from
  `exists_norm_sub_le_closure`).

These give the time-independent bounds `Λ` and the modulus `ω` required by Theorem 1.2.6 for
the coefficients `a^{ij}`, `b^i` and the extension `P` of `p⁰`, uniformly in the time shift.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Pointwise bound from a finite `supNormOn`. -/
theorem norm_le_toReal_of_supNormOn {F : Type*} [NormedAddCommGroup F] {Q : Set (E × ℝ)}
    {f : E × ℝ → F} (h : supNormOn Q f < ⊤) {X : E × ℝ} (hX : X ∈ Q) :
    ‖f X‖ ≤ (supNormOn Q f).toReal := by
  have h1 : ‖f X‖ₑ ≤ supNormOn Q f := le_iSup₂ (f := fun X (_ : X ∈ Q) => ‖f X‖ₑ) X hX
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_iff_le_toReal h.ne).1 h1

/-- Pointwise time-Hölder bound from a finite `timeHolderSeminormOn`. -/
theorem norm_sub_le_of_timeHolderSeminormOn {F : Type*} [NormedAddCommGroup F] {γ : ℝ}
    {Ω : Set E} {I : Set ℝ} {f : E × ℝ → F} (h : timeHolderSeminormOn γ Ω I f < ⊤) {x : E}
    (hx : x ∈ Ω) {t s : ℝ} (ht : t ∈ I) (hs : s ∈ I) :
    ‖f (x, t) - f (x, s)‖ ≤ (timeHolderSeminormOn γ Ω I f).toReal * |t - s| ^ γ := by
  rcases eq_or_ne t s with rfl | hts
  · simp only [sub_self, norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
  have hpos : 0 < |t - s| ^ γ := Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hts)) γ
  have h1 : ENNReal.ofReal (‖f (x, t) - f (x, s)‖ / |t - s| ^ γ) ≤
      timeHolderSeminormOn γ Ω I f := by
    rw [timeHolderSeminormOn]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le t ht (le_iSup₂_of_le s hs (le_iSup_of_le hts
      le_rfl)))
  have h2 := (ENNReal.ofReal_le_iff_le_toReal h.ne).1 h1
  rwa [div_le_iff₀ hpos] at h2

/-- **Bounds from `C^{1+β,(1+β)/2}(Ω̄ × ℝ)`.** -/
theorem IsParabolicHolderOnePlus.exists_bounds {β : ℝ} {Ω : Set E} {f : E × ℝ → ℝ}
    (h : IsParabolicHolderOnePlus β Ω univ f) :
    ∃ B L H : ℝ, 0 ≤ B ∧ 0 ≤ L ∧ 0 ≤ H ∧ (∀ X ∈ closure Ω ×ˢ univ, |f X| ≤ B) ∧
      (∀ X ∈ Ω ×ˢ univ, DifferentiableAt ℝ (fun y => f (y, X.2)) X.1 ∧
        ‖fderiv ℝ (fun y => f (y, X.2)) X.1‖ ≤ L) ∧
      ∀ x ∈ closure Ω, ∀ t s : ℝ, |f (x, t) - f (x, s)| ≤ H * |t - s| ^ ((1 + β) / 2) := by
  obtain ⟨-, Df, -, hD, hnorm⟩ := h
  rw [holderNormOnePlus] at hnorm
  obtain ⟨⟨⟨h0, h1⟩, -⟩, h3⟩ := ENNReal.add_lt_top.1 hnorm |>.imp_left ENNReal.add_lt_top.1
    |>.imp_left (And.imp_left ENNReal.add_lt_top.1)
  have h1' := ENNReal.sum_lt_top.1 h1
  refine ⟨(supNormOn (closure Ω ×ˢ univ) f).toReal,
    ∑ i, (supNormOn (closure Ω ×ˢ univ) fun X => Df X (EuclideanSpace.single i 1)).toReal,
    (timeHolderSeminormOn ((1 + β) / 2) (closure Ω) univ f).toReal, ENNReal.toReal_nonneg,
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg, ENNReal.toReal_nonneg,
    fun X hX => ?_, fun X hX => ?_, fun x hx t s => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_le_toReal_of_supNormOn h0 hX
  · have hDX := hD X hX
    refine ⟨hDX.differentiableAt, ?_⟩
    rw [hDX.fderiv]
    refine (ObliqueProblem.Thm630.norm_le_sum_norm_apply_single (Df X)).trans
      (Finset.sum_le_sum fun i _ => ?_)
    exact norm_le_toReal_of_supNormOn (h1' i (Finset.mem_univ i))
      ⟨subset_closure hX.1, hX.2⟩
  · rw [← Real.norm_eq_abs]
    exact norm_sub_le_of_timeHolderSeminormOn h3 hx (mem_univ t) (mem_univ s)

/-- **Modulus of continuity from `C^{1+β,(1+β)/2}(Ω̄ × ℝ)`** on a smooth bounded connected
domain: `|f(x, t) − f(y, s)| ≤ K (|x − y| + |t − s|^{(1+β)/2})`. -/
theorem IsParabolicHolderOnePlus.exists_modulus {β : ℝ} {Ω : Set E}
    (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ} (h : IsParabolicHolderOnePlus β Ω univ f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X ∈ closure Ω ×ˢ univ, ∀ Y ∈ closure Ω ×ˢ univ,
      |f X - f Y| ≤ K * (dist X.1 Y.1 + |X.2 - Y.2| ^ ((1 + β) / 2)) := by
  obtain ⟨B, L, H, hB0, hL0, hH0, hB, hL, hH⟩ := IsParabolicHolderOnePlus.exists_bounds h
  obtain ⟨K₀, hK₀, hlip⟩ := exists_norm_sub_le_closure (F := ℝ) hΩ
  refine ⟨K₀ * (L + B) + H, by positivity, ?_⟩
  rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨y, s⟩ ⟨hy, -⟩
  have hc : ContinuousOn (fun z => f (z, t)) (closure Ω) :=
    h.1.comp (continuous_id.prodMk continuous_const).continuousOn fun z hz => ⟨hz, mem_univ t⟩
  have h1 := hlip (fun z => f (z, t)) L B (fun z hz => (hL (z, t) ⟨hz, mem_univ t⟩).1)
    (fun z hz => (hL (z, t) ⟨hz, mem_univ t⟩).2) hc
    (fun z hz => by rw [Real.norm_eq_abs]; exact hB (z, t) ⟨hz, mem_univ t⟩) x hx y hy
  rw [Real.norm_eq_abs] at h1
  have h2 := hH y hy t s
  have hd : 0 ≤ dist x y := dist_nonneg
  have hr : 0 ≤ |t - s| ^ ((1 + β) / 2) := Real.rpow_nonneg (abs_nonneg _) _
  calc |f (x, t) - f (y, s)| ≤ |f (x, t) - f (y, t)| + |f (y, t) - f (y, s)| :=
        abs_sub_le _ _ _
    _ ≤ K₀ * (L + B) * dist x y + H * |t - s| ^ ((1 + β) / 2) := add_le_add h1 h2
    _ ≤ (K₀ * (L + B) + H) * (dist x y + |t - s| ^ ((1 + β) / 2)) := by
        have : 0 ≤ K₀ * (L + B) := by positivity
        nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
