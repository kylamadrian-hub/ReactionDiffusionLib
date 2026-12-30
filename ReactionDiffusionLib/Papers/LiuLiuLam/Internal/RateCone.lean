/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ThmBIter
public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.RateDefs

/-!
# Comparison on a cone with `exp(−tψ(x/t))`

Tool for the rate-function layer (Q. Liu, S. Liu, K.-Y. Lam I–III). For a `C²` function `ψ`,
`Z(t, x) = A exp(−tψ(x/t))` satisfies
`Z_t − D Z_xx = Z (−(ψ − sψ′ + Dψ′²) + Dψ″/t)`, `s = x/t` (`hasC21_expRate`). On the cone
`{t > T, |x − s₀t| < rt}` it is compared with a solution `w` (`cone_sub_le`: `Z` subsolution of
`z ↦ z (L − Kz)`, `w` supersolution; `cone_le_super`: `Z` supersolution of `z ↦ Uz`, `w`
subsolution), with data on the slice `t = T` and on the two rays `x = (s₀ ± r)t`.
-/

public section

namespace LiuLiuLam.Internal.Rate

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Comparison
  LiuLiuLam.Internal.ThmB GirardinLam.Internal

variable {ψ ψ' ψ'' : ℝ → ℝ}

/-- The function `A exp(−tψ(x/t))`. -/
@[expose] noncomputable def expRate (A : ℝ) (ψ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  A * exp (-(p.1 * ψ (p.2 / p.1)))

/-- **`C^{2,1}` structure of `expRate`** on `t > 0`. -/
theorem hasC21_expRate (A : ℝ) (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s) (hc'' : Continuous ψ'') :
    HasC21 (expRate A ψ)
      (fun p => -(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1)) * expRate A ψ p)
      (fun p => -ψ' (p.2 / p.1) * expRate A ψ p)
      (fun p => (ψ' (p.2 / p.1) ^ 2 - ψ'' (p.2 / p.1) / p.1) * expRate A ψ p)
      (Ioi 0 ×ˢ univ) := by
  have hc : Continuous ψ := continuous_iff_continuousAt.2 fun s => (hψ s).continuousAt
  have hc' : Continuous ψ' := continuous_iff_continuousAt.2 fun s => (hψ' s).continuousAt
  have hcs : ContinuousOn (fun p : ℝ × ℝ => p.2 / p.1) (Ioi 0 ×ˢ univ) :=
    continuous_snd.continuousOn.div continuous_fst.continuousOn fun p hp => (hp.1 : 0 < p.1).ne'
  have hE : ContinuousOn (expRate A ψ) (Ioi 0 ×ˢ univ) := by
    unfold expRate
    exact continuousOn_const.mul (continuous_exp.comp_continuousOn
      ((continuous_fst.continuousOn.mul (hc.comp_continuousOn hcs)).neg))
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
  · have ht : p.1 ≠ 0 := (hp.1 : 0 < p.1).ne'
    have h1 : HasDerivAt (fun t => p.2 / t) (-(p.2 / p.1 ^ 2)) p.1 := by
      have := (hasDerivAt_inv ht).const_mul p.2
      exact (this.congr_deriv (by field_simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun t => by simp [div_eq_mul_inv])
    have h2 : HasDerivAt (fun t => t * ψ (p.2 / t))
        (1 * ψ (p.2 / p.1) + p.1 * (ψ' (p.2 / p.1) * -(p.2 / p.1 ^ 2))) p.1 :=
      (hasDerivAt_id p.1).mul ((hψ _).comp p.1 h1)
    have h3 := (h2.neg.exp).const_mul A
    refine h3.congr_deriv ?_
    simp only [expRate, Pi.neg_apply]
    field_simp
    ring
  · have ht : p.1 ≠ 0 := (hp.1 : 0 < p.1).ne'
    have h1 : HasDerivAt (fun x => x / p.1) (1 / p.1) p.2 := (hasDerivAt_id p.2).div_const p.1
    have h2 : HasDerivAt (fun x => p.1 * ψ (x / p.1)) (p.1 * (ψ' (p.2 / p.1) * (1 / p.1))) p.2 :=
      ((hψ _).comp p.2 h1).const_mul p.1
    have h3 := (h2.neg.exp).const_mul A
    refine h3.congr_deriv ?_
    simp only [expRate, Pi.neg_apply]
    field_simp
  · have ht : p.1 ≠ 0 := (hp.1 : 0 < p.1).ne'
    have h1 : HasDerivAt (fun x => x / p.1) (1 / p.1) p.2 := (hasDerivAt_id p.2).div_const p.1
    have h2 : HasDerivAt (fun x => p.1 * ψ (x / p.1)) (p.1 * (ψ' (p.2 / p.1) * (1 / p.1))) p.2 :=
      ((hψ _).comp p.2 h1).const_mul p.1
    have h3 := (h2.neg.exp).const_mul A
    have h4 := ((hψ' _).comp p.2 h1).neg.mul h3
    refine h4.congr_deriv ?_
    simp only [expRate, Function.comp_apply, Pi.neg_apply]
    field_simp
    ring
  · exact (((hc.comp_continuousOn hcs).sub (hcs.mul (hc'.comp_continuousOn hcs))).neg).mul hE
  · exact ((hc'.comp_continuousOn hcs).neg).mul hE
  · exact (((hc'.comp_continuousOn hcs).pow 2).sub ((hc''.comp_continuousOn hcs).div
      continuous_fst.continuousOn fun p hp => (hp.1 : 0 < p.1).ne')).mul hE

/-- The open cone. -/
@[expose] def coneO (T s₀ r : ℝ) : Set (ℝ × ℝ) := {p | T < p.1} ∩ {p | |p.2 - s₀ * p.1| < r * p.1}

/-- The closed cone. -/
@[expose] def coneC (T s₀ r : ℝ) : Set (ℝ × ℝ) := {p | T ≤ p.1} ∩ {p | |p.2 - s₀ * p.1| ≤ r * p.1}

theorem isOpen_coneO (T s₀ r : ℝ) : IsOpen (coneO T s₀ r) :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (by fun_prop) (by fun_prop))

theorem isClosed_coneC (T s₀ r : ℝ) : IsClosed (coneC T s₀ r) :=
  (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le (by fun_prop) (by fun_prop))

theorem coneO_subset (T s₀ r : ℝ) : coneO T s₀ r ⊆ coneC T s₀ r := fun p hp => by
  obtain ⟨h1, h2⟩ := hp
  simp only [mem_ofPred_eq] at h1 h2
  change T ≤ p.1 ∧ |p.2 - s₀ * p.1| ≤ r * p.1
  exact ⟨h1.le, h2.le⟩

theorem coneC_boundary {T s₀ r : ℝ} {p : ℝ × ℝ} (hp : p ∈ coneC T s₀ r)
    (hpO : p ∉ coneO T s₀ r) : p.1 = T ∨ p.2 = (s₀ + r) * p.1 ∨ p.2 = (s₀ - r) * p.1 := by
  obtain ⟨h1, h2⟩ := hp
  simp only [mem_ofPred_eq] at h1 h2
  by_cases e1 : T < p.1
  · have e2 : |p.2 - s₀ * p.1| = r * p.1 := by
      by_contra hne
      exact hpO ⟨e1, lt_of_le_of_ne h2 hne⟩
    right
    rcases abs_eq (by rw [← e2]; exact abs_nonneg _) |>.1 e2 with h | h
    · left; linarith
    · right; linarith
  · left; linarith [not_lt.1 e1]

/-- **Cone comparison, subsolution `Z`.** -/
theorem cone_sub_le {D L K s₀ r T T₁ δ₀ : ℝ} {w : ℝ → ℝ → ℝ} (hD : 0 < D) (hT : 0 < T)
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s)
    (hc'' : Continuous ψ'') (hδ₀ : 0 ≤ δ₀)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hw01 : ∀ t, T ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hwsup : ∀ p ∈ coneO T s₀ r, w p.1 p.2 * (L - K * w p.1 p.2) ≤
      deriv (fun s => w s p.2) p.1 - D * deriv (deriv (w p.1)) p.2)
    (hZsub : ∀ p ∈ coneO T s₀ r, -(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1) +
      D * ψ' (p.2 / p.1) ^ 2) + D * (ψ'' (p.2 / p.1) / p.1) ≤ L - K * expRate δ₀ ψ p)
    (hZ1 : ∀ p ∈ coneC T s₀ r, expRate δ₀ ψ p ≤ 1)
    (hbd : ∀ p ∈ coneC T s₀ r, p ∉ coneO T s₀ r → p.1 ≤ T₁ → expRate δ₀ ψ p ≤ w p.1 p.2) :
    ∀ p ∈ coneC T s₀ r, p.1 ≤ T₁ → expRate δ₀ ψ p ≤ w p.1 p.2 := by
  have hOs : coneO T s₀ r ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hT.trans hp.1, trivial⟩
  have hCs : coneC T s₀ r ⊆ Ioi 0 ×ˢ univ := fun p hp =>
    ⟨lt_of_lt_of_le hT (hp.1 : T ≤ p.1), trivial⟩
  have hO := isOpen_coneO T s₀ r
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => z * (L - K * z) with hf
  have hZC := hasC21_expRate δ₀ hψ hψ' hc''
  have hE0 : ∀ p, 0 ≤ expRate δ₀ ψ p := fun p => by unfold expRate; positivity
  have hsub : IsGenSubD D (fun _ => 0) f (expRate δ₀ ψ) (coneO T s₀ r) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hZC.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]
      have h1 := hZsub p hp
      have ht : 0 < p.1 := hT.trans hp.1
      have h2 := hE0 p
      set E := expRate δ₀ ψ p
      have e : -(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1)) * E -
          D * ((ψ' (p.2 / p.1) ^ 2 - ψ'' (p.2 / p.1) / p.1) * E) - 0 * (-ψ' (p.2 / p.1) * E) -
          E * (L - K * E) = E * ((-(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1) +
          D * ψ' (p.2 / p.1) ^ 2) + D * (ψ'' (p.2 / p.1) / p.1)) - (L - K * E)) := by ring
      rw [e]
      exact mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)⟩
  have hsup : IsGenSuperD D (fun _ => 0) f (Function.uncurry w) (coneO T s₀ r) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hw.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith [hwsup p hp]⟩
  exact scalar_comparisonD_closed (t₀ := T) (T₁ := T₁) hD.le hO (fun p hp => hp.1)
    (coneO_subset T s₀ r) (isClosed_coneC T s₀ r)
    (fun M _ => ⟨|L| + 2 * |K| * M, fun _ _ z z' hz hz' => by
      simp only [hf]
      have e : z * (L - K * z) - z' * (L - K * z') = (z - z') * (L - K * (z + z')) := by ring
      rw [e, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |L - K * (z + z')| ≤ |L| + |K| * (|z| + |z'|) := by
            have := abs_sub L (K * (z + z'))
            rw [abs_mul] at this
            have := abs_add_le z z'
            nlinarith [abs_nonneg K]
        _ ≤ |L| + 2 * |K| * M := by nlinarith [abs_nonneg K]⟩)
    ((hZC.continuousOn (isOpen_Ioi.prod isOpen_univ)).mono (inter_subset_left.trans hCs))
    (hwc.mono (inter_subset_left.trans (hCs.trans (prod_mono Ioi_subset_Ici_self subset_rfl))))
    ⟨1, fun p hp => ⟨by rw [abs_of_nonneg (hE0 p)]; exact hZ1 p hp.1, by
      have h := hw01 p.1 hp.1.1 p.2
      rw [abs_of_nonneg h.1]
      exact h.2⟩⟩
    hsub hsup hbd

/-- **Cone comparison, supersolution `Z`.** -/
theorem cone_le_super {D U s₀ r T T₁ M : ℝ} {w : ℝ → ℝ → ℝ} (hD : 0 < D) (hT : 0 < T)
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s)
    (hc'' : Continuous ψ'') (hM : 0 ≤ M)
    (hw : HasC21d w (Ioi 0 ×ˢ univ)) (hwc : ContinuousOn (Function.uncurry w) (Ici 0 ×ˢ univ))
    (hw01 : ∀ t, T ≤ t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1)
    (hwsub : ∀ p ∈ coneO T s₀ r, deriv (fun s => w s p.2) p.1 -
      D * deriv (deriv (w p.1)) p.2 ≤ U * w p.1 p.2)
    (hZsup : ∀ p ∈ coneO T s₀ r, U ≤ -(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1) +
      D * ψ' (p.2 / p.1) ^ 2) + D * (ψ'' (p.2 / p.1) / p.1))
    (hbd : ∀ p ∈ coneC T s₀ r, p ∉ coneO T s₀ r → p.1 ≤ T₁ → w p.1 p.2 ≤ expRate M ψ p) :
    ∀ p ∈ coneC T s₀ r, p.1 ≤ T₁ → w p.1 p.2 ≤ expRate M ψ p := by
  have hOs : coneO T s₀ r ⊆ Ioi 0 ×ˢ univ := fun p hp => ⟨hT.trans hp.1, trivial⟩
  have hCs : coneC T s₀ r ⊆ Ioi 0 ×ˢ univ := fun p hp =>
    ⟨lt_of_lt_of_le hT (hp.1 : T ≤ p.1), trivial⟩
  have hO := isOpen_coneO T s₀ r
  set f : ℝ × ℝ → ℝ → ℝ := fun _ z => U * z with hf
  have hZC := hasC21_expRate M hψ hψ' hc''
  have hE0 : ∀ p, 0 ≤ expRate M ψ p := fun p => by unfold expRate; positivity
  have hsup : IsGenSuperD D (fun _ => 0) f (expRate M ψ) (coneO T s₀ r) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hZC.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]
      have h1 := hZsup p hp
      have h2 := hE0 p
      set E := expRate M ψ p
      have e : -(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1)) * E -
          D * ((ψ' (p.2 / p.1) ^ 2 - ψ'' (p.2 / p.1) / p.1) * E) - 0 * (-ψ' (p.2 / p.1) * E) -
          U * E = E * ((-(ψ (p.2 / p.1) - p.2 / p.1 * ψ' (p.2 / p.1) +
          D * ψ' (p.2 / p.1) ^ 2) + D * (ψ'' (p.2 / p.1) / p.1)) - U) := by ring
      rw [e]
      exact mul_nonneg h2 (by linarith)⟩
  have hsub : IsGenSubD D (fun _ => 0) f (Function.uncurry w) (coneO T s₀ r) :=
    isGenSubD_of_isClassicalSubD hO ⟨_, _, _, hw.mono hOs, fun p hp => by
      simp only [parabolicOpD, hf]
      rw [show Function.uncurry w p = w p.1 p.2 from rfl]
      linarith [hwsub p hp]⟩
  have hcomp : IsCompact (coneC T s₀ r ∩ {p | p.1 ≤ T₁}) := by
    refine (isCompact_Icc (a := T) (b := T₁)).prod (isCompact_Icc (a := -((|s₀| + |r|) * |T₁|))
      (b := (|s₀| + |r|) * |T₁|)) |>.of_isClosed_subset
      ((isClosed_coneC T s₀ r).inter (isClosed_le continuous_fst continuous_const)) ?_
    intro p hp
    obtain ⟨⟨h1, h2⟩, h3⟩ := hp
    simp only [mem_ofPred_eq] at h1 h2 h3
    have ht0 : 0 ≤ p.1 := hT.le.trans h1
    have hp1 : |p.1| ≤ |T₁| := by
      rw [abs_of_nonneg ht0]; exact h3.trans (le_abs_self _)
    have h4 : |p.2| ≤ (|s₀| + |r|) * |T₁| := by
      have h5 : |p.2| ≤ |s₀ * p.1| + |r * p.1| := by
        have := abs_sub_abs_le_abs_sub p.2 (s₀ * p.1)
        have := le_abs_self (r * p.1)
        linarith
      rw [abs_mul, abs_mul] at h5
      nlinarith [abs_nonneg s₀, abs_nonneg r, abs_nonneg p.1]
    exact ⟨⟨h1, h3⟩, abs_le.1 h4⟩
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
    ((hZC.continuousOn (isOpen_Ioi.prod isOpen_univ)).mono (inter_subset_left.trans hCs))
  exact scalar_comparisonD_closed (t₀ := T) (T₁ := T₁) hD.le hO (fun p hp => hp.1)
    (coneO_subset T s₀ r) (isClosed_coneC T s₀ r)
    (fun M' _ => ⟨|U|, fun _ _ z z' _ _ => by
      simp only [hf]; rw [← mul_sub, abs_mul]⟩)
    (hwc.mono (inter_subset_left.trans (hCs.trans (prod_mono Ioi_subset_Ici_self subset_rfl))))
    ((hZC.continuousOn (isOpen_Ioi.prod isOpen_univ)).mono (inter_subset_left.trans hCs))
    ⟨max 1 B, fun p hp => ⟨by
      have h := hw01 p.1 hp.1.1 p.2
      rw [abs_of_nonneg h.1]
      exact h.2.trans (le_max_left _ _), by
      have := hB p hp; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)⟩⟩
    hsub hsup hbd

end LiuLiuLam.Internal.Rate

end
