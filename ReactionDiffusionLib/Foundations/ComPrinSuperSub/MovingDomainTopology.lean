/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.GenSuperSubDefs

/-!
# Topology of the moving domains of Corollaries 2–3

The key observation: `r ∘ (max t₀ ·)` is continuous on all of `ℝ` and agrees with `r` on
`[t₀, ∞)`, so the open domains are open (`isOpen_lt`) and the closed ones are closed
(`isClosed_le`). The closed strip is compact up to any time `T₁`.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

variable {t₀ : ℝ} {r₁ r₂ : ℝ → ℝ}

lemma continuous_extend {r : ℝ → ℝ} (hr : ContinuousOn r (Ici t₀)) :
    Continuous (fun t => r (max t₀ t)) :=
  hr.comp_continuous (continuous_const.max continuous_id) fun t => le_max_left t₀ t

lemma isOpen_openStrip (hr₁ : ContinuousOn r₁ (Ici t₀)) (hr₂ : ContinuousOn r₂ (Ici t₀)) :
    IsOpen (openStrip t₀ r₁ r₂) := by
  have e : openStrip t₀ r₁ r₂ = {p : ℝ × ℝ | t₀ < p.1} ∩
      ({p | r₁ (max t₀ p.1) < p.2} ∩ {p | p.2 < r₂ (max t₀ p.1)}) := by
    ext p
    simp only [openStrip, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩; rw [max_eq_right h0.le]; exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩; rw [max_eq_right h0.le] at h1 h2; exact ⟨h0, h1, h2⟩
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt ((continuous_extend hr₁).comp continuous_fst) continuous_snd).inter
      (isOpen_lt continuous_snd ((continuous_extend hr₂).comp continuous_fst)))

lemma isClosed_closedStrip (hr₁ : ContinuousOn r₁ (Ici t₀)) (hr₂ : ContinuousOn r₂ (Ici t₀)) :
    IsClosed (closedStrip t₀ r₁ r₂) := by
  have e : closedStrip t₀ r₁ r₂ = {p : ℝ × ℝ | t₀ ≤ p.1} ∩
      ({p | r₁ (max t₀ p.1) ≤ p.2} ∩ {p | p.2 ≤ r₂ (max t₀ p.1)}) := by
    ext p
    simp only [closedStrip, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩; rw [max_eq_right h0]; exact ⟨h0, h1, h2⟩
    · rintro ⟨h0, h1, h2⟩; rw [max_eq_right h0] at h1 h2; exact ⟨h0, h1, h2⟩
  rw [e]
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le ((continuous_extend hr₁).comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd ((continuous_extend hr₂).comp continuous_fst)))

lemma isOpen_openRightHalf (hr₁ : ContinuousOn r₁ (Ici t₀)) :
    IsOpen (openRightHalf t₀ r₁) := by
  have e : openRightHalf t₀ r₁ = {p : ℝ × ℝ | t₀ < p.1} ∩ {p | r₁ (max t₀ p.1) < p.2} := by
    ext p
    simp only [openRightHalf, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0.le]; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0.le] at h1; exact ⟨h0, h1⟩
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt ((continuous_extend hr₁).comp continuous_fst) continuous_snd)

lemma isClosed_closedRightHalf (hr₁ : ContinuousOn r₁ (Ici t₀)) :
    IsClosed (closedRightHalf t₀ r₁) := by
  have e : closedRightHalf t₀ r₁ = {p : ℝ × ℝ | t₀ ≤ p.1} ∩ {p | r₁ (max t₀ p.1) ≤ p.2} := by
    ext p
    simp only [closedRightHalf, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0]; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0] at h1; exact ⟨h0, h1⟩
  rw [e]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le ((continuous_extend hr₁).comp continuous_fst) continuous_snd)

lemma isOpen_openLeftHalf (hr₂ : ContinuousOn r₂ (Ici t₀)) :
    IsOpen (openLeftHalf t₀ r₂) := by
  have e : openLeftHalf t₀ r₂ = {p : ℝ × ℝ | t₀ < p.1} ∩ {p | p.2 < r₂ (max t₀ p.1)} := by
    ext p
    simp only [openLeftHalf, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0.le]; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0.le] at h1; exact ⟨h0, h1⟩
  rw [e]
  exact (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd ((continuous_extend hr₂).comp continuous_fst))

lemma isClosed_closedLeftHalf (hr₂ : ContinuousOn r₂ (Ici t₀)) :
    IsClosed (closedLeftHalf t₀ r₂) := by
  have e : closedLeftHalf t₀ r₂ = {p : ℝ × ℝ | t₀ ≤ p.1} ∩ {p | p.2 ≤ r₂ (max t₀ p.1)} := by
    ext p
    simp only [closedLeftHalf, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0]; exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩; rw [max_eq_right h0] at h1; exact ⟨h0, h1⟩
  rw [e]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_snd ((continuous_extend hr₂).comp continuous_fst))

/-- The closed strip up to time `T₁` is compact. -/
lemma isCompact_closedStrip_inter (hr₁ : ContinuousOn r₁ (Ici t₀))
    (hr₂ : ContinuousOn r₂ (Ici t₀)) (T₁ : ℝ) :
    IsCompact (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}) := by
  have hK : IsCompact (Icc t₀ T₁) := isCompact_Icc
  obtain ⟨A, hA⟩ := (hK.image_of_continuousOn (hr₁.mono Icc_subset_Ici_self)).bddBelow
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn (hr₂.mono Icc_subset_Ici_self)).bddAbove
  refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc t₀ T₁ ×ˢ Icc A B)).of_isClosed_subset
    ((isClosed_closedStrip hr₁ hr₂).inter (isClosed_le continuous_fst continuous_const)) ?_
  rintro ⟨t, x⟩ ⟨⟨h0, h1, h2⟩, hT⟩
  have ht : t ∈ Icc t₀ T₁ := ⟨h0, hT⟩
  exact ⟨ht, (hA ⟨t, ht, rfl⟩).trans h1, h2.trans (hB ⟨t, ht, rfl⟩)⟩

end ReactionDiffusionLib.Comparison

end
