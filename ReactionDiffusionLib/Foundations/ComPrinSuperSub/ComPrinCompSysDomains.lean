/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinCompSys
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.MovingDomainTopology

/-!
# Competitive comparison on standard domains

The system analogue of `ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinLineStripHalfLine`.
From `compComparison` via `compComparison_of_closed` (an open `D` inside a closed
`C`): the whole line `(t₀, ∞) × ℝ` (`compComparison_wholeLine`), the moving strip
`{t > t₀, r₁(t) < x < r₂(t)}` with the order on the two lateral curves
(`compComparison_strip`), and the moving half-lines (`compComparison_rightHalf`,
`compComparison_leftHalf`). In each case a sub-pair `(u₁, v₁)` and a super-pair `(u₂, v₂)`
ordered initially and on the lateral boundary (`u₁ ≤ u₂`, `v₂ ≤ v₁`) stay ordered.
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

/-- The pair order `u₁ ≤ u₂`, `v₂ ≤ v₁` at `p`. -/
@[expose] def PairLe (u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  u₁ p ≤ u₂ p ∧ v₂ p ≤ v₁ p

theorem compComparison_of_closed {t₀ T₁ d₁ d₂ : ℝ} {D C : Set (ℝ × ℝ)} {b₁ b₂ : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hDt : D ⊆ {p | t₀ < p.1}) (hDC : D ⊆ C) (hC : IsClosed C)
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcoeff : PairCoeffHyp b₁ b₂ f₁ f₂ D) (hcomp : IsCompetitive f₁ f₂ D)
    (hcu₁ : ContinuousOn u₁ (C ∩ {p | p.1 ≤ T₁})) (hcv₁ : ContinuousOn v₁ (C ∩ {p | p.1 ≤ T₁}))
    (hcu₂ : ContinuousOn u₂ (C ∩ {p | p.1 ≤ T₁})) (hcv₂ : ContinuousOn v₂ (C ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ C ∩ {p | p.1 ≤ T₁},
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M)
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ D)
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ D)
    (hbd : ∀ p ∈ C, p ∉ D → p.1 ≤ T₁ → PairLe u₁ v₁ u₂ v₂ p) :
    ∀ p ∈ C, p.1 ≤ T₁ → PairLe u₁ v₁ u₂ v₂ p := by
  have hcl : closure D ⊆ C := closure_minimal hDC hC
  have hs : closure D ∩ {p | p.1 ≤ T₁} ⊆ C ∩ {p | p.1 ≤ T₁} := inter_subset_inter_left _ hcl
  obtain ⟨M, hMb⟩ := hM
  have key := compComparison t₀ T₁ D hD hDt hd₁ hd₂ hcoeff hcomp (hcu₁.mono hs) (hcv₁.mono hs)
    (hcu₂.mono hs) (hcv₂.mono hs) ⟨M, fun p hp => hMb p (hs hp)⟩ hsub hsup
    (fun p hp hpT => by
      rw [hD.frontier_eq] at hp
      exact hbd p (hcl hp.1) hp.2 hpT)
  intro p hpC hpT
  by_cases hpD : p ∈ D
  · exact key p (subset_closure hpD) hpT
  · exact hbd p hpC hpD hpT

/-- **Whole line**: ordered at `t = t₀`, bounded on `[t₀, T₁] × ℝ`. -/
theorem compComparison_wholeLine {t₀ T₁ d₁ d₂ : ℝ} {b₁ b₂ : ℝ × ℝ → ℝ}
    {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcoeff : PairCoeffHyp b₁ b₂ f₁ f₂ (Ioi t₀ ×ˢ univ))
    (hcomp : IsCompetitive f₁ f₂ (Ioi t₀ ×ˢ univ))
    (hcu₁ : ContinuousOn u₁ (Icc t₀ T₁ ×ˢ univ)) (hcv₁ : ContinuousOn v₁ (Icc t₀ T₁ ×ˢ univ))
    (hcu₂ : ContinuousOn u₂ (Icc t₀ T₁ ×ˢ univ)) (hcv₂ : ContinuousOn v₂ (Icc t₀ T₁ ×ˢ univ))
    (hM : ∃ M : ℝ, ∀ p ∈ Icc t₀ T₁ ×ˢ (univ : Set ℝ),
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M)
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ (Ioi t₀ ×ˢ univ))
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ (Ioi t₀ ×ˢ univ))
    (hinit : ∀ x : ℝ, PairLe u₁ v₁ u₂ v₂ (t₀, x)) :
    ∀ t ∈ Icc t₀ T₁, ∀ x : ℝ, PairLe u₁ v₁ u₂ v₂ (t, x) := by
  have e : (Ici t₀ ×ˢ univ : Set (ℝ × ℝ)) ∩ {p | p.1 ≤ T₁} = Icc t₀ T₁ ×ˢ univ := by
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_prod, mem_Ici, mem_univ, and_true, mem_ofPred_eq, mem_Icc]
  have key := compComparison_of_closed (t₀ := t₀) (T₁ := T₁) (C := Ici t₀ ×ˢ univ)
    (isOpen_Ioi.prod isOpen_univ) (fun p hp => hp.1)
    (prod_mono Ioi_subset_Ici_self subset_rfl) (isClosed_Ici.prod isClosed_univ) hd₁ hd₂
    hcoeff hcomp (e ▸ hcu₁) (e ▸ hcv₁) (e ▸ hcu₂) (e ▸ hcv₂) (e ▸ hM) hsub hsup (by
      rintro ⟨t, x⟩ hC hnot -
      have ht : t = t₀ := le_antisymm (not_lt.mp fun h => hnot ⟨h, mem_univ _⟩) hC.1
      subst ht
      exact hinit x)
  intro t ht x
  exact key (t, x) ⟨ht.1, mem_univ _⟩ ht.2

/-- **Moving strip** `{t > t₀, r₁(t) < x < r₂(t)}`: ordered at `t = t₀` and on both lateral
curves. -/
theorem compComparison_strip {t₀ T₁ d₁ d₂ : ℝ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀)) (hr₂ : ContinuousOn r₂ (Ici t₀))
    {b₁ b₂ : ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcoeff : PairCoeffHyp b₁ b₂ f₁ f₂ (openStrip t₀ r₁ r₂))
    (hcomp : IsCompetitive f₁ f₂ (openStrip t₀ r₁ r₂))
    (hcu₁ : ContinuousOn u₁ (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcv₁ : ContinuousOn v₁ (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcu₂ : ContinuousOn u₂ (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcv₂ : ContinuousOn v₂ (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ (openStrip t₀ r₁ r₂))
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ (openStrip t₀ r₁ r₂))
    (hinit : ∀ x : ℝ, r₁ t₀ ≤ x → x ≤ r₂ t₀ → PairLe u₁ v₁ u₂ v₂ (t₀, x))
    (hleft : ∀ t ∈ Icc t₀ T₁, PairLe u₁ v₁ u₂ v₂ (t, r₁ t))
    (hright : ∀ t ∈ Icc t₀ T₁, PairLe u₁ v₁ u₂ v₂ (t, r₂ t)) :
    ∀ p ∈ closedStrip t₀ r₁ r₂, p.1 ≤ T₁ → PairLe u₁ v₁ u₂ v₂ p := by
  have hK := isCompact_closedStrip_inter hr₁ hr₂ T₁
  have hM : ∃ M : ℝ, ∀ p ∈ closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁},
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M := by
    obtain ⟨M₁, h₁⟩ := hK.exists_bound_of_continuousOn hcu₁
    obtain ⟨M₂, h₂⟩ := hK.exists_bound_of_continuousOn hcv₁
    obtain ⟨M₃, h₃⟩ := hK.exists_bound_of_continuousOn hcu₂
    obtain ⟨M₄, h₄⟩ := hK.exists_bound_of_continuousOn hcv₂
    refine ⟨max (max M₁ M₂) (max M₃ M₄), fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (h₁ p hp).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h₂ p hp).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (h₃ p hp).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h₄ p hp).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine compComparison_of_closed (isOpen_openStrip hr₁ hr₂) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) (isClosed_closedStrip hr₁ hr₂) hd₁ hd₂
    hcoeff hcomp hcu₁ hcv₁ hcu₂ hcv₂ hM hsub hsup ?_
  rintro ⟨t, x⟩ ⟨h0, h1, h2⟩ hnot hT
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact absurd ⟨h0, h1, h2⟩ hnot
      · rw [show x = r₂ t from h2]
        exact hright t ⟨h0.le, hT⟩
    · rw [← show r₁ t = x from h1]
      exact hleft t ⟨h0.le, hT⟩
  · subst h0
    exact hinit x h1 h2

/-- **Moving right half-line** `{t > t₀, x > r₁(t)}`: ordered at `t = t₀` and on `x = r₁(t)`. -/
theorem compComparison_rightHalf {t₀ T₁ d₁ d₂ : ℝ} {r₁ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀))
    {b₁ b₂ : ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcoeff : PairCoeffHyp b₁ b₂ f₁ f₂ (openRightHalf t₀ r₁))
    (hcomp : IsCompetitive f₁ f₂ (openRightHalf t₀ r₁))
    (hcu₁ : ContinuousOn u₁ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hcv₁ : ContinuousOn v₁ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hcu₂ : ContinuousOn u₂ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hcv₂ : ContinuousOn v₂ (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁},
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M)
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ (openRightHalf t₀ r₁))
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ (openRightHalf t₀ r₁))
    (hinit : ∀ x : ℝ, r₁ t₀ ≤ x → PairLe u₁ v₁ u₂ v₂ (t₀, x))
    (hleft : ∀ t ∈ Icc t₀ T₁, PairLe u₁ v₁ u₂ v₂ (t, r₁ t)) :
    ∀ p ∈ closedRightHalf t₀ r₁, p.1 ≤ T₁ → PairLe u₁ v₁ u₂ v₂ p := by
  refine compComparison_of_closed (isOpen_openRightHalf hr₁) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) (isClosed_closedRightHalf hr₁) hd₁ hd₂ hcoeff hcomp
    hcu₁ hcv₁ hcu₂ hcv₂ hM hsub hsup ?_
  rintro ⟨t, x⟩ ⟨h0, h1⟩ hnot hT
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact absurd ⟨h0, h1⟩ hnot
    · rw [← show r₁ t = x from h1]
      exact hleft t ⟨h0.le, hT⟩
  · subst h0
    exact hinit x h1

/-- **Moving left half-line** `{t > t₀, x < r₂(t)}`: ordered at `t = t₀` and on `x = r₂(t)`. -/
theorem compComparison_leftHalf {t₀ T₁ d₁ d₂ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : ContinuousOn r₂ (Ici t₀))
    {b₁ b₂ : ℝ × ℝ → ℝ} {f₁ f₂ : ℝ × ℝ → ℝ → ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ × ℝ → ℝ}
    (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hcoeff : PairCoeffHyp b₁ b₂ f₁ f₂ (openLeftHalf t₀ r₂))
    (hcomp : IsCompetitive f₁ f₂ (openLeftHalf t₀ r₂))
    (hcu₁ : ContinuousOn u₁ (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcv₁ : ContinuousOn v₁ (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcu₂ : ContinuousOn u₂ (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hcv₂ : ContinuousOn v₂ (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hM : ∃ M : ℝ, ∀ p ∈ closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁},
      |u₁ p| ≤ M ∧ |v₁ p| ≤ M ∧ |u₂ p| ≤ M ∧ |v₂ p| ≤ M)
    (hsub : IsGenSubPair d₁ d₂ b₁ b₂ f₁ f₂ u₁ v₁ (openLeftHalf t₀ r₂))
    (hsup : IsGenSuperPair d₁ d₂ b₁ b₂ f₁ f₂ u₂ v₂ (openLeftHalf t₀ r₂))
    (hinit : ∀ x : ℝ, x ≤ r₂ t₀ → PairLe u₁ v₁ u₂ v₂ (t₀, x))
    (hright : ∀ t ∈ Icc t₀ T₁, PairLe u₁ v₁ u₂ v₂ (t, r₂ t)) :
    ∀ p ∈ closedLeftHalf t₀ r₂, p.1 ≤ T₁ → PairLe u₁ v₁ u₂ v₂ p := by
  refine compComparison_of_closed (isOpen_openLeftHalf hr₂) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) (isClosed_closedLeftHalf hr₂) hd₁ hd₂ hcoeff hcomp
    hcu₁ hcv₁ hcu₂ hcv₂ hM hsub hsup ?_
  rintro ⟨t, x⟩ ⟨h0, h1⟩ hnot hT
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact absurd ⟨h0, h1⟩ hnot
    · rw [show x = r₂ t from h1]
      exact hright t ⟨h0.le, hT⟩
  · subst h0
    exact hinit x h1

end ReactionDiffusionLib.Comparison

end
