/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.MovingDomainTopology
public import ReactionDiffusionLib.Foundations.ComPrinSuperSub.ComPrinGenSuperSub

/-!
# Corollaries 1–3: comparison on the whole line, a moving strip, moving half-lines

All four follow from the comparison principle `genComparison`
(module `ComPrinGenSuperSub`), via `comparison_of_closed`: if `D` is
open and contained in a closed set `C`, then `closure D ⊆ C`, so the hypotheses on `C` restrict
to `closure D`; a point of `C` is either in `D` (covered by `genComparison`, since
`D ⊆ closure D`) or in `C \ D` (covered by the boundary hypothesis directly).
-/

public section

namespace ReactionDiffusionLib.Comparison

open Set

theorem comparison_of_closed {t₀ T₁ : ℝ} {D C : Set (ℝ × ℝ)}
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hD : IsOpen D) (hDt : D ⊆ {p | t₀ < p.1}) (hDC : D ⊆ C) (hC : IsClosed C)
    (hcoeff : CoeffHyp b f D)
    (hu : ContinuousOn u (C ∩ {p | p.1 ≤ T₁})) (hv : ContinuousOn v (C ∩ {p | p.1 ≤ T₁}))
    (hu_bdd : BddAbove (u '' (C ∩ {p | p.1 ≤ T₁})))
    (hv_bdd : BddBelow (v '' (C ∩ {p | p.1 ≤ T₁})))
    (hsub : IsGenSub b f u D) (hsuper : IsGenSuper b f v D)
    (hbd : ∀ p ∈ C, p ∉ D → p.1 ≤ T₁ → u p ≤ v p) :
    ∀ p ∈ C, p.1 ≤ T₁ → u p ≤ v p := by
  have hcl : closure D ⊆ C := closure_minimal hDC hC
  have hs : closure D ∩ {p | p.1 ≤ T₁} ⊆ C ∩ {p | p.1 ≤ T₁} := inter_subset_inter_left _ hcl
  have key := genComparison t₀ T₁ D b f u v hD hDt hcoeff (hu.mono hs) (hv.mono hs)
    (BddAbove.mono (image_mono hs) hu_bdd) (BddBelow.mono (image_mono hs) hv_bdd) hsub hsuper
    (fun p hp hpT => by
      rw [hD.frontier_eq] at hp
      exact hbd p (hcl hp.1) hp.2 hpT)
  intro p hpC hpT
  by_cases hpD : p ∈ D
  · exact key p (subset_closure hpD) hpT
  · exact hbd p hpC hpD hpT

theorem comparison_wholeLine {t₀ T₁ : ℝ} {b : ℝ × ℝ → ℝ}
    {f : ℝ × ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hcoeff : CoeffHyp b f (Ioi t₀ ×ˢ univ))
    (hu : ContinuousOn u (Icc t₀ T₁ ×ˢ univ)) (hv : ContinuousOn v (Icc t₀ T₁ ×ˢ univ))
    (hu_bdd : BddAbove (u '' (Icc t₀ T₁ ×ˢ univ)))
    (hv_bdd : BddBelow (v '' (Icc t₀ T₁ ×ˢ univ)))
    (hsub : IsGenSub b f u (Ioi t₀ ×ˢ univ)) (hsuper : IsGenSuper b f v (Ioi t₀ ×ˢ univ))
    (hinit : ∀ x : ℝ, u (t₀, x) ≤ v (t₀, x)) :
    ∀ t ∈ Icc t₀ T₁, ∀ x : ℝ, u (t, x) ≤ v (t, x) := by
  have e : (Ici t₀ ×ˢ univ : Set (ℝ × ℝ)) ∩ {p | p.1 ≤ T₁} = Icc t₀ T₁ ×ˢ univ := by
    ext ⟨t, x⟩
    simp only [mem_inter_iff, mem_prod, mem_Ici, mem_univ, and_true, mem_ofPred_eq, mem_Icc]
  have key := comparison_of_closed (t₀ := t₀) (T₁ := T₁) (C := Ici t₀ ×ˢ univ)
    (isOpen_Ioi.prod isOpen_univ) (fun p hp => hp.1)
    (prod_mono Ioi_subset_Ici_self subset_rfl) (isClosed_Ici.prod isClosed_univ) hcoeff
    (e ▸ hu) (e ▸ hv) (e ▸ hu_bdd) (e ▸ hv_bdd) hsub hsuper (by
      rintro ⟨t, x⟩ hC hnot -
      have ht : t = t₀ := le_antisymm (not_lt.mp fun h => hnot ⟨h, mem_univ _⟩) hC.1
      subst ht
      exact hinit x)
  intro t ht x
  exact key (t, x) ⟨ht.1, mem_univ _⟩ ht.2

theorem comparison_strip {t₀ T₁ : ℝ} {r₁ r₂ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀)) (hr₂ : ContinuousOn r₂ (Ici t₀))
    (_hlt : ∀ t : ℝ, t₀ ≤ t → r₁ t < r₂ t)
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hcoeff : CoeffHyp b f (openStrip t₀ r₁ r₂))
    (hu : ContinuousOn u (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hv : ContinuousOn v (closedStrip t₀ r₁ r₂ ∩ {p | p.1 ≤ T₁}))
    (hsub : IsGenSub b f u (openStrip t₀ r₁ r₂))
    (hsuper : IsGenSuper b f v (openStrip t₀ r₁ r₂))
    (hinit : ∀ x : ℝ, r₁ t₀ ≤ x → x ≤ r₂ t₀ → u (t₀, x) ≤ v (t₀, x))
    (hleft : ∀ t ∈ Icc t₀ T₁, u (t, r₁ t) ≤ v (t, r₁ t))
    (hright : ∀ t ∈ Icc t₀ T₁, u (t, r₂ t) ≤ v (t, r₂ t)) :
    ∀ p ∈ closedStrip t₀ r₁ r₂, p.1 ≤ T₁ → u p ≤ v p := by
  have hK := isCompact_closedStrip_inter hr₁ hr₂ T₁
  refine comparison_of_closed (isOpen_openStrip hr₁ hr₂) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩) (isClosed_closedStrip hr₁ hr₂) hcoeff hu hv
    (hK.image_of_continuousOn hu).bddAbove (hK.image_of_continuousOn hv).bddBelow
    hsub hsuper ?_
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

theorem comparison_rightHalf {t₀ T₁ : ℝ} {r₁ : ℝ → ℝ}
    (hr₁ : ContinuousOn r₁ (Ici t₀))
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hcoeff : CoeffHyp b f (openRightHalf t₀ r₁))
    (hu : ContinuousOn u (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hv : ContinuousOn v (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁}))
    (hu_bdd : BddAbove (u '' (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁})))
    (hv_bdd : BddBelow (v '' (closedRightHalf t₀ r₁ ∩ {p | p.1 ≤ T₁})))
    (hsub : IsGenSub b f u (openRightHalf t₀ r₁))
    (hsuper : IsGenSuper b f v (openRightHalf t₀ r₁))
    (hinit : ∀ x : ℝ, r₁ t₀ ≤ x → u (t₀, x) ≤ v (t₀, x))
    (hleft : ∀ t ∈ Icc t₀ T₁, u (t, r₁ t) ≤ v (t, r₁ t)) :
    ∀ p ∈ closedRightHalf t₀ r₁, p.1 ≤ T₁ → u p ≤ v p := by
  refine comparison_of_closed (isOpen_openRightHalf hr₁) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) (isClosed_closedRightHalf hr₁) hcoeff hu hv
    hu_bdd hv_bdd hsub hsuper ?_
  rintro ⟨t, x⟩ ⟨h0, h1⟩ hnot hT
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · exact absurd ⟨h0, h1⟩ hnot
    · rw [← show r₁ t = x from h1]
      exact hleft t ⟨h0.le, hT⟩
  · subst h0
    exact hinit x h1

theorem comparison_leftHalf {t₀ T₁ : ℝ} {r₂ : ℝ → ℝ}
    (hr₂ : ContinuousOn r₂ (Ici t₀))
    {b : ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ → ℝ} {u v : ℝ × ℝ → ℝ}
    (hcoeff : CoeffHyp b f (openLeftHalf t₀ r₂))
    (hu : ContinuousOn u (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hv : ContinuousOn v (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁}))
    (hu_bdd : BddAbove (u '' (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁})))
    (hv_bdd : BddBelow (v '' (closedLeftHalf t₀ r₂ ∩ {p | p.1 ≤ T₁})))
    (hsub : IsGenSub b f u (openLeftHalf t₀ r₂))
    (hsuper : IsGenSuper b f v (openLeftHalf t₀ r₂))
    (hinit : ∀ x : ℝ, x ≤ r₂ t₀ → u (t₀, x) ≤ v (t₀, x))
    (hright : ∀ t ∈ Icc t₀ T₁, u (t, r₂ t) ≤ v (t, r₂ t)) :
    ∀ p ∈ closedLeftHalf t₀ r₂, p.1 ≤ T₁ → u p ≤ v p := by
  refine comparison_of_closed (isOpen_openLeftHalf hr₂) (fun p hp => hp.1)
    (fun p hp => ⟨hp.1.le, hp.2.le⟩) (isClosed_closedLeftHalf hr₂) hcoeff hu hv
    hu_bdd hv_bdd hsub hsuper ?_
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
