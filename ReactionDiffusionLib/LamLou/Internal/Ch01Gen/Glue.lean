/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Touching

/-!
# Gluing generalized sub- and supersolutions (Lam–Lou, Remark 1.1.2(5))

Let `K` be a set covered by two relatively open pieces `A₁ = O₁ ∩ K`, `A₂ = O₂ ∩ K`, and let
`u = max(u₁, u₂)` on `A₁ ∩ A₂`, `u = u₁` on `A₁ \ A₂`, `u = u₂` on `A₂ \ A₁`.

* `IsTouchedBelow.max`, `IsTouchedAbove.min`: maxima (minima) of functions touched from below
  (above), as in Remark 1.1.2(3)–(4);
* `isTouchedBelow_glue`: if `u_i` is touched from below at the points of `A_i ∩ Γ` (relative to
  `A_i ∩ R`), then `u` is touched from below at the points of `Γ` (relative to `R`), for any
  `Γ, R ⊆ K` and any condition `Q`; no continuity is needed for this part, since `u ≥ u_i` on
  `A_i`. `isTouchedAbove_glue` is the version with `min`.
* `continuousOn_glue`: `u` is continuous on `P ⊆ K` if `u_i` is continuous on `closure A_i ∩ P`
  and the strict inequalities `u₁ < u₂` on `(closure A₁ \ A₁) ∩ A₂ ∩ P`,
  `u₂ < u₁` on `A₁ ∩ (closure A₂ \ A₂) ∩ P` hold. `continuousOn_glue_min` is the version with
  `min`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Gen

open Filter Set Topology

section Topology

variable {α : Type*} [TopologicalSpace α] {K P O₁ O₂ : Set α} {u₁ u₂ u : α → ℝ}

/-- One side of `continuousOn_glue`: continuity at a point of `A₁ ∩ P`. -/
theorem continuousWithinAt_glue_of_mem_left (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hPK : P ⊆ K) (hc₁ : ContinuousOn u₁ (closure (O₁ ∩ K) ∩ P))
    (hc₂ : ContinuousOn u₂ (closure (O₂ ∩ K) ∩ P))
    (hb₂ : ∀ X ∈ (O₁ ∩ K) ∩ (closure (O₂ ∩ K) \ (O₂ ∩ K)) ∩ P, u₂ X < u₁ X)
    (hu₁₂ : ∀ X ∈ (O₁ ∩ K) ∩ (O₂ ∩ K), u X = max (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ (O₁ ∩ K) \ (O₂ ∩ K), u X = u₁ X) {X₀ : α} (hX₀P : X₀ ∈ P)
    (hX₀ : X₀ ∈ O₁ ∩ K) : ContinuousWithinAt u P X₀ := by
  have hPO₁ : P ∩ O₁ ⊆ O₁ ∩ K := fun X hX => ⟨hX.2, hPK hX.1⟩
  by_cases hX₀₂ : X₀ ∈ O₂ ∩ K
  · -- `u = max (u₁, u₂)` near `X₀`
    have hsub : P ∩ (O₁ ∩ O₂) ⊆ O₁ ∩ K ∩ (O₂ ∩ K) := fun X hX =>
      ⟨⟨hX.2.1, hPK hX.1⟩, hX.2.2, hPK hX.1⟩
    have h₁ : ContinuousWithinAt u₁ (P ∩ (O₁ ∩ O₂)) X₀ :=
      (hc₁ X₀ ⟨subset_closure hX₀, hX₀P⟩).mono fun X hX =>
        ⟨subset_closure (hsub hX).1, hX.1⟩
    have h₂ : ContinuousWithinAt u₂ (P ∩ (O₁ ∩ O₂)) X₀ :=
      (hc₂ X₀ ⟨subset_closure hX₀₂, hX₀P⟩).mono fun X hX =>
        ⟨subset_closure (hsub hX).2, hX.1⟩
    have h := ContinuousWithinAt.congr (h₁.max h₂) (fun X hX => hu₁₂ X (hsub hX))
      (hu₁₂ X₀ ⟨hX₀, hX₀₂⟩)
    exact (continuousWithinAt_inter ((hO₁.inter hO₂).mem_nhds ⟨hX₀.1, hX₀₂.1⟩)).mp h
  · -- `u = u₁` near `X₀`
    have hev : ∀ᶠ X in 𝓝 X₀, X ∈ P ∩ O₁ → X ∈ O₂ ∩ K → u₂ X ≤ u₁ X := by
      by_cases hcl : X₀ ∈ closure (O₂ ∩ K)
      · have hlt := hb₂ X₀ ⟨⟨hX₀, hcl, hX₀₂⟩, hX₀P⟩
        have h₁ : ContinuousWithinAt u₁ (closure (O₂ ∩ K) ∩ (P ∩ O₁)) X₀ :=
          (hc₁ X₀ ⟨subset_closure hX₀, hX₀P⟩).mono fun X hX =>
            ⟨subset_closure (hPO₁ hX.2), hX.2.1⟩
        have h₂ : ContinuousWithinAt u₂ (closure (O₂ ∩ K) ∩ (P ∩ O₁)) X₀ :=
          (hc₂ X₀ ⟨hcl, hX₀P⟩).mono fun X hX => ⟨hX.1, hX.2.1⟩
        have h := eventually_nhdsWithin_iff.mp (h₂.eventually_lt h₁ hlt)
        filter_upwards [h] with X hX hXP hX₂
        exact (hX ⟨subset_closure hX₂, hXP⟩).le
      · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with X hX _ hX₂
        exact absurd (subset_closure hX₂) hX
    have heq : u =ᶠ[𝓝[P ∩ O₁] X₀] u₁ := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hev] with X hX hXPO
      by_cases hX₂ : X ∈ O₂ ∩ K
      · rw [hu₁₂ X ⟨hPO₁ hXPO, hX₂⟩, max_eq_left (hX hXPO hX₂)]
      · exact hu₁' X ⟨hPO₁ hXPO, hX₂⟩
    have h₁ : ContinuousWithinAt u₁ (P ∩ O₁) X₀ :=
      (hc₁ X₀ ⟨subset_closure hX₀, hX₀P⟩).mono fun X hX => ⟨subset_closure (hPO₁ hX), hX.1⟩
    have h := h₁.congr_of_eventuallyEq heq (hu₁' X₀ ⟨hX₀, hX₀₂⟩)
    exact (continuousWithinAt_inter (hO₁.mem_nhds hX₀.1)).mp h

/-- **Continuity of the glued function** (Lam–Lou, Remark 1.1.2(5)). -/
theorem continuousOn_glue (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcover : K ⊆ (O₁ ∩ K) ∪ (O₂ ∩ K)) (hPK : P ⊆ K)
    (hc₁ : ContinuousOn u₁ (closure (O₁ ∩ K) ∩ P))
    (hc₂ : ContinuousOn u₂ (closure (O₂ ∩ K) ∩ P))
    (hb₁ : ∀ X ∈ (closure (O₁ ∩ K) \ (O₁ ∩ K)) ∩ (O₂ ∩ K) ∩ P, u₁ X < u₂ X)
    (hb₂ : ∀ X ∈ (O₁ ∩ K) ∩ (closure (O₂ ∩ K) \ (O₂ ∩ K)) ∩ P, u₂ X < u₁ X)
    (hu₁₂ : ∀ X ∈ (O₁ ∩ K) ∩ (O₂ ∩ K), u X = max (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ (O₁ ∩ K) \ (O₂ ∩ K), u X = u₁ X)
    (hu₂' : ∀ X ∈ (O₂ ∩ K) \ (O₁ ∩ K), u X = u₂ X) : ContinuousOn u P := by
  intro X₀ hX₀P
  rcases hcover (hPK hX₀P) with hX₀ | hX₀
  · exact continuousWithinAt_glue_of_mem_left hO₁ hO₂ hPK hc₁ hc₂ hb₂ hu₁₂ hu₁' hX₀P hX₀
  · refine continuousWithinAt_glue_of_mem_left hO₂ hO₁ hPK hc₂ hc₁ ?_ ?_ hu₂' hX₀P hX₀
    · exact fun X hX => hb₁ X ⟨⟨hX.1.2, hX.1.1⟩, hX.2⟩
    · exact fun X hX => by rw [max_comm]; exact hu₁₂ X ⟨hX.2, hX.1⟩

/-- **Continuity of the glued function**, version with `min`. -/
theorem continuousOn_glue_min (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcover : K ⊆ (O₁ ∩ K) ∪ (O₂ ∩ K)) (hPK : P ⊆ K)
    (hc₁ : ContinuousOn u₁ (closure (O₁ ∩ K) ∩ P))
    (hc₂ : ContinuousOn u₂ (closure (O₂ ∩ K) ∩ P))
    (hb₁ : ∀ X ∈ (closure (O₁ ∩ K) \ (O₁ ∩ K)) ∩ (O₂ ∩ K) ∩ P, u₂ X < u₁ X)
    (hb₂ : ∀ X ∈ (O₁ ∩ K) ∩ (closure (O₂ ∩ K) \ (O₂ ∩ K)) ∩ P, u₁ X < u₂ X)
    (hu₁₂ : ∀ X ∈ (O₁ ∩ K) ∩ (O₂ ∩ K), u X = min (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ (O₁ ∩ K) \ (O₂ ∩ K), u X = u₁ X)
    (hu₂' : ∀ X ∈ (O₂ ∩ K) \ (O₁ ∩ K), u X = u₂ X) : ContinuousOn u P := by
  have h := continuousOn_glue (u₁ := fun X => -u₁ X) (u₂ := fun X => -u₂ X)
    (u := fun X => -u X) hO₁ hO₂ hcover hPK hc₁.neg hc₂.neg
    (fun X hX => neg_lt_neg (hb₁ X hX)) (fun X hX => neg_lt_neg (hb₂ X hX))
    (fun X hX => by rw [hu₁₂ X hX, max_neg_neg]) (fun X hX => by rw [hu₁' X hX])
    (fun X hX => by rw [hu₂' X hX])
  simpa using h.neg

end Topology

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {K O₁ O₂ Γ R : Set (E × ℝ)} {Q : E × ℝ → (E × ℝ → ℝ) → Prop} {u₁ u₂ u : E × ℝ → ℝ}

/-- The maximum of two functions touched from below is touched from below. -/
theorem IsTouchedBelow.max (h₁ : IsTouchedBelow Γ R Q u₁) (h₂ : IsTouchedBelow Γ R Q u₂) :
    IsTouchedBelow Γ R Q (fun X => max (u₁ X) (u₂ X)) := by
  intro X₀ hX₀
  rcases le_total (u₂ X₀) (u₁ X₀) with h | h
  · obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQ⟩ := h₁ X₀ hX₀
    exact ⟨V, hX₀V, θ, hθ, fun X hX => (hle X hX).trans (le_max_left _ _),
      by rw [heq]; exact (max_eq_left h).symm, hQ⟩
  · obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQ⟩ := h₂ X₀ hX₀
    exact ⟨V, hX₀V, θ, hθ, fun X hX => (hle X hX).trans (le_max_right _ _),
      by rw [heq]; exact (max_eq_right h).symm, hQ⟩

/-- The minimum of two functions touched from above is touched from above. -/
theorem IsTouchedAbove.min (h₁ : IsTouchedAbove Γ R Q u₁) (h₂ : IsTouchedAbove Γ R Q u₂) :
    IsTouchedAbove Γ R Q (fun X => min (u₁ X) (u₂ X)) := by
  rw [isTouchedAbove_iff_neg] at h₁ h₂ ⊢
  simpa only [max_neg_neg] using IsTouchedBelow.max h₁ h₂

/-- One branch of `isTouchedBelow_glue`. -/
theorem isTouchedBelow_glue_branch (hO₁ : IsOpen O₁) (hRK : R ⊆ K)
    (hu₁ : IsTouchedBelow (O₁ ∩ K ∩ Γ) (O₁ ∩ K ∩ R) Q u₁) (hge : ∀ X ∈ O₁ ∩ K, u₁ X ≤ u X)
    {X₀ : E × ℝ} (hX₀Γ : X₀ ∈ Γ) (hX₀ : X₀ ∈ O₁ ∩ K) (hval : u X₀ = u₁ X₀) :
    ∃ V : Set (E × ℝ), X₀ ∈ V ∧ ∃ θ : E × ℝ → ℝ, IsC21On V θ ∧
      (∀ X ∈ V ∩ R, θ X ≤ u X) ∧ θ X₀ = u X₀ ∧ Q X₀ θ := by
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hQ⟩ := hu₁ X₀ ⟨hX₀, hX₀Γ⟩
  refine ⟨V ∩ O₁, ⟨hX₀V, hX₀.1⟩, θ, IsC21On.inter hθ hO₁, fun X hX => ?_, heq.trans hval.symm,
    hQ⟩
  have hXK := hRK hX.2
  exact (hle X ⟨hX.1.1, ⟨hX.1.2, hXK⟩, hX.2⟩).trans (hge X ⟨hX.1.2, hXK⟩)

/-- **Gluing touching functions from below** (Lam–Lou, Remark 1.1.2(5)): if `u_i` is touched from
below at the points of `A_i ∩ Γ` relative to `A_i ∩ R`, where `A_i = O_i ∩ K` cover `K` and
`Γ, R ⊆ K`, then the glued function `u` is touched from below at the points of `Γ` relative to
`R`. -/
theorem isTouchedBelow_glue (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcover : K ⊆ (O₁ ∩ K) ∪ (O₂ ∩ K)) (hΓK : Γ ⊆ K) (hRK : R ⊆ K)
    (hu₁ : IsTouchedBelow (O₁ ∩ K ∩ Γ) (O₁ ∩ K ∩ R) Q u₁)
    (hu₂ : IsTouchedBelow (O₂ ∩ K ∩ Γ) (O₂ ∩ K ∩ R) Q u₂)
    (hu₁₂ : ∀ X ∈ (O₁ ∩ K) ∩ (O₂ ∩ K), u X = max (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ (O₁ ∩ K) \ (O₂ ∩ K), u X = u₁ X)
    (hu₂' : ∀ X ∈ (O₂ ∩ K) \ (O₁ ∩ K), u X = u₂ X) : IsTouchedBelow Γ R Q u := by
  have hge₁ : ∀ X ∈ O₁ ∩ K, u₁ X ≤ u X := fun X hX => by
    by_cases hX₂ : X ∈ O₂ ∩ K
    · rw [hu₁₂ X ⟨hX, hX₂⟩]
      exact le_max_left _ _
    · rw [hu₁' X ⟨hX, hX₂⟩]
  have hge₂ : ∀ X ∈ O₂ ∩ K, u₂ X ≤ u X := fun X hX => by
    by_cases hX₁ : X ∈ O₁ ∩ K
    · rw [hu₁₂ X ⟨hX₁, hX⟩]
      exact le_max_right _ _
    · rw [hu₂' X ⟨hX, hX₁⟩]
  intro X₀ hX₀Γ
  rcases hcover (hΓK hX₀Γ) with hX₀ | hX₀
  · by_cases hX₀₂ : X₀ ∈ O₂ ∩ K
    · rcases max_choice (u₁ X₀) (u₂ X₀) with h | h
      · exact isTouchedBelow_glue_branch hO₁ hRK hu₁ hge₁ hX₀Γ hX₀
          ((hu₁₂ X₀ ⟨hX₀, hX₀₂⟩).trans h)
      · exact isTouchedBelow_glue_branch hO₂ hRK hu₂ hge₂ hX₀Γ hX₀₂
          ((hu₁₂ X₀ ⟨hX₀, hX₀₂⟩).trans h)
    · exact isTouchedBelow_glue_branch hO₁ hRK hu₁ hge₁ hX₀Γ hX₀ (hu₁' X₀ ⟨hX₀, hX₀₂⟩)
  · by_cases hX₀₁ : X₀ ∈ O₁ ∩ K
    · rcases max_choice (u₁ X₀) (u₂ X₀) with h | h
      · exact isTouchedBelow_glue_branch hO₁ hRK hu₁ hge₁ hX₀Γ hX₀₁
          ((hu₁₂ X₀ ⟨hX₀₁, hX₀⟩).trans h)
      · exact isTouchedBelow_glue_branch hO₂ hRK hu₂ hge₂ hX₀Γ hX₀
          ((hu₁₂ X₀ ⟨hX₀₁, hX₀⟩).trans h)
    · exact isTouchedBelow_glue_branch hO₂ hRK hu₂ hge₂ hX₀Γ hX₀ (hu₂' X₀ ⟨hX₀, hX₀₁⟩)

/-- **Gluing touching functions from above**, version with `min`. -/
theorem isTouchedAbove_glue (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂)
    (hcover : K ⊆ (O₁ ∩ K) ∪ (O₂ ∩ K)) (hΓK : Γ ⊆ K) (hRK : R ⊆ K)
    (hu₁ : IsTouchedAbove (O₁ ∩ K ∩ Γ) (O₁ ∩ K ∩ R) Q u₁)
    (hu₂ : IsTouchedAbove (O₂ ∩ K ∩ Γ) (O₂ ∩ K ∩ R) Q u₂)
    (hu₁₂ : ∀ X ∈ (O₁ ∩ K) ∩ (O₂ ∩ K), u X = min (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ (O₁ ∩ K) \ (O₂ ∩ K), u X = u₁ X)
    (hu₂' : ∀ X ∈ (O₂ ∩ K) \ (O₁ ∩ K), u X = u₂ X) : IsTouchedAbove Γ R Q u := by
  rw [isTouchedAbove_iff_neg] at hu₁ hu₂ ⊢
  exact isTouchedBelow_glue hO₁ hO₂ hcover hΓK hRK hu₁ hu₂
    (fun X hX => by rw [hu₁₂ X hX, max_neg_neg]) (fun X hX => by rw [hu₁' X hX])
    (fun X hX => by rw [hu₂' X hX])

end ReactionDiffusionLib.LamLou.Internal.Ch01Gen

end
