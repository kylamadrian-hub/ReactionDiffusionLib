/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.Internal.AppB.ConeBridge
public import ReactionDiffusionLib.LamLou.Internal.AppC.Derivative

/-!
# A sufficient condition for the first part of (H5) (Lam–Lou, Lemma E.1.11)

Let `S` satisfy (H1)–(H4) of Lam–Lou, Section E.1, and be continuously differentiable (within
`C = C₁ × C₂`) near `E₂ = (0, x̂₂)` with compact derivative `T = DS(E₂)`. Writing
`T(v₁, v₂) = (D₁S₁ v₁ + D₂S₁ v₂, D₁S₂ v₁ + D₂S₂ v₂)`:

* `D₂S₁(E₂) = 0`, because `S({0} × C₂) ⊆ {0} × C₂` and `x̂₂ ∈ Int C₂` (this is (E.5));
* `T` maps the cone `C₁ × (−X₂^+)` into itself (Step 1 of the book's proof): difference
  quotients `t⁻¹ (S(E₂ + t v) − E₂)` lie in it by (H1) and `S(C) ⊆ C`;
* if `r(T) ≥ 1`, the Krein–Rutman theorem (PaperLib, through
  `exists_eigenvector_gelfandRadius_of_isTotalCone`) gives `T v = r(T) v` with
  `v ∈ C₁ × (−X₂^+) \ {0}`; then `v₁ ≠ 0` (otherwise `r(T) ≤ r(D₂S₂(E₂)) < 1`),
  `v₁ ∈ Int C₁` and `v₂ ∈ −Int X₂^+` (Step 2), and `T v − v = (r(T) − 1) v ≥_K 0`.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.isTotalCone_of_interior_nonempty`
* `ReactionDiffusionLib.LamLou.AppE.tendsto_slope_of_hasFDerivWithinAt`
* `ReactionDiffusionLib.LamLou.AppE.lem_E_1_11`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, (E.5) and Lemma E.1.11; Appendix B, Theorem B.3.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology ContinuousLinearMap
open scoped Pointwise

section Cone

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The negative of a cone is a cone. -/
theorem isCone_neg {K : Set X} (hK : IsCone K) : IsCone (-K) := by
  refine IsCone.of_isProperConvexCone ⟨(AppC.isClosed hK).neg, hK.1.2.neg, ?_, ?_, ?_⟩
  · simpa using AppC.zero_mem hK
  · intro c hc x hx
    rw [Set.mem_neg] at hx ⊢
    rw [← smul_neg]
    exact AppC.smul_mem hK hc hx
  · intro x hx hnx
    rw [Set.mem_neg] at hx hnx
    rw [neg_neg] at hnx
    exact AppC.eq_zero_of_neg_mem hK hnx hx

/-- The product of two cones is a cone. -/
theorem isCone_prod {K : Set X} {L : Set Y} (hK : IsCone K) (hL : IsCone L) :
    IsCone (K ×ˢ L) := by
  refine IsCone.of_isProperConvexCone ⟨(AppC.isClosed hK).prod (AppC.isClosed hL),
    hK.1.2.prod hL.1.2, ⟨AppC.zero_mem hK, AppC.zero_mem hL⟩, ?_, ?_⟩
  · intro c hc x hx
    exact ⟨AppC.smul_mem hK hc hx.1, AppC.smul_mem hL hc hx.2⟩
  · intro x hx hnx
    exact Prod.ext (AppC.eq_zero_of_neg_mem hK hx.1 hnx.1)
      (AppC.eq_zero_of_neg_mem hL hx.2 hnx.2)

/-- A cone with nonempty interior is total: `K − K` is the whole space. -/
theorem isTotalCone_of_interior_nonempty {K : Set X} (hK : IsCone K)
    (hint : (interior K).Nonempty) : IsTotalCone K := by
  refine ⟨hK, ?_⟩
  obtain ⟨e, he⟩ := hint
  have : {z : X | ∃ x ∈ K, ∃ y ∈ K, z = x - y} = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨T, hT, hTz⟩ := AppC.exists_smul_sub_mem_of_mem_interior hK he z
    exact ⟨T • e, AppC.smul_mem hK hT.le (interior_subset he), T • e - z, hTz T le_rfl,
      (sub_sub_cancel _ _).symm⟩
  rw [this]
  exact dense_univ

end Cone

/-- One-sided directional derivative within a set: if `x + t v ∈ s` for small `t > 0`, then
`t⁻¹ (f(x + t v) − f(x)) → f'(v)` as `t → 0+`. -/
theorem tendsto_slope_of_hasFDerivWithinAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivWithinAt f f' s x) {v : E}
    (hv : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ s) :
    Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] 0) (𝓝 (f' v)) := by
  refine hf.lim (c := fun t : ℝ => t⁻¹) (d := fun t : ℝ => t • v) ?_ hv ?_
  · have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

section Linearization

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- Directions `v` with `v₁ ∈ C₁` are admissible at `E₂ = (0, x̂₂)`, `x̂₂ ∈ Int C₂`. -/
theorem eventually_add_smul_mem (hC₁ : IsCone C₁) (hx : xhat₂ ∈ interior C₂)
    {v : X₁ × X₂} (hv : v.1 ∈ C₁) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ((0 : X₁), xhat₂) + t • v ∈ C₁ ×ˢ C₂ := by
  have hc : Tendsto (fun t : ℝ => xhat₂ + t • v.2) (𝓝 0) (𝓝 xhat₂) := by
    have : Tendsto (fun t : ℝ => xhat₂ + t • v.2) (𝓝 0) (𝓝 (xhat₂ + (0 : ℝ) • v.2)) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    rwa [zero_smul, add_zero] at this
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, xhat₂ + t • v.2 ∈ C₂ :=
    hc.eventually (mem_interior_iff_mem_nhds.1 hx)
  filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
  refine ⟨?_, ht⟩
  change (0 : X₁) + t • v.1 ∈ C₁
  rw [zero_add]
  exact AppC.smul_mem hC₁ htpos.le hv

/-- **Lam–Lou, Lemma E.1.11** (with (H1)–(H4)). -/
theorem lem_E_1_11 [CompleteSpace X₁] [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hdiff : ∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    (hcpt : IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)))
    (h1 : (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) ''
        (P₂ \ {0}) ⊆ interior P₂ ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1)
    (h2 : (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
      (C₁ \ {0}) ⊆ interior C₁)
    (h3 : ∀ v ∈ interior C₁,
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) v ≠ 0) :
    IsCompactOperator (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) ∧
      gelfandRadius
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) < 1 ∧
      (1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) →
        ∃ v ∈ interior C₁ ×ˢ (-interior P₂),
          fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) v - v ∈ P₁ ×ˢ (-P₂)) := by
  set T := fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) with hTdef
  refine ⟨hcpt, h1.2, fun hr => ?_⟩
  have hC₁ : IsCone C₁ := hS.solid_C₁.1
  have hnP₂ : IsCone (-P₂) := isCone_neg hS.solid_P₂.1
  have hE₂C : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.zero_mem hC₁, interior_subset hS.h3_mem₂⟩
  have hT : HasFDerivWithinAt S T (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) := by
    obtain ⟨U, hU, hSU⟩ := hdiff
    have hd : DifferentiableWithinAt ℝ S (U ∩ C₁ ×ˢ C₂) ((0 : X₁), xhat₂) :=
      (hSU.differentiableOn one_ne_zero) _ ⟨mem_of_mem_nhds hU, hE₂C⟩
    rw [inter_comm] at hd
    exact ((differentiableWithinAt_inter hU).1 hd).hasFDerivWithinAt
  -- Step 1: `T` maps `C₁ × (−X₂^+)` into itself.
  have hKcone : IsCone (C₁ ×ˢ (-P₂)) := isCone_prod hC₁ hnP₂
  have hmono : ∀ v ∈ C₁ ×ˢ (-P₂), T v ∈ C₁ ×ˢ (-P₂) := by
    intro v hv
    have hev := eventually_add_smul_mem hC₁ hS.h3_mem₂ hv.1
    refine (AppC.isClosed hKcone).mem_of_tendsto (tendsto_slope_of_hasFDerivWithinAt hT hev) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with t ht (htpos : 0 < t)
    refine AppC.smul_mem hKcone (inv_nonneg.2 htpos.le) ?_
    rw [hS.h3_fixed₂]
    have htv : ((0 : X₁), xhat₂) + t • v - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := by
      rw [add_sub_cancel_left]
      exact ⟨hS.C₁_subset (AppC.smul_mem hC₁ htpos.le hv.1), AppC.smul_mem hnP₂ htpos.le hv.2⟩
    have hK2 : S (((0 : X₁), xhat₂) + t • v) - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) := by
      by_cases h0 : ((0 : X₁), xhat₂) + t • v - ((0 : X₁), xhat₂) = 0
      · rw [sub_eq_zero.1 h0, hS.h3_fixed₂, sub_self]
        exact ⟨AppC.zero_mem hS.solid_P₁.1, AppC.zero_mem hnP₂⟩
      · have := hS.h1_strictMono _ hE₂C _ ht ⟨htv, h0⟩
        rw [hS.h3_fixed₂] at this
        exact this.1
    refine ⟨?_, hK2.2⟩
    change (S (((0 : X₁), xhat₂) + t • v)).1 - 0 ∈ C₁
    rw [sub_zero]
    exact (hS.mapsTo ht).1
  -- (E.5): `D₂S₁(E₂) = 0`.
  have hT21 : ∀ w : X₂, (T (0, w)).1 = 0 := by
    intro w
    have hev := eventually_add_smul_mem (v := ((0 : X₁), w)) hC₁ hS.h3_mem₂ (AppC.zero_mem hC₁)
    have hlim := (continuous_fst.tendsto _).comp (tendsto_slope_of_hasFDerivWithinAt hT hev)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [hev] with t ht
    have hmem : S (((0 : X₁), xhat₂) + t • ((0 : X₁), w)) ∈ ({(0 : X₁)} ×ˢ C₂) := by
      apply hS.h3_mapsTo₂
      refine ⟨?_, ht.2⟩
      simp
    have h0 : (S (((0 : X₁), xhat₂) + t • ((0 : X₁), w))).1 = 0 := hmem.1
    change (0 : X₁) = (t⁻¹ • (S (((0 : X₁), xhat₂) + t • ((0 : X₁), w)) -
      S ((0 : X₁), xhat₂))).1
    rw [Prod.smul_fst, Prod.fst_sub, h0, hS.h3_fixed₂]
    simp
  -- Step 2: the Krein–Rutman eigenvector.
  set r := gelfandRadius T with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr
  have htot : IsTotalCone (C₁ ×ˢ (-P₂)) := by
    refine isTotalCone_of_interior_nonempty hKcone ?_
    obtain ⟨a, ha⟩ := hS.solid_C₁.2
    obtain ⟨b, hb⟩ := hS.solid_P₂.2
    rw [interior_prod_eq]
    refine ⟨(a, -b), ha, mem_interior_iff_mem_nhds.2 ?_⟩
    exact continuous_neg.continuousAt.preimage_mem_nhds
      (by rw [neg_neg]; exact mem_interior_iff_mem_nhds.1 hb)
  obtain ⟨⟨v₁, v₂⟩, ⟨hvK, hv0⟩, -, -, hTv, -⟩ := exists_eigenvector_gelfandRadius_of_isTotalCone
    hcpt (by rintro _ ⟨v, hv, rfl⟩; exact hmono v hv) hr0 htot
  have hsplit : T (v₁, v₂) = T (v₁, 0) + T (0, v₂) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hfst : (T (v₁, v₂)).1 = (fst ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ := by
    rw [hsplit, Prod.fst_add, hT21, add_zero]
    rfl
  have hsnd : (T (v₁, v₂)).2 = (snd ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ +
      (snd ℝ X₁ X₂ ∘L T ∘L inr ℝ X₁ X₂) v₂ := by
    rw [hsplit, Prod.snd_add]
    rfl
  have hA : (fst ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ = r • v₁ := by
    rw [← hfst, hTv]
    rfl
  have hBD : (snd ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ + (snd ℝ X₁ X₂ ∘L T ∘L inr ℝ X₁ X₂) v₂ =
      r • v₂ := by
    rw [← hsnd, hTv]
    rfl
  -- `v₁ ≠ 0`, since `r(D₂S₂(E₂)) < 1 ≤ r`.
  have hv₁0 : v₁ ≠ 0 := by
    intro hv₁
    subst hv₁
    have hv₂0 : v₂ ≠ 0 := fun h => hv0 (by rw [h, Prod.mk_zero_zero]; exact mem_singleton _)
    have hD : (snd ℝ X₁ X₂ ∘L T ∘L inr ℝ X₁ X₂) (-v₂) = r • (-v₂) := by
      rw [map_neg, smul_neg, ← hBD, map_zero, zero_add]
    have hle := (AppC.ofReal_le_bonsallConeSpectralRadius hS.solid_P₂.1 (Set.mem_neg.1 hvK.2)
      (neg_ne_zero.2 hv₂0) hr0.le hD).trans
      (AppC.bonsallConeSpectralRadius_le_gelfandRadius P₂ _)
    rw [ENNReal.ofReal_le_ofReal_iff (gelfandRadius_nonneg _)] at hle
    linarith [h1.2]
  -- `v₁ ∈ Int C₁`.
  have hv₁int : v₁ ∈ interior C₁ := by
    have h := h2 ⟨v₁, ⟨hvK.1, hv₁0⟩, rfl⟩
    rw [hA] at h
    have := AppC.smul_mem_interior hC₁ (inv_pos.2 hr0) h
    rwa [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at this
  -- `v₂ ∈ −Int X₂^+`.
  have hBK : -(snd ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ ∈ P₂ :=
    Set.mem_neg.1 (hmono (v₁, 0) ⟨hvK.1, AppC.zero_mem hnP₂⟩).2
  have hB0 : (snd ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ ≠ 0 := h3 v₁ hv₁int
  have hv₂0 : v₂ ≠ 0 := by
    intro h
    subst h
    apply hB0
    rw [map_zero, add_zero, smul_zero] at hBD
    exact hBD
  have hv₂int : -v₂ ∈ interior P₂ := by
    have hDv : (snd ℝ X₁ X₂ ∘L T ∘L inr ℝ X₁ X₂) (-v₂) ∈ interior P₂ :=
      h1.1 ⟨-v₂, ⟨Set.mem_neg.1 hvK.2, neg_ne_zero.2 hv₂0⟩, rfl⟩
    have hsum : r • (-v₂) = -(snd ℝ X₁ X₂ ∘L T ∘L inl ℝ X₁ X₂) v₁ +
        (snd ℝ X₁ X₂ ∘L T ∘L inr ℝ X₁ X₂) (-v₂) := by
      rw [map_neg, smul_neg, ← hBD]
      abel
    have h := AppC.add_mem_interior hS.solid_P₂.1 hBK hDv
    rw [← hsum] at h
    have := AppC.smul_mem_interior hS.solid_P₂.1 (inv_pos.2 hr0) h
    rwa [smul_smul, inv_mul_cancel₀ hr0.ne', one_smul] at this
  refine ⟨(v₁, v₂), ⟨hv₁int, Set.mem_neg.2 hv₂int⟩, ?_⟩
  rw [hTv]
  refine ⟨?_, ?_⟩
  · change r • v₁ - v₁ ∈ P₁
    rw [show r • v₁ - v₁ = (r - 1) • v₁ by rw [sub_smul, one_smul]]
    exact hS.C₁_subset (AppC.smul_mem hC₁ (by linarith) hvK.1)
  · change r • v₂ - v₂ ∈ -P₂
    rw [show r • v₂ - v₂ = (r - 1) • v₂ by rw [sub_smul, one_smul]]
    exact AppC.smul_mem hnP₂ (by linarith) hvK.2

end Linearization

end ReactionDiffusionLib.LamLou.AppE

end
