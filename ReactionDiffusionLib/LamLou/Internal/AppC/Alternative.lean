/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.AppC.Derivative

/-!
# Lam–Lou, Corollary C.1.5 (proof)

Under (S1)–(S3) and one of (S4) (with `f` continuous) or (S5),
exactly one of the alternatives holds: `S` has no fixed point in `C ∩ Int K` (and then
`Sⁿ(x) → 0` on `C \ {0}`), or `S(x₀) ≥_K x₀` for some `x₀ ∈ C \ {0}` (and then `S` has a unique
fixed point `x* ∈ C ∩ Int K` attracting `C \ {0}`). Under (S5), the derivative `L` plays the
role of `f` (`ReactionDiffusionLib.LamLou.AppC.tendsto_inv_smul_of_hasFDerivWithinAt`).

## Main results

* `ReactionDiffusionLib.LamLou.AppC.exists_limitMap_of_S45`
* `ReactionDiffusionLib.LamLou.AppC.cor_C_1_5`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix C, Corollary C.1.5.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppC

open Set Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- (S4) or (S5) gives a compact, continuous limit map `f : C → C`. -/
theorem exists_limitMap_of_S45 [CompleteSpace X] {C : Set X} (hC : IsCone C) {S : X → X}
    (hSC : MapsTo S C C) (hS0 : S 0 = 0)
    (hS45 : (∃ f : X → X, MapsTo f C C ∧ IsCompactMapOn C f ∧ ContinuousOn f C ∧
        ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) ∨
      (IsCompactMapOn C S ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt S L C 0)) :
    ∃ f : X → X, MapsTo f C C ∧ IsCompactMapOn C f ∧ ContinuousOn f C ∧
      ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x)) := by
  rcases hS45 with h | ⟨hS5, L, hL⟩
  · exact h
  · exact ⟨L, mapsTo_of_hasFDerivWithinAt hC hSC hS0 hL,
      isCompactMapOn_of_hasFDerivWithinAt hC hS0 hS5 hL, L.continuous.continuousOn,
      fun x hx => tendsto_inv_smul_of_hasFDerivWithinAt hS0 hL hx hC⟩

/-- (S3) forces `0 ∉ C ∩ Int K`. -/
theorem zero_notMem_inter_interior {K C : Set X} {S : X → X} (hS0 : S 0 = 0)
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0}) : (0 : X) ∉ C ∩ interior K := by
  intro h
  have := (hS3 0 h (1 / 2) (by norm_num) (by norm_num)).2
  simp [hS0] at this

/-- **Lam–Lou, Corollary C.1.5** (statement of `lamlou_cor_C_1_5`). -/
theorem cor_C_1_5 [CompleteSpace X]
    {K C : Set X} (hK : IsSolidCone K) (hC : IsCone C) (hCK : C ⊆ K)
    {S : X → X} (hSC : MapsTo S C C) (hScont : ContinuousOn S C)
    (hS1 : S 0 = 0 ∧
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, x₂ - x₁ ∈ K \ {0} → S x₂ - S x₁ ∈ interior K)
    (hS2 : ∀ x ∈ C, IsCompact (closure (range fun n : ℕ => S^[n + 1] x)))
    (hS3 : ∀ x ∈ C ∩ interior K, ∀ lam : ℝ, 0 < lam → lam < 1 →
      S (lam • x) - lam • S x ∈ K \ {0})
    (hS45 : (∃ f : X → X, MapsTo f C C ∧ IsCompactMapOn C f ∧ ContinuousOn f C ∧
        ∀ x ∈ C, Tendsto (fun lam : ℝ => lam⁻¹ • S (lam • x)) (𝓝[>] 0) (𝓝 (f x))) ∨
      (IsCompactMapOn C S ∧ ∃ L : X →L[ℝ] X, HasFDerivWithinAt S L C 0)) :
    Xor (¬ ∃ x ∈ C ∩ interior K, S x = x) (∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K) ∧
    ((¬ ∃ x ∈ C ∩ interior K, S x = x) →
      ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 0)) ∧
    ((∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K) →
      ∃ xs ∈ C ∩ interior K, S xs = xs ∧ (∀ y ∈ C ∩ interior K, S y = y → y = xs) ∧
        ∀ x ∈ C \ {0}, Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 xs)) := by
  obtain ⟨f, hfC, hfc, hfcont, hS4⟩ := exists_limitMap_of_S45 hC hSC hS1.1 hS45
  obtain ⟨-, hP1, hP2⟩ := thm_C_1_3 hK hC hCK hSC hScont hS1 hS2 hS3 hfC hfc hfcont hS4
  have h0 := zero_notMem_inter_interior hS1.1 hS3
  -- `r̃ ≤ 1`: no fixed point in `C ∩ Int K`, and no `x₀` with `S(x₀) ≥_K x₀`
  have hA : bonsallConeSpectralRadius C f ≤ 1 → ¬ ∃ x ∈ C ∩ interior K, S x = x := by
    rintro hr ⟨x, hx, hSx⟩
    have hlim := hP1 hr x hx.1
    simp only [Function.iterate_fixed hSx] at hlim
    have hx0 : x = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact h0 (hx0 ▸ hx)
  have hnB : bonsallConeSpectralRadius C f ≤ 1 → ¬ ∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K := by
    rintro hr ⟨x₀, hx₀, hSx₀⟩
    have hup : ∀ n, S^[n] x₀ - x₀ ∈ K := by
      intro n
      induction n with
      | zero => simpa using zero_mem hK.1
      | succ n ih =>
        have h1 := iterate_sub_mem hK.1 hSC hS1.2 hx₀.1 (hSC hx₀.1) hSx₀ n
        rw [Function.iterate_succ_apply]
        exact sub_mem_trans hK.1 ih h1
    have hlim := hP1 hr x₀ hx₀.1
    have hneg : 0 - x₀ ∈ K := (isClosed hK.1).mem_of_tendsto (hlim.sub tendsto_const_nhds)
      (Eventually.of_forall hup)
    rw [zero_sub] at hneg
    exact hx₀.2 (eq_zero_of_neg_mem hK.1 (hCK hx₀.1) hneg)
  -- `r̃ > 1`: a fixed point in `C ∩ Int K`, which is an `x₀`
  have hnA : 1 < bonsallConeSpectralRadius C f → ∃ x ∈ C ∩ interior K, S x = x := by
    intro hr
    obtain ⟨xs, hxs, hSxs, -⟩ := hP2 hr
    exact ⟨xs, hxs, hSxs⟩
  have hB : 1 < bonsallConeSpectralRadius C f → ∃ x₀ ∈ C \ {0}, S x₀ - x₀ ∈ K := by
    intro hr
    obtain ⟨xs, hxs, hSxs, -⟩ := hP2 hr
    refine ⟨xs, ⟨hxs.1, fun h => h0 (h ▸ hxs)⟩, ?_⟩
    rw [hSxs, sub_self]; exact zero_mem hK.1
  refine ⟨?_, fun hA' x hx => ?_, fun hB' => ?_⟩
  · rcases le_or_gt (bonsallConeSpectralRadius C f) 1 with hr | hr
    · exact Or.inl ⟨hA hr, hnB hr⟩
    · exact Or.inr ⟨hB hr, not_not.mpr (hnA hr)⟩
  · rcases le_or_gt (bonsallConeSpectralRadius C f) 1 with hr | hr
    · exact hP1 hr x hx.1
    · exact absurd (hnA hr) hA'
  · rcases le_or_gt (bonsallConeSpectralRadius C f) 1 with hr | hr
    · exact absurd hB' (hnB hr)
    · exact hP2 hr

end ReactionDiffusionLib.LamLou.AppC

end
