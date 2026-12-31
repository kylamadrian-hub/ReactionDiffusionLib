/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
public import ReactionDiffusionLib.LamLou.AppE.CompetitionH5
import ReactionDiffusionLib.LamLou.AppE.Internal.LemE114Linear
import ReactionDiffusionLib.LamLou.AppE.Internal.LinearInvasionTools
import ReactionDiffusionLib.LamLou.AppE.Internal.RepellingBoundary
import PaperLib.Dynamics.FixedPoints.OstrowskiStability

/-!
# `E₂` is repelling (Lam–Lou, Lemma E.1.14)

Lam–Lou, Lemma E.1.14. In the book: assume (H1)–(H5), that `E₂` is an isolated fixed point, and
that some fixed point `E*` with `E₂ ≪_K E* ≤_K E₁` satisfies `Sⁿ(x) → E*` for every
`x = (x₁, x₂) ∈ [E₂, E*]` with `x₁ ≠ 0`. Then `Sⁿ(x₁, x₂) ↛ E₂` whenever `x_i ≠ 0` for
`i = 1, 2`.

The proof follows the book's Steps 1–4.

* Step 1 (`hasFDerivAt_axis₂`, `iterate_axis₂`): on the axis `{0} × C₂` the map is
  `(0, x₂) ↦ (0, T(x₂))` with `T(x₂) = S₂(0, x₂)`; since `x̂₂ ∈ Int C₂`, `T` is differentiable at
  `x̂₂` with derivative `D₂S₂(E₂)`, and `r(D₂S₂(E₂)) < 1` gives the exponential decay (E.8) of
  `Tⁿ(x₂) − x̂₂` (Ostrowski's theorem, PaperLib).
* Step 2 (`one_le_gelfandRadius_fderivWithin_E₂`): `r(DS(E₂)) ≥ 1`; otherwise `E₂` attracts
  the points of `C` near it (chain rule `D(Sᵐ)(E₂) = DS(E₂)ᵐ` within `C` and Gelfand's
  formula), which contradicts the attraction of `E₂ + ε(E* − E₂)` to `E* ≠ E₂`.
* Step 3 (`exists_E9`): (E.9) `S(tv₁, tv₂ + x₂) ≥_K λ₂ t v + S(0, x₂)`; the book integrates
  `DS` along the segment, here the strict differentiability of `S` at `E₂` within `C`
  (`exists_norm_sub_sub_fderivWithin_le`, from the mean value inequality) and `v ∈ Int K` are
  used.
* Step 4 (`lem_E_1_14`): the comparison `Sⁿ(x) ≥_K λ₂ⁿ t v + Sⁿ(0, x₂ − t v₂)`. The decay of
  Step 1 holds along all `n` (not only `n = km`), and the orbit is compared with its tail
  instead of first reducing to `‖Sⁿ(x) − E₂‖ < δ` for all `n`.

Hypothesis 1 (`E₂` isolated) is not used by the argument.

## Main results

* `ReactionDiffusionLib.LamLou.AppE.lem_E_1_14`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Lemma E.1.14.
-/

public section

namespace ReactionDiffusionLib.LamLou.AppE

open Set Filter Topology ContinuousLinearMap
open scoped Pointwise

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- A map that is `C¹` on `U ∩ s` with `U ∈ 𝓝 x` has derivative `fderivWithin ℝ f s x` at `x`
within `s`. -/
private theorem hasFDerivWithinAt_of_contDiffOn_inter {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U s : Set E}
    {x : E} (hU : U ∈ 𝓝 x) (hf : ContDiffOn ℝ 1 f (U ∩ s)) (hx : x ∈ s) :
    HasFDerivWithinAt f (fderivWithin ℝ f s x) s x := by
  have h := (hf.differentiableOn one_ne_zero) x ⟨mem_of_mem_nhds hU, hx⟩
  rw [inter_comm] at h
  exact ((differentiableWithinAt_inter hU).1 h).hasFDerivWithinAt

/-- On the second axis, `Sⁿ(0, y) = (0, Tⁿ(y))` with `T(y) = S₂(0, y)`, and `Tⁿ(y) ∈ C₂`. -/
private theorem iterate_axis₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) {y : X₂}
    (hy : y ∈ C₂) (n : ℕ) :
    S^[n] ((0 : X₁), y) = ((0 : X₁), (fun z : X₂ => (S ((0 : X₁), z)).2)^[n] y) ∧
      (fun z : X₂ => (S ((0 : X₁), z)).2)^[n] y ∈ C₂ := by
  induction n with
  | zero => exact ⟨rfl, hy⟩
  | succ n ih =>
    have h := hS.h3_mapsTo₂ (x := ((0 : X₁), (fun z : X₂ => (S ((0 : X₁), z)).2)^[n] y))
      ⟨mem_singleton _, ih.2⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
    exact ⟨Prod.ext h.1 rfl, h.2⟩

/-- Step 1: `T(y) = S₂(0, y)` has derivative `D₂S₂(E₂)` at `x̂₂`. -/
private theorem hasFDerivAt_axis₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {U : Set (X₁ × X₂)} (hU : U ∈ 𝓝 ((0 : X₁), xhat₂))
    (hS1 : ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) :
    HasFDerivAt (fun y : X₂ => (S ((0 : X₁), y)).2)
      (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inr ℝ X₁ X₂) xhat₂ := by
  have hd := hasFDerivWithinAt_of_contDiffOn_inter hU hS1
    ⟨AppC.zero_mem hS.solid_C₁.1, interior_subset hS.h3_mem₂⟩
  have hι : HasFDerivWithinAt (fun y : X₂ => ((0 : X₁), y)) (inr ℝ X₁ X₂) C₂ xhat₂ :=
    (hasFDerivAt_prodMk_right (0 : X₁) xhat₂).hasFDerivWithinAt
  have hcomp := (hd.comp xhat₂ hι fun y hy => ⟨AppC.zero_mem hS.solid_C₁.1, hy⟩).snd
  exact hcomp.hasFDerivAt (mem_interior_iff_mem_nhds.1 hS.h3_mem₂)

/-- Step 2: `r(DS(E₂)) ≥ 1`, since otherwise `E₂` would attract the points of `C` near it. -/
private theorem one_le_gelfandRadius_fderivWithin_E₂
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEsC : Es ∈ C₁ ×ˢ C₂) (hEs₂ : Es - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂))
    (hEsattr : ∀ x ∈ C₁ ×ˢ C₂, x - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) → Es - x ∈ P₁ ×ˢ (-P₂) →
      x.1 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es))
    (hne : Es ≠ ((0 : X₁), xhat₂)) (hEs1 : Es.1 ≠ 0) :
    1 ≤ gelfandRadius (fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂)) := by
  set E₂ : X₁ × X₂ := ((0 : X₁), xhat₂) with hE₂
  have hK := isCone_K hS
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨N, hN1, hN⟩ := exists_norm_pow_lt_pow_of_gelfandRadius_lt _ hlt
  rw [one_pow] at hN
  obtain ⟨U, hU, hS1⟩ := hH5.1.2
  have hE₂C : E₂ ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hS.solid_C₁.1, interior_subset hS.h3_mem₂⟩
  have hd := hasFDerivWithinAt_of_contDiffOn_inter hU hS1 hE₂C
  have hit := hd.iterate hS.h3_fixed₂ hS.mapsTo N
  obtain ⟨δ, hδ, hconv⟩ := exists_tendsto_iterate_of_hasFDerivWithinAt hit
    (Function.iterate_fixed hS.h3_fixed₂ N) (hS.mapsTo.iterate N) hN
  set ε : ℝ := min (1 / 2) (δ / (2 * (‖Es - E₂‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  set y₀ : X₁ × X₂ := E₂ + ε • (Es - E₂) with hy₀
  have hy₀C : y₀ ∈ C₁ ×ˢ C₂ :=
    (hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2).add_smul_sub_mem hE₂C hEsC
      ⟨hε0.le, by linarith⟩
  have hy₀δ : ‖y₀ - E₂‖ < δ := by
    rw [hy₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
    calc ε * ‖Es - E₂‖ ≤ δ / (2 * (‖Es - E₂‖ + 1)) * ‖Es - E₂‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (Es - E₂)]
  have hy₀K : y₀ - E₂ ∈ P₁ ×ˢ (-P₂) := by
    rw [hy₀, add_sub_cancel_left]
    exact AppC.smul_mem hK hε0.le hEs₂
  have hEsy₀ : Es - y₀ ∈ P₁ ×ˢ (-P₂) := by
    have : Es - y₀ = (1 - ε) • (Es - E₂) := by rw [hy₀]; module
    rw [this]
    exact AppC.smul_mem hK (by linarith : (0 : ℝ) ≤ 1 - ε) hEs₂
  have hy₀1 : y₀.1 ≠ 0 := by
    change (0 : X₁) + ε • (Es.1 - 0) ≠ 0
    rw [zero_add, sub_zero]
    exact smul_ne_zero hε0.ne' hEs1
  have hlimEs := hEsattr y₀ hy₀C hy₀K hEsy₀ hy₀1
  have hmul : Tendsto (fun k : ℕ => N * k) atTop atTop :=
    tendsto_atTop_mono (fun k => by simpa using Nat.mul_le_mul_right k hN1) tendsto_id
  have hEs' : Tendsto (fun k : ℕ => S^[N]^[k] y₀) atTop (𝓝 Es) :=
    (hlimEs.comp hmul).congr fun k => by
      simp only [Function.comp_apply, Function.iterate_mul]
  exact hne (tendsto_nhds_unique hEs' (hconv y₀ hy₀C hy₀δ))

/-- Step 3, (E.9): for `v ∈ Int K` with `DS(E₂)[v] ≥_K v` and `λ < 1`,
`S(s v + (0, y)) ≥_K λ s v + S(0, y)` for `0 < s ≤ τ` and `‖y − x̂₂‖ < δ`. -/
private theorem exists_E9 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {U : Set (X₁ × X₂)} (hU : U ∈ 𝓝 ((0 : X₁), xhat₂))
    (hS1 : ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂))
    {v : X₁ × X₂} (hvK : v ∈ interior (P₁ ×ˢ (-P₂))) (hv₁ : v.1 ∈ C₁)
    (hAv : fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) v - v ∈ P₁ ×ˢ (-P₂))
    {lam : ℝ} (hlam : lam < 1) :
    ∃ δ > 0, ∃ τ > 0, (∀ y : X₂, ‖y - xhat₂‖ < δ → y ∈ C₂) ∧
      ∀ y : X₂, ‖y - xhat₂‖ < δ → ∀ s : ℝ, 0 < s → s ≤ τ →
        s • v + ((0 : X₁), y) ∈ C₁ ×ˢ C₂ ∧
        S (s • v + ((0 : X₁), y)) - S ((0 : X₁), y) - (lam * s) • v ∈ P₁ ×ˢ (-P₂) := by
  set E₂ : X₁ × X₂ := ((0 : X₁), xhat₂) with hE₂
  set A := fderivWithin ℝ S (C₁ ×ˢ C₂) E₂ with hA
  have hK := isCone_K hS
  have hC₁ := hS.solid_C₁.1
  have hconv : Convex ℝ (C₁ ×ˢ C₂) := hC₁.1.2.prod hS.solid_C₂.1.1.2
  have hE₂C : E₂ ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hC₁, interior_subset hS.h3_mem₂⟩
  have hlam' : 0 < 1 - lam := by linarith
  obtain ⟨ρ, hρ, hρK⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hvK)
  set ε : ℝ := (1 - lam) * ρ / (2 * (‖v‖ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  -- strict differentiability at `E₂` within `C` (`LinearInvasionTools.lean`)
  have hint : (interior (C₁ ×ˢ C₂)).Nonempty := by
    rw [interior_prod_eq]
    exact hS.solid_C₁.2.prod hS.solid_C₂.2
  obtain ⟨r, hr0, hMVI⟩ := exists_norm_sub_sub_fderivWithin_le hconv hint hE₂C hU hS1 hε0
  -- the radii
  obtain ⟨δC, hδC, hδCsub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hS.h3_mem₂)
  set ρ' : ℝ := min δC r with hρ'
  have hρ'0 : 0 < ρ' := lt_min hδC hr0
  have hρ'δC : ρ' ≤ δC := min_le_left _ _
  have hρ'r : ρ' ≤ r := min_le_right _ _
  have hyC : ∀ y : X₂, ‖y - xhat₂‖ < ρ' / 2 → y ∈ C₂ := fun y hy =>
    hδCsub (mem_ball_iff_norm.2 (by linarith))
  refine ⟨ρ' / 2, by positivity, ρ' / (4 * (‖v‖ + 1)), by positivity, hyC, ?_⟩
  intro y hy s hs hsτ
  have hqE : ‖((0 : X₁), y) - E₂‖ = ‖y - xhat₂‖ := by
    simp [hE₂, Prod.norm_def]
  have hsv : ‖s • v‖ ≤ ρ' / 4 := by
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖v‖ ≤ ρ' / (4 * (‖v‖ + 1)) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hsτ (norm_nonneg _)
      _ ≤ ρ' / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg v]
  have hpE : ‖s • v + ((0 : X₁), y) - E₂‖ < ρ' := by
    rw [add_sub_assoc]
    calc _ ≤ ‖s • v‖ + ‖((0 : X₁), y) - E₂‖ := norm_add_le _ _
      _ < ρ' := by rw [hqE]; linarith
  have hqC : ((0 : X₁), y) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hC₁, hyC y hy⟩
  have hpC : s • v + ((0 : X₁), y) ∈ C₁ ×ˢ C₂ := by
    refine ⟨?_, ?_⟩
    · change s • v.1 + 0 ∈ C₁
      rw [add_zero]
      exact AppC.smul_mem hC₁ hs.le hv₁
    · apply hδCsub
      rw [mem_ball_iff_norm]
      exact lt_of_le_of_lt (norm_snd_le (s • v + ((0 : X₁), y) - E₂))
        (lt_of_lt_of_le hpE hρ'δC)
  refine ⟨hpC, ?_⟩
  have he := hMVI _ hqC _ hpC (by rw [hqE]; linarith) (lt_of_lt_of_le hpE hρ'r)
  rw [add_sub_cancel_right, map_smul] at he
  have hc : 0 < (1 - lam) * s := by positivity
  have hεv : ε * ‖v‖ < (1 - lam) * ρ := by
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h1 : 0 < (1 - lam) * ρ := by positivity
    nlinarith [norm_nonneg v, mul_pos h1 (by positivity : (0 : ℝ) < ‖v‖ + 2)]
  have hball : v + ((1 - lam) * s)⁻¹ •
      (S (s • v + ((0 : X₁), y)) - S ((0 : X₁), y) - s • A v) ∈ P₁ ×ˢ (-P₂) := by
    apply hρK
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hc.le), inv_mul_lt_iff₀ hc]
    calc _ ≤ ε * ‖s • v‖ := he
      _ = s * (ε * ‖v‖) := by rw [norm_smul, Real.norm_of_nonneg hs.le]; ring
      _ < s * ((1 - lam) * ρ) := mul_lt_mul_of_pos_left hεv hs
      _ = (1 - lam) * s * ρ := by ring
  have hsum := AppC.add_mem hK (AppC.smul_mem hK hs.le hAv) (AppC.smul_mem hK hc.le hball)
  convert hsum using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  module

/-- **Lam–Lou, Lemma E.1.14** (Step 4 of the book's proof). Hypothesis 1 (`E₂` isolated) and
completeness are not needed by the argument. -/
theorem lem_E_1_14 (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hH5 : CompetitionH5 P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    {Es : X₁ × X₂} (hEsC : Es ∈ C₁ ×ˢ C₂)
    (hEs₂ : Es - ((0 : X₁), xhat₂) ∈ interior (P₁ ×ˢ (-P₂)))
    (hEsattr : ∀ x ∈ C₁ ×ˢ C₂, x - ((0 : X₁), xhat₂) ∈ P₁ ×ˢ (-P₂) → Es - x ∈ P₁ ×ˢ (-P₂) →
      x.1 ≠ 0 → Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 Es)) :
    ∀ x ∈ C₁ ×ˢ C₂, x.1 ≠ 0 → x.2 ≠ 0 →
      ¬ Tendsto (fun n : ℕ => S^[n] x) atTop (𝓝 ((0 : X₁), xhat₂)) := by
  intro x hx hx1 hx2 hlim
  set E₂ : X₁ × X₂ := ((0 : X₁), xhat₂) with hE₂
  have hK := isCone_K hS
  have h0K : (0 : X₁ × X₂) ∉ interior (P₁ ×ˢ (-P₂)) :=
    AppC.zero_notMem_interior hK (e := (x.1, (0 : X₂))) fun h => hx1 (congrArg Prod.fst h)
  have h0P₁ : (0 : X₁) ∉ interior P₁ := AppC.zero_notMem_interior hS.solid_P₁.1 hx1
  have hfst : ∀ z : X₁ × X₂, z - E₂ ∈ interior (P₁ ×ˢ (-P₂)) → z.1 ≠ 0 := by
    intro z hz h
    rw [interior_prod_eq] at hz
    have h1 : z.1 - 0 ∈ interior P₁ := hz.1
    rw [h, sub_zero] at h1
    exact h0P₁ h1
  have hne : Es ≠ E₂ := fun h => h0K (by rw [h, sub_self] at hEs₂; exact hEs₂)
  -- Step 2 and the vector `v` of (H5)
  have hr := one_le_gelfandRadius_fderivWithin_E₂ hS hH5 hEsC (interior_subset hEs₂) hEsattr
    hne (hfst Es hEs₂)
  obtain ⟨v, hv, hAv⟩ := hH5.2.1.2.2 hr
  have hvK : v ∈ interior (P₁ ×ˢ (-P₂)) := by
    rw [interior_prod_eq]
    exact ⟨interior_mono hS.C₁_subset hv.1,
      interior_maximal (neg_subset_neg.2 interior_subset) isOpen_interior.neg hv.2⟩
  -- Step 1
  obtain ⟨U, hU, hS1⟩ := hH5.1.2
  set T : X₂ → X₂ := fun z => (S ((0 : X₁), z)).2 with hT
  have hTd := hasFDerivAt_axis₂ hS hU hS1
  have hTfix : T xhat₂ = xhat₂ := by
    change (S ((0 : X₁), xhat₂)).2 = xhat₂
    rw [hS.h3_fixed₂]
  set r₁ : ℝ := (gelfandRadius
    (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) E₂ ∘L inr ℝ X₁ X₂) + 1) / 2 with hr₁
  have hg := hH5.2.1.2.1
  have hg0 := gelfandRadius_nonneg
    (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) E₂ ∘L inr ℝ X₁ X₂)
  obtain ⟨N, hN1, hN⟩ := exists_norm_pow_lt_pow_of_gelfandRadius_lt
    (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) E₂ ∘L inr ℝ X₁ X₂)
    (show _ < r₁ by rw [hr₁]; linarith)
  set r : ℝ := (r₁ + 1) / 2 with hr
  set lam : ℝ := (r + 1) / 2 with hlam
  have hr₁0 : 0 ≤ r₁ := by rw [hr₁]; linarith
  have hr₁1 : r₁ < 1 := by rw [hr₁]; linarith
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r < 1 := by rw [hr]; linarith
  have hrlam : r < lam := by rw [hlam]; linarith
  have hlam0 : 0 < lam := by linarith
  have hlam1 : lam < 1 := by rw [hlam]; linarith
  obtain ⟨δO, hδO, CO, hCO, hOst⟩ := Dynamics.ostrowski_local_linear_convergence_of_pow_norm_le
    hTfix hTd hr₁0 hr₁1 (show r₁ < r by rw [hr]; linarith) hN1 hN.le
  -- Step 3
  obtain ⟨δ₃, hδ₃, τ, hτ, hδ₃C, hE9⟩ :=
    exists_E9 hS hU hS1 hvK (interior_subset hv.1) hAv hlam1
  -- the starting point `x₀ = S^{M+1}(x) ∈ Int C` close to `E₂`
  set η : ℝ := min δO (δ₃ / CO) / 2 with hη
  have hCO0 : 0 < CO := by linarith
  have hη0 : 0 < η := by rw [hη]; exact half_pos (lt_min hδO (by positivity))
  have hηO : η < δO := by
    rw [hη]; linarith [min_le_left δO (δ₃ / CO), lt_min hδO (div_pos hδ₃ hCO0)]
  have hηC : CO * η ≤ δ₃ / 2 := by
    rw [hη]
    have := min_le_right δO (δ₃ / CO)
    calc CO * (min δO (δ₃ / CO) / 2) ≤ CO * (δ₃ / CO / 2) := by gcongr
      _ = δ₃ / 2 := by field_simp
  have hηδ₃ : η < δ₃ := by nlinarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 hlim (η / 2) (by positivity)
  set x₀ := S^[M + 1] x with hx₀
  have hx₀int : x₀ ∈ interior (C₁ ×ˢ C₂) := iterate_succ_mem_interior hS hx hx1 hx2 M
  have hx₀C : x₀ ∈ C₁ ×ˢ C₂ := interior_subset hx₀int
  have hx₀E : ‖x₀ - E₂‖ < η / 2 := by rw [← dist_eq_norm]; exact hM (M + 1) (by omega)
  have hx₀1 : x₀.1 ∈ interior P₁ := by
    rw [interior_prod_eq] at hx₀int
    exact interior_mono hS.C₁_subset hx₀int.1
  have hx₀lim : Tendsto (fun n : ℕ => S^[n] x₀) atTop (𝓝 E₂) :=
    ((tendsto_add_atTop_iff_nat (M + 1)).2 hlim).congr fun n => by
      rw [hx₀, ← Function.iterate_add_apply]
  obtain ⟨s₀, hs₀, hs₀sub⟩ := AppC.exists_sub_smul_mem_of_mem_interior hx₀1 v.1
  set t : ℝ := min (min s₀ τ) (η / 2 / (‖v‖ + 1)) with ht
  have ht0 : 0 < t := lt_min (lt_min hs₀ hτ) (by positivity)
  have hts₀ : t ≤ s₀ := (min_le_left _ _).trans (min_le_left _ _)
  have htτ : t ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have htv : t * ‖v‖ < η / 2 := by
    calc t * ‖v‖ ≤ η / 2 / (‖v‖ + 1) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < η / 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
  set y₀ : X₂ := x₀.2 - t • v.2 with hy₀
  have hy₀η : ‖y₀ - xhat₂‖ < η := by
    have : y₀ - xhat₂ = (x₀ - E₂).2 - t • v.2 := by rw [hy₀, hE₂, Prod.snd_sub]; abel
    rw [this]
    calc _ ≤ ‖(x₀ - E₂).2‖ + ‖t • v.2‖ := norm_sub_le _ _
      _ ≤ ‖x₀ - E₂‖ + t * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
        gcongr
        · exact norm_snd_le _
        · exact norm_snd_le _
      _ < η := by linarith
  have hy₀C₂ : y₀ ∈ C₂ := hδ₃C y₀ (by linarith)
  have hTbound := (hOst y₀ (mem_ball_iff_norm.2 (by linarith))).1
  have hTδ : ∀ j : ℕ, ‖T^[j] y₀ - xhat₂‖ < δ₃ := by
    intro j
    have hrj : r ^ j ≤ 1 := pow_le_one₀ hr0 hr1.le
    calc _ ≤ CO * r ^ j * ‖y₀ - xhat₂‖ := hTbound j
      _ ≤ CO * 1 * η := by gcongr
      _ < δ₃ := by linarith
  have hsn : ∀ n : ℕ, 0 < lam ^ n * t := fun n => by positivity
  have hsτ : ∀ n : ℕ, lam ^ n * t ≤ τ := fun n =>
    (mul_le_of_le_one_left ht0.le (pow_le_one₀ hlam0.le hlam1.le)).trans htτ
  -- Step 4: `Sⁿ(x₀) ≥_K λⁿ t v + Sⁿ(0, y₀)`
  have hcomp : ∀ n : ℕ, (lam ^ n * t) • v + ((0 : X₁), T^[n] y₀) ∈ C₁ ×ˢ C₂ ∧
      S^[n] x₀ - ((lam ^ n * t) • v + ((0 : X₁), T^[n] y₀)) ∈ P₁ ×ˢ (-P₂) := by
    intro n
    refine ⟨(hE9 _ (hTδ n) _ (hsn n) (hsτ n)).1, ?_⟩
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · change x₀.1 - ((lam ^ 0 * t) • v.1 + 0) ∈ P₁
        rw [pow_zero, one_mul, add_zero]
        exact hs₀sub t ht0.le hts₀
      · change x₀.2 - ((lam ^ 0 * t) • v.2 + y₀) ∈ -P₂
        rw [pow_zero, one_mul, hy₀, add_sub_cancel, sub_self]
        exact AppC.zero_mem (isCone_neg hS.solid_P₂.1)
    | succ n ih =>
      have hmemC := (hE9 _ (hTδ n) _ (hsn n) (hsτ n)).1
      have h1 := sub_mem_of_sub_mem hS hmemC (hS.mapsTo.iterate n hx₀C) ih
      have h2 := (hE9 _ (hTδ n) _ (hsn n) (hsτ n)).2
      have hSaxis : S ((0 : X₁), T^[n] y₀) = ((0 : X₁), T^[n + 1] y₀) := by
        have h := (iterate_axis₂ hS hy₀C₂ (n + 1)).1
        rw [Function.iterate_succ_apply', (iterate_axis₂ hS hy₀C₂ n).1] at h
        exact h
      rw [hSaxis] at h2
      have := AppC.add_mem hK h1 h2
      rw [Function.iterate_succ_apply']
      convert this using 1
      rw [pow_succ]
      module
  -- the error term `wₙ = (λⁿ t)⁻¹ (Sⁿ(0, y₀) − E₂)` tends to zero
  obtain ⟨ρ, hρ, hρK⟩ := Metric.isOpen_iff.1 isOpen_interior v hvK
  have hw : Tendsto (fun n : ℕ => ‖(lam ^ n * t)⁻¹ • (((0 : X₁), T^[n] y₀) - E₂)‖)
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun n : ℕ => CO * ‖y₀ - xhat₂‖ / t * (r / lam) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hlam0).2 hrlam)).const_mul (CO * ‖y₀ - xhat₂‖ / t)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim0
    have hnorm : ‖((0 : X₁), T^[n] y₀) - E₂‖ = ‖T^[n] y₀ - xhat₂‖ := by
      simp [hE₂, Prod.norm_def]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hsn n).le), hnorm]
    calc _ ≤ (lam ^ n * t)⁻¹ * (CO * r ^ n * ‖y₀ - xhat₂‖) :=
          mul_le_mul_of_nonneg_left (hTbound n) (inv_nonneg.2 (hsn n).le)
      _ = CO * ‖y₀ - xhat₂‖ / t * (r / lam) ^ n := by
        have key : ∀ L R a c t' : ℝ, 0 < L → 0 < t' →
            (L * t')⁻¹ * (c * R * a) = c * a / t' * (R / L) := by
          intro L R a c t' hL ht'
          field_simp
        rw [div_pow r lam n]
        exact key _ _ _ _ _ (pow_pos hlam0 n) ht0
  have hev1 := hw.eventually (eventually_lt_nhds hρ)
  have hev2 : ∀ᶠ n : ℕ in atTop, Es - S^[n] x₀ ∈ interior (P₁ ×ˢ (-P₂)) :=
    (tendsto_const_nhds.sub hx₀lim).eventually (isOpen_interior.mem_nhds hEs₂)
  obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
  have hx'C : S^[n] x₀ ∈ C₁ ×ˢ C₂ := hS.mapsTo.iterate n hx₀C
  have hx'int : S^[n] x₀ - E₂ ∈ interior (P₁ ×ˢ (-P₂)) := by
    have hdecomp : S^[n] x₀ - E₂ =
        (S^[n] x₀ - ((lam ^ n * t) • v + ((0 : X₁), T^[n] y₀))) +
          (lam ^ n * t) • (v + (lam ^ n * t)⁻¹ • (((0 : X₁), T^[n] y₀) - E₂)) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ (hsn n).ne', one_smul]
      abel
    rw [hdecomp]
    refine AppC.add_mem_interior hK (hcomp n).2 (AppC.smul_mem_interior hK (hsn n) (hρK ?_))
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hn1
  have hlim' := hEsattr _ hx'C (interior_subset hx'int) (interior_subset hn2)
    (hfst _ hx'int)
  have hlim'' : Tendsto (fun k : ℕ => S^[k] (S^[n] x₀)) atTop (𝓝 E₂) :=
    ((tendsto_add_atTop_iff_nat n).2 hx₀lim).congr fun k => by
      rw [Function.iterate_add_apply]
  exact hne (tendsto_nhds_unique hlim' hlim'')

end ReactionDiffusionLib.LamLou.AppE

end
