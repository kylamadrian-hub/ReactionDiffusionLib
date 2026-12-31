/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import ReactionDiffusionLib.LamLou.AppB.IsSolidCone
public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
import ReactionDiffusionLib.LamLou.AppE.Internal.LinearInvasionTools
import ReactionDiffusionLib.LamLou.Internal.AppB.KreinRutmanStrong
import ReactionDiffusionLib.LamLou.Internal.AppC.ConeOrder

/-!
# Linearised invasion implies condition (E.4) (Step 1 of Lam–Lou, Proposition E.1.9)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
Proposition E.1.9, condition 2: `S : C → C` is continuously differentiable near `E₂`, with
`D₁S₁(E₂) : X₁ → X₁` compact and strongly positive w.r.t. `C₁` and `r(D₁S₁(E₂)) > 1`.
Condition 1 (E.4): for some `δ > 0` and `u₁ ∈ C₁ \ {0}`, `S₁(tu₁, x₂) ≥ tu₁` for all
`0 ≤ t ≤ 1` and all `(0, x₂) ∈ B_δ(E₂)`.

Under (H1)–(H4), condition 2 implies condition 1, in the encoding of the statement
`lamlou_prop_E_1_9` (and symmetrically at `E₁`, in the encoding of `hE₁` in
`lamlou_cor_E_1_10`).

Proof (Step 1 of the book's proof). Write `T = D₁S₁(E₂)`, `r = r(T) > 1`. By the Krein–Rutman
theorem (strong form) there is `u ∈ Int C₁ ⊆ Int X₁^+` with `T u = r u`; fix `η > 0` with
`B̄_η(u) ⊆ X₁^+`. Since `S` is `C¹` near `E₂` within the convex set `C` with nonempty interior,
`‖S(y) − S(x) − DS(E₂)(y − x)‖ ≤ ε ‖y − x‖` for `x, y ∈ C` near `E₂`, with
`ε ‖u‖ ≤ (r − 1) η`. As `S₁(0, x₂) = 0` (by (H3)), for `u₁ = s u` with `s > 0` small,
`S₁(t u₁, x₂) − t u₁ = t s (r − 1) u + R` with `‖R‖ ≤ t s (r − 1) η`, which lies in `X₁^+`.

## Main results

* `ReactionDiffusionLib.LamLou.exists_eigenvector_closedBall_subset`
* `ReactionDiffusionLib.LamLou.exists_E4_of_linearInvasion_E₂`
* `ReactionDiffusionLib.LamLou.exists_E4_of_linearInvasion_E₁`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Appendix E, Proposition E.1.9 (Step 1 of the proof) and Corollary E.1.10.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set Filter Topology Metric ContinuousLinearMap

/-- Krein–Rutman eigenvector well inside the larger cone: if `T` is compact, maps `C \ {0}` into
`Int C`, and `r(T) > 1`, where `C ⊆ P` are solid cones, then there are `u ∈ C \ {0}` with
`T u = r(T) u` and `η > 0` with `closedBall u η ⊆ P`. -/
theorem exists_eigenvector_closedBall_subset {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {P C : Set X} (hC : IsSolidCone C) (hCP : C ⊆ P)
    {T : X →L[ℝ] X} (hT : IsCompactOperator T) (hTC : T '' (C \ {0}) ⊆ interior C)
    (hr : 1 < gelfandRadius T) :
    ∃ u ∈ C \ {0}, T u = gelfandRadius T • u ∧ ∃ η > 0, closedBall u η ⊆ P := by
  have : Nontrivial X := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [Subsingleton.elim T 0, gelfandRadius_zero] at hr
    exact absurd hr (by norm_num)
  obtain ⟨-, -, -, ⟨v, hv, hTv⟩, -⟩ := kreinRutman_strong_simple hC hT hTC
  have hv0 : v ≠ 0 := fun h => hC.isSolidCone.1.zero_notMem_interior (h ▸ hv)
  have hvP : v ∈ interior P := interior_mono hCP hv
  obtain ⟨η, hη, hηP⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hvP)
  refine ⟨v, ⟨interior_subset hv, hv0⟩, hTv, η / 2, half_pos hη, ?_⟩
  exact (closedBall_subset_ball (half_lt_self hη)).trans hηP

variable {X₁ X₂ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
  [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  {P₁ C₁ : Set X₁} {P₂ C₂ : Set X₂} {S : X₁ × X₂ → X₁ × X₂} {xhat₁ : X₁} {xhat₂ : X₂}

/-- The state space `C = C₁ × C₂` is convex. -/
private theorem convex_C₁_prod_C₂ (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    Convex ℝ (C₁ ×ˢ C₂) :=
  hS.solid_C₁.1.1.2.prod hS.solid_C₂.1.1.2

/-- The state space `C = C₁ × C₂` has nonempty interior. -/
private theorem interior_C₁_prod_C₂_nonempty
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂) :
    (interior (C₁ ×ˢ C₂)).Nonempty := by
  rw [interior_prod_eq]
  exact hS.solid_C₁.2.prod hS.solid_C₂.2

/-- **Lam–Lou, Proposition E.1.9, condition 2 ⇒ condition 1 (E.4)** (Step 1 of the proof,
p. 297), at `E₂ = (0, x̂₂)`: if `S` is `C¹` near `E₂` within `C`, and
`D₁S₁(E₂) = fst ∘ DS(E₂) ∘ inl` is compact, maps `C₁ \ {0}` into `Int C₁`, and has spectral
radius `> 1`, then there are `δ > 0` and `u₁ ∈ C₁ \ {0}` with `S₁(t u₁, x₂) ≥ t u₁` for
`0 ≤ t ≤ 1`, `x₂ ∈ C₂`, `‖(0, x₂) − E₂‖ ≤ δ`. -/
theorem exists_E4_of_linearInvasion_E₂ [CompleteSpace X₁]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hcond : (∃ U ∈ 𝓝 ((0 : X₁), xhat₂), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ∧
        (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂) ''
          (C₁ \ {0}) ⊆ interior C₁ ∧
        1 < gelfandRadius
          (fst ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) ∘L inl ℝ X₁ X₂)) :
    ∃ δ > 0, ∃ u₁ ∈ C₁ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ C₂,
      ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ ≤ δ → (S (t • u₁, x₂)).1 - t • u₁ ∈ P₁ := by
  obtain ⟨⟨U, hU, hCD⟩, hTc, hTpos, hr⟩ := hcond
  set A := fderivWithin ℝ S (C₁ ×ˢ C₂) ((0 : X₁), xhat₂) with hA
  set T := fst ℝ X₁ X₂ ∘L A ∘L inl ℝ X₁ X₂ with hT
  obtain ⟨u, ⟨huC, hu0⟩, hTu, η, hη, hball⟩ :=
    exists_eigenvector_closedBall_subset hS.solid_C₁ hS.C₁_subset hTc hTpos hr
  set r := gelfandRadius T with hr_def
  have hC₁ := hS.solid_C₁.1
  have hCc := convex_C₁_prod_C₂ hS
  have hint := interior_C₁_prod_C₂_nonempty hS
  have hE : ((0 : X₁), xhat₂) ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.zero_mem hC₁, interior_subset hS.h3_mem₂⟩
  have hun : 0 < ‖u‖ + 1 := by positivity
  set ε := (r - 1) * η / (‖u‖ + 1) with hε_def
  have hε : 0 < ε := div_pos (mul_pos (by linarith) hη) hun
  have hεu : ε * ‖u‖ ≤ (r - 1) * η := by
    rw [hε_def, div_mul_eq_mul_div, div_le_iff₀ hun]
    have : 0 ≤ (r - 1) * η := (mul_pos (by linarith) hη).le
    nlinarith
  obtain ⟨ρ, hρ, hexp⟩ := exists_norm_sub_sub_fderivWithin_le hCc hint hE hU hCD hε
  set s := ρ / (2 * (‖u‖ + 1)) with hs_def
  have hs : 0 < s := div_pos hρ (by positivity)
  have hsu : s * ‖u‖ < ρ / 2 := by
    rw [hs_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  refine ⟨ρ / 2, half_pos hρ, s • u, ⟨AppC.smul_mem hC₁ hs.le huC, smul_ne_zero hs.ne' hu0⟩, ?_⟩
  intro t ht x₂ hx₂ hdist
  have hx : ((0 : X₁), x₂) ∈ C₁ ×ˢ C₂ := ⟨AppC.zero_mem hC₁, hx₂⟩
  have hy : (t • s • u, x₂) ∈ C₁ ×ˢ C₂ :=
    ⟨AppC.smul_mem hC₁ ht.1 (AppC.smul_mem hC₁ hs.le huC), hx₂⟩
  have hyx : (t • s • u, x₂) - ((0 : X₁), x₂) = inl ℝ X₁ X₂ ((t * s) • u) := by
    ext <;> simp [smul_smul]
  have hnyx : ‖(t • s • u, x₂) - ((0 : X₁), x₂)‖ = t * s * ‖u‖ := by
    rw [hyx, inl_apply, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.1 hs.le),
      max_eq_left (mul_nonneg (mul_nonneg ht.1 hs.le) (norm_nonneg u))]
  have hxa : ‖((0 : X₁), x₂) - ((0 : X₁), xhat₂)‖ < ρ := by linarith
  have hya : ‖(t • s • u, x₂) - ((0 : X₁), xhat₂)‖ < ρ := by
    have h := norm_add_le ((t • s • u, x₂) - ((0 : X₁), x₂))
      (((0 : X₁), x₂) - ((0 : X₁), xhat₂))
    rw [sub_add_sub_cancel, hnyx] at h
    have : t * s * ‖u‖ ≤ s * ‖u‖ := by
      have := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hs.le (norm_nonneg u))
      nlinarith
    linarith
  have hmain := hexp _ hx _ hy hxa hya
  rw [hnyx] at hmain
  set R := (S (t • s • u, x₂) - S ((0 : X₁), x₂) - A ((t • s • u, x₂) - ((0 : X₁), x₂))).1
    with hR_def
  have hRn : ‖R‖ ≤ t * s * (r - 1) * η := by
    refine (norm_fst_le _).trans (hmain.trans ?_)
    have h0 : 0 ≤ t * s := mul_nonneg ht.1 hs.le
    calc ε * (t * s * ‖u‖) = t * s * (ε * ‖u‖) := by ring
      _ ≤ t * s * ((r - 1) * η) := mul_le_mul_of_nonneg_left hεu h0
      _ = t * s * (r - 1) * η := by ring
  have hS0 : (S ((0 : X₁), x₂)).1 = 0 := (hS.h3_mapsTo₂ (mk_mem_prod (mem_singleton _) hx₂)).1
  have hAu : (A ((t • s • u, x₂) - ((0 : X₁), x₂))).1 = (t * s * r) • u := by
    rw [hyx]
    have : (A (inl ℝ X₁ X₂ ((t * s) • u))).1 = T ((t * s) • u) := rfl
    rw [this, map_smul, hTu, smul_smul]
  have hkey : (S (t • (s • u), x₂)).1 - t • s • u = (t * s * (r - 1)) • u + R := by
    rw [hR_def, Prod.fst_sub, Prod.fst_sub, hS0, hAu]
    module
  rw [hkey]
  exact smul_add_mem_of_closedBall_subset (fun μ hμ x hx => AppC.smul_mem hS.solid_P₁.1 hμ hx)
    hη.le hball (mul_nonneg (mul_nonneg ht.1 hs.le) (by linarith)) hRn

/-- **Lam–Lou, Corollary E.1.10, hypothesis at `E₁`: the linearised condition implies the
analogue of (E.4)** (Step 1 of the proof of Proposition E.1.9, p. 297, with the roles of the
components swapped), at `E₁ = (x̂₁, 0)`: if `S` is `C¹` near `E₁` within `C`, and
`D₂S₂(E₁) = snd ∘ DS(E₁) ∘ inr` is compact, maps `C₂ \ {0}` into `Int C₂`, and has spectral
radius `> 1`, then there are `δ > 0` and `u₂ ∈ C₂ \ {0}` with `S₂(x₁, t u₂) ≥ t u₂` for
`0 ≤ t ≤ 1`, `x₁ ∈ C₁`, `‖(x₁, 0) − E₁‖ ≤ δ`. -/
theorem exists_E4_of_linearInvasion_E₁ [CompleteSpace X₂]
    (hS : IsCompetitionSystem P₁ P₂ C₁ C₂ S xhat₁ xhat₂)
    (hcond : (∃ U ∈ 𝓝 (xhat₁, (0 : X₂)), ContDiffOn ℝ 1 S (U ∩ C₁ ×ˢ C₂)) ∧
        IsCompactOperator
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ∧
        (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂) ''
          (C₂ \ {0}) ⊆ interior C₂ ∧
        1 < gelfandRadius
          (snd ℝ X₁ X₂ ∘L fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) ∘L inr ℝ X₁ X₂)) :
    ∃ δ > 0, ∃ u₂ ∈ C₂ \ {0}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x₁ ∈ C₁,
      ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ ≤ δ → (S (x₁, t • u₂)).2 - t • u₂ ∈ P₂ := by
  obtain ⟨⟨U, hU, hCD⟩, hTc, hTpos, hr⟩ := hcond
  set A := fderivWithin ℝ S (C₁ ×ˢ C₂) (xhat₁, (0 : X₂)) with hA
  set T := snd ℝ X₁ X₂ ∘L A ∘L inr ℝ X₁ X₂ with hT
  obtain ⟨u, ⟨huC, hu0⟩, hTu, η, hη, hball⟩ :=
    exists_eigenvector_closedBall_subset hS.solid_C₂ hS.C₂_subset hTc hTpos hr
  set r := gelfandRadius T with hr_def
  have hC₂ := hS.solid_C₂.1
  have hCc := convex_C₁_prod_C₂ hS
  have hint := interior_C₁_prod_C₂_nonempty hS
  have hE : (xhat₁, (0 : X₂)) ∈ C₁ ×ˢ C₂ :=
    ⟨interior_subset hS.h3_mem₁, AppC.zero_mem hC₂⟩
  have hun : 0 < ‖u‖ + 1 := by positivity
  set ε := (r - 1) * η / (‖u‖ + 1) with hε_def
  have hε : 0 < ε := div_pos (mul_pos (by linarith) hη) hun
  have hεu : ε * ‖u‖ ≤ (r - 1) * η := by
    rw [hε_def, div_mul_eq_mul_div, div_le_iff₀ hun]
    have : 0 ≤ (r - 1) * η := (mul_pos (by linarith) hη).le
    nlinarith
  obtain ⟨ρ, hρ, hexp⟩ := exists_norm_sub_sub_fderivWithin_le hCc hint hE hU hCD hε
  set s := ρ / (2 * (‖u‖ + 1)) with hs_def
  have hs : 0 < s := div_pos hρ (by positivity)
  have hsu : s * ‖u‖ < ρ / 2 := by
    rw [hs_def, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  refine ⟨ρ / 2, half_pos hρ, s • u, ⟨AppC.smul_mem hC₂ hs.le huC, smul_ne_zero hs.ne' hu0⟩, ?_⟩
  intro t ht x₁ hx₁ hdist
  have hx : (x₁, (0 : X₂)) ∈ C₁ ×ˢ C₂ := ⟨hx₁, AppC.zero_mem hC₂⟩
  have hy : (x₁, t • s • u) ∈ C₁ ×ˢ C₂ :=
    ⟨hx₁, AppC.smul_mem hC₂ ht.1 (AppC.smul_mem hC₂ hs.le huC)⟩
  have hyx : (x₁, t • s • u) - (x₁, (0 : X₂)) = inr ℝ X₁ X₂ ((t * s) • u) := by
    ext <;> simp [smul_smul]
  have hnyx : ‖(x₁, t • s • u) - (x₁, (0 : X₂))‖ = t * s * ‖u‖ := by
    rw [hyx, inr_apply, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht.1 hs.le),
      max_eq_right (mul_nonneg (mul_nonneg ht.1 hs.le) (norm_nonneg u))]
  have hxa : ‖(x₁, (0 : X₂)) - (xhat₁, (0 : X₂))‖ < ρ := by linarith
  have hya : ‖(x₁, t • s • u) - (xhat₁, (0 : X₂))‖ < ρ := by
    have h := norm_add_le ((x₁, t • s • u) - (x₁, (0 : X₂)))
      ((x₁, (0 : X₂)) - (xhat₁, (0 : X₂)))
    rw [sub_add_sub_cancel, hnyx] at h
    have : t * s * ‖u‖ ≤ s * ‖u‖ := by
      have := mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hs.le (norm_nonneg u))
      nlinarith
    linarith
  have hmain := hexp _ hx _ hy hxa hya
  rw [hnyx] at hmain
  set R := (S (x₁, t • s • u) - S (x₁, (0 : X₂)) - A ((x₁, t • s • u) - (x₁, (0 : X₂)))).2
    with hR_def
  have hRn : ‖R‖ ≤ t * s * (r - 1) * η := by
    refine (norm_snd_le _).trans (hmain.trans ?_)
    have h0 : 0 ≤ t * s := mul_nonneg ht.1 hs.le
    calc ε * (t * s * ‖u‖) = t * s * (ε * ‖u‖) := by ring
      _ ≤ t * s * ((r - 1) * η) := mul_le_mul_of_nonneg_left hεu h0
      _ = t * s * (r - 1) * η := by ring
  have hS0 : (S (x₁, (0 : X₂))).2 = 0 := (hS.h3_mapsTo₁ (mk_mem_prod hx₁ (mem_singleton _))).2
  have hAu : (A ((x₁, t • s • u) - (x₁, (0 : X₂)))).2 = (t * s * r) • u := by
    rw [hyx]
    have : (A (inr ℝ X₁ X₂ ((t * s) • u))).2 = T ((t * s) • u) := rfl
    rw [this, map_smul, hTu, smul_smul]
  have hkey : (S (x₁, t • (s • u))).2 - t • s • u = (t * s * (r - 1)) • u + R := by
    rw [hR_def, Prod.snd_sub, Prod.snd_sub, hS0, hAu]
    module
  rw [hkey]
  exact smul_add_mem_of_closedBall_subset (fun μ hμ x hx => AppC.smul_mem hS.solid_P₂.1 hμ hx)
    hη.le hball (mul_nonneg (mul_nonneg ht.1 hs.le) (by linarith)) hRn

end ReactionDiffusionLib.LamLou

end
