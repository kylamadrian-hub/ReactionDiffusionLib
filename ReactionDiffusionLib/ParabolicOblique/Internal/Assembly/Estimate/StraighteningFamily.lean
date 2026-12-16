/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.Gauge
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.CommutatorTrace

/-!
# The straightening family and the oscillation radius

Freezing on the support of a piece, the oscillation radius of the twice transported matrix,
and the straightening family with the flat piece estimate.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Freezing on the support of a piece
* All coefficients frozen off the support
* The radius `r(ε)` of the oscillation of the twice transported matrix
* The oscillation radius with the matrix frozen at an interior point near the anchor
* The straightening family exported with the flat piece estimate
* The flat piece estimate with the ellipticity constant chosen after the straightening

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Freezing on the support of a piece

Boundary piece of the bounded-domain assembly, freezing step. The freezing estimate of
`exists_boundary_piece_gauge_le` needs `|A_ij − ã_ij| ≤ ε` almost everywhere on the whole
cylinder. For a piece `v` whose second derivatives vanish off a set `S`, the coefficient may be
replaced by `ã := a` on `S` and `ã := A` off `S` (`frozenOn`): the oscillation condition then only
has to be checked on `S` (`abs_sub_frozenOn_le`), and the operator is unchanged
(`frozenOn_op_eq`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

open Classical in
/-- `ã := a` on `S`, `ã := A` off `S`. -/
noncomputable def frozenOn (S : Set (ℝ × (Fin d → ℝ)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (z : ℝ × (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  if z ∈ S then a z else A

/-- The oscillation of `ã` around `A` only has to be checked on `S`. -/
theorem abs_sub_frozenOn_le {S : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ z ∈ S, ∀ i j, |A i j - a z i j| ≤ ε) (z : ℝ × (Fin d → ℝ))
    (i j : Fin d) : |A i j - frozenOn S a A z i j| ≤ ε := by
  unfold frozenOn
  split_ifs with hz
  · exact h z hz i j
  · simpa using hε

/-- The operator with `ã` equals the operator with `a` where the second derivatives vanish
off `S`. -/
theorem frozenOn_op_eq {S : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (h : ∀ z ∉ S, ∀ i j, vxx i j z = 0)
    (z : ℝ × (Fin d → ℝ)) :
    ∑ i, ∑ j, (frozenOn S a A z i j : ℂ) * vxx i j z = ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z := by
  unfold frozenOn
  split_ifs with hz
  · rfl
  · simp [h z hz]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## All coefficients frozen off the support

Boundary piece of the bounded-domain assembly, freezing step. The flat piece estimate needs
`|A₀ − a| ≤ ε`, `|b| ≤ K_b`, `|c| ≤ K_b` almost everywhere on the whole half-cylinder, for the
same coefficients as in the operator bound. The transported coefficients are only controlled
where the original point lies in the domain. Off a set `S` containing the support of the
function, the leading matrix is replaced by `A₀` (`frozenOn`) and the lower-order coefficients
by `0` (`Set.indicator`); the operator applied to the function does not change.

* `frozen_op_eq`: the operator with `(frozenOn S a A₀, 1_S b, 1_S c)` equals the operator with
  `(a, b, c)` at every point, if `v`, `Dv`, `D²v` vanish off `S`.
* `abs_indicator_le_of_le`: the bound of a coefficient on `S` holds everywhere for `1_S` times
  it.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A bound on `S` holds everywhere for the coefficient multiplied by `1_S`. -/
theorem abs_indicator_le_of_le {S : Set (ℝ × (Fin d → ℝ))} {f : ℝ × (Fin d → ℝ) → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (h : ∀ z ∈ S, |f z| ≤ K) (z : ℝ × (Fin d → ℝ)) : |S.indicator f z| ≤ K := by
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]; exact h z hz
  · rw [Set.indicator_of_notMem hz, abs_zero]; exact hK

/-- **The operator with all coefficients frozen off `S`.** If `v`, `Dv` and `D²v` vanish off
`S`, the operator with `(frozenOn S a A₀, 1_S b, 1_S c)` equals the operator with `(a, b, c)`. -/
theorem frozen_op_eq {S : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A₀ : Matrix (Fin d) (Fin d) ℝ}
    {b : Fin d → ℝ × (Fin d → ℝ) → ℝ} {cc : ℝ × (Fin d → ℝ) → ℝ} (lam : ℝ)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ z ∉ S, v z = 0 ∧ (∀ i, vx i z = 0) ∧ ∀ i j, vxx i j z = 0) :
    (fun z => vt z + ∑ i, ∑ j, (frozenOn S a A₀ z i j : ℂ) * vxx i j z +
      ∑ i, ((S.indicator (b i) z : ℝ) : ℂ) * vx i z + ((S.indicator cc z : ℝ) : ℂ) * v z -
      (lam : ℂ) * v z) =
    fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z + ∑ i, (b i z : ℂ) * vx i z +
      (cc z : ℂ) * v z - (lam : ℂ) * v z := by
  funext z
  rw [frozenOn_op_eq (fun z hz => (h z hz).2.2) z]
  by_cases hz : z ∈ S
  · simp only [Set.indicator_of_mem hz]
  · obtain ⟨h0, h1, -⟩ := h z hz
    simp [Set.indicator_of_notMem hz, h0, h1]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The radius `r(ε)` of the oscillation of the twice transported matrix

Boundary piece of the bounded-domain assembly, freezing step. The flat piece estimate
(`flat_piece_corr_le`) needs `|Ã₀ − ã| ≤ ε` for the leading matrix `ã = pullA (pullA a Φ₁) Φ₂`
of `v = u ∘ Ψ₁ ∘ Ψ₂` (`Φ₁` the chart map, independent of time; `Φ₂` the straightening) and the
frozen matrix `Ã₀ = congrR (congrR a(Ψ₁ z₀) R₁(z₀)) R₂(z₀)` at an anchor `z₀` fixed by `Ψ₂`.
`exists_osc_radius` gives one `δ(ε) > 0`, depending only on the chart family, the modulus of `a`
on `S`, the bound of `a` on `S` and the constants `L₂, M₂, H₂, C₂, θ` of the straightening, such
that the oscillation is at most `ε` at every `z` with `dist z z₀ ≤ δ`. The straightening enters
through the bound `‖D_xΦ₂(z) − D_xΦ₂(z₀)‖ ≤ C₂ (‖x − x₀‖ + |t − t₀|^θ)`
(`norm_straightenGlobD_sub_le` with `straightenGlobD_anchor`). `abs_sub_frozenOn_le` then
extends the bound to all of `Q_T` for the matrix frozen off the support.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem dist_fst_le_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (w w' : α × β) : dist w.1 w'.1 ≤ dist w w' := by
  rw [Prod.dist_eq]; exact le_max_left _ _

theorem dist_snd_le_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (w w' : α × β) : dist w.2 w'.2 ≤ dist w w' := by
  rw [Prod.dist_eq]; exact le_max_right _ _

/-- `Ψ(t, x) = (t, Φ(t, x))` is `(1 + M + H)`-Lipschitz. -/
theorem dist_timeMap_le (h : IsC11Family Φ DΦ Φt K L M H) (w w' : ℝ × (Fin d → ℝ)) :
    dist (timeMap Φ w) (timeMap Φ w') ≤ (1 + M + H) * dist w w' := by
  have hM := h.M_nonneg
  have hH := h.H_nonneg
  have h1 : dist w.1 w'.1 ≤ dist w w' := dist_fst_le_prod w w'
  have h2 : dist w.2 w'.2 ≤ dist w w' := dist_snd_le_prod w w'
  have h0 : 0 ≤ dist w w' := dist_nonneg
  have hx : dist (Φ w.1 w.2) (Φ w'.1 w'.2) ≤ M * dist w w' + H * dist w w' := by
    rw [dist_eq_norm]
    calc ‖Φ w.1 w.2 - Φ w'.1 w'.2‖
        ≤ ‖Φ w.1 w.2 - Φ w.1 w'.2‖ + ‖Φ w.1 w'.2 - Φ w'.1 w'.2‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ M * ‖w.2 - w'.2‖ + H * |w.1 - w'.1| :=
          add_le_add (h.norm_sub_le _ _ _) (h.lip_time _ _ _)
      _ ≤ M * dist w w' + H * dist w w' := by
          rw [← dist_eq_norm, ← Real.dist_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left h2 hM) (mul_le_mul_of_nonneg_left h1 hH)
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · simp only [timeMap]; nlinarith
  · simp only [timeMap]; nlinarith

/-- The explicit bound of `abs_pullA_pullA_sub_le` is monotone and linear in the three
oscillations: with `εa, ε₁, ε₂ ≤ η`, it is at most `Q η` with `Q` independent of `η`. -/
theorem osc_bound_le {L₁ L₂ KA εa ε₁ ε₂ η : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hKA : 0 ≤ KA)
    (ha : εa ≤ η) (h₁ : ε₁ ≤ η) (h₂ : ε₂ ≤ η) :
    (d : ℝ) * d * (((d : ℝ) * d * (εa * L₁ ^ 2 + 2 * KA * L₁ * (L₁ * ε₁ * L₁))) * L₂ ^ 2 +
        2 * ((d : ℝ) * d * (KA * L₁ ^ 2)) * L₂ * (L₂ * ε₂ * L₂)) ≤
      ((d : ℝ) * d * (((d : ℝ) * d * (L₁ ^ 2 + 2 * KA * L₁ * (L₁ * L₁))) * L₂ ^ 2 +
        2 * ((d : ℝ) * d * (KA * L₁ ^ 2)) * L₂ * (L₂ * L₂))) * η := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc _ ≤ (d : ℝ) * d * (((d : ℝ) * d * (η * L₁ ^ 2 + 2 * KA * L₁ * (L₁ * η * L₁))) *
        L₂ ^ 2 + 2 * ((d : ℝ) * d * (KA * L₁ ^ 2)) * L₂ * (L₂ * η * L₂)) := by gcongr
    _ = _ := by ring

/-- **The oscillation radius.** For every `ε > 0` there is `δ > 0` (depending only on the chart
family `Φ₁`, the modulus of `a` on `S`, the bound `K_A` of `a` on `S` and `L₂, M₂, H₂, C₂, θ`)
such that for every `C^{1,1}` family `Φ₂` with these constants, every anchor `z₀` fixed by
`Ψ₂` with `Ψ₁ z₀ ∈ S`, and every `z` with `dist z z₀ ≤ δ`, `Ψ₁ Ψ₂ z ∈ S` and the
straightening oscillation bound at `z`: `|ã(z) − Ã₀| ≤ ε` entrywise. -/
theorem exists_osc_radius {Φ₁ Φ₁t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ₁ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ : ℝ≥0} {M₁ H₁ : ℝ}
    (h₁ : IsC11Family Φ₁ DΦ₁ Φ₁t K₁ L₁ M₁ H₁) (h₁c : ∀ t t' x, DΦ₁ t x = DΦ₁ t' x)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : Set (ℝ × (Fin d → ℝ))}
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) S) {KA : ℝ} (hKA0 : 0 ≤ KA)
    (hKA : ∀ w ∈ S, ∀ i j, |a w i j| ≤ KA) {L₂ : ℝ≥0} {M₂ H₂ C₂ θ : ℝ} (hM₂ : 0 ≤ M₂)
    (hH₂ : 0 ≤ H₂) (hC₂ : 0 ≤ C₂) (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Φ₂ Φ₂t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
      {DΦ₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₂ : ℝ≥0},
      IsC11Family Φ₂ DΦ₂ Φ₂t K₂ L₂ M₂ H₂ → ∀ z₀ : ℝ × (Fin d → ℝ), timeMap Φ₂ z₀ = z₀ →
      timeMap Φ₁ z₀ ∈ S → ∀ z : ℝ × (Fin d → ℝ), dist z z₀ ≤ δ →
      timeMap Φ₁ (timeMap Φ₂ z) ∈ S →
      ‖DΦ₂ z.1 z.2 - DΦ₂ z₀.1 z₀.2‖ ≤ C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θ) →
      ∀ k l, |congrR (congrR (a (timeMap Φ₁ z₀)) (fun m i => invJacT DΦ₁ m i z₀))
          (fun m i => invJacT DΦ₂ m i z₀) k l -
        pullA (fun i j w => pullA (fun i j w => a w i j) Φ₁ DΦ₁ w i j) Φ₂ DΦ₂ z k l| ≤ ε := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL₁ : (0 : ℝ) ≤ L₁ := L₁.coe_nonneg
  have hL₂ : (0 : ℝ) ≤ L₂ := L₂.coe_nonneg
  have hK₁ : (0 : ℝ) ≤ K₁ := K₁.coe_nonneg
  set Q := (d : ℝ) * d * (((d : ℝ) * d * ((L₁ : ℝ) ^ 2 + 2 * KA * L₁ * ((L₁ : ℝ) * L₁))) *
    (L₂ : ℝ) ^ 2 + 2 * ((d : ℝ) * d * (KA * (L₁ : ℝ) ^ 2)) * L₂ * ((L₂ : ℝ) * L₂)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set η := ε / (Q + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hQη : Q * η ≤ ε := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δa, hδa, Ha⟩ := exists_modulus_of_uniformContinuousOn ha_uc hη0
  set Λ := (1 + M₁ + H₁) * (1 + M₂ + H₂) with hΛ
  have hΛ0 : 0 ≤ Λ := by have := h₁.M_nonneg; have := h₁.H_nonneg; positivity
  set s := η / (2 * C₂ + 1) with hs
  have hs0 : 0 < s := div_pos hη0 (by linarith)
  set δ := min (min (δa / (2 * (Λ + 1))) (η / (K₁ * (1 + M₂ + H₂) + 1))) (min s (s ^ θ⁻¹))
    with hδ
  have hδ1 : 0 < δa / (2 * (Λ + 1)) := div_pos hδa (by linarith)
  have hδ2 : 0 < η / (K₁ * (1 + M₂ + H₂) + 1) := div_pos hη0 (by positivity)
  have hδ3 : 0 < s ^ θ⁻¹ := Real.rpow_pos_of_pos hs0 _
  have hδ0 : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hs0 hδ3)
  refine ⟨δ, hδ0, fun {Φ₂ Φ₂t DΦ₂ K₂} h₂ z₀ hfix hz₀S z hz hzS hJ k l => ?_⟩
  have hδa' : δ ≤ δa / (2 * (Λ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hδK : δ ≤ η / (K₁ * (1 + M₂ + H₂) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hδθ : δ ≤ s ^ θ⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hdz : 0 ≤ dist z z₀ := dist_nonneg
  -- (ha): the modulus along `Ψ₁ ∘ Ψ₂`
  have hG : ∀ w w', dist (timeMap Φ₁ (timeMap Φ₂ w)) (timeMap Φ₁ (timeMap Φ₂ w')) ≤
      Λ * dist w w' := fun w w' => by
    have e1 := dist_timeMap_le h₁ (timeMap Φ₂ w) (timeMap Φ₂ w')
    have e2 := dist_timeMap_le h₂ w w'
    have := h₁.M_nonneg; have := h₁.H_nonneg
    calc _ ≤ (1 + M₁ + H₁) * dist (timeMap Φ₂ w) (timeMap Φ₂ w') := e1
      _ ≤ (1 + M₁ + H₁) * ((1 + M₂ + H₂) * dist w w') := by gcongr
      _ = Λ * dist w w' := by rw [hΛ]; ring
  have hz₀S' : timeMap Φ₁ (timeMap Φ₂ z₀) ∈ S := by rwa [hfix]
  have hlt : dist z z₀ < δa / (Λ + 1) := by
    have h2 : δa / (2 * (Λ + 1)) < δa / (Λ + 1) :=
      div_lt_div_of_pos_left hδa (by linarith) (by linarith)
    exact hz.trans_lt (hδa'.trans_lt h2)
  have ha : ∀ i j, |(fun i j w => a w i j) i j (timeMap Φ₁ (timeMap Φ₂ z)) -
      a (timeMap Φ₁ z₀) i j| ≤ η := fun i j => by
    have := abs_comp_sub_le_of_modulus Ha hΛ0 hG hzS hz₀S' hlt i j
    rwa [hfix] at this
  -- (hJ₁): `D_xΦ₁` is `K₁`-Lipschitz and independent of `t`
  have hJ₁ : ‖DΦ₁ (timeMap Φ₂ z).1 (timeMap Φ₂ z).2 - DΦ₁ z₀.1 z₀.2‖ ≤ η := by
    rw [h₁c (timeMap Φ₂ z).1 z₀.1]
    have hL := (h₁.lipschitz_deriv z₀.1).dist_le_mul (timeMap Φ₂ z).2 z₀.2
    rw [dist_eq_norm] at hL
    have e : z₀.2 = (timeMap Φ₂ z₀).2 := by rw [hfix]
    have h2 : dist (timeMap Φ₂ z).2 z₀.2 ≤ (1 + M₂ + H₂) * dist z z₀ := by
      rw [e]
      exact (dist_snd_le_prod _ _).trans (dist_timeMap_le h₂ z z₀)
    have hpos : 0 < K₁ * (1 + M₂ + H₂) + 1 := by positivity
    calc _ ≤ (K₁ : ℝ) * dist (timeMap Φ₂ z).2 z₀.2 := hL
      _ ≤ K₁ * ((1 + M₂ + H₂) * δ) := by gcongr; exact h2.trans (by gcongr)
      _ ≤ (K₁ * (1 + M₂ + H₂) + 1) * δ := by nlinarith
      _ ≤ η := by rwa [le_div_iff₀ hpos, mul_comm] at hδK
  -- (hJ₂): the straightening bound with `dist z z₀ ≤ δ ≤ s, s^{1/θ}`
  have hJ₂ : ‖DΦ₂ z.1 z.2 - DΦ₂ z₀.1 z₀.2‖ ≤ η := by
    have hx : ‖z.2 - z₀.2‖ ≤ s := by
      rw [← dist_eq_norm]; exact (dist_snd_le_prod z z₀).trans (hz.trans hδs)
    have ht : |z.1 - z₀.1| ^ θ ≤ s := by
      have h1 : |z.1 - z₀.1| ≤ s ^ θ⁻¹ := by
        rw [← Real.dist_eq]; exact (dist_fst_le_prod z z₀).trans (hz.trans hδθ)
      calc |z.1 - z₀.1| ^ θ ≤ (s ^ θ⁻¹) ^ θ :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hθ.le
        _ = s := Real.rpow_inv_rpow hs0.le hθ.ne'
    have hsum : C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θ) ≤ C₂ * (2 * s) := by gcongr; linarith
    have : C₂ * (2 * s) ≤ η := by
      rw [hs, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hA₀ : ∀ i j, |a (timeMap Φ₁ z₀) i j| ≤ KA := hKA _ hz₀S
  have key := abs_pullA_pullA_sub_le h₁ h₂ (fun i j w => a w i j) (a (timeMap Φ₁ z₀)) z z₀ z₀
    ha hA₀ hJ₁ hJ₂ k l
  rw [abs_sub_comm]
  refine key.trans ((osc_bound_le (d := d) hL₁ hL₂ hKA0 le_rfl le_rfl le_rfl).trans ?_)
  rw [← hQ]; exact hQη

/-- **The frozen oscillation on `Q_T`.** If the bound of `exists_osc_radius` holds on a set `S̃`
(the support of the straightened function), then the matrix frozen off `S̃` satisfies it
everywhere (`abs_sub_frozenOn_le`). -/
theorem abs_sub_frozenOn_osc_le {S' : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A₀ : Matrix (Fin d) (Fin d) ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ z ∈ S', ∀ i j, |A₀ i j - a z i j| ≤ ε) :
    ∀ z i j, |A₀ i j - frozenOn S' a A₀ z i j| ≤ ε :=
  fun z i j => abs_sub_frozenOn_le hε h z i j

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The oscillation radius with the matrix frozen at an interior point near the anchor

Boundary piece of the bounded-domain assembly, freezing step. In `exists_osc_radius` the
matrix is frozen at the image `Ψ₁ z₀` of the anchor `z₀` of the straightening, which must lie in
the set `S` where `a` is uniformly continuous. At a boundary chart the anchor is a flat boundary
point, so `Ψ₁ z₀ ∈ ∂Ω` lies outside `S = (-∞, ∞) × Ω`, where the coefficient `a` is controlled.
`exists_osc_radius_near` freezes `a` instead at any point `w₁ ∈ S` within `δ` of `Ψ₁ z₀`
(same constants, same proof; the modulus is applied between `Ψ₁ Ψ₂ z` and `w₁`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A point `z` within `δ` of `z₀`, `G` `Λ`-Lipschitz, `w` within `δ` of `G z₀` and
`δ ≤ δ_a / (2 (Λ + 1))`: `dist (G z) w < δ_a`. -/
theorem dist_lt_of_lip_near {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {G : Y → X} {Λ δ δa : ℝ} (hΛ : 0 ≤ Λ) (hδa : 0 < δa) (hδ : δ ≤ δa / (2 * (Λ + 1)))
    {z z₀ : Y} {w : X} (hG : dist (G z) (G z₀) ≤ Λ * dist z z₀) (hz : dist z z₀ ≤ δ)
    (hw : dist (G z₀) w ≤ δ) : dist (G z) w < δa := by
  have h1 : Λ * dist z z₀ ≤ Λ * δ := mul_le_mul_of_nonneg_left hz hΛ
  have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Λ + 1))).1 hδ
  have h3 := dist_triangle (G z) (G z₀) w
  have h4 : 0 ≤ δ := dist_nonneg.trans hz
  have h5 : 0 ≤ Λ * δ := mul_nonneg hΛ h4
  nlinarith

/-- **The oscillation radius, frozen near the anchor.** As `exists_osc_radius`, with the matrix
frozen at a point `w₁ ∈ S` with `dist (Ψ₁ z₀) w₁ ≤ δ` (the anchor image `Ψ₁ z₀` need not lie in
`S`). -/
theorem exists_osc_radius_near {Φ₁ Φ₁t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ₁ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₁ L₁ : ℝ≥0} {M₁ H₁ : ℝ}
    (h₁ : IsC11Family Φ₁ DΦ₁ Φ₁t K₁ L₁ M₁ H₁) (h₁c : ∀ t t' x, DΦ₁ t x = DΦ₁ t' x)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {S : Set (ℝ × (Fin d → ℝ))}
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) S) {KA : ℝ} (hKA0 : 0 ≤ KA)
    (hKA : ∀ w ∈ S, ∀ i j, |a w i j| ≤ KA) {L₂ : ℝ≥0} {M₂ H₂ C₂ θ : ℝ} (hM₂ : 0 ≤ M₂)
    (hH₂ : 0 ≤ H₂) (hC₂ : 0 ≤ C₂) (hθ : 0 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {Φ₂ Φ₂t : ℝ → (Fin d → ℝ) → Fin d → ℝ}
      {DΦ₂ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K₂ : ℝ≥0},
      IsC11Family Φ₂ DΦ₂ Φ₂t K₂ L₂ M₂ H₂ → ∀ z₀ : ℝ × (Fin d → ℝ), timeMap Φ₂ z₀ = z₀ →
      ∀ w₁ ∈ S, dist (timeMap Φ₁ z₀) w₁ ≤ δ → ∀ z : ℝ × (Fin d → ℝ), dist z z₀ ≤ δ →
      timeMap Φ₁ (timeMap Φ₂ z) ∈ S →
      ‖DΦ₂ z.1 z.2 - DΦ₂ z₀.1 z₀.2‖ ≤ C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θ) →
      ∀ k l, |congrR (congrR (a w₁) (fun m i => invJacT DΦ₁ m i z₀))
          (fun m i => invJacT DΦ₂ m i z₀) k l -
        pullA (fun i j w => pullA (fun i j w => a w i j) Φ₁ DΦ₁ w i j) Φ₂ DΦ₂ z k l| ≤ ε := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hL₁ : (0 : ℝ) ≤ L₁ := L₁.coe_nonneg
  have hL₂ : (0 : ℝ) ≤ L₂ := L₂.coe_nonneg
  have hK₁ : (0 : ℝ) ≤ K₁ := K₁.coe_nonneg
  set Q := (d : ℝ) * d * (((d : ℝ) * d * ((L₁ : ℝ) ^ 2 + 2 * KA * L₁ * ((L₁ : ℝ) * L₁))) *
    (L₂ : ℝ) ^ 2 + 2 * ((d : ℝ) * d * (KA * (L₁ : ℝ) ^ 2)) * L₂ * ((L₂ : ℝ) * L₂)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set η := ε / (Q + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  have hQη : Q * η ≤ ε := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨δa, hδa, Ha⟩ := exists_modulus_of_uniformContinuousOn ha_uc hη0
  set Λ := (1 + M₁ + H₁) * (1 + M₂ + H₂) with hΛ
  have hΛ0 : 0 ≤ Λ := by have := h₁.M_nonneg; have := h₁.H_nonneg; positivity
  set s := η / (2 * C₂ + 1) with hs
  have hs0 : 0 < s := div_pos hη0 (by linarith)
  set δ := min (min (δa / (2 * (Λ + 1))) (η / (K₁ * (1 + M₂ + H₂) + 1))) (min s (s ^ θ⁻¹))
    with hδ
  have hδ1 : 0 < δa / (2 * (Λ + 1)) := div_pos hδa (by linarith)
  have hδ2 : 0 < η / (K₁ * (1 + M₂ + H₂) + 1) := div_pos hη0 (by positivity)
  have hδ3 : 0 < s ^ θ⁻¹ := Real.rpow_pos_of_pos hs0 _
  have hδ0 : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hs0 hδ3)
  refine ⟨δ, hδ0, fun {Φ₂ Φ₂t DΦ₂ K₂} h₂ z₀ hfix w₁ hw₁ hw₁d z hz hzS hJ k l => ?_⟩
  have hδa' : δ ≤ δa / (2 * (Λ + 1)) := (min_le_left _ _).trans (min_le_left _ _)
  have hδK : δ ≤ η / (K₁ * (1 + M₂ + H₂) + 1) := (min_le_left _ _).trans (min_le_right _ _)
  have hδs : δ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hδθ : δ ≤ s ^ θ⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hdz : 0 ≤ dist z z₀ := dist_nonneg
  -- (ha): the modulus along `Ψ₁ ∘ Ψ₂`
  have hG : ∀ w w', dist (timeMap Φ₁ (timeMap Φ₂ w)) (timeMap Φ₁ (timeMap Φ₂ w')) ≤
      Λ * dist w w' := fun w w' => by
    have e1 := dist_timeMap_le h₁ (timeMap Φ₂ w) (timeMap Φ₂ w')
    have e2 := dist_timeMap_le h₂ w w'
    have := h₁.M_nonneg; have := h₁.H_nonneg
    calc _ ≤ (1 + M₁ + H₁) * dist (timeMap Φ₂ w) (timeMap Φ₂ w') := e1
      _ ≤ (1 + M₁ + H₁) * ((1 + M₂ + H₂) * dist w w') := by gcongr
      _ = Λ * dist w w' := by rw [hΛ]; ring
  -- (hJ₁): `D_xΦ₁` is `K₁`-Lipschitz and independent of `t`
  have hJ₁ : ‖DΦ₁ (timeMap Φ₂ z).1 (timeMap Φ₂ z).2 - DΦ₁ z₀.1 z₀.2‖ ≤ η := by
    rw [h₁c (timeMap Φ₂ z).1 z₀.1]
    have hL := (h₁.lipschitz_deriv z₀.1).dist_le_mul (timeMap Φ₂ z).2 z₀.2
    rw [dist_eq_norm] at hL
    have e : z₀.2 = (timeMap Φ₂ z₀).2 := by rw [hfix]
    have h2 : dist (timeMap Φ₂ z).2 z₀.2 ≤ (1 + M₂ + H₂) * dist z z₀ := by
      rw [e]
      exact (dist_snd_le_prod _ _).trans (dist_timeMap_le h₂ z z₀)
    have hpos : 0 < K₁ * (1 + M₂ + H₂) + 1 := by positivity
    calc _ ≤ (K₁ : ℝ) * dist (timeMap Φ₂ z).2 z₀.2 := hL
      _ ≤ K₁ * ((1 + M₂ + H₂) * δ) := by gcongr; exact h2.trans (by gcongr)
      _ ≤ (K₁ * (1 + M₂ + H₂) + 1) * δ := by nlinarith
      _ ≤ η := by rwa [le_div_iff₀ hpos, mul_comm] at hδK
  -- (hJ₂): the straightening bound with `dist z z₀ ≤ δ ≤ s, s^{1/θ}`
  have hJ₂ : ‖DΦ₂ z.1 z.2 - DΦ₂ z₀.1 z₀.2‖ ≤ η := by
    have hx : ‖z.2 - z₀.2‖ ≤ s := by
      rw [← dist_eq_norm]; exact (dist_snd_le_prod z z₀).trans (hz.trans hδs)
    have ht : |z.1 - z₀.1| ^ θ ≤ s := by
      have h1 : |z.1 - z₀.1| ≤ s ^ θ⁻¹ := by
        rw [← Real.dist_eq]; exact (dist_fst_le_prod z z₀).trans (hz.trans hδθ)
      calc |z.1 - z₀.1| ^ θ ≤ (s ^ θ⁻¹) ^ θ :=
            Real.rpow_le_rpow (abs_nonneg _) h1 hθ.le
        _ = s := Real.rpow_inv_rpow hs0.le hθ.ne'
    have hsum : C₂ * (‖z.2 - z₀.2‖ + |z.1 - z₀.1| ^ θ) ≤ C₂ * (2 * s) := by gcongr; linarith
    have : C₂ * (2 * s) ≤ η := by
      rw [hs, ← mul_assoc, mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hdG : dist (timeMap Φ₁ (timeMap Φ₂ z)) w₁ < δa :=
    dist_lt_of_lip_near (G := fun w => timeMap Φ₁ (timeMap Φ₂ w)) hΛ0 hδa hδa' (hG z z₀) hz
      (by simp only [hfix]; exact hw₁d)
  have ha : ∀ i j, |(fun i j w => a w i j) i j (timeMap Φ₁ (timeMap Φ₂ z)) - a w₁ i j| ≤ η :=
    fun i j => Ha _ hzS _ hw₁ hdG i j
  have hA₀ : ∀ i j, |a w₁ i j| ≤ KA := hKA _ hw₁
  have key := abs_pullA_pullA_sub_le h₁ h₂ (fun i j w => a w i j) (a w₁) z z₀ z₀
    ha hA₀ hJ₁ hJ₂ k l
  rw [abs_sub_comm]
  refine key.trans ((osc_bound_le (d := d) hL₁ hL₂ hKA0 le_rfl le_rfl le_rfl).trans ?_)
  rw [← hQ]; exact hQη

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The straightening family exported with the flat piece estimate

Boundary piece of the bounded-domain assembly, flat side.
`exists_straightenGlob_wNormLam_equiv_sob`, `robin_piece_corr_le_of_bound` and
`flat_piece_corr_le` choose the straightening radius `r` and
time window `τ` existentially and export only `0 < r ≤ 1/3`, `0 < τ`; the `IsC11Family` of the
straightening map `Φ̃ = straightenGlob ψ V¹ V′ r τ t₀ y₀` (constants uniform in the base point),
which their proofs obtain from `exists_isC11Family_straightenGlob_inv`, is not exported, so a
consumer cannot discharge a hypothesis `IsC11Family (straightenGlob … r τ t₀ y₀) …` for these
`r, τ`. The variants here (`…_fam`) have the same proofs and also export
`∃ K_Φ L_Φ M_Φ H_Φ, ∀ t₀ y₀, IsC11Family Φ̃ (D_xΦ̃) (∂_tΦ̃) K_Φ L_Φ M_Φ H_Φ`;
`flat_piece_corr_le_fam` is `flat_piece_corr_le` without the hypothesis `hfam`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

/-- `exists_straightenGlob_wNormLam_equiv_sob`, also exporting the `IsC11Family` of the
straightening map (constants uniform in the base point). -/
theorem exists_straightenGlob_wNormLam_equiv_sob_fam
    {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧
      (∃ (KΦ LΦ : ℝ≥0) (MΦ HΦ : ℝ), ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) KΦ LΦ MΦ HΦ) ∧
      ∃ C : ℝ≥0, ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
      ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam → ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
        IsW12pSobolev p (neumannCyl 0 T)
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) ∧
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          C * wNormLam p (neumannCyl 0 T) lam
            (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z))
            (chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobT ψ V1 V' r τ t₀ y₀))
            (chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀))
            (chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
              (straightenGlobD ψ V1 V' r τ t₀ y₀)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, K₁, L₁, K₂, L₂, M₁, H₁, M₂, H₂, hfam⟩ :=
    exists_isC11Family_straightenGlob_inv hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  set C : ℝ≥0 := (wConst (n + 1) p K₂ L₂ M₂ H₂).toNNReal
  have hC2 : wConst (n + 1) p K₂ L₂ M₂ H₂ ≤ C := by
    rw [ENNReal.coe_toNNReal (wConst_ne_top _ _ _ _ _ _)]
  refine ⟨r, τ, hr0, hr3, hτ0, ⟨K₁, L₁, M₁, H₁, fun t₀ y₀ => (hfam t₀ y₀).1⟩, C,
    fun t₀ y₀ T lam hlam u ut ux uxx hu => ?_⟩
  obtain ⟨hF, hI, hΦΨ, -, hk', -⟩ := hfam t₀ y₀
  have hk := straightenGlob_zero_pos_iff hψ1 hψ0 hV hV' hθ0 hψ' hψc hc0 hc r τ t₀ y₀
  exact ⟨IsW12pSobolev.comp_timeMap_neumannCyl hp1 hp hu hF hk,
    (wNormLam_le_comp_neumannCyl hp1 hp hu hF hk hI hk' hΦΨ hlam).trans (by gcongr)⟩

/-- `robin_piece_corr_le_of_bound`, also exporting the `IsC11Family` of the straightening map
(same proof, from `exists_straightenGlob_wNormLam_equiv_sob_fam`). -/
theorem robin_piece_corr_le_of_bound_fam {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧
      (∃ (KΦ LΦ : ℝ≥0) (MΦ HΦ : ℝ), ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) KΦ LΦ MΦ HΦ) ∧
      ∃ C N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B → ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
      ∀ {Gx : ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z - Gx z) →
      ∀ {X Xt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Xx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {Xxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) X Xt Xx Xxx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          Xx 0 z - (robinMul ψg m η z : ℂ) * Gx z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) *
              gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx) +
            Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
              wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam X Xt Xx Xxx)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, hFam, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob_fam hV hV' hθ.le hH hL hψ hψc hψ0 hψ1 hc0 hc
      hp.le hp'.ne
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨r, τ, hr0, hr3, hτ0, hFam, C, N, fun t₀ y₀ Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η
    hη R hηR hηk B hBd T lam hlam u ut ux uxx hu v vt vx vxx ev evt evx evxx A hA a b cc ε Kb
    hε hKb hosc hb hcc hLmeas g gt gx hg Gx hBdry X Xt Xx Xxx hX hXB Lu Cop E' Cf hCf1 hCfB hinv
    hop hsmall => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  have hB0 : 0 ≤ B := hBd.nonneg
  have hκ0 := hκ.1
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.2 hκ0).le
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  have hVs := isW12pSobolev_mul_extExpMul hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk hp.le
    hp'.ne hv
  obtain ⟨hgG, hVB, hGh⟩ :=
    robin_gauge_neumann_corr_of_bound hm hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hBd hp.le hp'.ne T
      hlam hv hg hBdry
  have hAK0 : ∀ i j, |A i j| ≤ κ⁻¹ := by
    obtain ⟨-, hsymm, hell⟩ := hA
    exact abs_entry_le_of_ell hκ.1 (hsymm 0) (hell 0)
  have hmodel := model_corr_le (hN A hA lam hlam T) hp.le hVs hX hgG
    (by
      refine (hVB.sub hXB).congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      ring)
    hAK0 (inv_nonneg.2 hκ.1.le) (zero_le_one.trans hlam)
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLmeas
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  obtain ⟨-, hsymm, hell⟩ := hA
  have hAK : ∀ i j, |A i j| ≤ κ⁻¹ := abs_entry_le_of_ell hκ0 (hsymm 0) (hell 0)
  set a₁ : ℝ := ((n + 1 : ℕ) : ℝ) with ha₁
  have hLV : eLpNorm (fun z => (vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z) +
      ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * robinMul ψg m η z +
        vx i z * dX (robinMul ψg m η) j z +
        (vx j z * dX (robinMul ψg m η) i z +
          v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) -
      (lam : ℂ) * (v z * robinMul ψg m η z)) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ)))
      ≤ ENNReal.ofReal B * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) +
        ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) * (Real.sqrt lam)⁻¹) *
          wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
    have h := eLpNorm_frozenOp_mul_le hp.le (Ω := neumannCyl 0 (T : WithBot ℝ)) hlam hκi hB0
      hB0 A hAK (v := v) (vt := vt) (vx := vx) (vxx := vxx) hBd.meas hBd.measT hBd.measX
      hBd.measXX hBd.abs_le hBd.absT_le hBd.absX_le hBd.absXX_le
    rw [ha₁]
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h
  have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
  have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
  have hc1 : B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  have hc2 : (n + 3) * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  set δ := ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹) with hδ
  have hδ1 : ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) *
      (Real.sqrt lam)⁻¹) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hs)
  have hδ2 : ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hs)
  have mr : ∀ {x y : ℝ≥0∞} (w : ℝ≥0∞), x ≤ y → x * w ≤ y * w := fun w h => by gcongr
  have hLV' := hLV.trans (add_le_add (mr _ hCfB) (mr _ hδ1))
  set G := gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx with hG
  have hGg : ENNReal.ofReal ((n + 3) * B) * G ≤ Cf * (ENNReal.ofReal ((n + 3) * B) * G) := by
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mr _ hCf1
  have hGh' := hGh.trans (add_le_add hGg (mr _ hδ2))
  refine gauge_piece_corr_le hback hinv hmodel hLV' hGh' ?_ (wNormLam_lt_top hv).ne hsmall
  refine hfreeze.trans ?_
  gcongr

/-- **`flat_piece_corr_le` without the family hypothesis**: the straightening family (constants
`K_Φ, L_Φ, M_Φ, H_Φ`, uniform in the base point) is exported instead of assumed. -/
theorem flat_piece_corr_le_fam {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧
      (∃ (KΦ LΦ : ℝ≥0) (MΦ HΦ : ℝ), ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) KΦ LΦ MΦ HΦ) ∧
      ∃ C N : ℝ≥0,
      ∀ {KM LM HM : ℝ}, 0 ≤ KM → 0 ≤ HM → 0 ≤ LM → ∀ {ψC : ℝ × (Fin n → ℝ) → ℝ},
      ContDiff ℝ 2 ψC → HasCompactSupport ψC → ∫ q, ψC q = 1 → ∃ NC : ℝ, 0 ≤ NC ∧
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B →
      ∀ {G : ℝ × (Fin (n + 1) → ℝ) → ℝ}, IsBoundaryCoeff θ KM LM HM G →
      ∀ (T : WithBot ℝ) (lam A : ℝ), 1 ≤ lam → 0 ≤ A →
      ∀ {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 ηC → ∀ {RC : ℝ},
      (∀ z, RC < ‖z‖ → ηC z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → ηC z = 0) →
      (∀ z, |ηC z| ≤ A) → (∀ z, |dT ηC z| ≤ A) → (∀ i z, |dX ηC i z| ≤ A * Real.sqrt lam) →
      (∀ t (x y : Fin (n + 1) → ℝ), |ηC (t, x) - ηC (t, y)| ≤ A * Real.sqrt lam * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ),
        |dX ηC i (t, x) - dX ηC i (t, y)| ≤ A * lam * dist x y) →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A₀) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i j, |A₀ i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 T)) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) T) g gt gx →
      ∀ {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) w wt wx wxx →
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, w z * (robinMul ψg m η z : ℂ) ≠ 0 →
          straightenGlob ψ V1 V' r τ t₀ y₀ z.1 (Function.update z.2 0 0) =
              Function.update z.2 0 0 ∧ ηC (z.1, Function.update z.2 0 0) = 1) →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z -
            (G (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) : ℂ) * w z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 T) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 T) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 T)) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 T) lam g gt gx) +
            Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
              (ENNReal.ofReal (NC * A / Real.sqrt lam) *
                (ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B) *
                  wNormLam p (neumannCyl 0 T) lam w wt wx wxx)))) := by
  obtain ⟨r, τ, hr, hr3, hτ, hFam, C, N, hR⟩ :=
    robin_piece_corr_le_of_bound_fam hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hκ hp hp'
  obtain ⟨KΦ, LΦ, MΦ, HΦ, hfamAll⟩ := hFam
  refine ⟨r, τ, hr, hr3, hτ, ⟨KΦ, LΦ, MΦ, HΦ, hfamAll⟩, C, N,
    fun {KM LM HM} hKM hHM hLM {ψC} hψC hψCc hψC1 => ?_⟩
  obtain ⟨NC, hNC, hLC⟩ := exists_lemmaC_corr hθ hKM hHM hLM hψC hψCc hψC1
  refine ⟨NC, hNC, fun t₀ y₀ {Km Lm Hm m} hm hHm hLm {ψg} hψg hψgc hψg1 {η} hη {R} hηR hη0
    {B} hB {G} hG T lam A hlam hA {ηC} hηC {RC} hηCR hηC0 hηCA hηCt
    hηCx hηCl hηCdl {u ut ux uxx} hu {v vt vx vxx} hv hvt hvx hvxx A₀ hA₀ a b cc {ε Kb} hε hKb
    hosc hbB hcB hmeas {g gt gx} hg {w wt wx wxx} hw hfix hbd {Lu Cop E' Cf} hCf1 hCfB hinv
    hop hsmall => ?_⟩
  have hfam := hfamAll t₀ y₀
  have hθ0 : 0 < θ := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hpi : p ≠ ∞ := hp'.ne
  obtain ⟨hc₂c, hc₂K, hc₂L⟩ := comp_timeMap_bounds hG hθ0 hfam hLM
  obtain ⟨X, Xt, Xx, Xxx, hX, hXW, hXB⟩ := hLC (isBoundaryCoeff_commTrace hG hLM) T lam A hlam
    hA hηC hηCR hηC0 hηCA hηCt hηCx hηCl hηCdl hm hHm hLm hψg hψgc hψg1 hη hηR hη0 hB hp1 hpi
    hw hc₂c hc₂K (mul_nonneg hLM hfam.M_nonneg) hc₂L (hagree_of_fix hfix)
  have h := hR t₀ y₀ hm hHm hLm hψg hψgc hψg1 hη hηR hη0 hB T lam hlam hu hv hvt hvx hvxx A₀
    hA₀ a b cc hε hKb hosc hbB hcB hmeas hg (Gx := fun z =>
      (G (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) : ℂ) * w z) hbd hX hXW hCf1 hCfB hinv
    hop hsmall
  refine h.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat piece estimate with the ellipticity constant chosen after the straightening

Boundary piece of the bounded-domain assembly, flat side. In `flat_piece_corr_le_fam` the
ellipticity constant `κ` of the frozen matrix is a hypothesis, so the straightening radius,
window and family constants it exports may depend on `κ`. The frozen matrix of a chart is the
twice transported matrix `congrR (congrR a(w₁) R₁) R₂`, whose ellipticity constant depends on
the family constants of the straightening (`isCh4Coeff_congrR_invJacT`). The variants here
choose the straightening first (`exists_straightenGlob_wNormLam_equiv_sob_fam` does not involve
`κ`) and only then, for every `κ ∈ (0, 1)`, the model constant `N` (`model_wNormLam_le`).

* `robin_piece_corr_le_of_bound_famK`, `flat_piece_corr_le_famK`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}


/-- `robin_piece_corr_le_of_bound_fam` with the ellipticity constant `κ` quantified after the
straightening (radius, window, family constants and `C` do not depend on `κ`; only `N` does).
Same proof. -/
theorem robin_piece_corr_le_of_bound_famK {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧
      (∃ (KΦ LΦ : ℝ≥0) (MΦ HΦ : ℝ), ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) KΦ LΦ MΦ HΦ) ∧
      ∃ C : ℝ≥0, ∀ {κ : ℝ}, 0 < κ ∧ κ < 1 → ∃ N : ℝ≥0,
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B → ∀ (T : WithBot ℝ) (lam : ℝ), 1 ≤ lam →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i j, |A i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 (T : WithBot ℝ))), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) g gt gx →
      ∀ {Gx : ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z - Gx z) →
      ∀ {X Xt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {Xx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {Xxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) X Xt Xx Xxx →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ)) (fun z =>
          Xx 0 z - (robinMul ψg m η z : ℂ) * Gx z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) *
              gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx) +
            Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
              wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam X Xt Xx Xxx)) := by
  obtain ⟨r, τ, hr0, hr3, hτ0, hFam, C, hC⟩ :=
    exists_straightenGlob_wNormLam_equiv_sob_fam hV hV' hθ.le hH hL hψ hψc hψ0 hψ1 hc0 hc
      hp.le hp'.ne
  refine ⟨r, τ, hr0, hr3, hτ0, hFam, C, fun {κ} hκ => ?_⟩
  obtain ⟨N, hN⟩ := model_wNormLam_le (n := n) hκ hp hp'
  refine ⟨N, fun t₀ y₀ Km Lm Hm m hm hHm hLm ψg hψg hψgc hψg1 η
    hη R hηR hηk B hBd T lam hlam u ut ux uxx hu v vt vx vxx ev evt evx evxx A hA a b cc ε Kb
    hε hKb hosc hb hcc hLmeas g gt gx hg Gx hBdry X Xt Xx Xxx hX hXB Lu Cop E' Cf hCf1 hCfB hinv
    hop hsmall => ?_⟩
  have hm' := isBoundaryCoeff_comp_toLp hm hLm
  have hLm' : 0 ≤ Lm * Flatten.eucC n := mul_nonneg hLm (Flatten.eucC n).coe_nonneg
  have hB0 : 0 ≤ B := hBd.nonneg
  have hκ0 := hκ.1
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.2 hκ0).le
  have hs : 0 ≤ (Real.sqrt lam)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  obtain ⟨hv, hback⟩ := hC t₀ y₀ T lam hlam hu
  rw [← ev, ← evt, ← evx, ← evxx] at hv hback
  have hVs := isW12pSobolev_mul_extExpMul hm' hθ hHm hLm' hψg hψgc hψg1 hη hηR 0 hηk hp.le
    hp'.ne hv
  obtain ⟨hgG, hVB, hGh⟩ :=
    robin_gauge_neumann_corr_of_bound hm hθ hHm hLm hψg hψgc hψg1 hη hηR hηk hBd hp.le hp'.ne T
      hlam hv hg hBdry
  have hAK0 : ∀ i j, |A i j| ≤ κ⁻¹ := by
    obtain ⟨-, hsymm, hell⟩ := hA
    exact abs_entry_le_of_ell hκ.1 (hsymm 0) (hell 0)
  have hmodel := model_corr_le (hN A hA lam hlam T) hp.le hVs hX hgG
    (by
      refine (hVB.sub hXB).congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.sub_apply]
      ring)
    hAK0 (inv_nonneg.2 hκ.1.le) (zero_le_one.trans hlam)
  have hfreeze := eLpNorm_frozenOp_le_wNormH hp.le A a b cc hε hKb hosc hb hcc hlam0 hv hLmeas
  have hWH := wNormH_le_wNormLam (lam := lam) hp.le v vt
    (fun i => (hv.2.2.1 i).aestronglyMeasurable) (fun i j => (hv.2.2.2.1 i j).aestronglyMeasurable)
  obtain ⟨-, hsymm, hell⟩ := hA
  have hAK : ∀ i j, |A i j| ≤ κ⁻¹ := abs_entry_le_of_ell hκ0 (hsymm 0) (hell 0)
  set a₁ : ℝ := ((n + 1 : ℕ) : ℝ) with ha₁
  have hLV : eLpNorm (fun z => (vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z) +
      ∑ i, ∑ j, (A i j : ℂ) * (vxx i j z * robinMul ψg m η z +
        vx i z * dX (robinMul ψg m η) j z +
        (vx j z * dX (robinMul ψg m η) i z +
          v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) -
      (lam : ℂ) * (v z * robinMul ψg m η z)) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ)))
      ≤ ENNReal.ofReal B * eLpNorm (fun z => vt z + ∑ i, ∑ j, (A i j : ℂ) * vxx i j z -
          (lam : ℂ) * v z) p (volume.restrict (neumannCyl 0 (T : WithBot ℝ))) +
        ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) * (Real.sqrt lam)⁻¹) *
          wNormLam p (neumannCyl 0 (T : WithBot ℝ)) lam v vt vx vxx := by
    have h := eLpNorm_frozenOp_mul_le hp.le (Ω := neumannCyl 0 (T : WithBot ℝ)) hlam hκi hB0
      hB0 A hAK (v := v) (vt := vt) (vx := vx) (vxx := vxx) hBd.meas hBd.measT hBd.measX
      hBd.measXX hBd.abs_le hBd.absT_le hBd.absX_le hBd.absXX_le
    rw [ha₁]
    push_cast at h ⊢
    simp only [add_assoc] at h ⊢
    exact h
  have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
  have hk : 0 ≤ 1 + a₁ * a₁ * κ⁻¹ + 2 * a₁ * κ⁻¹ := by positivity
  have hc1 : B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  have hc2 : (n + 3) * B ≤ robinDeltaConst n κ * B := by
    unfold robinDeltaConst
    rw [← ha₁]
    nlinarith
  set δ := ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹) with hδ
  have hδ1 : ENNReal.ofReal ((B + a₁ * a₁ * κ⁻¹ * B + 2 * a₁ * κ⁻¹ * B) *
      (Real.sqrt lam)⁻¹) ≤ δ :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc1 hs)
  have hδ2 : ENNReal.ofReal ((n + 3) * B) * ENNReal.ofReal (Real.sqrt lam)⁻¹ ≤ δ := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc2 hs)
  have mr : ∀ {x y : ℝ≥0∞} (w : ℝ≥0∞), x ≤ y → x * w ≤ y * w := fun w h => by gcongr
  have hLV' := hLV.trans (add_le_add (mr _ hCfB) (mr _ hδ1))
  set G := gNormH p (neumannCyl 0 (T : WithBot ℝ)) lam g gt gx with hG
  have hGg : ENNReal.ofReal ((n + 3) * B) * G ≤ Cf * (ENNReal.ofReal ((n + 3) * B) * G) := by
    calc _ = 1 * _ := (one_mul _).symm
      _ ≤ _ := mr _ hCf1
  have hGh' := hGh.trans (add_le_add hGg (mr _ hδ2))
  refine gauge_piece_corr_le hback hinv hmodel hLV' hGh' ?_ (wNormLam_lt_top hv).ne hsmall
  refine hfreeze.trans ?_
  gcongr

/-- **`flat_piece_corr_le_fam` with `κ` quantified after the straightening.** The radius, window,
family constants and `C` are chosen first; then for every `κ ∈ (0, 1)` a constant `N`. Same
proof. -/
theorem flat_piece_corr_le_famK {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧
      (∃ (KΦ LΦ : ℝ≥0) (MΦ HΦ : ℝ), ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) KΦ LΦ MΦ HΦ) ∧
      ∃ C : ℝ≥0, ∀ {κ : ℝ}, 0 < κ ∧ κ < 1 → ∃ N : ℝ≥0,
      ∀ {KM LM HM : ℝ}, 0 ≤ KM → 0 ≤ HM → 0 ≤ LM → ∀ {ψC : ℝ × (Fin n → ℝ) → ℝ},
      ContDiff ℝ 2 ψC → HasCompactSupport ψC → ∫ q, ψC q = 1 → ∃ NC : ℝ, 0 ≤ NC ∧
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B →
      ∀ {G : ℝ × (Fin (n + 1) → ℝ) → ℝ}, IsBoundaryCoeff θ KM LM HM G →
      ∀ (T : WithBot ℝ) (lam A : ℝ), 1 ≤ lam → 0 ≤ A →
      ∀ {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 ηC → ∀ {RC : ℝ},
      (∀ z, RC < ‖z‖ → ηC z = 0) → (∀ z, 1 / Real.sqrt lam ≤ |z.2 0| → ηC z = 0) →
      (∀ z, |ηC z| ≤ A) → (∀ z, |dT ηC z| ≤ A) → (∀ i z, |dX ηC i z| ≤ A * Real.sqrt lam) →
      (∀ t (x y : Fin (n + 1) → ℝ), |ηC (t, x) - ηC (t, y)| ≤ A * Real.sqrt lam * dist x y) →
      (∀ i t (x y : Fin (n + 1) → ℝ),
        |dX ηC i (t, x) - dX ηC i (t, y)| ≤ A * lam * dist x y) →
      ∀ {u ut : ℝ × (Fin (n + 1) → ℝ) → ℂ} {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {uxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) u ut ux uxx →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        v = (fun z => u (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z)) →
        vt = chainDTT ut ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) →
        vx = chainDXT ux (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
        vxx = chainDXXT ux uxx (straightenGlob ψ V1 V' r τ t₀ y₀)
          (straightenGlobD ψ V1 V' r τ t₀ y₀) →
      ∀ (A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), IsCh4Coeff κ (fun _ => A₀) →
      ∀ (a : ℝ × (Fin (n + 1) → ℝ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        (b : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ) (cc : ℝ × (Fin (n + 1) → ℝ) → ℝ)
        {ε Kb : ℝ}, 0 ≤ ε → 0 ≤ Kb →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i j, |A₀ i j - a z i j| ≤ ε) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), ∀ i, |b i z| ≤ Kb) →
        (∀ᵐ z ∂(volume.restrict (neumannCyl 0 T)), |cc z| ≤ Kb) →
        AEStronglyMeasurable (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z)
          (volume.restrict (neumannCyl 0 T)) →
      ∀ {g gt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {gx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsLiftClassG p (neumannCyl (0 : Fin (n + 1)) T) g gt gx →
      ∀ {w wt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {wx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {wxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 T) w wt wx wxx →
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, w z * (robinMul ψg m η z : ℂ) ≠ 0 →
          straightenGlob ψ V1 V' r τ t₀ y₀ z.1 (Function.update z.2 0 0) =
              Function.update z.2 0 0 ∧ ηC (z.1, Function.update z.2 0 0) = 1) →
        IsW01pZero p (neumannCyl (0 : Fin (n + 1)) T) (fun z =>
          vx 0 z + (m (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - g z -
            (G (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) : ℂ) * w z) →
      ∀ {Lu Cop E' Cf : ℝ≥0∞}, 1 ≤ Cf → ENNReal.ofReal B ≤ Cf →
        wNormLam p (neumannCyl 0 T) lam v vt vx vxx ≤
          Cf * wNormLam p (neumannCyl 0 T) lam
            (fun z => v z * robinMul ψg m η z)
            (fun z => vt z * robinMul ψg m η z + v z * dT (robinMul ψg m η) z)
            (fun i z => vx i z * robinMul ψg m η z + v z * dX (robinMul ψg m η) i z)
            (fun i j z => vxx i j z * robinMul ψg m η z + vx i z * dX (robinMul ψg m η) j z +
              (vx j z * dX (robinMul ψg m η) i z +
                v z * sliceDeriv (dX (robinMul ψg m η) i) j z)) →
        eLpNorm (fun z => vt z + ∑ i, ∑ j, (a z i j : ℂ) * vxx i j z +
          ∑ i, (b i z : ℂ) * vx i z + (cc z : ℂ) * v z - (lam : ℂ) * v z) p
          (volume.restrict (neumannCyl 0 T)) ≤ Cop * Lu + E' →
        Cf * N * (Cf * ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ 2 * ε +
          ((n + 1 : ℕ) : ℝ) * Kb * (Real.sqrt lam)⁻¹ + Kb * lam⁻¹) +
          2 * ENNReal.ofReal (robinDeltaConst n κ * B * (Real.sqrt lam)⁻¹)) ≤ 2⁻¹ →
        wNormLam p (neumannCyl 0 T) lam u ut ux uxx ≤
          2 * C * (Cf * N * Cf * (Cop * Lu + E' +
            ENNReal.ofReal ((n + 3) * B) * gNormH p (neumannCyl 0 T) lam g gt gx) +
            Cf * ((N * ENNReal.ofReal (1 + κ⁻¹) + 1) *
              (ENNReal.ofReal (NC * A / Real.sqrt lam) *
                (ENNReal.ofReal (((((n + 1 : ℕ) : ℝ) + 1) ^ 2 + 1) * B) *
                  wNormLam p (neumannCyl 0 T) lam w wt wx wxx)))) := by
  obtain ⟨r, τ, hr, hr3, hτ, hFam, C, hRK⟩ :=
    robin_piece_corr_le_of_bound_famK hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hp hp'
  obtain ⟨KΦ, LΦ, MΦ, HΦ, hfamAll⟩ := hFam
  refine ⟨r, τ, hr, hr3, hτ, ⟨KΦ, LΦ, MΦ, HΦ, hfamAll⟩, C, fun {κ} hκ => ?_⟩
  obtain ⟨N, hR⟩ := hRK hκ
  refine ⟨N, fun {KM LM HM} hKM hHM hLM {ψC} hψC hψCc hψC1 => ?_⟩
  obtain ⟨NC, hNC, hLC⟩ := exists_lemmaC_corr hθ hKM hHM hLM hψC hψCc hψC1
  refine ⟨NC, hNC, fun t₀ y₀ {Km Lm Hm m} hm hHm hLm {ψg} hψg hψgc hψg1 {η} hη {R} hηR hη0
    {B} hB {G} hG T lam A hlam hA {ηC} hηC {RC} hηCR hηC0 hηCA hηCt
    hηCx hηCl hηCdl {u ut ux uxx} hu {v vt vx vxx} hv hvt hvx hvxx A₀ hA₀ a b cc {ε Kb} hε hKb
    hosc hbB hcB hmeas {g gt gx} hg {w wt wx wxx} hw hfix hbd {Lu Cop E' Cf} hCf1 hCfB hinv
    hop hsmall => ?_⟩
  have hfam := hfamAll t₀ y₀
  have hθ0 : 0 < θ := by linarith
  have hp1 : 1 ≤ p := hp.le
  have hpi : p ≠ ∞ := hp'.ne
  obtain ⟨hc₂c, hc₂K, hc₂L⟩ := comp_timeMap_bounds hG hθ0 hfam hLM
  obtain ⟨X, Xt, Xx, Xxx, hX, hXW, hXB⟩ := hLC (isBoundaryCoeff_commTrace hG hLM) T lam A hlam
    hA hηC hηCR hηC0 hηCA hηCt hηCx hηCl hηCdl hm hHm hLm hψg hψgc hψg1 hη hηR hη0 hB hp1 hpi
    hw hc₂c hc₂K (mul_nonneg hLM hfam.M_nonneg) hc₂L (hagree_of_fix hfix)
  have h := hR t₀ y₀ hm hHm hLm hψg hψgc hψg1 hη hηR hη0 hB T lam hlam hu hv hvt hvx hvxx A₀
    hA₀ a b cc hε hKb hosc hbB hcB hmeas hg (Gx := fun z =>
      (G (timeMap (straightenGlob ψ V1 V' r τ t₀ y₀) z) : ℂ) * w z) hbd hX hXW hCf1 hCfB hinv
    hop hsmall
  refine h.trans ?_
  gcongr

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
