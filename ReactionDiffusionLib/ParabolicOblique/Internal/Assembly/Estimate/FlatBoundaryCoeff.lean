/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Blend
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.BoundaryValue
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.SliceCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.W01FlatT

/-!
# The flattened boundary condition and its coefficients

Normalised global boundary coefficients of a flattening chart, the flattened oblique boundary
condition and its normalised form.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Normalised global boundary coefficients of a flattening chart
* The flattened oblique boundary condition
* Boundary values of the flattened coefficients through global replacements
* Global flattened boundary coefficients
* The normalised flattened boundary condition

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Normalised global boundary coefficients of a flattening chart

Boundary piece of the bounded-domain assembly, original coordinates, coefficient step. After
flattening with a chart pair `(Ψ, Φ)`, the boundary operator `β · D` becomes `Σ_i f_i D_i` on
the slice `{y_0 = 0}` with `f_i = sliceCoeff β Ψ (invCoeff DΨ) i`. Around a flat boundary point
`y₁′` whose image lies in the chart neighbourhood `W`, obliqueness gives `|f_0| ≥ δ′ > 0`, so
`f_0` has a constant sign `s ∈ {1, −1}` on `ℝ × B_{2ρ}(y₁′)`. The normalised coefficients

* `V¹ = blend(s f_0 − 1, 0)` (`bdryV1`), `V′_j = blend(s f_{j+1}, 0)` (`bdryV'`),

blended with `ballCut y₁′ ρ`, are global boundary coefficients in `M_θ(K′, L′, H′)` with
`1 + V¹ ≥ c > 0` everywhere, and `(1 + V¹, V′) = s f` on `ℝ × B̄_ρ(y₁′)`. These are the inputs
`hV`, `hV'`, `hc` of the boundary piece estimate `exists_boundary_piece_trace_le`, whose
straightening has `D_0(u ∘ Φ̃) = (1 + V¹, V′) · Du` on the boundary.

The flat centre of a chart pair need not lie on the slice; the ball is therefore taken around
a flat point `y₁′` given by the caller, with radius chosen so that `B_{4ρ}(y₁′)` stays over `W`.

Main results: `exists_sign_bdryCoeff` (abstract coefficients), `exists_normalised_bdryCoeff`
(flattened boundary vector of a chart pair).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped NNReal

variable {n : ℕ}

/-- Monotonicity of `M_θ(K, L, H)` in the constants. -/
theorem isBoundaryCoeff_of_le {E : Type*} [NormedAddCommGroup E] {θ K L H K' L' H' : ℝ}
    {m : ℝ × E → ℝ} (h : IsBoundaryCoeff θ K L H m) (hK : K ≤ K') (hL : L ≤ L') (hH : H ≤ H') :
    IsBoundaryCoeff θ K' L' H' m where
  abs_le q := (h.abs_le q).trans hK
  lip t y y' := (h.lip t y y').trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  hol t t' y :=
    (h.hol t t' y).trans (mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (abs_nonneg _) _))

/-- Bounds of `s f − a` for `|s| = 1` from bounds of `f` on a set. -/
theorem smul_sub_bounds {E : Type*} [NormedAddCommGroup E] {S : Set E} {f : ℝ × E → ℝ}
    {s a θ K L H : ℝ} (hs : |s| = 1) (hK : ∀ t, ∀ y ∈ S, |f (t, y)| ≤ K)
    (hL : ∀ t, ∀ y ∈ S, ∀ y' ∈ S, |f (t, y) - f (t, y')| ≤ L * ‖y - y'‖)
    (hH : ∀ t t', ∀ y ∈ S, |f (t, y) - f (t', y)| ≤ H * |t - t'| ^ θ) :
    (∀ t, ∀ y ∈ S, |s * f (t, y) - a| ≤ K + |a|) ∧
      (∀ t, ∀ y ∈ S, ∀ y' ∈ S, |(s * f (t, y) - a) - (s * f (t, y') - a)| ≤ L * ‖y - y'‖) ∧
      ∀ t t', ∀ y ∈ S, |(s * f (t, y) - a) - (s * f (t', y) - a)| ≤ H * |t - t'| ^ θ := by
  refine ⟨fun t y hy => ?_, fun t y hy y' hy' => ?_, fun t t' y hy => ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, hs, one_mul]
    exact add_le_add_left (hK t y hy) _
  · rw [show s * f (t, y) - a - (s * f (t, y') - a) = s * (f (t, y) - f (t, y')) by ring,
      abs_mul, hs, one_mul]
    exact hL t y hy y' hy'
  · rw [show s * f (t, y) - a - (s * f (t', y) - a) = s * (f (t, y) - f (t', y)) by ring,
      abs_mul, hs, one_mul]
    exact hH t t' y hy

/-- The normalised normal coefficient `V¹ = blend(s f_0 − 1, 0)` on `ℝ × ℝ^n`. -/
noncomputable def bdryV1 (f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  blend (ballCut y₁ ρ) (fun q => s * f 0 q - 1) 0

/-- The normalised tangential coefficients `V′_j = blend(s f_{j+1}, 0)` on `ℝ × ℝ^n`. -/
noncomputable def bdryV' (f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (s : ℝ)
    (y₁ : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (j : Fin n) : ℝ × EuclideanSpace ℝ (Fin n) → ℝ :=
  blend (ballCut y₁ ρ) (fun q => s * f j.succ q) 0

/-- **Normalised coefficients for a fixed sign.** If `f_i` are bounded, Lipschitz in `y′` and
Hölder in `t` on `ℝ × B_{4ρ}(y₁′)` and `s f_0 ≥ δ′ > 0` on `ℝ × B_{2ρ}(y₁′)`, `|s| = 1`, then
`V¹ = bdryV1 f s y₁′ ρ`, `V′ = bdryV' f s y₁′ ρ` are in `M_θ(K₀ + 1, L₀ + (K₀ + 1)/ρ, H₀)`,
`1 + V¹ ≥ min δ′ 1`, and `(1 + V¹, V′) = s f` on `ℝ × B̄_ρ(y₁′)`. -/
theorem bdryCoeff_of_sign {f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {y₁ : EuclideanSpace ℝ (Fin n)} {ρ θ K₀ L₀ H₀ s δ' : ℝ} (hρ : 0 < ρ) (hK₀ : 0 ≤ K₀)
    (hL₀ : 0 ≤ L₀) (hH₀ : 0 ≤ H₀)
    (hfK : ∀ i t, ∀ y ∈ ball y₁ (4 * ρ), |f i (t, y)| ≤ K₀)
    (hfL : ∀ i t, ∀ y ∈ ball y₁ (4 * ρ), ∀ y' ∈ ball y₁ (4 * ρ),
      |f i (t, y) - f i (t, y')| ≤ L₀ * ‖y - y'‖)
    (hfH : ∀ i t t', ∀ y ∈ ball y₁ (4 * ρ), |f i (t, y) - f i (t', y)| ≤ H₀ * |t - t'| ^ θ)
    (hs : |s| = 1) (hlow : ∀ t, ∀ y ∈ ball y₁ (2 * ρ), δ' ≤ s * f 0 (t, y)) :
    IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀ (bdryV1 f s y₁ ρ) ∧
      (∀ j, IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀
        (bdryV' f s y₁ ρ j)) ∧
      (∀ q, min δ' 1 ≤ 1 + bdryV1 f s y₁ ρ q) ∧
      (∀ t, ∀ y ∈ closedBall y₁ ρ, 1 + bdryV1 f s y₁ ρ (t, y) = s * f 0 (t, y)) ∧
      ∀ j, ∀ t, ∀ y ∈ closedBall y₁ ρ, bdryV' f s y₁ ρ j (t, y) = s * f j.succ (t, y) := by
  have hsub : ball y₁ (2 * ρ) ⊆ ball y₁ (4 * ρ) := ball_subset_ball (by linarith)
  have hb : ∀ i (a : ℝ), _ := fun i a => smul_sub_bounds (S := ball y₁ (2 * ρ)) (a := a)
    (θ := θ) hs (fun t y hy => hfK i t y (hsub hy))
    (fun t y hy y' hy' => hfL i t y (hsub hy) y' (hsub hy'))
    (fun t t' y hy => hfH i t t' y (hsub hy))
  obtain ⟨h1K, h1L, h1H⟩ := hb 0 1
  obtain ⟨hB1, hE1, hlow1⟩ := isBoundaryCoeff_ballBlend (b := 0)
    (f := fun q => s * f 0 q - 1) hρ (add_nonneg hK₀ (abs_nonneg _)) hL₀ hH₀ h1K h1L h1H
  have hKeq : K₀ + |(1 : ℝ)| + |(0 : ℝ)| = K₀ + 1 := by simp
  refine ⟨?_, fun j => ?_, fun q => ?_, fun t y hy => ?_, fun j t y hy => ?_⟩
  · exact isBoundaryCoeff_of_le hB1 hKeq.le (by rw [hKeq]) le_rfl
  · obtain ⟨hjK, hjL, hjH⟩ := hb j.succ 0
    simp only [sub_zero, abs_zero, add_zero] at hjK hjL hjH
    obtain ⟨hBj, -, -⟩ := isBoundaryCoeff_ballBlend (b := 0)
      (f := fun q => s * f j.succ q) hρ hK₀ hL₀ hH₀ hjK hjL hjH
    refine isBoundaryCoeff_of_le hBj (by simp) ?_ le_rfl
    simp only [abs_zero, add_zero]
    gcongr
    linarith
  · have h := hlow1 (min δ' 1 - 1) (by linarith [min_le_right δ' 1]) (fun t y hy => by
      linarith [min_le_left δ' 1, hlow t y hy]) q
    change min δ' 1 - 1 ≤ bdryV1 f s y₁ ρ q at h
    linarith
  · have h := hE1 t y hy
    change bdryV1 f s y₁ ρ (t, y) = s * f 0 (t, y) - 1 at h
    linarith
  · exact blend_eq_of_mem (ballCut_eq_one hρ hy)

/-- **Sign normalisation.** If in addition `|f_0| ≥ δ′ > 0` on `ℝ × B_{4ρ}(y₁′)` and `θ > 0`,
there is a sign `s ∈ {1, −1}` such that the normalised coefficients of `bdryCoeff_of_sign`
have the stated properties with `c = min δ′ 1`. -/
theorem exists_sign_bdryCoeff {f : Fin (n + 1) → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {y₁ : EuclideanSpace ℝ (Fin n)} {ρ θ K₀ L₀ H₀ δ' : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (hK₀ : 0 ≤ K₀) (hL₀ : 0 ≤ L₀) (hH₀ : 0 ≤ H₀) (hδ' : 0 < δ')
    (hfK : ∀ i t, ∀ y ∈ ball y₁ (4 * ρ), |f i (t, y)| ≤ K₀)
    (hfL : ∀ i t, ∀ y ∈ ball y₁ (4 * ρ), ∀ y' ∈ ball y₁ (4 * ρ),
      |f i (t, y) - f i (t, y')| ≤ L₀ * ‖y - y'‖)
    (hfH : ∀ i t t', ∀ y ∈ ball y₁ (4 * ρ), |f i (t, y) - f i (t', y)| ≤ H₀ * |t - t'| ^ θ)
    (hobl : ∀ t, ∀ y ∈ ball y₁ (4 * ρ), δ' ≤ |f 0 (t, y)|) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀ (bdryV1 f s y₁ ρ) ∧
      (∀ j, IsBoundaryCoeff θ (K₀ + 1) (L₀ + (K₀ + 1) * (ρ⁻¹).toNNReal) H₀
        (bdryV' f s y₁ ρ j)) ∧
      (∀ q, min δ' 1 ≤ 1 + bdryV1 f s y₁ ρ q) ∧
      (∀ t, ∀ y ∈ closedBall y₁ ρ, 1 + bdryV1 f s y₁ ρ (t, y) = s * f 0 (t, y)) ∧
      ∀ j, ∀ t, ∀ y ∈ closedBall y₁ ρ, bdryV' f s y₁ ρ j (t, y) = s * f j.succ (t, y) := by
  have h22 : 2 * (2 * ρ) = 4 * ρ := by ring
  -- continuity of `f_0` on `ℝ × B_{2ρ}` through the blend of radius `2ρ`
  obtain ⟨hB2, hE2, -⟩ := isBoundaryCoeff_ballBlend (b := 0) (ρ := 2 * ρ) (by positivity) hK₀
    hL₀ hH₀ (fun t y hy => hfK 0 t y (h22 ▸ hy))
    (fun t y hy y' hy' => hfL 0 t y (h22 ▸ hy) y' (h22 ▸ hy'))
    (fun t t' y hy => hfH 0 t t' y (h22 ▸ hy))
  have hcont : ContinuousOn (f 0) ((univ : Set ℝ) ×ˢ ball y₁ (2 * ρ)) :=
    (hB2.continuous hθ).continuousOn.congr fun q hq =>
      (hE2 q.1 q.2 (ball_subset_closedBall hq.2)).symm
  have hpc : IsPreconnected ((univ : Set ℝ) ×ˢ ball y₁ (2 * ρ)) :=
    isPreconnected_univ.prod (convex_ball y₁ (2 * ρ)).isPreconnected
  have hsub : ball y₁ (2 * ρ) ⊆ ball y₁ (4 * ρ) := ball_subset_ball (by linarith)
  rcases sign_const_of_abs_ge hpc hcont hδ' (fun q hq => hobl q.1 q.2 (hsub hq.2)) with h | h
  · exact ⟨1, Or.inl rfl, bdryCoeff_of_sign hρ hK₀ hL₀ hH₀ hfK hfL hfH (by simp)
      fun t y hy => by simpa using h (t, y) ⟨mem_univ _, hy⟩⟩
  · exact ⟨-1, Or.inr rfl, bdryCoeff_of_sign hρ hK₀ hL₀ hH₀ hfK hfL hfH (by simp)
      fun t y hy => by have := h (t, y) ⟨mem_univ _, hy⟩; linarith⟩

/-- **Normalised global boundary coefficients of a flattening chart pair.** Chart-pair data as
in `IsFlatChartPair` (flat coordinate `0`, `d = n + 1`), a boundary vector `β` bounded by `K`,
`Lc`-Lipschitz in `x ∈ Ω̄` and `H`-`θ`-Hölder in `t` (`θ > 0`), oblique with constant `δ > 0`
on `∂Ω`, and a flat point `y₁′` with `Ψ(0, y₁′) ∈ W`. Then for some `ρ > 0` (with
`Ψ(0, B_{4ρ}(y₁′)) ⊆ W`), a sign `s ∈ {1, −1}` and constants, the normalised coefficients of
`f_i = sliceCoeff β Ψ (invCoeff DΨ) i` are global boundary coefficients with
`1 + V¹ ≥ c > 0`, and `(1 + V¹, V′) = s f` on `ℝ × B̄_ρ(y₁′)`. -/
theorem exists_normalised_bdryCoeff {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : IsOpen W) (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {θ K Lc H δ : ℝ} (hθ : 0 < θ)
    (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    {y₁ : EuclideanSpace ℝ (Fin n)} (hy₁ : WithLp.toLp 2 (Ψ (slice y₁)) ∈ W) :
    ∃ ρ s c K' L' H' : ℝ, 0 < ρ ∧ (s = 1 ∨ s = -1) ∧ 0 < c ∧ 0 ≤ L' ∧ 0 ≤ H' ∧
      (∀ y ∈ ball y₁ (4 * ρ), WithLp.toLp 2 (Ψ (slice y)) ∈ W) ∧
      IsBoundaryCoeff θ K' L' H' (bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ) ∧
      (∀ j, IsBoundaryCoeff θ K' L' H' (bdryV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ j)) ∧
      (∀ q, c ≤ 1 + bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ q) ∧
      (∀ t, ∀ y ∈ closedBall y₁ ρ, 1 + bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ (t, y) =
        s * sliceCoeff β Ψ (invCoeff DΨ) 0 (t, y)) ∧
      ∀ j, ∀ t, ∀ y ∈ closedBall y₁ ρ, bdryV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ j (t, y) =
        s * sliceCoeff β Ψ (invCoeff DΨ) j.succ (t, y) := by
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  set U : Set (EuclideanSpace ℝ (Fin n)) := {y | WithLp.toLp 2 (Ψ (slice y)) ∈ W}
  have hUo : IsOpen U :=
    hWo.preimage ((PiLp.continuous_toLp 2 _).comp (hΨc.comp lipschitzWith_slice.continuous))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.isOpen_iff.1 hUo y₁ hy₁
  have hρ : 0 < ρ₀ / 4 := by positivity
  have h4 : ball y₁ (4 * (ρ₀ / 4)) ⊆ U := by
    rw [show 4 * (ρ₀ / 4) = ρ₀ by ring]; exact hball
  have hSr : ∀ y ∈ ball y₁ (4 * (ρ₀ / 4)), slice y ∈ ball y₀ r := fun y hy => by
    have h1 := hWsub _ (h4 hy)
    rw [mem_ball] at h1 ⊢
    have := dist_nonneg (x := slice y) (y := y₀)
    linarith
  have hB := fun i => sliceCoeff_invCoeff_bounds (S := ball y₁ (4 * (ρ₀ / 4))) hΩo hΨ hM hanti
    hΦ hDΦ hflat hΦΨ hSr hβK hL0 hβL hβH i
  -- obliqueness on the slice
  set C := ‖(euc (n + 1)).symm.toContinuousLinearMap‖
  have hO : ∀ t, ∀ y ∈ ball y₁ (4 * (ρ₀ / 4)),
      δ ≤ C * MΨ * |sliceCoeff β Ψ (invCoeff DΨ) 0 (t, y)| := fun t y hy =>
    oblique_flat_le n.succ_pos hΩo hΨ hDΨ.continuous hM hΦ hDΦ.continuous hflat hΦΨ hWo hWsub
      hΨΦ hobl t (h4 hy) (mem_frontier_of_flat n.succ_pos hΩo hΨc hflat (hSr y hy) rfl)
  have hCM : 0 < C * MΨ := by
    refine lt_of_le_of_ne (mul_nonneg (norm_nonneg _) hM0) fun h => ?_
    have := hO 0 y₁ (mem_ball_self (by positivity))
    rw [← h, zero_mul] at this
    linarith
  have hlow : ∀ t, ∀ y ∈ ball y₁ (4 * (ρ₀ / 4)),
      δ / (C * MΨ) ≤ |sliceCoeff β Ψ (invCoeff DΨ) 0 (t, y)| := fun t y hy => by
    rw [div_le_iff₀ hCM, mul_comm]; exact hO t y hy
  have hL₀ : (0 : ℝ) ≤ (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ)) :=
    mul_nonneg (by positivity) (add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hL0 (by positivity)) hM0) (by positivity))
      (mul_nonneg hK (mul_nonneg (by positivity) hM0)))
  have hK₀ : (0 : ℝ) ≤ (n + 1) * (K * LΨ) := mul_nonneg (by positivity) (mul_nonneg hK
    (by positivity))
  obtain ⟨s, hs, h1, h2, h3, h4', h5⟩ := exists_sign_bdryCoeff hρ hθ hK₀ hL₀
    (mul_nonneg (by positivity) (mul_nonneg hH (by positivity))) (div_pos hδ hCM)
    (fun i => (hB i).1) (fun i => (hB i).2.1) (fun i => (hB i).2.2) hlow
  refine ⟨ρ₀ / 4, s, _, _, _, _, hρ, hs, lt_min (div_pos hδ hCM) one_pos, ?_,
    mul_nonneg (by positivity) (mul_nonneg hH (by positivity)), fun y hy => h4 hy, h1, h2, h3,
    h4', h5⟩
  exact add_nonneg hL₀ (mul_nonneg (by linarith) (by positivity))

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flattened oblique boundary condition

Boundary piece of the bounded-domain assembly, original coordinates, boundary-condition step.
For a chart `Ψ` with `R(y) = DΨ(y)⁻¹` (`invCoeff`), the first-order boundary expression
`Σ_m β_m D_m u + γ u − g`, composed with `(t, y) ↦ (t, Ψ y)`, equals
`Σ_i F_i D_i(u ∘ Ψ) + (γ ∘ Ψ)(u ∘ Ψ) − g ∘ Ψ` with the flattened coefficients
`F_i(t, y) = Σ_m β_m(t, Ψ y) R(y) m i` (`flatCoeff`; `flat_bdry_expr_eq`). Hence the boundary
condition `W̊(Bu − g)` on `Q_T = parabolicCyl Ω T` becomes the flattened condition on
`neumannCyl 0 T` (`isW01pZero_flat_bdry`, every `T : WithBot ℝ`). On the boundary slice the
flattened coefficients are the slice coefficients of `NormalCoeff`:
`bdryVal 0 F_i (t, y) = sliceCoeff β Ψ R i (t, y′)` with `y′ = (y_1, …, y_n)`
(`bdryVal_flatCoeff`), and similarly for `γ` (`bdryVal_flatVal`).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening) and Section 6.7 (oblique derivative
  problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The flattened boundary coefficients `F_i(t, y) = Σ_m β_m(t, Ψ y) R(y) m i`,
`R = invCoeff DΨ`. -/
noncomputable def flatCoeff (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (Ψ : (Fin d → ℝ) → Fin d → ℝ)
    (DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    ℝ :=
  ∑ m, β m (spaceMap Ψ z) * invCoeff DΨ z.2 m i

/-- **The flattened boundary expression**, pointwise, for `R(y) P(y) = I`. -/
theorem flat_bdry_expr_eq {Ψ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    (hR : ∀ y m l, ∑ i, invCoeff DΨ y m i * dPhi DΨ i l y = if m = l then 1 else 0)
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (u g : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    ∑ m, (β m (spaceMap Ψ z) : ℂ) * ux m (spaceMap Ψ z) + (γ (spaceMap Ψ z) : ℂ) *
        u (spaceMap Ψ z) - g (spaceMap Ψ z) =
      ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * chainDX ux Ψ DΨ i z +
        (γ (spaceMap Ψ z) : ℂ) * u (spaceMap Ψ z) - g (spaceMap Ψ z) := by
  rw [flat_first_order_eq z (invCoeff DΨ z.2) (hR z.2) (fun m => (β m (spaceMap Ψ z) : ℂ)) ux]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [flatCoeff]

/-- **The flattened boundary condition on `Q_T`.** If `W̊(Σ_m β_m D_m u + γ u − g)` holds on
`parabolicCyl Ω T` and the boundary expression vanishes over `|y − y₀| ≥ r/4`, then for a
global `C^{1,1}` antilipschitz chart flattening `Ω` on `B_r(y₀)`:
`W̊(Σ_i F_i D_i(u ∘ Ψ) + (γ ∘ Ψ)(u ∘ Ψ) − g ∘ Ψ)` on `neumannCyl k T`. -/
theorem isW01pZero_flat_bdry {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {u g : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (parabolicCyl Ω T)
      fun z => ∑ m, (β m z : ℂ) * ux m z + (γ z : ℂ) * u z - g z)
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {DΨ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {K L : ℝ≥0} {M : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith K DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ M) (hanti : AntilipschitzWith L Ψ) {y₀ : Fin d → ℝ} {r : ℝ}
    (hr : 0 < r) (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y k)
    (hsupp : ∀ t y, r / 4 ≤ dist y y₀ →
      ∑ m, (β m (t, Ψ y) : ℂ) * ux m (t, Ψ y) + (γ (t, Ψ y) : ℂ) * u (t, Ψ y) -
        g (t, Ψ y) = 0) :
    IsW01pZero p (neumannCyl k T) fun z =>
      ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * chainDX ux Ψ DΨ i z +
        (γ (spaceMap Ψ z) : ℂ) * u (spaceMap Ψ z) - g (spaceMap Ψ z) := by
  have hR := (invCoeff_props hΨ hDΨ.continuous hanti).1
  have h := IsW01pZero.comp_flat_parabolicCyl hp1 hp hΩ hB hΨ hDΨ hM hanti hr hflat hsupp
  convert h using 1
  funext z
  exact (flat_bdry_expr_eq hR β γ u g ux z).symm

/-- `update y 0 0 = (0, y′)` for `y : Fin (n + 1) → ℝ`, `y′ = (y_1, …, y_n)`. -/
theorem update_zero_eq_slice {n : ℕ} (y : Fin (n + 1) → ℝ) :
    Function.update y ⟨0, n.succ_pos⟩ 0 = slice (WithLp.toLp 2 (Fin.tail y)) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [slice]
  · rw [Function.update_of_ne (show j.succ ≠ ⟨0, n.succ_pos⟩ from Fin.succ_ne_zero j)]
    simp [slice, Fin.tail]

/-- **The flattened coefficients on the boundary slice** are the slice coefficients. -/
theorem bdryVal_flatCoeff {n : ℕ} (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (i : Fin (n + 1))
    (z : ℝ × (Fin (n + 1) → ℝ)) :
    bdryVal ⟨0, n.succ_pos⟩ (flatCoeff β Ψ DΨ i) z =
      sliceCoeff β Ψ (invCoeff DΨ) i (z.1, WithLp.toLp 2 (Fin.tail z.2)) := by
  simp only [bdryVal, flatCoeff, sliceCoeff, spaceMap, update_zero_eq_slice]

/-- **The flattened scalar coefficient on the boundary slice.** -/
theorem bdryVal_flatVal {n : ℕ} (γ : ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (z : ℝ × (Fin (n + 1) → ℝ)) :
    bdryVal ⟨0, n.succ_pos⟩ (fun w => γ (spaceMap Ψ w)) z =
      sliceVal γ Ψ (z.1, WithLp.toLp 2 (Fin.tail z.2)) := by
  simp only [bdryVal, sliceVal, spaceMap, update_zero_eq_slice]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Boundary values of the flattened coefficients through global replacements

Boundary piece of the bounded-domain assembly, original coordinates. The boundary-value lemma
`isW01pZero_bdryVal` needs coefficients that are continuous, bounded and Lipschitz on all of
`ℝ × ℝ^d`, whereas the flattened coefficients are controlled only where the chart lands in
`Ω̄`. Since `W̊` only sees a function a.e. on the cylinder, the coefficients may be replaced by
global ones `F'_i`, `γ'` that give the same boundary expression on `neumannCyl k T`
(`isW01pZero_bdryVal_of_eqOn`); the conclusion is stated with the boundary values of the
replacements.

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal

variable {d : ℕ}

/-- **Boundary values after a global replacement of the coefficients.** If
`W̊(Σ_i F_i D_i v + γ v − g)` holds on `neumannCyl k T` and the global coefficients `F'_i`, `γ'`
(continuous, bounded by `K`, `L`-Lipschitz in `y`) give the same first-order expression at every
point of `neumannCyl k T`, then
`W̊(Σ_i F'_i(t, y|_{y_k = 0}) D_i v + γ'(t, y|_{y_k = 0}) v − g)`. -/
theorem isW01pZero_bdryVal_of_eqOn {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) v vt vx vxx)
    {F F' : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ γ' : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hFc : ∀ i, Continuous (F' i)) (hFK : ∀ i z, |F' i z| ≤ K)
    (hFL : ∀ i t (x y : Fin d → ℝ), |F' i (t, x) - F' i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ') (hγK : ∀ z, |γ' z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ' (t, x) - γ' (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (F i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z)
    (heq : ∀ z ∈ neumannCyl k (T : WithBot ℝ),
      ∑ i, (F' i z : ℂ) * vx i z + (γ' z : ℂ) * v z =
        ∑ i, (F i z : ℂ) * vx i z + (γ z : ℂ) * v z) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (bdryVal k (F' i) z : ℂ) * vx i z + (bdryVal k γ' z : ℂ) * v z - g z := by
  have hB' : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (F' i z : ℂ) * vx i z + (γ' z : ℂ) * v z - g z := by
    refine hB.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl k _)] with z hz
    rw [heq z hz]
  exact isW01pZero_bdryVal hp1 hp k T hv hFc hFK hFL hγc hγK hγL hL0 hB'

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Global flattened boundary coefficients

Boundary piece of the bounded-domain assembly, original coordinates, coefficient step. The
flattened coefficients `F_i(t, y) = Σ_m β_m(t, Ψ y) R(y) m i` (`flatCoeff`) and `γ(t, Ψ y)` are
controlled only where `Ψ y ∈ Ω̄`, i.e. over the closed half ball `{y ∈ B_r(y₀), y_0 ≥ 0}` of a
flattening chart. To use boundary values (`isW01pZero_bdryVal`), which need coefficients that are
bounded and Lipschitz on all of `ℝ × ℝ^d`, a coefficient `f` is replaced by

* `globCoeff f y₁ ρ (t, y) = χ(y) f(t, (max y_0 0, y′))`, `χ = ballCut y₁ ρ`,

the blend over `ℝ^d` of `f` composed with the `1`-Lipschitz projection `posProj` onto
`{y_0 ≥ 0}`. It is a boundary coefficient on `ℝ × ℝ^d` (`isBoundaryCoeff_globCoeff`), agrees
with `f` on `ℝ × (B̄_ρ(y₁) ∩ {y_0 ≥ 0})` (`globCoeff_eq`), and its boundary values are those of
`f` (`bdryVal_globCoeff`). The flattened coefficients satisfy the required bounds on the half
ball (`flatCoeff_bounds`, `flatVal_bounds`).

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening) and Section 6.7 (oblique derivative
  problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Set Metric ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped NNReal

variable {n : ℕ}

/-! ### The projection onto `{y_0 ≥ 0}` -/

/-- `y ↦ (max y_0 0, y_1, …, y_n)`. -/
noncomputable def posProj (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Function.update y ⟨0, n.succ_pos⟩ (max (y ⟨0, n.succ_pos⟩) 0)

theorem posProj_of_nonneg {y : Fin (n + 1) → ℝ} (hy : 0 ≤ y ⟨0, n.succ_pos⟩) :
    posProj y = y := by
  rw [posProj, max_eq_left hy, Function.update_eq_self]

theorem posProj_zero_nonneg (y : Fin (n + 1) → ℝ) : 0 ≤ posProj y ⟨0, n.succ_pos⟩ := by
  simp [posProj]

theorem norm_posProj_sub_le (a b : Fin (n + 1) → ℝ) : ‖posProj a - posProj b‖ ≤ ‖a - b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  by_cases hl : l = ⟨0, n.succ_pos⟩
  · subst hl
    simp only [posProj, Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    have := norm_le_pi_norm (a - b) ⟨0, n.succ_pos⟩
    simpa [Real.norm_eq_abs] using this
  · simp only [posProj, Pi.sub_apply, Function.update_of_ne hl]
    exact norm_le_pi_norm (a - b) l

theorem update_posProj (y : Fin (n + 1) → ℝ) :
    Function.update (posProj y) ⟨0, n.succ_pos⟩ 0 = Function.update y ⟨0, n.succ_pos⟩ 0 := by
  simp [posProj]

/-! ### The global coefficient -/

/-- `globCoeff f y₁ ρ (t, y) = χ(y) f(t, posProj y)` with `χ = ballCut y₁ ρ`. -/
noncomputable def globCoeff (f : ℝ × (Fin (n + 1) → ℝ) → ℝ) (y₁ : Fin (n + 1) → ℝ) (ρ : ℝ) :
    ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  blend (ballCut y₁ ρ) (fun q => f (q.1, posProj q.2)) 0

/-- **The global coefficient is a boundary coefficient on `ℝ × ℝ^d`.** For `f` bounded,
Lipschitz in `y` and Hölder in `t` on `ℝ × (B_{2ρ}(y₁) ∩ {y_0 ≥ 0})`, `y₁ ∈ {y_0 ≥ 0}`. -/
theorem isBoundaryCoeff_globCoeff {f : ℝ × (Fin (n + 1) → ℝ) → ℝ} {y₁ : Fin (n + 1) → ℝ}
    (hy₁ : 0 ≤ y₁ ⟨0, n.succ_pos⟩) {ρ θ K L H : ℝ} (hρ : 0 < ρ) (hK0 : 0 ≤ K) (hL0 : 0 ≤ L)
    (hH0 : 0 ≤ H)
    (hfK : ∀ t, ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ → |f (t, y)| ≤ K)
    (hfL : ∀ t, ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ → ∀ y' ∈ ball y₁ (2 * ρ),
      0 ≤ y' ⟨0, n.succ_pos⟩ → |f (t, y) - f (t, y')| ≤ L * ‖y - y'‖)
    (hfH : ∀ t t', ∀ y ∈ ball y₁ (2 * ρ), 0 ≤ y ⟨0, n.succ_pos⟩ →
      |f (t, y) - f (t', y)| ≤ H * |t - t'| ^ θ) :
    IsBoundaryCoeff θ K (L + K * ρ⁻¹) H (globCoeff f y₁ ρ) := by
  have hP : ∀ y ∈ ball y₁ (2 * ρ), posProj y ∈ ball y₁ (2 * ρ) := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have h := norm_posProj_sub_le y y₁
    rw [posProj_of_nonneg hy₁] at h
    exact h.trans_lt hy
  obtain ⟨h, -, -⟩ := isBoundaryCoeff_ballBlend (f := fun q : ℝ × (Fin (n + 1) → ℝ) =>
      f (q.1, posProj q.2)) (b := 0) (θ := θ) hρ hK0 hL0 hH0
    (fun t y hy => hfK t _ (hP y hy) (posProj_zero_nonneg y))
    (fun t y hy y' hy' => (hfL t _ (hP y hy) (posProj_zero_nonneg y) _ (hP y' hy')
      (posProj_zero_nonneg y')).trans (mul_le_mul_of_nonneg_left (norm_posProj_sub_le y y') hL0))
    (fun t t' y hy => hfH t t' _ (hP y hy) (posProj_zero_nonneg y))
  refine isBoundaryCoeff_of_le h (by simp) (le_of_eq ?_) le_rfl
  rw [abs_zero, add_zero, Real.coe_toNNReal _ (inv_pos.2 hρ).le]

/-- The global coefficient agrees with `f` on `ℝ × (B̄_ρ(y₁) ∩ {y_0 ≥ 0})`. -/
theorem globCoeff_eq {f : ℝ × (Fin (n + 1) → ℝ) → ℝ} {y₁ : Fin (n + 1) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {t : ℝ} {y : Fin (n + 1) → ℝ} (hy : y ∈ closedBall y₁ ρ)
    (hy0 : 0 ≤ y ⟨0, n.succ_pos⟩) : globCoeff f y₁ ρ (t, y) = f (t, y) := by
  rw [globCoeff, blend_eq_of_mem (ballCut_eq_one hρ hy)]
  simp [posProj_of_nonneg hy0]

/-- The boundary values of the global coefficient are those of `f` over `B̄_ρ(y₁)`. -/
theorem bdryVal_globCoeff {f : ℝ × (Fin (n + 1) → ℝ) → ℝ} {y₁ : Fin (n + 1) → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (hz : Function.update z.2 ⟨0, n.succ_pos⟩ 0 ∈ closedBall y₁ ρ) :
    bdryVal ⟨0, n.succ_pos⟩ (globCoeff f y₁ ρ) z = bdryVal ⟨0, n.succ_pos⟩ f z := by
  simp only [bdryVal]
  exact globCoeff_eq hρ hz (by simp)

/-! ### Bounds of the flattened coefficients over the half ball -/

section Bounds

variable {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
  {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {LΨ KΦ : ℝ≥0}
  {MΨ Lc θ K H : ℝ} {y₀ : Fin (n + 1) → ℝ} {r : ℝ}

/-- Over the closed half ball, `Ψ y ∈ Ω̄`. -/
theorem mem_closure_of_halfBall (hΩo : IsOpen Ω) (hΨc : Continuous Ψ)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    {y : Fin (n + 1) → ℝ} (hy : y ∈ ball y₀ r) (hy0 : 0 ≤ y ⟨0, n.succ_pos⟩) :
    WithLp.toLp 2 (Ψ y) ∈ closure Ω := by
  rcases hy0.lt_or_eq with h | h
  · exact subset_closure ((hflat y hy).2 h)
  · exact frontier_subset_closure (mem_frontier_of_flat n.succ_pos hΩo hΨc hflat hy h.symm)

/-- A coefficient Lipschitz on `Ω̄` (Euclidean distance) composed with an `MΨ`-Lipschitz chart. -/
theorem abs_sub_comp_le (hΨL : ∀ a b, ‖Ψ a - Ψ b‖ ≤ MΨ * ‖a - b‖)
    {g : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hL0 : 0 ≤ Lc)
    (hgL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |g (t, WithLp.ofLp x) - g (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (t : ℝ) {a b : Fin (n + 1) → ℝ} (ha : WithLp.toLp 2 (Ψ a) ∈ closure Ω)
    (hb : WithLp.toLp 2 (Ψ b) ∈ closure Ω) :
    |g (t, Ψ a) - g (t, Ψ b)| ≤ Lc * eucC (n + 1) * MΨ * ‖a - b‖ := by
  have h := hgL t _ ha _ hb
  refine h.trans ?_
  have h1 := dist_toLp_le (Ψ a) (Ψ b)
  rw [dist_eq_norm] at h1
  calc Lc * dist (WithLp.toLp 2 (Ψ a)) (WithLp.toLp 2 (Ψ b))
      ≤ Lc * (eucC (n + 1) * (MΨ * ‖a - b‖)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hΨL a b)
          (by positivity))) hL0
    _ = Lc * eucC (n + 1) * MΨ * ‖a - b‖ := by ring

/-- **Bounds of the flattened coefficients over the half ball.** With `R = invCoeff DΨ`
(`= DΦ ∘ Ψ` on the chart ball): on `ℝ × (B_r(y₀) ∩ {y_0 ≥ 0})`, `F_i` is bounded by
`(n+1) K LΨ`, `(n+1)(Lβ √(n+1) MΨ LΨ + K KΦ MΨ)`-Lipschitz in `y` and `(n+1) H LΨ`-`θ`-Hölder
in `t`. -/
theorem flatCoeff_bounds (hΩo : IsOpen Ω) (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : LipschitzWith KΦ DΦ)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K) (hL0 : 0 ≤ Lc)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (i : Fin (n + 1)) :
    (∀ t, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ →
      |flatCoeff β Ψ DΨ i (t, y)| ≤ (n + 1) * (K * LΨ)) ∧
    (∀ t, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ → ∀ y' ∈ ball y₀ r,
      0 ≤ y' ⟨0, n.succ_pos⟩ → |flatCoeff β Ψ DΨ i (t, y) - flatCoeff β Ψ DΨ i (t, y')| ≤
        (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ)) * ‖y - y'‖) ∧
    ∀ t s, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ →
      |flatCoeff β Ψ DΨ i (t, y) - flatCoeff β Ψ DΨ i (s, y)| ≤
        (n + 1) * (H * LΨ) * |t - s| ^ θ := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hΨL := norm_sub_le_of_fderiv_le hΨ hM
  have hA : ∀ y v, ‖v‖ ≤ LΨ * ‖DΨ y v‖ := fun y v =>
    norm_le_mul_norm_fderiv_of_antilipschitz (hΨ y) hanti v
  have hRK : ∀ y k, |invCoeff DΨ y k i| ≤ LΨ := fun y k => abs_invCoeff_le (hA y) k i
  have hR : ∀ y ∈ ball y₀ r, invCoeff DΨ y = Matrix.of fun m i => dPhi DΦ m i (Ψ y) :=
    fun y hy => invCoeff_eq_of_comp (comp_eq_id_of_eventually hΨ hΦ
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hΦΨ))
  have hcl := fun y (hy : y ∈ ball y₀ r) (hy0 : 0 ≤ y ⟨0, n.succ_pos⟩) =>
    mem_closure_of_halfBall hΩo hΨc hflat hy hy0
  have hβK' : ∀ k t y, y ∈ ball y₀ r → 0 ≤ y ⟨0, n.succ_pos⟩ → |β k (t, Ψ y)| ≤ K :=
    fun k t y hy hy0 => by simpa using hβK k t _ (hcl y hy hy0)
  have hRL : ∀ y ∈ ball y₀ r, ∀ y' ∈ ball y₀ r, ∀ k,
      |invCoeff DΨ y k i - invCoeff DΨ y' k i| ≤ KΦ * MΨ * ‖y - y'‖ := by
    intro y hy y' hy' k
    rw [hR y hy, hR y' hy']
    simp only [Matrix.of_apply, dPhi]
    have e : DΦ (Ψ y) (Pi.single k 1) i - DΦ (Ψ y') (Pi.single k 1) i =
        (DΦ (Ψ y) - DΦ (Ψ y')) (Pi.single k 1) i := by simp
    rw [e, ← Real.norm_eq_abs]
    refine (norm_le_pi_norm _ i).trans ?_
    refine ((DΦ _ - DΦ _).le_opNorm _).trans ?_
    have h1 : ‖DΦ (Ψ y) - DΦ (Ψ y')‖ ≤ KΦ * ‖Ψ y - Ψ y'‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hDΦ.dist_le_mul _ _
    calc ‖DΦ (Ψ y) - DΦ (Ψ y')‖ * ‖(Pi.single k 1 : Fin (n + 1) → ℝ)‖
        ≤ (KΦ * (MΨ * ‖y - y'‖)) * 1 :=
          mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left (hΨL y y') KΦ.2)) (norm_single_le k)
            (norm_nonneg _) (by positivity)
      _ = KΦ * MΨ * ‖y - y'‖ := by ring
  refine ⟨fun t y hy hy0 => ?_, fun t y hy hy0 y' hy' hy0' => ?_, fun t s y hy hy0 => ?_⟩
  · unfold flatCoeff
    have := sum_abs_le_card_mul (m := n + 1) (c := K * LΨ)
      (g := fun k => β k (t, Ψ y) * invCoeff DΨ y k i) fun k => by
        rw [abs_mul]
        exact mul_le_mul (hβK' k t y hy hy0) (hRK y k) (abs_nonneg _)
          ((abs_nonneg _).trans (hβK' k t y hy hy0))
    simpa [spaceMap] using this
  · unfold flatCoeff
    rw [← Finset.sum_sub_distrib]
    have hK : 0 ≤ K := (abs_nonneg _).trans (hβK' 0 t y hy hy0)
    have := sum_abs_le_card_mul (m := n + 1)
      (c := (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ)) * ‖y - y'‖)
      (g := fun k => β k (t, Ψ y) * invCoeff DΨ y k i -
        β k (t, Ψ y') * invCoeff DΨ y' k i) fun k => by
        have e : β k (t, Ψ y) * invCoeff DΨ y k i - β k (t, Ψ y') * invCoeff DΨ y' k i =
            (β k (t, Ψ y) - β k (t, Ψ y')) * invCoeff DΨ y k i +
              β k (t, Ψ y') * (invCoeff DΨ y k i - invCoeff DΨ y' k i) := by ring
        rw [e]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have h1 := abs_sub_comp_le hΨL hL0 (hβL k) t (hcl y hy hy0) (hcl y' hy' hy0')
        have h2 := hRL y hy y' hy' k
        calc |β k (t, Ψ y) - β k (t, Ψ y')| * |invCoeff DΨ y k i| +
              |β k (t, Ψ y')| * |invCoeff DΨ y k i - invCoeff DΨ y' k i|
            ≤ Lc * eucC (n + 1) * MΨ * ‖y - y'‖ * LΨ + K * (KΦ * MΨ * ‖y - y'‖) :=
              add_le_add (mul_le_mul h1 (hRK y k) (abs_nonneg _) ((abs_nonneg _).trans h1))
                (mul_le_mul (hβK' k t y' hy' hy0') h2 (abs_nonneg _) hK)
          _ = (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ)) * ‖y - y'‖ := by ring
    simpa [spaceMap, mul_assoc] using this
  · unfold flatCoeff
    rw [← Finset.sum_sub_distrib]
    have := sum_abs_le_card_mul (m := n + 1) (c := H * LΨ * |t - s| ^ θ)
      (g := fun k => β k (t, Ψ y) * invCoeff DΨ y k i -
        β k (s, Ψ y) * invCoeff DΨ y k i) fun k => by
        rw [← sub_mul, abs_mul]
        have h1 : |β k (t, Ψ y) - β k (s, Ψ y)| ≤ H * |t - s| ^ θ := by
          simpa using hβH k t s _ (hcl y hy hy0)
        calc |β k (t, Ψ y) - β k (s, Ψ y)| * |invCoeff DΨ y k i|
            ≤ H * |t - s| ^ θ * LΨ :=
              mul_le_mul h1 (hRK y k) (abs_nonneg _) ((abs_nonneg _).trans h1)
          _ = H * LΨ * |t - s| ^ θ := by ring
    simpa [spaceMap, mul_assoc] using this

/-- **Bounds of the flattened scalar coefficient `γ(t, Ψ y)` over the half ball.** -/
theorem flatVal_bounds (hΩo : IsOpen Ω) (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ)
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ} (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hL0 : 0 ≤ Lc) (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) :
    (∀ t, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ → |γ (spaceMap Ψ (t, y))| ≤ K) ∧
    (∀ t, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ → ∀ y' ∈ ball y₀ r,
      0 ≤ y' ⟨0, n.succ_pos⟩ → |γ (spaceMap Ψ (t, y)) - γ (spaceMap Ψ (t, y'))| ≤
        Lc * eucC (n + 1) * MΨ * ‖y - y'‖) ∧
    ∀ t s, ∀ y ∈ ball y₀ r, 0 ≤ y ⟨0, n.succ_pos⟩ →
      |γ (spaceMap Ψ (t, y)) - γ (spaceMap Ψ (s, y))| ≤ H * |t - s| ^ θ := by
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hΨL := norm_sub_le_of_fderiv_le hΨ hM
  have hcl := fun y (hy : y ∈ ball y₀ r) (hy0 : 0 ≤ y ⟨0, n.succ_pos⟩) =>
    mem_closure_of_halfBall hΩo hΨc hflat hy hy0
  exact ⟨fun t y hy hy0 => by simpa [spaceMap] using hγK t _ (hcl y hy hy0),
    fun t y hy hy0 y' hy' hy0' => by
      simpa [spaceMap] using abs_sub_comp_le hΨL hL0 hγL t (hcl y hy hy0) (hcl y' hy' hy0'),
    fun t s y hy hy0 => by simpa [spaceMap] using hγH t s _ (hcl y hy hy0)⟩

end Bounds

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The normalised flattened boundary condition

Boundary piece of the bounded-domain assembly, original coordinates, boundary-condition step.
Let `(Ψ, Φ)` be a flattening chart pair and `y₁′` a flat boundary point whose image lies in the
chart neighbourhood. For `v ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, y_0 > 0}`, supported over the
Euclidean ball `B̄_ρ((0, y₁′))`, the flattened boundary condition
`W̊(Σ_i F_i D_i v + γ(t, Ψ y) v − g)` (`F_i = flatCoeff β Ψ DΨ i`) implies the normalised
condition

`W̊((1 + V¹(t, y′)) D_0 v + Σ_j V′_j(t, y′) D_{j+1} v + m(t, y′) v − s g)`,  `y′ = (y_1, …, y_n)`,

with the global boundary coefficients `V¹`, `V′` of `exists_normalised_bdryCoeff`
(`1 + V¹ ≥ c > 0`), a global boundary coefficient `m` equal to `s γ(t, Ψ(0, y′))` near `y₁′`,
and the sign `s ∈ {1, −1}` (`exists_normalised_flat_bdry`). The proof replaces `F_i` and `γ ∘ Ψ`
by global coefficients (`globCoeff`), passes to boundary values (`isW01pZero_bdryVal_of_eqOn`),
and multiplies by `s`.

### References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

variable {n : ℕ}

/-- The sup distance is at most the Euclidean distance. -/
theorem dist_le_dist_toLp {d : ℕ} (x y : Fin d → ℝ) :
    dist x y ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) := by
  have h := (PiLp.lipschitzWith_ofLp 2 fun _ : Fin d => ℝ).dist_le_mul (WithLp.toLp 2 x)
    (WithLp.toLp 2 y)
  simpa using h

/-- Dropping the normal coordinate does not increase the Euclidean distance to a flat point. -/
theorem dist_tail_le (y : Fin (n + 1) → ℝ) (y₁ : EuclideanSpace ℝ (Fin n)) :
    dist (WithLp.toLp 2 (Fin.tail y)) y₁ ≤ dist (WithLp.toLp 2 y) (WithLp.toLp 2 (slice y₁)) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_succ]
  simp only [slice, Fin.tail, Fin.cons_succ]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- `update y 0 0` stays in a sup ball around a flat point. -/
theorem update_mem_closedBall_slice {y : Fin (n + 1) → ℝ} {y₁ : EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ} (hy : y ∈ closedBall (slice y₁) ρ) :
    Function.update y ⟨0, n.succ_pos⟩ 0 ∈ closedBall (slice y₁) ρ := by
  rw [mem_closedBall, dist_eq_norm] at hy ⊢
  have e : Function.update (slice y₁) ⟨0, n.succ_pos⟩ 0 = slice y₁ := by
    rw [← slice_zero y₁]; exact Function.update_eq_self _ _
  have h := norm_update_sub_update_le ⟨0, n.succ_pos⟩ y (slice y₁)
  rw [e] at h
  exact h.trans hy

/-- **The normalised flattened boundary condition.** Chart-pair data and coefficient bounds in
the form of the target theorem, obliqueness with constant `δ > 0`, and a flat point `y₁′` over the
chart neighbourhood. There are a radius `ρ ≤ ρ₀`, a sign `s` and global boundary coefficients
`V¹, V′_j` (those of `exists_normalised_bdryCoeff` with radius `ρ₀`) and `m`, all in
`M_θ`, with `1 + V¹ ≥ c > 0`, such that for every finite `T` and every
`v ∈ W^{1,2}_p(Q_T)` vanishing with `Dv` on `Q_T` outside the Euclidean ball
`B̄_ρ((0, y₁′))`: the flattened boundary condition implies the normalised one. -/
theorem exists_normalised_flat_bdry {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWo : IsOpen W) (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {γ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {θ K Lc H δ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    (hγK : ∀ t, ∀ x ∈ closure Ω, |γ (t, WithLp.ofLp x)| ≤ K)
    (hγL : ∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hγH : ∀ t s, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ) (hδ : 0 < δ)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|)
    {y₁ : EuclideanSpace ℝ (Fin n)} (hy₁ : WithLp.toLp 2 (Ψ (slice y₁)) ∈ W) :
    ∃ ρ₀ ρ s c K' L' H' Km Lm : ℝ, 0 < ρ₀ ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ (s = 1 ∨ s = -1) ∧ 0 < c ∧
      0 ≤ L' ∧ 0 ≤ H' ∧ 0 ≤ Lm ∧
      IsBoundaryCoeff θ K' L' H' (bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ₀) ∧
      (∀ j, IsBoundaryCoeff θ K' L' H' (bdryV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ₀ j)) ∧
      (∀ q, c ≤ 1 + bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ₀ q) ∧
      IsBoundaryCoeff θ Km Lm H (blend (ballCut y₁ ρ₀) (fun q => s * sliceVal γ Ψ q) 0) ∧
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ (T : ℝ) {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {g : ℝ × (Fin (n + 1) → ℝ) → ℂ},
        IsW12pSobolev p (neumannCyl 0 (T : WithBot ℝ)) v vt vx vxx →
        (∀ z ∈ neumannCyl (0 : Fin (n + 1)) (T : WithBot ℝ),
          ρ < dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 (slice y₁)) →
            v z = 0 ∧ ∀ i, vx i z = 0) →
        IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) (fun z =>
          ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z - g z) →
        IsW01pZero p (neumannCyl 0 (T : WithBot ℝ)) (fun z =>
          ((1 + bdryV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ₀
              (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℝ) : ℂ) * vx 0 z +
            ∑ j : Fin n, (bdryV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₁ ρ₀ j
              (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * vx j.succ z +
            (blend (ballCut y₁ ρ₀) (fun q => s * sliceVal γ Ψ q) 0
              (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) * v z - (s : ℂ) * g z) := by
  obtain ⟨ρ₀, s, c, K', L', H', hρ₀, hs, hc, hL', hH', hW4, hV1, hV', hc1, hE0, hEj⟩ :=
    exists_normalised_bdryCoeff hΩo hΨ hDΨ hM hanti hΦ hDΦ hflat hΦΨ hWo hWsub hΨΦ hθ hK hL0
      hH hβK hβL hβH hδ hobl hy₁
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  -- the chart ball around the flat point
  have hy₁r : slice y₁ ∈ ball y₀ (r / 4) := hWsub _ hy₁
  have hr4 : 0 < r / 4 := lt_of_le_of_lt dist_nonneg (mem_ball.1 hy₁r)
  set ρ := min ρ₀ (r / 4) with hρ_def
  have hρ : 0 < ρ := lt_min hρ₀ hr4
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hball : ball (slice y₁) (2 * ρ) ⊆ ball y₀ r := fun y hy => by
    rw [mem_ball] at hy hy₁r ⊢
    have h1 : ρ ≤ r / 4 := min_le_right _ _
    linarith [dist_triangle y (slice y₁) y₀]
  -- `m` is a boundary coefficient
  have hSr : ∀ y ∈ ball y₁ (2 * ρ₀), slice y ∈ ball y₀ r := fun y hy => by
    have h4 : y ∈ ball y₁ (4 * ρ₀) := ball_subset_ball (by linarith) hy
    have h1 := hWsub _ (hW4 y h4)
    exact ball_subset_ball (by linarith) h1
  obtain ⟨hmK, hmL, hmH⟩ := sliceVal_bounds (S := ball y₁ (2 * ρ₀)) hM0
    (norm_sub_le_of_fderiv_le hΨ hM)
    (fun y hy => mem_closure_of_slice hΩo hΨc hflat (hSr y hy)) hγK hL0 hγL hγH
  obtain ⟨hmB, hmE, -⟩ := isBoundaryCoeff_ballBlend (f := fun q => s * sliceVal γ Ψ q)
    (b := 0) (θ := θ) (K := K) (L := Lc * eucC (n + 1) * MΨ) hρ₀ hK (by positivity) hH
    (fun t y hy => by rw [abs_mul, hs1, one_mul]; exact hmK t y hy)
    (fun t y hy y' hy' => by
      rw [← mul_sub, abs_mul, hs1, one_mul]; exact hmL t y hy y' hy')
    (fun t t' y hy => by rw [← mul_sub, abs_mul, hs1, one_mul]; exact hmH t t' y hy)
  -- global coefficients over `ℝ^{n+1}`
  have hFB := fun i => flatCoeff_bounds hΩo hΨ hM hanti hΦ hDΦ hflat hΦΨ hβK hL0 hβL hβH i
  have hGB := flatVal_bounds hΩo hΨ hM hflat hγK hL0 hγL hγH
  set KF : ℝ := (n + 1) * (K * LΨ)
  set LF : ℝ := (n + 1) * (Lc * eucC (n + 1) * MΨ * LΨ + K * (KΦ * MΨ))
  set LG : ℝ := Lc * eucC (n + 1) * MΨ
  have hKF : 0 ≤ KF := by positivity
  have hLF : 0 ≤ LF := by positivity
  have hLG : 0 ≤ LG := by positivity
  have hs0 : 0 ≤ slice y₁ ⟨0, n.succ_pos⟩ := by rw [slice_zero]
  have hFc : ∀ i, IsBoundaryCoeff θ KF (LF + KF * ρ⁻¹) ((n + 1) * (H * LΨ))
      (globCoeff (flatCoeff β Ψ DΨ i) (slice y₁) ρ) := fun i =>
    isBoundaryCoeff_globCoeff hs0 hρ hKF hLF (by positivity)
      (fun t y hy hy0 => (hFB i).1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => (hFB i).2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => (hFB i).2.2 t t' y (hball hy) hy0)
  have hGc : IsBoundaryCoeff θ K (LG + K * ρ⁻¹) H
      (globCoeff (fun z => γ (spaceMap Ψ z)) (slice y₁) ρ) :=
    isBoundaryCoeff_globCoeff hs0 hρ hK hLG hH
      (fun t y hy hy0 => hGB.1 t y (hball hy) hy0)
      (fun t y hy hy0 y' hy' hy0' => hGB.2.1 t y (hball hy) hy0 y' (hball hy') hy0')
      (fun t t' y hy hy0 => hGB.2.2 t t' y (hball hy) hy0)
  set KK : ℝ := KF + K
  set LL : ℝ := (LF + KF * ρ⁻¹) + (LG + K * ρ⁻¹)
  have hLL : 0 ≤ LL := by positivity
  refine ⟨ρ₀, ρ, s, c, K', L', H', K + |(0 : ℝ)|, LG + (K + |(0 : ℝ)|) * (ρ₀⁻¹).toNNReal, hρ₀,
    hρ, hρρ₀, hs, hc, hL', hH', by positivity, hV1, hV', hc1, hmB,
    fun {p} hp1 hp T v vt vx vxx g hv hsupp hB => ?_⟩
  -- replace by global coefficients and pass to boundary values
  have hW := isW01pZero_bdryVal_of_eqOn hp1 hp 0 T hv
    (F := fun i => flatCoeff β Ψ DΨ i) (F' := fun i => globCoeff (flatCoeff β Ψ DΨ i) (slice y₁) ρ)
    (γ := fun z => γ (spaceMap Ψ z)) (γ' := globCoeff (fun z => γ (spaceMap Ψ z)) (slice y₁) ρ)
    (K := KK) (L := LL) (fun i => (hFc i).continuous hθ)
    (fun i z => ((hFc i).abs_le z).trans (le_add_of_nonneg_right hK))
    (fun i t x y => ((hFc i).lip t x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)))
    (hGc.continuous hθ) (fun z => (hGc.abs_le z).trans (le_add_of_nonneg_left hKF))
    (fun t x y => (hGc.lip t x y).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (norm_nonneg _)))
    hLL hB (fun z hz => ?_)
  swap
  · by_cases hzs : ρ < dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 (slice y₁))
    · obtain ⟨h0, h1⟩ := hsupp z hz hzs
      simp [h0, h1]
    · have hzb : z.2 ∈ closedBall (slice y₁) ρ :=
        mem_closedBall.2 ((dist_le_dist_toLp _ _).trans (not_lt.1 hzs))
      have hz0 : 0 ≤ z.2 ⟨0, n.succ_pos⟩ := hz.2.le
      obtain ⟨t, y⟩ := z
      simp only at hzb hz0
      rw [globCoeff_eq hρ hzb hz0]
      simp only [globCoeff_eq hρ hzb hz0]
  -- multiply by `s` and identify the coefficients on the support
  refine (hW.smul (s : ℂ)).congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  by_cases hzs : ρ < dist (WithLp.toLp 2 z.2) (WithLp.toLp 2 (slice y₁))
  · obtain ⟨h0, h1⟩ := hsupp z hz hzs
    simp [h0, h1]
  have hzb : z.2 ∈ closedBall (slice y₁) ρ :=
    mem_closedBall.2 ((dist_le_dist_toLp _ _).trans (not_lt.1 hzs))
  have hzu := update_mem_closedBall_slice hzb
  have hzt : WithLp.toLp 2 (Fin.tail z.2) ∈ closedBall y₁ ρ₀ :=
    mem_closedBall.2 (((dist_tail_le z.2 y₁).trans (not_lt.1 hzs)).trans hρρ₀)
  have eF : ∀ i, bdryVal 0 (globCoeff (flatCoeff β Ψ DΨ i) (slice y₁) ρ) z =
      sliceCoeff β Ψ (invCoeff DΨ) i (z.1, WithLp.toLp 2 (Fin.tail z.2)) := fun i =>
    (bdryVal_globCoeff hρ hzu).trans (bdryVal_flatCoeff β Ψ DΨ i z)
  have eG : bdryVal 0 (globCoeff (fun z => γ (spaceMap Ψ z)) (slice y₁) ρ) z =
      sliceVal γ Ψ (z.1, WithLp.toLp 2 (Fin.tail z.2)) :=
    (bdryVal_globCoeff hρ hzu).trans (bdryVal_flatVal γ Ψ z)
  have e0 := hE0 z.1 _ hzt
  have ej := fun j => hEj j z.1 _ hzt
  have em := hmE z.1 _ hzt
  rw [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ]
  simp only [eF, eG]
  rw [e0, em]
  simp only [ej, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
