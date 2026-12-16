/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ChartNormalisation
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.LemmaC
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.ShallowBoxEstimate
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.FlatPieces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.MarginPieces

/-!
# The commutator coefficient and its boundary trace

The commutator coefficient of a localised boundary condition, its trace in flat coordinates,
the localised boundary condition in straightened coordinates, and the flat Robin piece with
the commutator datum removed by Lemma C.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The commutator coefficient of a localised boundary condition
* The commutator coefficient in flat coordinates and its boundary trace
* The localised boundary condition in straightened coordinates
* The flat Robin piece with the commutator datum removed by Lemma C

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## The commutator coefficient of a localised boundary condition

Localising the boundary condition `β·Du + γu = g` with a cut-off `φ` produces the datum
`(β·Dφ) u` (`isW01pZero_cut_bdry`). Lemma C removes it if its coefficient
`c = s Σ_i β_i D_iφ` lies in a Hölder class `M_θ` with `θ > 1/2`. This section proves the bounds
of `c` on `ℝ × Ω̄` in the form of the coefficient hypotheses of the target theorem
(`commCoeff_bounds`):

* `|c| ≤ d K Λ`;
* `|c(t, x) − c(t, y)| ≤ d (L Λ + K d Λ) |x − y|`;
* `|c(t, x) − c(s, x)| ≤ d (H Λ + 2 K Λ) |t − s|^θ`,

for `β` with the bounds `K, L, H` of the target theorem and a cut-off with `|D_iφ|, |D_jD_iφ| ≤ Λ`
and `|∂_t D_iφ| ≤ Λ`.

The last bound is the reason for the hypothesis on the mixed derivative `∂_t D_iφ`: the
bounds of `IsCutOn` (`|φ|, |∂_tφ|, |D_iφ|, |D_jD_iφ|`) only give
`|D_iφ(t) − D_iφ(s)| ≲ Λ|t − s|^{1/2}` (interpolation between `∂_tφ` and `D²φ`), which is
sharp for cut-offs of the form `δ² sin(x/δ) g(t/δ²)`, while Lemma C needs a time-Hölder
exponent `θ > 1/2`. The resulting bounds have exactly the shape of the hypotheses on `γ`
consumed by `flatVal_bounds` (transport to the flat chart).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- Mean value inequality in time. -/
theorem abs_sub_le_of_dT {f : ℝ × (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) {B : ℝ}
    (hB : ∀ z, |dT f z| ≤ B) (t s : ℝ) (x : Fin d → ℝ) :
    |f (t, x) - f (s, x)| ≤ B * |t - s| := by
  set g : ℝ → ℝ := fun τ => f (τ, x)
  have hg : ∀ τ, HasDerivAt g (dT f (τ, x)) τ := fun τ =>
    (hf (τ, x)).hasFDerivAt.comp_hasDerivAt_of_eq τ (hasDerivAt_timeLine ((τ, x) :
      ℝ × (Fin d → ℝ))) rfl
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (C := B) (fun τ _ => (hg τ).hasDerivWithinAt)
    (fun τ _ => by rw [Real.norm_eq_abs]; exact hB _) (mem_univ s) (mem_univ t)
  simpa [g, Real.norm_eq_abs] using h

/-- A difference bounded by `B|t − s|` and by `2B` is bounded by `2B|t − s|^θ`, `0 < θ ≤ 1`. -/
theorem abs_le_two_mul_rpow {e B t s θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B)
    (h1 : |e| ≤ B * |t - s|) (h2 : |e| ≤ 2 * B) : |e| ≤ 2 * B * |t - s| ^ θ := by
  rcases le_total |t - s| 1 with h | h
  · have hr : |t - s| ≤ |t - s| ^ θ := by
      rcases (abs_nonneg (t - s)).eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow hθ0.ne']
      have := Real.rpow_le_rpow_of_exponent_ge h0 h hθ1
      rwa [Real.rpow_one] at this
    nlinarith [mul_le_mul_of_nonneg_left hr hB, Real.rpow_nonneg (abs_nonneg (t - s)) θ]
  · have hr : 1 ≤ |t - s| ^ θ := Real.one_le_rpow h hθ0.le
    nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 2 * B)]

/-- The commutator coefficient `s Σ_i β_i D_iφ` of the localised boundary condition. -/
noncomputable def commCoeff (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (φ : ℝ × (Fin d → ℝ) → ℝ)
    (s : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  s * ∑ i, β i z * dX φ i z

/-- **Bounds of the commutator coefficient** in the form of the target theorem (on `ℝ × Ω̄`,
Euclidean distance in space). See the section docstring. -/
theorem commCoeff_bounds {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {θ K Lc H : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOn S₀ c₀ Λ φ) (hΛ : 0 ≤ Λ) (hφtx : ∀ i z, |dT (dX φ i) z| ≤ Λ)
    {s : ℝ} (hs : |s| ≤ 1) :
    (∀ t, ∀ x ∈ closure Ω, |commCoeff β φ s (t, WithLp.ofLp x)| ≤ d * (K * Λ)) ∧
    (∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |commCoeff β φ s (t, WithLp.ofLp x) - commCoeff β φ s (t, WithLp.ofLp y)| ≤
        d * (Lc * Λ + K * (d * Λ)) * dist x y) ∧
    ∀ t t', ∀ x ∈ closure Ω,
      |commCoeff β φ s (t, WithLp.ofLp x) - commCoeff β φ s (t', WithLp.ofLp x)| ≤
        d * (H * Λ + K * (2 * Λ)) * |t - t'| ^ θ := by
  have hD : ∀ i z, |dX φ i z| ≤ Λ := fun i z => by
    have h := (hφ.2 z).2.2.1 i
    have hi : S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ 1 := by
      by_cases hz : z ∈ S₀ <;> simp [hz]
    nlinarith [mul_le_mul_of_nonneg_left hi hΛ]
  have hDD : ∀ i j z, |dX (dX φ i) j z| ≤ Λ := fun i j z => by
    have h := (hφ.2 z).2.2.2 i j
    have hi : S₀.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ 1 := by
      by_cases hz : z ∈ S₀ <;> simp [hz]
    have e : dX (dX φ i) j z = dXX φ i j z := rfl
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hi hΛ]
  have hdiff : ∀ i, Differentiable ℝ (dX φ i) := fun i =>
    (hφ.1.differentiable_dX i).differentiable one_ne_zero
  -- the sum without the sign
  have hsum : ∀ (z w : ℝ × (Fin d → ℝ)) {C : ℝ},
      (∀ i, |β i z * dX φ i z - β i w * dX φ i w| ≤ C) →
      |commCoeff β φ s z - commCoeff β φ s w| ≤ d * C := by
    intro z w C hC
    simp only [commCoeff]
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
    have h := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i (_ :
      i ∈ Finset.univ) => hC i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have h0 : 0 ≤ |∑ i, (β i z * dX φ i z - β i w * dX φ i w)| := abs_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hs h0, abs_nonneg s]
  refine ⟨fun t x hx => ?_, fun t x hx y hy => ?_, fun t t' x hx => ?_⟩
  · rw [commCoeff, abs_mul]
    have h : |∑ i, β i (t, WithLp.ofLp x) * dX φ i (t, WithLp.ofLp x)| ≤ d * (K * Λ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [abs_mul]
      exact mul_le_mul (hβK i t x hx) (hD i _) (abs_nonneg _) hK
    have h0 := abs_nonneg (∑ i, β i (t, WithLp.ofLp x) * dX φ i (t, WithLp.ofLp x))
    nlinarith [mul_le_mul_of_nonneg_right hs h0, abs_nonneg s]
  · have hxy : ‖WithLp.ofLp x - WithLp.ofLp y‖ ≤ dist x y := by
      have := (PiLp.lipschitzWith_ofLp 2 fun _ : Fin d => ℝ).dist_le_mul x y
      simpa [dist_eq_norm] using this
    refine (hsum (t, WithLp.ofLp x) (t, WithLp.ofLp y)
      (C := (Lc * Λ + K * (d * Λ)) * dist x y) fun i => ?_).trans_eq (by ring)
    have e : β i (t, WithLp.ofLp x) * dX φ i (t, WithLp.ofLp x) -
        β i (t, WithLp.ofLp y) * dX φ i (t, WithLp.ofLp y) =
        (β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)) * dX φ i (t, WithLp.ofLp x) +
          β i (t, WithLp.ofLp y) * (dX φ i (t, WithLp.ofLp x) - dX φ i (t, WithLp.ofLp y)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hβL i t x hx y hy) (hD i (t, WithLp.ofLp x)) (abs_nonneg _)
      (by positivity)
    have h2 := abs_sub_le_of_dX (hdiff i) hΛ (hDD i) t (WithLp.ofLp x) (WithLp.ofLp y)
    have h3 := mul_le_mul (hβK i t y hy) (h2.trans (mul_le_mul_of_nonneg_left hxy
      (by positivity))) (abs_nonneg _) hK
    have hdist := dist_nonneg (x := x) (y := y)
    nlinarith
  · refine (hsum (t, WithLp.ofLp x) (t', WithLp.ofLp x)
      (C := (H * Λ + K * (2 * Λ)) * |t - t'| ^ θ) fun i => ?_).trans_eq (by ring)
    have e : β i (t, WithLp.ofLp x) * dX φ i (t, WithLp.ofLp x) -
        β i (t', WithLp.ofLp x) * dX φ i (t', WithLp.ofLp x) =
        (β i (t, WithLp.ofLp x) - β i (t', WithLp.ofLp x)) * dX φ i (t, WithLp.ofLp x) +
          β i (t', WithLp.ofLp x) * (dX φ i (t, WithLp.ofLp x) - dX φ i (t', WithLp.ofLp x)) := by
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hβH i t t' x hx) (hD i (t, WithLp.ofLp x)) (abs_nonneg _)
      (by positivity)
    have h2 : |dX φ i (t, WithLp.ofLp x) - dX φ i (t', WithLp.ofLp x)| ≤
        2 * Λ * |t - t'| ^ θ :=
      abs_le_two_mul_rpow hθ0 hθ1 hΛ (abs_sub_le_of_dT (hdiff i) (hφtx i) t t' _)
        ((abs_sub _ _).trans (by linarith [hD i (t, WithLp.ofLp x), hD i (t', WithLp.ofLp x)]))
    have h3 := mul_le_mul (hβK i t' x hx) h2 (abs_nonneg _) hK
    have hr := Real.rpow_nonneg (abs_nonneg (t - t')) θ
    nlinarith

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The commutator coefficient in flat coordinates and its boundary trace

Boundary piece of the bounded-domain assembly. Localising the boundary condition with a cut-off
`φ` produces the datum `c·(χu)` with `c = s Σ_i β_i D_iφ` (`commCoeff`). After flattening by `Ψ`
and straightening by a family `Φ̃`, the datum is `c(Ψ(Φ̃ z))·w̃(z)`. Lemma C
(`exists_lemmaC_corr`) needs

* a global coefficient `c₂` on `ℝ × ℝ^{n+1}` (continuous, bounded, Lipschitz in space) equal to
  `c ∘ Ψ ∘ Φ̃` on the support of `w̃`: `c₂ = G ∘ Φ̃` with
  `G = commGlob β φ s Ψ y₀ ρ = globCoeff (c ∘ Ψ) y₀ ρ` (`commGlob_comp_eq`, `comp_timeMap_bounds`);
* a boundary coefficient `M ∈ M_θ`, `θ > 1/2`, on `ℝ × ℝ^n` whose constants depend only on the
  chart, the bounds of `β` and the cut-off constant `Λ`: `M = commTrace G`, the trace of `G` on
  `{y_0 = 0}` (`isBoundaryCoeff_commGlob`, `isBoundaryCoeff_commTrace`). The time-Hölder bound
  uses the mixed derivative bound `|∂_t D_iφ| ≤ Λ` of `IsCutOnT` (`IsCutOnT.abs_dT_dX_le`);
* the agreement `hagree` of the boundary values of `ηC·M̂` and `c₂` on the support, which holds
  because the trace of `G` IS `M̂` (`bdryVal_eq_commTrace`), as soon as `Φ̃` fixes the boundary
  points below the support and `ηC = 1` there (`hagree_of_fix`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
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

/-- Bridge: the mixed derivative bound of an `IsCutOnT` cut-off without the indicator. -/
theorem IsCutOnT.abs_dT_dX_le {d : ℕ} {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOnT S c₀ Λ φ) (hΛ : 0 ≤ Λ) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |dT (dX φ i) z| ≤ Λ := by
  have hi : S.indicator (1 : ℝ × (Fin d → ℝ) → ℝ) z ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [hz]
  exact (h.2 i z).trans (by nlinarith [mul_le_mul_of_nonneg_left hi hΛ])

/-- `commCoeff_bounds` for an `IsCutOnT` cut-off (the mixed bound is part of the class). -/
theorem commCoeff_bounds_of_cutOnT {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {θ K Lc H : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    {S₀ : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ} {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : IsCutOnT S₀ c₀ Λ φ) (hΛ : 0 ≤ Λ) {s : ℝ} (hs : |s| ≤ 1) :
    (∀ t, ∀ x ∈ closure Ω, |commCoeff β φ s (t, WithLp.ofLp x)| ≤ d * (K * Λ)) ∧
    (∀ t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |commCoeff β φ s (t, WithLp.ofLp x) - commCoeff β φ s (t, WithLp.ofLp y)| ≤
        d * (Lc * Λ + K * (d * Λ)) * dist x y) ∧
    ∀ t t', ∀ x ∈ closure Ω,
      |commCoeff β φ s (t, WithLp.ofLp x) - commCoeff β φ s (t', WithLp.ofLp x)| ≤
        d * (H * Λ + K * (2 * Λ)) * |t - t'| ^ θ :=
  commCoeff_bounds hθ0 hθ1 hK hL0 hH hβK hβL hβH hφ.1 hΛ (hφ.abs_dT_dX_le hΛ) hs

/-! ### The global commutator coefficient in flat coordinates -/

/-- `G = globCoeff (c ∘ Ψ) y₀ ρ`, `c = commCoeff β φ s`: the commutator coefficient in flat
coordinates, extended from the half chart ball to `ℝ × ℝ^{n+1}`. -/
noncomputable def commGlob (β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ)
    (φ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (s : ℝ) (Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
    (y₀ : Fin (n + 1) → ℝ) (ρ : ℝ) : ℝ × (Fin (n + 1) → ℝ) → ℝ :=
  globCoeff (fun z => commCoeff β φ s (spaceMap Ψ z)) y₀ ρ

/-- **The global commutator coefficient is a boundary coefficient** with constants depending only
on the chart (`MΨ`, `ρ`), the bounds `K, Lc, H` of `β` and the cut-off constant `Λ`. -/
theorem isBoundaryCoeff_commGlob {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hΩo : IsOpen Ω)
    {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)} {MΨ : ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) {y₀ : Fin (n + 1) → ℝ}
    {r ρ : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hρ : 0 < ρ) (hρr : 2 * ρ ≤ r) (hy₀ : |y₀ ⟨0, n.succ_pos⟩| < 2 * ρ)
    {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ} {θ K Lc H : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hK : 0 ≤ K) (hL0 : 0 ≤ Lc) (hH : 0 ≤ H)
    (hβK : ∀ k t, ∀ x ∈ closure Ω, |β k (t, WithLp.ofLp x)| ≤ K)
    (hβL : ∀ k t, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (t, WithLp.ofLp y)| ≤ Lc * dist x y)
    (hβH : ∀ k t s, ∀ x ∈ closure Ω,
      |β k (t, WithLp.ofLp x) - β k (s, WithLp.ofLp x)| ≤ H * |t - s| ^ θ)
    {S₀ : Set (ℝ × (Fin (n + 1) → ℝ))} {c₀ Λ : ℝ} {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    (hφ : IsCutOnT S₀ c₀ Λ φ) (hΛ : 0 ≤ Λ) {s : ℝ} (hs : |s| ≤ 1) :
    IsBoundaryCoeff θ (((n + 1 : ℕ) : ℝ) * (K * Λ))
      (((n + 1 : ℕ) : ℝ) * (Lc * Λ + K * (((n + 1 : ℕ) : ℝ) * Λ)) * eucC (n + 1) * MΨ +
        ((n + 1 : ℕ) : ℝ) * (K * Λ) * ρ⁻¹)
      (((n + 1 : ℕ) : ℝ) * (H * Λ + K * (2 * Λ))) (commGlob β φ s Ψ y₀ ρ) := by
  obtain ⟨hcK, hcL, hcH⟩ := commCoeff_bounds_of_cutOnT hθ0 hθ1 hK hL0 hH hβK hβL hβH hφ hΛ hs
  have hLC : 0 ≤ ((n + 1 : ℕ) : ℝ) * (Lc * Λ + K * (((n + 1 : ℕ) : ℝ) * Λ)) := by positivity
  obtain ⟨hgK, hgL, hgH⟩ := flatVal_bounds (γ := commCoeff β φ s) hΩo hΨ hM hflat hcK hLC hcL hcH
  have hball : ball y₀ (2 * ρ) ⊆ ball y₀ r := ball_subset_ball hρr
  have hM0 : 0 ≤ MΨ := (norm_nonneg _).trans (hM 0)
  exact isBoundaryCoeff_globCoeff_of_abs hρ hy₀ (by positivity) (by positivity) (by positivity)
    (fun t y hy hy0 => hgK t y (hball hy) hy0)
    (fun t y hy hy0 y' hy' hy0' => hgL t y (hball hy) hy0 y' (hball hy') hy0')
    (fun t t' y hy hy0 => hgH t t' y (hball hy) hy0)

/-- `G ∘ Φ̃` equals `c ∘ Ψ ∘ Φ̃` where `Φ̃` lands in `B̄_ρ(y₀) ∩ {y_0 ≥ 0}`. -/
theorem commGlob_comp_eq {β : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {φ : ℝ × (Fin (n + 1) → ℝ) → ℝ} {s : ℝ} {Ψ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {y₀ : Fin (n + 1) → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {Φ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {z : ℝ × (Fin (n + 1) → ℝ)} (hz : Φ z.1 z.2 ∈ closedBall y₀ ρ)
    (hz0 : 0 ≤ Φ z.1 z.2 ⟨0, n.succ_pos⟩) :
    commGlob β φ s Ψ y₀ ρ (timeMap Φ z) = commCoeff β φ s (spaceMap Ψ (timeMap Φ z)) :=
  globCoeff_eq hρ hz hz0

/-! ### The trace on the flat boundary -/

/-- The trace `M(t, x′) = G(t, (0, x′))` on `ℝ × ℝ^n` (sup norm). -/
def commTrace (G : ℝ × (Fin (n + 1) → ℝ) → ℝ) (q : ℝ × (Fin n → ℝ)) : ℝ :=
  G (q.1, Fin.cons 0 q.2)

theorem norm_cons_zero_sub (x y : Fin n → ℝ) :
    ‖(Fin.cons 0 x : Fin (n + 1) → ℝ) - Fin.cons 0 y‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using norm_le_pi_norm (x - y) j

/-- The trace of a boundary coefficient is a boundary coefficient (same constants). -/
theorem isBoundaryCoeff_commTrace {G : ℝ × (Fin (n + 1) → ℝ) → ℝ} {θ K L H : ℝ}
    (hG : IsBoundaryCoeff θ K L H G) (hL : 0 ≤ L) : IsBoundaryCoeff θ K L H (commTrace G) where
  abs_le _ := hG.abs_le _
  lip t x y := (hG.lip t _ _).trans (mul_le_mul_of_nonneg_left (norm_cons_zero_sub x y) hL)
  hol t t' _ := hG.hol t t' _

/-- The boundary values of `G` are its trace: `bdryVal 0 G z = M(z.1, z′)` with
`z′ = (z.2 (succAbove 0 j))_j`, exactly the form `M̂` used by Lemma C. -/
theorem bdryVal_eq_commTrace (G : ℝ × (Fin (n + 1) → ℝ) → ℝ) (z : ℝ × (Fin (n + 1) → ℝ)) :
    bdryVal ⟨0, n.succ_pos⟩ G z = commTrace G (z.1, fun j => z.2 (Fin.succAbove 0 j)) := by
  simp only [bdryVal, commTrace]
  congr 2
  rw [update_zero_eq_slice]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [slice]
  · simp [slice, Fin.tail]

/-- **Bounds of `c₂ = G ∘ Φ̃`** (the inputs of `exists_lemmaC_corr`). -/
theorem comp_timeMap_bounds {G : ℝ × (Fin (n + 1) → ℝ) → ℝ} {θ K L H : ℝ}
    (hG : IsBoundaryCoeff θ K L H G) (hθ : 0 < θ) {Φ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΦ : ℝ → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ}
    (hΦ : IsC11Family Φ DΦ Φt KΦ LΦ MΦ HΦ) (hL : 0 ≤ L) :
    Continuous (fun z => G (timeMap Φ z)) ∧ (∀ z, |G (timeMap Φ z)| ≤ K) ∧
      ∀ t (x y : Fin (n + 1) → ℝ),
        |G (timeMap Φ (t, x)) - G (timeMap Φ (t, y))| ≤ L * MΦ * ‖x - y‖ := by
  refine ⟨(hG.continuous hθ).comp hΦ.continuous_timeMap, fun z => hG.abs_le _,
    fun t x y => ?_⟩
  refine (hG.lip t _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hΦ.norm_sub_le t x y) hL

/-- **The agreement `hagree` of Lemma C.** If, at every point of `Q_T` where the multiplicand
`P` does not vanish, `Φ̃` fixes the boundary point below it and `ηC = 1` there, then the boundary
values of `ηC·M̂` (`M = commTrace G`) and of `c₂ = G ∘ Φ̃` agree on the support of `P`. -/
theorem hagree_of_fix {G : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {Φ : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ}
    {T : WithBot ℝ} {P : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hfix : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, P z ≠ 0 →
      Φ z.1 (Function.update z.2 0 0) = Function.update z.2 0 0 ∧
        ηC (z.1, Function.update z.2 0 0) = 1) :
    ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
      (bdryVal 0 (fun z => ηC z * commTrace G (z.1, fun j => z.2 (Fin.succAbove 0 j))) z -
        bdryVal 0 (fun z => G (timeMap Φ z)) z) * P z = 0 := by
  intro z hz
  by_cases hP : P z = 0
  · rw [hP, mul_zero]
  obtain ⟨h1, h2⟩ := hfix z hz hP
  have e : bdryVal 0 (fun z => ηC z * commTrace G (z.1, fun j => z.2 (Fin.succAbove 0 j))) z =
      bdryVal 0 (fun z => G (timeMap Φ z)) z := by
    have e2 := bdryVal_eq_commTrace G z
    simp only [bdryVal, timeMap] at e2 ⊢
    rw [h1, h2, one_mul]
    have e3 : (fun j => Function.update z.2 0 0 (Fin.succAbove 0 j)) =
        fun j => z.2 (Fin.succAbove 0 j) := by
      funext j
      rw [Function.update_of_ne (Fin.succAbove_ne 0 j)]
    rw [e3]
    exact e2.symm
  rw [e, sub_self]
  simp

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The localised boundary condition in straightened coordinates

Boundary piece of the bounded-domain assembly, wiring of the boundary condition. For a chart
pair `(Ψ, Φ)` over `W`, a cut-off `φ` on `S₀`, a second cut-off `χ` with `χ = 1` on `S₀` and
`χ = 0` off a set `S` lying over `W`, the localised condition (`isW01pZero_cut_bdry`)

`W̊(β·D(φu) + γ φu − (φg + (β·Dφ)(χu)))` on `Q_T = (T, ∞) × Ω`

is flattened (`isW01pZero_flat_bdry`), normalised once per chart
(`exists_chart_normalised_flat_bdry`) and straightened (`isW01pZero_straightenGlob_bdry_all`).
The result (`exists_chart_straight_bdry`) is the Robin condition

`W̊(D_0 ṽ + m ṽ − s (φg)~ − c₂ (χu)~)` on `{t > T, y_0 > 0}`,

`ṽ = (φu) ∘ Ψ ∘ Φ̃`, `(·)~ = · ∘ Ψ ∘ Φ̃`, with the global commutator coefficient
`c₂ = commGlob β φ s Ψ y₀ (r/4) ∘ Φ̃` (`CommTrace`): the input form of
`robin_piece_corr_le_of_bound` with `g := s (φg)~` and `Gx := c₂ (χu)~`. The coefficients
`V¹, V′, m` and the sign `s` are fixed by the chart; the statement holds for every `T ∈ [−∞, ∞)`.

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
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

/-- Values of a cut-off off its set. -/
theorem IsCutOn.eq_zero_and_dX_eq_zero {d : ℕ} {S : Set (ℝ × (Fin d → ℝ))} {c₀ Λ : ℝ}
    {φ : ℝ × (Fin d → ℝ) → ℝ} (h : IsCutOn S c₀ Λ φ) {z : ℝ × (Fin d → ℝ)} (hz : z ∉ S) :
    φ z = 0 ∧ ∀ i, dX φ i z = 0 := by
  obtain ⟨h0, -, h1, -⟩ := h.2 z
  simp only [Set.indicator_of_notMem hz, mul_zero] at h0 h1
  exact ⟨abs_nonpos_iff.1 h0, fun i => abs_nonpos_iff.1 (h1 i)⟩

/-- **The localised boundary condition in straightened coordinates.** See the section docstring.
Chart data on `B_r(y₀)` over `W` (`hWsub`), `|y₀_0| < r/4`, bounds of `β, γ` as in the target
theorem, obliqueness `δ > 0`, `θ > 0`. The sign `s`, the chart coefficients `V¹, V′, m` and their
constants are chosen first; then for every straightening family of `(V¹, V′)`, every `T`, `u`,
`g`, cut-offs `φ` (on `S₀ ⊆ S`) and `χ` (`= 1` on `S₀`, `= 0` off `S`), `S` over `W`, and the
flat function `v` (with `v = (φu) ∘ Ψ`, `Dv` = chain rule of the Leibniz derivative, on `Q_T`)
vanishing outside the straightening cylinder: the original condition implies the straightened
Robin condition with the commutator datum `c₂ (χu)~`. -/
theorem exists_chart_straight_bdry {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {DΨ DΦ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)}
    {KΨ LΨ KΦ : ℝ≥0} {MΨ : ℝ} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y) (hDΨ : LipschitzWith KΨ DΨ)
    (hM : ∀ y, ‖DΨ y‖ ≤ MΨ) (hanti : AntilipschitzWith LΨ Ψ)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : LipschitzWith KΦ DΦ) {y₀ : Fin (n + 1) → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, n.succ_pos⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) {W : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hy₀ : |y₀ ⟨0, n.succ_pos⟩| < r / 4)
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
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal n.succ_pos Ω x i|) :
    ∃ s c K' L' H' Km Lm : ℝ, (s = 1 ∨ s = -1) ∧ 0 < c ∧ 0 ≤ L' ∧ 0 ≤ H' ∧ 0 ≤ Lm ∧
      IsBoundaryCoeff θ K' L' H' (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) ∧
      (∀ j, IsBoundaryCoeff θ K' L' H' (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) j)) ∧
      (∀ q, c ≤ 1 + chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4) q) ∧
      IsBoundaryCoeff θ Km Lm H (chartM γ Ψ s y₀ (r / 4)) ∧
      ∀ {ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      ∫ q, ψ q = 1 →
      ∀ {rs τ t₀ : ℝ}, 0 < rs → ∀ (y₁ : EuclideanSpace ℝ (Fin n))
        {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {KΦ' LΦ' : ℝ≥0} {MΦ' HΦ' : ℝ},
      IsC11Family (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
          (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁)
        (straightenGlobD ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
          (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) Φt KΦ' LΦ' MΦ' HΦ' →
      (∀ t x, 0 < straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
          (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁ t x 0 ↔ 0 < x 0) →
      ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ (T : WithBot ℝ) {u g : ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {ux : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW01pZero p (parabolicCyl Ω T)
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      ∀ {S₀ S : Set (ℝ × (Fin (n + 1) → ℝ))} {c₀ Λ : ℝ} {φ χ : ℝ × (Fin (n + 1) → ℝ) → ℝ},
      IsCutOn S₀ c₀ Λ φ → ∀ {t₂ : ℝ} {y₂ : Fin (n + 1) → ℝ} {ρ : ℝ}, S₀ ⊆ closedBox t₂ y₂ ρ →
      S₀ ⊆ S → (∀ z ∈ S₀, χ z = 1) → (∀ z, z ∉ S → χ z = 0) →
      (∀ z ∈ S, WithLp.toLp 2 z.2 ∈ W) →
      ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
        {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
      IsW12pSobolev p (neumannCyl 0 T) v vt vx vxx →
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
        v z = u (spaceMap Ψ z) * (φ (spaceMap Ψ z) : ℂ) ∧
          ∀ i, vx i z = chainDX (fun i z => ux i z * (φ z : ℂ) + u z * (dX φ i z : ℂ)) Ψ DΨ i z) →
      (∀ z ∈ neumannCyl (0 : Fin (n + 1)) T,
        ¬(|z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₁) < rs) →
          v (timeMap (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z) = 0 ∧
            ∀ k, vx k (timeMap (straightenGlob ψ
              (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z) = 0) →
      IsW01pZero p (neumannCyl 0 T) fun z =>
        chainDXT vx (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
            (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁)
          (straightenGlobD ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
            (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) 0 z +
          (chartM γ Ψ s y₀ (r / 4) (z.1, WithLp.toLp 2 (Fin.tail z.2)) : ℂ) *
            v (timeMap (straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z) -
          (s : ℂ) * ((φ (spaceMap Ψ (timeMap (straightenGlob ψ
              (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z)) : ℂ) *
            g (spaceMap Ψ (timeMap (straightenGlob ψ
              (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z))) -
          (commGlob β φ s Ψ y₀ (r / 4) (timeMap (straightenGlob ψ
              (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z) : ℂ) *
            ((χ (spaceMap Ψ (timeMap (straightenGlob ψ
              (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
              (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z)) : ℂ) *
              u (spaceMap Ψ (timeMap (straightenGlob ψ
                (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
                (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁) z))) := by
  obtain ⟨s, c, K', L', H', Km, Lm, hs, hc, hL', hH', hLm, hV1, hV', hc1, hm, hN⟩ :=
    exists_chart_normalised_flat_bdry hΩo hΨ hDΨ hM hanti hΦ hDΦ hflat hΦΨ hy₀ hθ hK hL0 hH
      hβK hβL hβH hγK hγL hγH hδ hobl
  have hr : 0 < r := by linarith [abs_nonneg (y₀ ⟨0, n.succ_pos⟩)]
  refine ⟨s, c, K', L', H', Km, Lm, hs, hc, hL', hH', hLm, hV1, hV', hc1, hm,
    fun {ψ} hψ hψc hψ1 {rs τ t₀} hrs y₁ {Φt KΦ' LΦ' MΦ' HΦ'} hfam hΦk {p} hp1 hp T {u g ux}
      hB {S₀ S c₀ Λ φ χ} hφ {t₂ y₂ ρ} hS₂ hS₀S hχ1 hχ0 hSW {v vt vx vxx} hv hvdef hcyl => ?_⟩
  set Φs := straightenGlob ψ (chartV1 (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4))
    (chartV' (sliceCoeff β Ψ (invCoeff DΨ)) s y₀ (r / 4)) rs τ t₀ y₁
  -- off `W`, the cut-offs vanish
  have hoff : ∀ w : ℝ × (Fin (n + 1) → ℝ), WithLp.toLp 2 w.2 ∉ W →
      φ w = 0 ∧ (∀ i, dX φ i w = 0) ∧ χ w = 0 := fun w hw => by
    have hwS : w ∉ S := fun h => hw (hSW w h)
    obtain ⟨h0, h1⟩ := hφ.eq_zero_and_dX_eq_zero fun h => hwS (hS₀S h)
    exact ⟨h0, h1, hχ0 w hwS⟩
  have hfar : ∀ y, ¬ y ∈ ball y₀ (r / 4) → WithLp.toLp 2 (Ψ y) ∉ W := fun y hy hW =>
    hy (hWsub y hW)
  -- step 1: localisation
  have h1 := isW01pZero_cut_bdry hp1 hp hB hφ hS₂ hχ1
  -- step 2: flattening
  have h2 := isW01pZero_flat_bdry hp1 hp hΩo h1 hΨ hDΨ hM hanti hr hflat (fun t y hy => by
    obtain ⟨e0, e1, e2⟩ := hoff (t, Ψ y) (hfar y fun h => by
      rw [mem_ball] at h; linarith)
    simp [e0, e1, e2])
  have h2' : IsW01pZero p (neumannCyl 0 T) fun z =>
      ∑ i, (flatCoeff β Ψ DΨ i z : ℂ) * vx i z + (γ (spaceMap Ψ z) : ℂ) * v z -
        (fun w => (φ w : ℂ) * g w + ((∑ i, β i w * dX φ i w : ℝ) : ℂ) * ((χ w : ℂ) * u w))
          (spaceMap Ψ z) := by
    refine h2.congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
    obtain ⟨ev, evx⟩ := hvdef z hz
    simp only [ev, evx]
  -- step 3: normalisation
  have h3 := hN hp1 hp T hv (fun z hz hzs => by
    have hz' : ¬ z.2 ∈ ball y₀ (r / 4) := fun h => by rw [mem_ball] at h; linarith
    obtain ⟨e0, e1, -⟩ := hoff (spaceMap Ψ z) (hfar z.2 hz')
    obtain ⟨ev, evx⟩ := hvdef z hz
    refine ⟨by rw [ev]; simp [spaceMap] at e0 ⊢; simp [e0], fun i => ?_⟩
    rw [evx]
    simp only [chainDX]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [spaceMap] at e0 e1 ⊢
    simp [e0, e1]) h2'
  -- step 4: straightening
  have h4 := isW01pZero_straightenGlob_bdry_all hV1 hV' hθ hL' hψ hψc hψ1 hrs y₁ hfam hΦk hm hLm
    hp1 hp T hv (g := fun z => (s : ℂ) * ((φ (spaceMap Ψ z) : ℂ) * g (spaceMap Ψ z) +
      ((∑ i, β i (spaceMap Ψ z) * dX φ i (spaceMap Ψ z) : ℝ) : ℂ) *
        ((χ (spaceMap Ψ z) : ℂ) * u (spaceMap Ψ z)))) h3 hcyl
  -- step 5: the commutator coefficient as `c₂ = commGlob ∘ Φ̃` on the support
  refine h4.congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_neumannCyl 0 _)] with z hz
  set w := spaceMap Ψ (timeMap Φs z)
  by_cases hχw : χ w = 0
  · simp only [hχw]
    simp
    ring
  · have hwW : WithLp.toLp 2 w.2 ∈ W := by
      by_contra h
      exact hχw (hoff w h).2.2
    have hb : Φs z.1 z.2 ∈ closedBall y₀ (r / 4) := ball_subset_closedBall (hWsub _ hwW)
    have hpos : 0 < Φs z.1 z.2 ⟨0, n.succ_pos⟩ := (hΦk z.1 z.2).2 hz.2
    have e := commGlob_comp_eq (β := β) (φ := φ) (s := s) (Ψ := Ψ) (by positivity) hb hpos.le
    rw [e]
    simp only [commCoeff, w]
    push_cast
    ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The flat Robin piece with the commutator datum removed by Lemma C

Boundary piece of the bounded-domain assembly, flat side. `robin_piece_corr_le_of_bound` takes
the Robin condition `W̊(D_0 v + m v − g − Gx)` together with a correction `X ∈ W^{1,2}_p` with
`W̊(D_0 X − f·Gx)` (`f` the Robin gauge). For the commutator datum `Gx = c₂ w̃` of a localised
condition, `c₂ = G ∘ Φ̃` with a global boundary coefficient `G` (`commGlob`), the correction is
supplied by Lemma C (`exists_lemmaC_corr`) with coefficient `M = commTrace G`, the agreement
`hagree` coming from `hagree_of_fix`. This section composes the three
(`flat_piece_corr_le`): the remaining inputs are geometric (the straightening fixes the boundary
points below the support, the Lemma C cut-off equals `1` there) and the operator/gauge
hypotheses of `robin_piece_corr_le_of_bound`. The correction costs a term
`N_C A λ^{-1/2} B ‖w̃‖_{W,λ}`, with `N_C` fixed by the class `M_θ(K_M, L_M, H_M)` of `G`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.3 (localisation).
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

/-- **The flat Robin piece with the commutator datum `c₂ w̃` removed by Lemma C.** Hypotheses of
`robin_piece_corr_le_of_bound`; after `r, τ, C, N` the class constants of `G` and the Lemma C
mollifier fix `N_C`. Then for every base point, gauge, `G ∈ M_θ(K_M, L_M, H_M)`, straightening
family, `T`, `λ`, Lemma C cut-off `ηC` (constant `A`), `u` (flat), `v = u ∘ Φ̃`, the data of the
target theorem, `g ∈ G(Q_T)` and `w̃ ∈ W^{1,2}_p(Q_T)` with `W̊(v_{x_0} + m v − g − (G ∘ Φ̃) w̃)`
and the geometric condition `hfix` on the support of `w̃ f`: the estimate of
`robin_piece_corr_le_of_bound` with the correction norm replaced by
`N_C A λ^{-1/2} · c_n B ‖w̃‖_{W,λ}`. -/
theorem flat_piece_corr_le {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞}
    (hp : 1 < p) (hp' : p < ∞) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ C N : ℝ≥0,
      ∀ {KM LM HM : ℝ}, 0 ≤ KM → 0 ≤ HM → 0 ≤ LM → ∀ {ψC : ℝ × (Fin n → ℝ) → ℝ},
      ContDiff ℝ 2 ψC → HasCompactSupport ψC → ∫ q, ψC q = 1 → ∃ NC : ℝ, 0 ≤ NC ∧
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)) {Km Lm Hm : ℝ}
        {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ Km Lm Hm m → 0 ≤ Hm →
        0 ≤ Lm → ∀ {ψg : ℝ × (Fin n → ℝ) → ℝ}, ContDiff ℝ 2 ψg → HasCompactSupport ψg →
        ∫ q, ψg q = 1 → ∀ {η : ℝ × (Fin (n + 1) → ℝ) → ℝ}, ContDiff ℝ 2 η → ∀ {R : ℝ},
        (∀ z, R < ‖z‖ → η z = 0) → (∀ z, 1 ≤ |z.2 0| → η z = 0) →
      ∀ {B : ℝ}, IsRobinGaugeBound ψg m η B →
      ∀ {G : ℝ × (Fin (n + 1) → ℝ) → ℝ}, IsBoundaryCoeff θ KM LM HM G →
      ∀ {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ} {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ},
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀) Φt
          KΦ LΦ MΦ HΦ →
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
  obtain ⟨r, τ, hr, hr3, hτ, C, N, hR⟩ :=
    robin_piece_corr_le_of_bound hV hV' hθ hH hL hψ hψc hψ0 hψ1 hc0 hc hκ hp hp'
  refine ⟨r, τ, hr, hr3, hτ, C, N, fun {KM LM HM} hKM hHM hLM {ψC} hψC hψCc hψC1 => ?_⟩
  obtain ⟨NC, hNC, hLC⟩ := exists_lemmaC_corr hθ hKM hHM hLM hψC hψCc hψC1
  refine ⟨NC, hNC, fun t₀ y₀ {Km Lm Hm m} hm hHm hLm {ψg} hψg hψgc hψg1 {η} hη {R} hηR hη0
    {B} hB {G} hG {Φt KΦ LΦ MΦ HΦ} hfam T lam A hlam hA {ηC} hηC {RC} hηCR hηC0 hηCA hηCt
    hηCx hηCl hηCdl {u ut ux uxx} hu {v vt vx vxx} hv hvt hvx hvxx A₀ hA₀ a b cc {ε Kb} hε hKb
    hosc hbB hcB hmeas {g gt gx} hg {w wt wx wxx} hw hfix hbd {Lu Cop E' Cf} hCf1 hCfB hinv
    hop hsmall => ?_⟩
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

/-- **The geometric input `hfix` from the straightening cylinder.** If the multiplicand vanishes
outside the straightening cylinder (`|t − t₀| ≤ τ`, boundary point within `r` of `(0, y₀′)`) and
the Lemma C cut-off is `1` on the flat part of that cylinder, then `hfix` of
`flat_piece_corr_le` holds (`straightenGlob_bdry_fix`). -/
theorem hfix_of_cyl {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {ηC : ℝ × (Fin (n + 1) → ℝ) → ℝ} {T : WithBot ℝ}
    {P : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hcyl : ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, P z ≠ 0 →
      |z.1 - t₀| ≤ τ ∧ dist (Function.update z.2 0 0) (finBdry y₀) ≤ r)
    (hηC : ∀ t (x : Fin (n + 1) → ℝ), |t - t₀| ≤ τ → dist x (finBdry y₀) ≤ r → x 0 = 0 →
      ηC (t, x) = 1) :
    ∀ z ∈ neumannCyl (0 : Fin (n + 1)) T, P z ≠ 0 →
      straightenGlob ψ V1 V' r τ t₀ y₀ z.1 (Function.update z.2 0 0) =
          Function.update z.2 0 0 ∧ ηC (z.1, Function.update z.2 0 0) = 1 := by
  intro z hz hP
  obtain ⟨ht, hx⟩ := hcyl z hz hP
  have hx0 : Function.update z.2 0 0 0 = 0 := Function.update_self _ _ _
  exact ⟨straightenGlob_bdry_fix hr y₀ ht hx hx0, hηC z.1 _ ht hx hx0⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
