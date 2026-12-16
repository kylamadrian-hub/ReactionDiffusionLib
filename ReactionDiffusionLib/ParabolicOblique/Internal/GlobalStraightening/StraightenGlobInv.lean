/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenTransport
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.NormBoundT

/-!
# The inverse of the globalised straightening map, and the reverse change of variables

For the globalised, time-frozen straightening map `Φ̃ = straightenGlob ψ V1 V' r τ t₀ y₀`:
* `hasDerivAt_straightenGlob_time`: `∂_tΦ̃(t, x) = straightenGlobT t x` for every `x` and every
  `t ≠ t₀ ± τ`;
* `exists_isC11Family_straightenGlob_inv`: with the radius and window of
  `exists_isC11Family_straightenGlob`, the inverse `(t, y) ↦ Φ̃(t, ·)⁻¹ y` is an `IsC11Family`
  with constants independent of the base point, it preserves the sign of the normal coordinate,
  `Φ̃(t, Φ̃(t, ·)⁻¹ y) = y`, `Φ̃(t, ·)⁻¹ (Φ̃(t, x)) = x`, and it transports `W^{1,2}_p(halfCyl 0)`
  (the reverse change of variables);
* `w12pNorm_chainT_le_halfCyl`: the `W^{1,2}_p(halfCyl k)` norm bound for a family preserving the
  half-space; applied to `Φ̃` and to its inverse it gives the two-sided norm comparison with
  constants independent of the base point.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set ChangeOfVariables ReactionDiffusionLib.Krylov
open scoped NNReal ENNReal

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}

/-- `∂_tΦ̃ = straightenGlobT` off the two endpoints of the time window. -/
theorem hasDerivAt_straightenGlob_time (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {r τ t₀ : ℝ} (hτ : 0 ≤ τ) (y₀ : EuclideanSpace ℝ (Fin n))
    {t : ℝ} (h1 : t ≠ t₀ - τ) (h2 : t ≠ t₀ + τ) (x : Fin (n + 1) → ℝ) :
    HasDerivAt (fun s => straightenGlob ψ V1 V' r τ t₀ y₀ s x)
      (straightenGlobT ψ V1 V' r τ t₀ y₀ t x) t := by
  have hd := hasDerivAt_straightenCl_time hV hV' hθ hψ hψc hτ x h1 h2
  have h3 := ((hd.sub_const (finBdry y₀ + straightenA ψ V1 V' t₀ y₀ (x - finBdry y₀))).const_smul
    (cutoffAt (finBdry y₀) r x)).const_add
    (finBdry y₀ + straightenA ψ V1 V' t₀ y₀ (x - finBdry y₀))
  convert h3 using 1
  · funext s
    simp only [straightenGlob, globalExt, sub_sub]
    rfl
  · simp [straightenGlobT, globalExtT]

theorem ae_ne_ne (a b : ℝ) : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := a)),
    measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := b))] with t ha hb
  exact ⟨ha, hb⟩

/-- **The inverse of the globalised straightening map, uniformly in the base point**, and the
reverse change of variables on `halfCyl 0`. -/
theorem exists_isC11Family_straightenGlob_inv (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ1 : ∫ q, ψ q = 1) {c : ℝ} (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ (K' L' K'' L'' : ℝ≥0) (M' H' M'' H'' : ℝ),
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) K' L' M' H' ∧
        IsC11Family (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
          (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀) (straightenGlob ψ V1 V' r τ t₀ y₀))
          (invFamT (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobT ψ V1 V' r τ t₀ y₀)
            (straightenGlobD ψ V1 V' r τ t₀ y₀)) K'' L'' M'' H'' ∧
        (∀ t y, straightenGlob ψ V1 V' r τ t₀ y₀ t
          (invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t y) = y) ∧
        (∀ t x, invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t
          (straightenGlob ψ V1 V' r τ t₀ y₀ t x) = x) ∧
        (∀ t y, 0 < invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t y 0 ↔ 0 < y 0) ∧
        ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ → ∀ {v vt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
          {vx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
          {vxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ},
          IsW12pSobolev p (halfCyl 0) v vt vx vxx →
          IsW12pSobolev p (halfCyl 0)
            (fun z => v (timeMap (invFam (straightenGlob ψ V1 V' r τ t₀ y₀)) z))
            (chainDTT vt vx (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
              (invFamT (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobT ψ V1 V' r τ t₀ y₀)
                (straightenGlobD ψ V1 V' r τ t₀ y₀)))
            (chainDXT vx (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
              (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀) (straightenGlob ψ V1 V' r τ t₀ y₀)))
            (chainDXXT vx vxx (invFam (straightenGlob ψ V1 V' r τ t₀ y₀))
              (DinvFam (straightenGlobD ψ V1 V' r τ t₀ y₀)
                (straightenGlob ψ V1 V' r τ t₀ y₀))) := by
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨r, τ, hr0, hr3, hτ0, K', L', M', H', hfam⟩ :=
    exists_isC11Family_straightenGlob hV hV' hθ hH hL hψ hψc hψ1 hc0 hc
  refine ⟨r, τ, hr0, hr3, hτ0, K', L', L' * K' * L' * L', M'.toNNReal, M', H', L', L' * H',
    fun t₀ y₀ => ?_⟩
  obtain ⟨hF, hhom⟩ := hfam t₀ y₀
  set Φ := straightenGlob ψ V1 V' r τ t₀ y₀
  have hs : ∀ t, Function.Surjective (Φ t) := fun t => by
    obtain ⟨e, he⟩ := hhom t
    intro y
    obtain ⟨x, hx⟩ := e.surjective y
    exact ⟨x, by rw [← he]; exact hx⟩
  have htime : ∀ᵐ t : ℝ, ∀ x, HasDerivAt (fun s => Φ s x)
      (straightenGlobT ψ V1 V' r τ t₀ y₀ t x) t :=
    (ae_ne_ne (t₀ - τ) (t₀ + τ)).mono fun t ht x =>
      hasDerivAt_straightenGlob_time hV hV' hθ0 hψ' hψc hτ0.le y₀ ht.1 ht.2 x
  have hinv := hF.isC11Family_invFam hs htime
  have hk := straightenGlob_zero_pos_iff hψ1 hψ0 hV hV' hθ0 hψ' hψc hc0 hc r τ t₀ y₀
  have hk' : ∀ t y, 0 < invFam Φ t y 0 ↔ 0 < y 0 := fun t y => by
    have := hk t (invFam Φ t y)
    rw [show straightenGlob ψ V1 V' r τ t₀ y₀ t (invFam Φ t y) = y from
      IsC11Family.apply_invFam hs t y] at this
    exact this.symm
  exact ⟨hF, hinv, fun t y => IsC11Family.apply_invFam hs t y,
    fun t x => hF.invFam_apply t x, hk', fun hp1 hp _ _ _ _ hv =>
      IsW12pSobolev.comp_timeMap_halfCyl hp1 hp hv hinv hk'⟩

/-- The norm bound of `w12pNorm_chainT_le` on `halfCyl k`, for a family preserving it. -/
theorem w12pNorm_chainT_le_halfCyl {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfCyl k) u ut ux uxx) {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family Φ DΦ Φt K L M H) (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) :
    w12pNorm p (halfCyl k) (fun z => u (timeMap Φ z)) (chainDTT ut ux Φ Φt)
        (chainDXT ux Φ DΦ) (chainDXXT ux uxx Φ DΦ) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        (2 + d * (H.toNNReal : ℝ≥0∞) + d * d * (M.toNNReal : ℝ≥0∞) +
          d * d * (d * d * (M.toNNReal : ℝ≥0∞) * (M.toNNReal : ℝ≥0∞) + d * (K : ℝ≥0∞))) *
        w12pNorm p (halfCyl k) u ut ux uxx := by
  have h := w12pNorm_chainT_le hp1 hp (measurableSet_halfCyl k) hu hfam
  rwa [preimage_timeMap_halfCyl hΦk] at h

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
