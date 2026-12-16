/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ScaleMollifierBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The straightening map (Lemma S, first part)

Boundary-straightening argument, Lemma S. Coordinates `X = (x¹, y) ∈ ℝ × E`,
`E = EuclideanSpace ℝ (Fin n)` (normal coordinate first). Given boundary coefficients `V¹` and
`V′ = (V′_j)` on `ℝ × E` (in the intended use `V = (e₁ − β)/β¹`), extend them by the boundary-scale
mollifier at the scale `|x¹|`: `EV(t, X) = (E_ψ V¹(t, |x¹|, y), (E_ψ V′_j(t, |x¹|, y))_j)`
(`extCoeff`), and put `Φ(t, X) = X + x¹ · EV(t, X)` (`straighten`). Then:
* (S1) `straighten_zero_fst`: `Φ(t, 0, y) = (0, y)`; `straighten_fst`, `le_one_add_extNormal`,
  `straighten_fst_pos`: `Φ¹(t, X) = x¹ (1 + E_ψ V¹)` with `1 + E_ψ V¹ ≥ c` when `1 + V¹ ≥ c`
  (so `Φ` preserves the sign of `x¹`, i.e. the half-space and its boundary);
* (S2) `hasFDerivAt_straighten_boundary`: at `x¹ = 0`, `D_X Φ(t, 0, y) = I + V(t, y) e₁ᵀ`
  (only continuity of `EV` is used), and `boundaryJac_apply_beta`: for
  `V = ((1 − β¹)/β¹, −β′/β¹)`, `(I + V e₁ᵀ) β = e₁`;
* (S3, proved in `StraightenTime`) `hasDerivAt_straighten_time`, `abs_mul_timeDeriv_ext_le`: for
  `x¹ > 0` the time
  derivative is `x¹ ∂_t EV` with `|x¹ ∂_t E_ψ V^α| ≤ H ∫ |s|^θ |∂_s ψ|` for `θ ≥ ½`, `x¹ ≤ 1`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Asymptotics

variable {n : ℕ}

/-- Components to a vector of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def toEuc (f : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm f

theorem continuous_toEuc : Continuous (toEuc (n := n)) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- The extension `EV(t, X) = (E_ψ V¹(t, |x¹|, y), (E_ψ V′_j(t, |x¹|, y))_j)`. -/
noncomputable def extCoeff (ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  (scaleMollify ψ V1 t |X.1| X.2, toEuc fun j => scaleMollify ψ (V' j) t |X.1| X.2)

/-- The straightening map `Φ(t, X) = X + x¹ · EV(t, X)`. -/
noncomputable def straighten (ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  X + X.1 • extCoeff ψ V1 V' t X

/-- The boundary Jacobian `I + v e₁ᵀ`: `(h, k) ↦ (h, k) + h • v`. -/
noncomputable def boundaryJac (v : ℝ × EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight v

theorem boundaryJac_apply (v X : ℝ × EuclideanSpace ℝ (Fin n)) :
    boundaryJac v X = X + X.1 • v := by
  simp [boundaryJac]

variable {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- (S1) The boundary is fixed: `Φ(t, 0, y) = (0, y)`. -/
theorem straighten_zero_fst (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    straighten ψ V1 V' t (0, y) = (0, y) := by
  simp [straighten]

/-- `Φ¹(t, X) = x¹ (1 + E_ψ V¹(t, |x¹|, y))`. -/
theorem straighten_fst (t : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    (straighten ψ V1 V' t X).1 = X.1 * (1 + scaleMollify ψ V1 t |X.1| X.2) := by
  simp [straighten, extCoeff]
  ring

/-- If `1 + V¹ ≥ c`, then `1 + E_ψ V¹ ≥ c` for a probability kernel `ψ`. -/
theorem le_one_add_extNormal {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1) (hθ : 0 < θ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ1 : ∫ q, ψ q = 1) {c : ℝ} (hc : ∀ q, c ≤ 1 + V1 q) (t ρ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : c ≤ 1 + scaleMollify ψ V1 t ρ y := by
  have hint := integrable_scaleMollify_integrand hV hθ hψ hψc t ρ y
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  have h1 : ∫ q : ℝ × EuclideanSpace ℝ (Fin n), (c - 1) * ψ q ≤
      ∫ q, V1 (t - ρ ^ 2 * q.1, y - ρ • q.2) * ψ q :=
    integral_mono (hψi.const_mul _) hint fun q =>
      mul_le_mul_of_nonneg_right (by linarith [hc (t - ρ ^ 2 * q.1, y - ρ • q.2)]) (hψ0 q)
  rw [integral_const_mul, hψ1, mul_one] at h1
  rw [scaleMollify]
  linarith

/-- (S1) `Φ¹ ≥ c x¹ > 0` for `x¹ > 0`. -/
theorem straighten_fst_pos {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1) (hθ : 0 < θ)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψ0 : ∀ q, 0 ≤ ψ q)
    (hψ1 : ∫ q, ψ q = 1) {c : ℝ} (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) (t : ℝ)
    {X : ℝ × EuclideanSpace ℝ (Fin n)} (hX : 0 < X.1) :
    c * X.1 ≤ (straighten ψ V1 V' t X).1 ∧ 0 < (straighten ψ V1 V' t X).1 := by
  rw [straighten_fst]
  have h := le_one_add_extNormal hV hθ hψ hψc hψ0 hψ1 hc t |X.1| X.2
  constructor
  · nlinarith
  · nlinarith

/-- A map `X ↦ X + x¹ • G(X)` with `G` continuous at a boundary point `X₀` (`x¹ = 0`) is
differentiable there, with derivative `I + G(X₀) e₁ᵀ`. -/
theorem hasFDerivAt_add_fst_smul {G : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n)}
    {X₀ : ℝ × EuclideanSpace ℝ (Fin n)} (hX₀ : X₀.1 = 0) (hG : ContinuousAt G X₀) :
    HasFDerivAt (fun X => X + X.1 • G X) (boundaryJac (G X₀)) X₀ := by
  refine HasFDerivAt.of_isLittleO (isLittleO_iff.2 fun c hc => ?_)
  have hev : ∀ᶠ X in 𝓝 X₀, ‖G X - G X₀‖ ≤ c := by
    have := (Metric.tendsto_nhds.1 hG) c hc
    filter_upwards [this] with X hX
    rw [dist_eq_norm] at hX
    exact hX.le
  filter_upwards [hev] with X hX
  have heq : X + X.1 • G X - (X₀ + X₀.1 • G X₀) - boundaryJac (G X₀) (X - X₀) =
      X.1 • (G X - G X₀) := by
    rw [boundaryJac_apply, hX₀, zero_smul, add_zero, Prod.fst_sub, hX₀, sub_zero, smul_sub]
    abel
  rw [heq, norm_smul, Real.norm_eq_abs]
  have h1 : |X.1| ≤ ‖X - X₀‖ := by
    have := norm_fst_le (X - X₀)
    rwa [Prod.fst_sub, hX₀, sub_zero, Real.norm_eq_abs] at this
  calc |X.1| * ‖G X - G X₀‖ ≤ ‖X - X₀‖ * c :=
        mul_le_mul h1 hX (norm_nonneg _) (norm_nonneg _)
    _ = c * ‖X - X₀‖ := mul_comm _ _

theorem continuous_extCoeff {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (t : ℝ) : Continuous (extCoeff ψ V1 V' t) := by
  have hc : ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ K L H m →
      Continuous fun X : ℝ × EuclideanSpace ℝ (Fin n) => scaleMollify ψ m t |X.1| X.2 :=
    fun hm => (continuous_scaleMollify hm hθ hψ hψc).comp
      (by fun_prop : Continuous fun X : ℝ × EuclideanSpace ℝ (Fin n) => (t, |X.1|, X.2))
  exact (hc hV).prodMk (continuous_toEuc.comp (continuous_pi fun j => hc (hV' j)))

theorem extCoeff_zero (hψ1 : ∫ q, ψ q = 1) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    extCoeff ψ V1 V' t (0, y) = (V1 (t, y), toEuc fun j => V' j (t, y)) := by
  simp [extCoeff, scaleMollify_zero_scale, hψ1]

/-- (S2) At the boundary, `D_X Φ(t, 0, y) = I + V(t, y) e₁ᵀ`. -/
theorem hasFDerivAt_straighten_boundary {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (straighten ψ V1 V' t)
      (boundaryJac (V1 (t, y), toEuc fun j => V' j (t, y))) (0, y) := by
  have h := hasFDerivAt_add_fst_smul (X₀ := (0, y)) rfl
    (continuous_extCoeff hV hV' hθ hψ hψc t).continuousAt
  rwa [extCoeff_zero hψ1] at h

/-- (S2) `(I + V e₁ᵀ) β = e₁` for `V = ((1 − β¹)/β¹, −β′/β¹)`, `β¹ ≠ 0`. -/
theorem boundaryJac_apply_beta {b1 : ℝ} (hb1 : b1 ≠ 0) (b' : Fin n → ℝ) :
    boundaryJac (((1 - b1) / b1 : ℝ), toEuc fun j => -b' j / b1) (b1, toEuc b') =
      (1, 0) := by
  rw [boundaryJac_apply]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd]
    rw [show (b1 • toEuc fun j => -b' j / b1) = -toEuc b' by
      simp only [toEuc, ← map_smul, ← map_neg]
      congr 1
      funext j
      simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      field_simp]
    simp

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
