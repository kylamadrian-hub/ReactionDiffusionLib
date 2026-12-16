/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenDeriv
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The straightening map in the coordinates `Fin (n + 1) → ℝ`, frozen outside a time window

The boundary-straightening map, transferred to the setting of the time-dependent change of
variables, which works on `Fin d → ℝ` with the normal coordinate `0`.
* `finToProd n : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)`,
  `x ↦ (x 0, (x (j + 1))_j)`;
* `straightenFin`, `straightenFinD`, `straightenFinT`: the conjugated map
  `x ↦ e⁻¹ Φ(t, e x)` and its spatial and time derivatives;
* `tclamp t₀ τ t = max (t₀ − τ) (min t (t₀ + τ))` and `straightenCl`: the map with the time
  frozen outside `[t₀ − τ, t₀ + τ]`; its time derivative `straightenClT` (zero outside the
  window) is the time derivative off the two endpoints.

The results are the hypotheses of the global modification lemma
`ChangeOfVariables.isC11Family_globalExt`, on `{|x₀| ≤ 1}`, with constants independent of
`t₀` and of the boundary point:
`hasFDerivAt_straightenCl`, `continuous_straightenClD`, `exists_lip_straightenClD`,
`norm_straightenClD_sub_boundary_le`, `straightenCl_boundary`, `norm_straightenCl_sub_time_le`,
`ae_hasDerivAt_straightenCl_time`, `measurable_straightenClT`, `norm_straightenClT_le`, and the
normal component `straightenCl_zero`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set
open scoped NNReal

variable {n : ℕ}

/-- `x ↦ (x 0, (x (j + 1))_j)`. -/
noncomputable def finToProd (n : ℕ) : (Fin (n + 1) → ℝ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  (Fin.consEquivL ℝ (fun _ : Fin (n + 1) => ℝ)).symm.trans
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin n) ℝ).symm)

theorem finToProd_fst (x : Fin (n + 1) → ℝ) : (finToProd n x).1 = x 0 := rfl

/-- `e` as a continuous linear map. -/
noncomputable abbrev eL (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  (finToProd n).toContinuousLinearMap

/-- `e⁻¹` as a continuous linear map. -/
noncomputable abbrev eLi (n : ℕ) : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin (n + 1) → ℝ :=
  (finToProd n).symm.toContinuousLinearMap

/-- The operator norm `‖e‖` of `finToProd n`. -/
noncomputable def finToProdNorm (n : ℕ) : ℝ :=
  ‖eL n‖

/-- The operator norm `‖e⁻¹‖` of `(finToProd n).symm`. -/
noncomputable def finToProdInvNorm (n : ℕ) : ℝ :=
  ‖eLi n‖

theorem norm_finToProd_le (x : Fin (n + 1) → ℝ) : ‖finToProd n x‖ ≤ finToProdNorm n * ‖x‖ :=
  (eL n).le_opNorm x

theorem norm_finToProd_symm_le (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖(finToProd n).symm X‖ ≤ finToProdInvNorm n * ‖X‖ :=
  (eLi n).le_opNorm X

theorem finToProdNorm_nonneg : 0 ≤ finToProdNorm n := norm_nonneg _

theorem finToProdInvNorm_nonneg : 0 ≤ finToProdInvNorm n := norm_nonneg _

/-- The norm of a conjugated operator. -/
theorem norm_conj_le (T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖(eLi n).comp
      (T.comp (eL n))‖ ≤
      finToProdInvNorm n * ‖T‖ * finToProdNorm n := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    finToProdInvNorm_nonneg

variable (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
  (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)

/-- The conjugated straightening map `x ↦ e⁻¹ Φ(t, e x)`. -/
noncomputable def straightenFin (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (finToProd n).symm (straighten ψ V1 V' t (finToProd n x))

/-- Its spatial derivative `e⁻¹ D_XΦ(t, e x) e`. -/
noncomputable def straightenFinD (t : ℝ) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (eLi n).comp
    ((straightenD ψ V1 V' t (finToProd n x)).comp (eL n))

/-- Its time derivative `e⁻¹ ∂_tΦ(t, e x)`. -/
noncomputable def straightenFinT (t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  (finToProd n).symm (straightenT ψ V1 V' t (finToProd n x))

/-- The time clamp `t ↦ max (t₀ − τ) (min t (t₀ + τ))`. -/
def tclamp (t₀ τ t : ℝ) : ℝ := max (t₀ - τ) (min t (t₀ + τ))

/-- The straightening map with the time frozen outside `[t₀ − τ, t₀ + τ]`. -/
noncomputable def straightenCl (t₀ τ t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  straightenFin ψ V1 V' (tclamp t₀ τ t) x

/-- The spatial derivative of the time-frozen straightening map. -/
noncomputable def straightenClD (t₀ τ t : ℝ) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  straightenFinD ψ V1 V' (tclamp t₀ τ t) x

open Classical in
/-- The time derivative of the time-frozen straightening map: `∂_tΦ` inside the open window
`(t₀ − τ, t₀ + τ)`, and `0` outside it (including the two endpoints). -/
noncomputable def straightenClT (t₀ τ t : ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  if t ∈ Ioo (t₀ - τ) (t₀ + τ) then straightenFinT ψ V1 V' t x else 0

/-- The boundary point `e⁻¹(0, y₀)`. -/
noncomputable def finBdry (y₀ : EuclideanSpace ℝ (Fin n)) : Fin (n + 1) → ℝ :=
  (finToProd n).symm (0, y₀)

variable {ψ V1 V'}

section Clamp

theorem tclamp_of_mem {t₀ τ t : ℝ} (ht : t ∈ Icc (t₀ - τ) (t₀ + τ)) : tclamp t₀ τ t = t := by
  simp [tclamp, ht.1, ht.2]

theorem abs_tclamp_sub_le {t₀ τ : ℝ} (hτ : 0 ≤ τ) (t : ℝ) : |tclamp t₀ τ t - t₀| ≤ τ := by
  unfold tclamp
  rw [abs_le]
  constructor
  · have := le_max_left (t₀ - τ) (min t (t₀ + τ)); linarith
  · have h1 : min t (t₀ + τ) ≤ t₀ + τ := min_le_right _ _
    have h2 : max (t₀ - τ) (min t (t₀ + τ)) ≤ t₀ + τ := max_le (by linarith) h1
    linarith

theorem lipschitzWith_tclamp (t₀ τ : ℝ) : LipschitzWith 1 (tclamp t₀ τ) :=
  by
  have h := (LipschitzWith.id.const_min (t₀ + τ)).const_max (t₀ - τ)
  have he : (fun x => max (t₀ - τ) (min (t₀ + τ) (id x))) = tclamp t₀ τ := by
    funext t; simp [tclamp, min_comm]
  rwa [he] at h

theorem abs_tclamp_sub_tclamp_le (t₀ τ t t' : ℝ) :
    |tclamp t₀ τ t - tclamp t₀ τ t'| ≤ |t - t'| := by
  have := (lipschitzWith_tclamp t₀ τ).dist_le_mul t t'
  simpa [Real.dist_eq] using this

theorem continuous_tclamp (t₀ τ : ℝ) : Continuous (tclamp t₀ τ) :=
  (lipschitzWith_tclamp t₀ τ).continuous

end Clamp

variable {θ K L H : ℝ}

theorem hasFDerivAt_straightenFin (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (straightenFin ψ V1 V' t) (straightenFinD ψ V1 V' t x) x := by
  have h := (hasFDerivAt_straighten hV hV' hθ hψ hψc hψ1 t (finToProd n x)).comp x
    (eL n).hasFDerivAt
  exact (eLi n).hasFDerivAt.comp x h

/-- (h1) `D_x Φ_cl(t, x) = straightenClD t x` at every point. -/
theorem hasFDerivAt_straightenCl (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t₀ τ t : ℝ) (x : Fin (n + 1) → ℝ) :
    HasFDerivAt (straightenCl ψ V1 V' t₀ τ t) (straightenClD ψ V1 V' t₀ τ t x) x :=
  hasFDerivAt_straightenFin hV hV' hθ hψ hψc hψ1 _ x

/-- (h4) Joint continuity of `D_x Φ_cl`. -/
theorem continuous_straightenClD (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t₀ τ : ℝ) :
    Continuous fun z : ℝ × (Fin (n + 1) → ℝ) => straightenClD ψ V1 V' t₀ τ z.1 z.2 := by
  refine continuous_clm_apply.2 fun w => ?_
  have hD := (continuous_straightenD hV hV' hθ hL hψ hψc).comp
    (((continuous_tclamp t₀ τ).comp continuous_fst).prodMk
      ((finToProd n).continuous.comp continuous_snd))
  exact ((finToProd n).symm.continuous.comp
    (hD.clm_apply continuous_const) :)

/-- (h3) `D_x Φ_cl(t, ·)` is Lipschitz on `{|x₀| ≤ 1}`, uniformly in `t`. -/
theorem exists_lip_straightenClD (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t₀ τ t (x x' : Fin (n + 1) → ℝ), |x 0| ≤ 1 → |x' 0| ≤ 1 →
      ‖straightenClD ψ V1 V' t₀ τ t x - straightenClD ψ V1 V' t₀ τ t x'‖ ≤ C * ‖x - x'‖ := by
  obtain ⟨C, hC, h⟩ := exists_lip_straightenD hV hV' hθ hH hL hψ hψc
  refine ⟨finToProdInvNorm n * C * finToProdNorm n * finToProdNorm n,
    by have := finToProdNorm_nonneg (n := n); have := finToProdInvNorm_nonneg (n := n)
       positivity, fun t₀ τ t x x' hx hx' => ?_⟩
  have heq : straightenClD ψ V1 V' t₀ τ t x - straightenClD ψ V1 V' t₀ τ t x' =
      (eLi n).comp
        ((straightenD ψ V1 V' (tclamp t₀ τ t) (finToProd n x) -
          straightenD ψ V1 V' (tclamp t₀ τ t) (finToProd n x')).comp
          (eL n)) := by
    simp only [straightenClD, straightenFinD, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
  rw [heq]
  refine (norm_conj_le _).trans ?_
  have h1 := h (tclamp t₀ τ t) (finToProd n x) (finToProd n x') hx hx'
  rw [← map_sub] at h1
  have h2 := norm_finToProd_le (x - x')
  have hE := finToProdNorm_nonneg (n := n)
  have hI := finToProdInvNorm_nonneg (n := n)
  calc finToProdInvNorm n * ‖straightenD ψ V1 V' (tclamp t₀ τ t) (finToProd n x) -
        straightenD ψ V1 V' (tclamp t₀ τ t) (finToProd n x')‖ * finToProdNorm n
      ≤ finToProdInvNorm n * (C * (finToProdNorm n * ‖x - x'‖)) * finToProdNorm n := by
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
    _ = _ := by ring

theorem finToProd_finBdry (y₀ : EuclideanSpace ℝ (Fin n)) :
    finToProd n (finBdry y₀) = (0, y₀) := by
  simp [finBdry]

/-- The frozen Jacobian `e⁻¹ (I + V(t₀, y₀) e₁ᵀ) e` at the boundary point. -/
theorem straightenClD_boundary_self (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {t₀ τ : ℝ} (hτ : 0 ≤ τ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    straightenClD ψ V1 V' t₀ τ t₀ (finBdry y₀) =
      (eLi n).comp
        ((boundaryJac (V1 (t₀, y₀), toEuc fun j => V' j (t₀, y₀))).comp
          (eL n)) := by
  rw [straightenClD, tclamp_of_mem ⟨by linarith, by linarith⟩, straightenFinD,
    finToProd_finBdry, straightenD_boundary hV hV' hθ hψ hψc hψ1]

/-- (h2, time part) `‖D_xΦ_cl(t, x₀) − D_xΦ_cl(t₀, x₀)‖ ≤ ‖e⁻¹‖(1 + ‖toEuc‖)H‖e‖ τ^θ`. -/
theorem norm_straightenClD_sub_boundary_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {t₀ τ : ℝ}
    (hτ : 0 ≤ τ) (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖straightenClD ψ V1 V' t₀ τ t (finBdry y₀) - straightenClD ψ V1 V' t₀ τ t₀ (finBdry y₀)‖ ≤
      finToProdInvNorm n * ((1 + toEucNorm n) * (H * τ ^ θ)) * finToProdNorm n := by
  have heq : straightenClD ψ V1 V' t₀ τ t (finBdry y₀) -
      straightenClD ψ V1 V' t₀ τ t₀ (finBdry y₀) =
      (eLi n).comp
        ((straightenD ψ V1 V' (tclamp t₀ τ t) (0, y₀) -
          straightenD ψ V1 V' (tclamp t₀ τ t₀) (0, y₀)).comp
          (eL n)) := by
    simp only [straightenClD, straightenFinD, finToProd_finBdry, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
  rw [heq]
  refine (norm_conj_le _).trans ?_
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  have h1 := norm_straightenD_boundary_sub_le hV hV' hθ hH hψ hψc hψ1 (tclamp t₀ τ t)
    (tclamp t₀ τ t₀) y₀
  rw [tclamp_of_mem (t := t₀) ⟨by linarith, by linarith⟩] at h1
  have h2 : |tclamp t₀ τ t - t₀| ^ θ ≤ τ ^ θ :=
    Real.rpow_le_rpow (abs_nonneg _) (abs_tclamp_sub_le hτ t) hθ.le
  have hE := finToProdNorm_nonneg (n := n)
  have hI := finToProdInvNorm_nonneg (n := n)
  rw [tclamp_of_mem (t := t₀) ⟨by linarith, by linarith⟩]
  gcongr
  exact h1.trans (by gcongr)

/-- (h5) The boundary point is fixed. -/
theorem straightenCl_boundary (t₀ τ t : ℝ) (y₀ : EuclideanSpace ℝ (Fin n)) :
    straightenCl ψ V1 V' t₀ τ t (finBdry y₀) = finBdry y₀ := by
  simp only [straightenCl, straightenFin, finToProd_finBdry, straighten_zero_fst]
  rfl

/-- (h6) `Φ_cl` is Lipschitz in `t` on `{|x₀| ≤ 1}`. -/
theorem norm_straightenCl_sub_time_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t₀ τ t t' : ℝ)
    {x : Fin (n + 1) → ℝ} (hx : |x 0| ≤ 1) :
    ‖straightenCl ψ V1 V' t₀ τ t x - straightenCl ψ V1 V' t₀ τ t' x‖ ≤
      finToProdInvNorm n * straightenTimeLip ψ θ H * |t - t'| := by
  simp only [straightenCl, straightenFin, ← map_sub]
  refine (norm_finToProd_symm_le _).trans ?_
  have h := norm_straighten_sub_time_le hV hV' hθ hH hψ hψc (X := finToProd n x) hx
    (tclamp t₀ τ t) (tclamp t₀ τ t')
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) finToProdInvNorm_nonneg
  exact mul_le_mul_of_nonneg_left (abs_tclamp_sub_tclamp_le t₀ τ t t')
    (straightenTimeLip_nonneg hH)

theorem hasDerivAt_straightenFin_time (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => straightenFin ψ V1 V' s x) (straightenFinT ψ V1 V' t x) t :=
  (eLi n).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_straighten_time_all hV hV' hθ hψ hψc (finToProd n x) t)

/-- Off the two endpoints of the window, `∂_tΦ_cl = straightenClT`. -/
theorem hasDerivAt_straightenCl_time (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {t₀ τ : ℝ} (hτ : 0 ≤ τ) (x : Fin (n + 1) → ℝ) {t : ℝ}
    (h1 : t ≠ t₀ - τ) (h2 : t ≠ t₀ + τ) :
    HasDerivAt (fun s => straightenCl ψ V1 V' t₀ τ s x) (straightenClT ψ V1 V' t₀ τ t x) t := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · -- left of the window: frozen at `t₀ − τ`
    have hev : (fun s => straightenCl ψ V1 V' t₀ τ s x) =ᶠ[𝓝 t]
        fun _ => straightenFin ψ V1 V' (t₀ - τ) x := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      have : tclamp t₀ τ s = t₀ - τ := by
        unfold tclamp; exact max_eq_left ((min_le_left _ _).trans (le_of_lt hs))
      simp [straightenCl, this]
    have hT : straightenClT ψ V1 V' t₀ τ t x = 0 := by
      simp only [straightenClT, mem_Ioo]
      split_ifs with h
      · linarith [h.1]
      · rfl
    rw [hT]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq hev
  rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
  · -- inside the window
    have hev : (fun s => straightenCl ψ V1 V' t₀ τ s x) =ᶠ[𝓝 t]
        fun s => straightenFin ψ V1 V' s x := by
      filter_upwards [Ioo_mem_nhds hgt hlt2] with s hs
      simp [straightenCl, tclamp_of_mem (Ioo_subset_Icc_self hs)]
    have hT : straightenClT ψ V1 V' t₀ τ t x = straightenFinT ψ V1 V' t x := by
      simp only [straightenClT]
      split_ifs with h
      · rfl
      · exact absurd ⟨hgt, hlt2⟩ h
    rw [hT]
    exact (hasDerivAt_straightenFin_time hV hV' hθ hψ hψc x t).congr_of_eventuallyEq hev
  · -- right of the window: frozen at `t₀ + τ`
    have hev : (fun s => straightenCl ψ V1 V' t₀ τ s x) =ᶠ[𝓝 t]
        fun _ => straightenFin ψ V1 V' (t₀ + τ) x := by
      filter_upwards [Ioi_mem_nhds hgt2] with s hs
      have : tclamp t₀ τ s = t₀ + τ := by
        unfold tclamp
        rw [min_eq_right hs.le]; exact max_eq_right (by linarith)
      simp [straightenCl, this]
    have hT : straightenClT ψ V1 V' t₀ τ t x = 0 := by
      simp only [straightenClT, mem_Ioo]
      split_ifs with h
      · linarith [h.2]
      · rfl
    rw [hT]
    exact (hasDerivAt_const t _).congr_of_eventuallyEq hev

theorem ae_fst_ne {d : ℕ} (c : ℝ) : ∀ᵐ z : ℝ × (Fin d → ℝ), z.1 ≠ c := by
  have h : volume (({c} : Set ℝ) ×ˢ (univ : Set (Fin d → ℝ))) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; simp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with z hz
  intro hzc
  exact hz ⟨hzc, mem_univ _⟩

/-- (h7) `∂_tΦ_cl = straightenClT` almost everywhere. -/
theorem ae_hasDerivAt_straightenCl_time (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) {t₀ τ : ℝ} (hτ : 0 ≤ τ) :
    ∀ᵐ z : ℝ × (Fin (n + 1) → ℝ),
      HasDerivAt (fun s => straightenCl ψ V1 V' t₀ τ s z.2) (straightenClT ψ V1 V' t₀ τ z.1 z.2)
        z.1 := by
  filter_upwards [ae_fst_ne (d := n + 1) (t₀ - τ), ae_fst_ne (d := n + 1) (t₀ + τ)]
    with z h1 h2
  exact hasDerivAt_straightenCl_time hV hV' hθ hψ hψc hτ z.2 h1 h2

/-- (h8) Measurability of `straightenClT`. -/
theorem measurable_straightenClT (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (t₀ τ : ℝ) :
    Measurable fun z : ℝ × (Fin (n + 1) → ℝ) => straightenClT ψ V1 V' t₀ τ z.1 z.2 := by
  have hT : Measurable fun z : ℝ × (Fin (n + 1) → ℝ) => straightenFinT ψ V1 V' z.1 z.2 :=
    (finToProd n).symm.continuous.measurable.comp
      ((measurable_straightenT hV hV' hθ hψ hψc).comp
        (measurable_fst.prodMk ((finToProd n).continuous.measurable.comp measurable_snd)))
  exact Measurable.ite (measurableSet_Ioo.preimage measurable_fst) hT measurable_const

/-- (h9) `‖straightenClT‖ ≤ ‖e⁻¹‖ H_S` on `{|x₀| ≤ 1}`. -/
theorem norm_straightenClT_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t₀ τ t : ℝ) {x : Fin (n + 1) → ℝ}
    (hx : |x 0| ≤ 1) :
    ‖straightenClT ψ V1 V' t₀ τ t x‖ ≤ finToProdInvNorm n * straightenTimeLip ψ θ H := by
  have h0 : 0 ≤ finToProdInvNorm n * straightenTimeLip ψ θ H :=
    mul_nonneg finToProdInvNorm_nonneg (straightenTimeLip_nonneg hH)
  unfold straightenClT
  split_ifs
  · refine (norm_finToProd_symm_le _).trans (mul_le_mul_of_nonneg_left ?_
      finToProdInvNorm_nonneg)
    exact norm_straightenT_le hV hV' hθ hH hψ hψc (X := finToProd n x) hx t
  · simpa using h0

/-- The normal component: `Φ_cl(t, x)₀ = x₀ (1 + E_ψ V¹(t̂, |x₀|, y))`. -/
theorem straightenCl_zero (t₀ τ t : ℝ) (x : Fin (n + 1) → ℝ) :
    straightenCl ψ V1 V' t₀ τ t x 0 =
      x 0 * (1 + scaleMollify ψ V1 (tclamp t₀ τ t) |x 0| (finToProd n x).2) := by
  have h := straighten_fst (ψ := ψ) (V1 := V1) (V' := V') (tclamp t₀ τ t) (finToProd n x)
  rw [finToProd_fst] at h
  rw [← h]
  rfl

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
