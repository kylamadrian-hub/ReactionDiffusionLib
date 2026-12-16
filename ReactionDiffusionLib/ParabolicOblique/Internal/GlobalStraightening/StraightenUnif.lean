/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.StraightenGlobal
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.GlobalExtensionBound

/-!
# The straightening map: one chart radius and one time window for all base points

Under `V¹, V′_j ∈ M_θ(K, L, H)`, `θ ≥ ½`, `1 + V¹ ≥ c > 0` and a
`C²` probability kernel `ψ`, there are `r ∈ (0, 1/3]`, `τ > 0` and constants `K′, L′, M′, H′`
such that for **every** base point `(t₀, y₀)` the globally modified, time-frozen straightening
map `straightenGlob ψ V1 V' r τ t₀ y₀` is an `IsC11Family` with these constants
and each `Φ̃(t, ·)` is a homeomorphism of `ℝ^{n+1}` (`exists_isC11Family_straightenGlob`).
It agrees with the straightening map `straightenFin` on `|t − t₀| ≤ τ`, `|x − x₀| ≤ r`
(`straightenGlob_eq`); its spatial derivative agrees on `|t − t₀| ≤ τ`, `|x − x₀| < r`
(`straightenGlobD_eq`), and its time derivative on `|t − t₀| < τ`, `|x − x₀| ≤ r`
(`straightenGlobT_eq`). It preserves the sign of the normal coordinate
(`straightenGlob_zero_pos_iff`).

Proof: feed `ChangeOfVariables.isC11Family_globalExt` with `A = A₀(t₀, y₀)`; the smallness
`‖D_xΦ − A₀‖ ≤ ε` on the cylinder comes from the uniform Lipschitz bound of `D_xΦ` (size `r`)
and the Hölder bound `‖V(t) − V(t₀)‖ ≤ H|t − t₀|^θ` (size `τ^θ`); `‖A₀⁻¹‖ ≤ ‖e⁻¹‖‖e‖(1 + K_V/c)`
uniformly.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Metric ChangeOfVariables
open scoped NNReal

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {θ K L H : ℝ}

theorem norm_boundaryValue_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hK : 0 ≤ K) (t : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖((V1 (t, y), toEuc fun j => V' j (t, y)) : ℝ × EuclideanSpace ℝ (Fin n))‖ ≤
      (1 + toEucNorm n) * K := by
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Real.norm_eq_abs]
    exact (hV.abs_le _).trans (le_mul_of_one_le_left hK (by linarith))
  · refine (norm_toEuc_le _).trans ?_
    have hf : ‖fun j => V' j (t, y)‖ ≤ K :=
      (pi_norm_le_iff_of_nonneg hK).2 fun j => by
        rw [Real.norm_eq_abs]; exact (hV' j).abs_le _
    calc toEucNorm n * _ ≤ toEucNorm n * K := mul_le_mul_of_nonneg_left hf hT
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hK

theorem straightenA_eq (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    straightenA ψ V1 V' t₀ y₀ = (eLi n).comp
      ((boundaryJac (V1 (t₀, y₀), toEuc fun j => V' j (t₀, y₀))).comp (eL n)) := by
  rw [straightenA, straightenFinD, finToProd_finBdry,
    straightenD_boundary hV hV' hθ hψ hψc hψ1]

/-- `‖A₀⁻¹‖ ≤ ‖e⁻¹‖ (1 + K_V/c) ‖e‖`, uniformly in the base point. -/
theorem norm_le_straightenA (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (hK : 0 ≤ K) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ q, c ≤ 1 + V1 q) (t₀ : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (v : Fin (n + 1) → ℝ) :
    ‖v‖ ≤ finToProdInvNorm n * (1 + (1 + toEucNorm n) * K / c) * finToProdNorm n *
      ‖straightenA ψ V1 V' t₀ y₀ v‖ := by
  set w : ℝ × EuclideanSpace ℝ (Fin n) := (V1 (t₀, y₀), toEuc fun j => V' j (t₀, y₀))
  have hw := norm_le_boundaryJac (v := w) hc0 (hc (t₀, y₀))
    (norm_boundaryValue_le hV hV' hK t₀ y₀) (eL n v)
  rw [straightenA_eq hV hV' hθ hψ hψc hψ1]
  set Av := (eLi n).comp ((boundaryJac w).comp (eL n)) v
  have h1 : ‖v‖ ≤ finToProdInvNorm n * ‖eL n v‖ := by
    have := norm_finToProd_symm_le (eL n v)
    simpa using this
  have h2 : ‖boundaryJac w (eL n v)‖ ≤ finToProdNorm n * ‖Av‖ := by
    have := norm_finToProd_le Av
    simpa [Av] using this
  have hI := finToProdInvNorm_nonneg (n := n)
  have hE := finToProdNorm_nonneg (n := n)
  have hc1 : 0 ≤ 1 + (1 + toEucNorm n) * K / c := by
    have hT : 0 ≤ toEucNorm n := norm_nonneg _
    positivity
  calc ‖v‖ ≤ finToProdInvNorm n * ((1 + (1 + toEucNorm n) * K / c) *
        (finToProdNorm n * ‖Av‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left (hw.trans
          (mul_le_mul_of_nonneg_left h2 hc1)) hI)
    _ = _ := by ring

theorem norm_straightenA_le (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (hK : 0 ≤ K) (t₀ : ℝ)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ‖straightenA ψ V1 V' t₀ y₀‖ ≤
      finToProdInvNorm n * (1 + (1 + toEucNorm n) * K) * finToProdNorm n := by
  rw [straightenA_eq hV hV' hθ hψ hψc hψ1]
  refine (norm_conj_le _).trans ?_
  have hI := finToProdInvNorm_nonneg (n := n)
  have hE := finToProdNorm_nonneg (n := n)
  gcongr
  exact (norm_boundaryJac_le _).trans (by linarith [norm_boundaryValue_le hV hV' hK t₀ y₀])

/-- **Uniform straightening.** One chart radius `r`, one time window `τ` and one set of
`IsC11Family` constants serve every base point `(t₀, y₀)`; each `Φ̃(t, ·)` is a
homeomorphism. -/
theorem exists_isC11Family_straightenGlob (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {c : ℝ}
    (hc0 : 0 < c) (hc : ∀ q, c ≤ 1 + V1 q) :
    ∃ r τ : ℝ, 0 < r ∧ r ≤ 1 / 3 ∧ 0 < τ ∧ ∃ (K' L' : ℝ≥0) (M' H' : ℝ),
      ∀ t₀ (y₀ : EuclideanSpace ℝ (Fin n)),
        IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
          (straightenGlobT ψ V1 V' r τ t₀ y₀) K' L' M' H' ∧
        ∀ t, ∃ e : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ),
          ∀ x, e x = straightenGlob ψ V1 V' r τ t₀ y₀ t x := by
  have hθ0 : 0 < θ := by linarith
  have hψ' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hK : 0 ≤ K := hV.nonneg_K
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  have hI := finToProdInvNorm_nonneg (n := n)
  have hE := finToProdNorm_nonneg (n := n)
  obtain ⟨C, hC0, hC1, hC2⟩ := exists_unitBump_bounds (d := n + 1)
  obtain ⟨K₂, hK₂, hlip⟩ := exists_lip_straightenClD hV hV' hθ hH hL hψ hψc
  set a := finToProdInvNorm n * (1 + (1 + toEucNorm n) * K / c) * finToProdNorm n with ha_def
  have ha : 0 ≤ a := by positivity
  set Q := a * (1 + 3 * C) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set η := 1 / (4 * (Q + 1)) with hη
  have hη0 : 0 < η := by positivity
  set Cb := finToProdInvNorm n * ((1 + toEucNorm n) * H) * finToProdNorm n with hCb
  have hCb0 : 0 ≤ Cb := by positivity
  set r := min (1 / 3 : ℝ) (η / (3 * K₂ + 1)) with hr_def
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr3 : r ≤ 1 / 3 := min_le_left _ _
  set τ := (η / (Cb + 1)) ^ θ⁻¹ with hτ_def
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos (by positivity) _
  have hτθ : τ ^ θ = η / (Cb + 1) := Real.rpow_inv_rpow (by positivity) hθ0.ne'
  set ε := K₂ * (3 * r) + Cb * τ ^ θ with hε_def
  have hε0 : 0 ≤ ε := by positivity
  have hεr : K₂ * (3 * r) ≤ η := by
    have h1 : r ≤ η / (3 * K₂ + 1) := min_le_right _ _
    have h2 : K₂ * (3 * r) ≤ 3 * K₂ * (η / (3 * K₂ + 1)) := by nlinarith
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hετ : Cb * τ ^ θ ≤ η := by
    rw [hτθ, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have hsmall : a * ((1 + 3 * C) * ε) < 1 := by
    have h1 : a * ((1 + 3 * C) * ε) = Q * ε := by ring
    rw [h1]
    have h2 : Q * ε ≤ Q * (2 * η) := mul_le_mul_of_nonneg_left (by linarith) hQ0
    have h3 : Q * (2 * η) < 1 := by
      rw [hη]; field_simp; nlinarith
    linarith
  set Ht := finToProdInvNorm n * straightenTimeLip ψ θ H
  have hHt : 0 ≤ Ht := mul_nonneg hI (straightenTimeLip_nonneg hH)
  set M' := finToProdInvNorm n * (1 + (1 + toEucNorm n) * K) * finToProdNorm n +
    (1 + 3 * C) * ε
  refine ⟨r, τ, hr0, hr3, hτ0, (K₂ + 5 * C * ε * r⁻¹ + (1 + 3 * C) * ε * r⁻¹).toNNReal,
    (a / (1 - a * ((1 + 3 * C) * ε))).toNNReal, M', Ht, fun t₀ y₀ => ?_⟩
  set x₀ := finBdry y₀
  have hx0 : ∀ x ∈ ball x₀ (3 * r), |x 0| ≤ 1 := fun x hx =>
    (abs_zero_le_of_mem_ball hx).le.trans (by linarith)
  have hx₀0 : |x₀ 0| ≤ 1 := by simp [x₀, finBdry_zero]
  have hAeq : straightenClD ψ V1 V' t₀ τ t₀ x₀ = straightenA ψ V1 V' t₀ y₀ := by
    rw [straightenClD, tclamp_of_mem ⟨by linarith, by linarith⟩, straightenA]
  have h1' : ∀ t, ∀ x ∈ ball x₀ (3 * r),
      HasFDerivAt (straightenCl ψ V1 V' t₀ τ t) (straightenClD ψ V1 V' t₀ τ t x) x :=
    fun t x _ => hasFDerivAt_straightenCl hV hV' hθ0 hψ' hψc hψ1 t₀ τ t x
  have hA' := norm_le_straightenA hV hV' hθ0 hψ' hψc hψ1 hK hc0 hc t₀ y₀
  have h2' : ∀ t, ∀ x ∈ ball x₀ (3 * r),
      ‖straightenClD ψ V1 V' t₀ τ t x - straightenA ψ V1 V' t₀ y₀‖ ≤ ε := fun t x hx => by
      rw [← hAeq]
      have h1 := hlip t₀ τ t x x₀ (hx0 x hx) hx₀0
      have h2 := norm_straightenClD_sub_boundary_le hV hV' hθ0 hH hψ' hψc hψ1 (t₀ := t₀)
        hτ0.le y₀ t
      have h3 : ‖x - x₀‖ < 3 * r := by rw [← dist_eq_norm]; exact hx
      calc ‖straightenClD ψ V1 V' t₀ τ t x - straightenClD ψ V1 V' t₀ τ t₀ x₀‖
          ≤ ‖straightenClD ψ V1 V' t₀ τ t x - straightenClD ψ V1 V' t₀ τ t x₀‖ +
            ‖straightenClD ψ V1 V' t₀ τ t x₀ - straightenClD ψ V1 V' t₀ τ t₀ x₀‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ K₂ * (3 * r) + Cb * τ ^ θ := by
            refine add_le_add (h1.trans (mul_le_mul_of_nonneg_left h3.le hK₂))
              (h2.trans (le_of_eq ?_))
            rw [hCb]; ring
  have hfam := isC11Family_globalExt hC0 hC1 hC2 (x₀ := x₀) (r := r) hr0
    (Φ := straightenCl ψ V1 V' t₀ τ) (Φt := straightenClT ψ V1 V' t₀ τ)
    (DΦ := straightenClD ψ V1 V' t₀ τ) (A := straightenA ψ V1 V' t₀ y₀) (a := a) (ε := ε)
    (K := K₂) (H := Ht) ha hε0 hK₂ hHt
    hA' h1' h2'
    (fun t x hx y hy => hlip t₀ τ t x y (hx0 x hx) (hx0 y hy))
    (continuous_straightenClD hV hV' hθ0 hL hψ' hψc t₀ τ).continuousOn
    (fun t => straightenCl_boundary t₀ τ t y₀)
    (fun t t' x hx => norm_straightenCl_sub_time_le hV hV' hθ hH hψ' hψc t₀ τ t t' (hx0 x hx))
    ((ae_hasDerivAt_straightenCl_time hV hV' hθ0 hψ' hψc hτ0.le).mono fun z hz _ => hz)
    (measurable_straightenClT hV hV' hθ0 hψ' hψc t₀ τ)
    (fun t x hx => norm_straightenClT_le hV hV' hθ hH hψ' hψc t₀ τ t (hx0 x hx))
    hsmall
  refine ⟨hfam.mono le_rfl le_rfl
    (add_le_add_left (norm_straightenA_le hV hV' hθ0 hψ' hψc hψ1 hK t₀ y₀) _) le_rfl,
    fun t => exists_homeomorph_globalExt hC0 hC1 hr0 ha hε0 hA' h1' h2'
      (fun t => straightenCl_boundary t₀ τ t y₀) hsmall hfam t⟩

/-- Agreement of `Φ̃` with the straightening map on the cylinder. -/
theorem straightenGlob_eq {r τ t₀ : ℝ} (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ} (hx : dist x (finBdry y₀) ≤ r) :
    straightenGlob ψ V1 V' r τ t₀ y₀ t x = straightenFin ψ V1 V' t x := by
  rw [straightenGlob, globalExt_eq hr t hx, straightenCl,
    tclamp_of_mem ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩]

/-- Agreement of `D_xΦ̃` with `D_xΦ` on the open cylinder. -/
theorem straightenGlobD_eq {r τ t₀ : ℝ} (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ} (hx : dist x (finBdry y₀) < r) :
    straightenGlobD ψ V1 V' r τ t₀ y₀ t x = straightenFinD ψ V1 V' t x := by
  rw [straightenGlobD, globalExtD_eq hr t hx, straightenClD,
    tclamp_of_mem ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩]

/-- Agreement of `∂_tΦ̃` with `∂_tΦ` on the cylinder (open in time). -/
theorem straightenGlobT_eq {r τ t₀ : ℝ} (hr : 0 < r) (y₀ : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : |t - t₀| < τ) {x : Fin (n + 1) → ℝ} (hx : dist x (finBdry y₀) ≤ r) :
    straightenGlobT ψ V1 V' r τ t₀ y₀ t x = straightenFinT ψ V1 V' t x := by
  have hmem : t ∈ Ioo (t₀ - τ) (t₀ + τ) :=
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  rw [straightenGlobT, globalExtT_eq hr t hx, straightenClT]
  simp [hmem]

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
