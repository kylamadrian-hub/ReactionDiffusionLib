/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.RayLemma
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExtT
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.WeakEq
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.StripCond
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero

/-!
# Uniqueness for the half-space model in trace form (block-diagonal coefficients)

Let `Q_T = {t > T, x_k > 0}`
(`neumannCyl k T`, `T ∈ [−∞, ∞)`), `1 < p < ∞`, `λ > 0`, and let `A` be a constant Chapter 4
coefficient with `A^{kj} = A^{jk} = 0` for `j ≠ k`. If `z ∈ W^{1,2}_p(Q_T)` solves
`z_t + A^{ij} D_{ij} z − λz = 0` a.e. in `Q_T` and `D_k z ∈ W̊^{0,1}_p(Q_T)` (the trace form of
the Neumann condition `D_k z = 0` on `{x_k = 0}`), then `z = 0` a.e. in `Q_T`
(`ae_eq_zero_of_trace_blockDiag`).

Proof. `y = D_k z`, extended by zero to `{t ≤ T}`, solves the homogeneous equation weakly in
`Q_T` (`IsW12pSobolev.integral_ux_mul_adjOp`) and, by the `W̊^{0,1}_p` approximants, satisfies the
averaged boundary condition on `{x_k = 0}` (`tendsto_strip_of_approx`). The uniqueness theorem for
the Dirichlet-type weak problem (`ae_eq_zero_of_weak_eq_strip`, `ae_eq_zero_of_weak_eq_strip_T`)
gives `y = 0`, and the ray lemma (`IsW12pSobolev.ae_eq_zero_of_dK`) gives `z = 0`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Chapter 4: the coefficients `IsCh4Coeff`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
open scoped ENNReal

variable {n : ℕ}

/-- The derivative of a differentiable function along the line `s ↦ sliceIncl k s w`. -/
theorem hasDerivAt_sliceIncl {F : ℝ × (Fin (n + 1) → ℝ) → ℂ} (hF : Differentiable ℝ F)
    (k : Fin (n + 1)) (w : ℝ × (Fin n → ℝ)) (r : ℝ) :
    HasDerivAt (fun s => F (sliceIncl k s w))
      (fderiv ℝ F (sliceIncl k r w) ((0 : ℝ), (Pi.single k 1 : Fin (n + 1) → ℝ))) r := by
  set x0 : Fin (n + 1) → ℝ := Fin.insertNth k r w.2
  have hl : HasDerivAt (fun s : ℝ => ((w.1, Function.update x0 k s) : ℝ × (Fin (n + 1) → ℝ)))
      ((0 : ℝ), (Pi.single k 1 : Fin (n + 1) → ℝ)) r :=
    (hasDerivAt_const r w.1).prodMk (hasDerivAt_update x0 k r)
  have h : HasDerivAt (fun s : ℝ => F ((w.1, Function.update x0 k s) : ℝ × (Fin (n + 1) → ℝ)))
      (fderiv ℝ F (w.1, Function.update x0 k r) ((0 : ℝ), (Pi.single k 1 : Fin (n + 1) → ℝ)))
      r :=
    (hF _).hasFDerivAt.comp_hasDerivAt r hl
  have e : (fun s : ℝ => F ((w.1, Function.update x0 k s) : ℝ × (Fin (n + 1) → ℝ))) =
      fun s => F (sliceIncl k s w) := by
    funext s; simp [x0, sliceIncl, Fin.update_insertNth]
  have e2 : ((w.1, Function.update x0 k r) : ℝ × (Fin (n + 1) → ℝ)) = sliceIncl k r w := by
    simp [x0, sliceIncl, Fin.update_insertNth]
  rw [e, e2] at h
  exact h

/-- Smooth functions supported in `Q_T`, and their derivatives, vanish off `Q_T`. -/
theorem eq_zero_of_tsupport_subset {φ : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))}
    (hφ : tsupport φ ⊆ S) {x : ℝ × (Fin (n + 1) → ℝ)} (hx : x ∉ S) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hφ h)

theorem fderiv_eq_zero_of_tsupport_subset {φ : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {S : Set (ℝ × (Fin (n + 1) → ℝ))} (hφ : tsupport φ ⊆ S) {x : ℝ × (Fin (n + 1) → ℝ)}
    (hx : x ∉ S) : fderiv ℝ φ x = 0 := by
  by_contra h
  exact hx (hφ (support_fderiv_subset ℝ (Function.mem_support.2 h)))

section Pieces

variable {p : ℝ≥0∞} {k : Fin (n + 1)} {T : WithBot ℝ}

theorem neumannCyl_subset_halfCyl (k : Fin (n + 1)) (T : WithBot ℝ) :
    neumannCyl k T ⊆ {x : ℝ × (Fin (n + 1) → ℝ) | 0 < x.2 k} :=
  inter_subset_right

/-- Extension by zero from `Q_T` to `{x_k > 0}` keeps `L_p`. -/
theorem memLp_indicator_halfCyl {f : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hf : MemLp f p (volume.restrict (neumannCyl k T))) :
    MemLp ((neumannCyl k T).indicator f) p (volume.restrict {x | 0 < x.2 k}) :=
  ((memLp_indicator_iff_restrict (measurableSet_neumannCyl k T).nullMeasurableSet).2 hf).restrict _

theorem eLpNorm_indicator_halfCyl (f : ℝ × (Fin (n + 1) → ℝ) → ℂ) :
    eLpNorm ((neumannCyl k T).indicator f) p (volume.restrict {x | 0 < x.2 k}) =
      eLpNorm f p (volume.restrict (neumannCyl k T)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_neumannCyl k T).nullMeasurableSet,
    Measure.restrict_restrict (measurableSet_neumannCyl k T),
    inter_eq_left.2 (neumannCyl_subset_halfCyl k T)]

/-- **The averaged boundary condition from `W̊^{0,1}_p(Q_T)`**: the extension by zero of
`h ∈ W̊^{0,1}_p(Q_T)` satisfies the strip condition on `{x_k = 0}`. -/
theorem tendsto_strip_indicator_of_isW01pZero (hp1 : 1 ≤ p) {h : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k T) h) (K : Set (ℝ × (Fin (n + 1) → ℝ))) (hK : IsCompact K) :
    Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x : ℝ × (Fin (n + 1) → ℝ) | 0 < x.2 k} ∩
      (K ∩ {x | x.2 k ≤ 2 * δ}), ‖(neumannCyl k T).indicator h x‖) (𝓝[>] 0) (𝓝 0) := by
  set H := neumannCyl k T
  obtain ⟨hY, hx, φ, hxL, hφ, hc, hcx⟩ := hB
  set e : ℝ × (Fin (n + 1) → ℝ) := ((0 : ℝ), (Pi.single k 1 : Fin (n + 1) → ℝ))
  refine tendsto_strip_of_approx k hp1 (memLp_indicator_halfCyl hY)
    (memLp_indicator_halfCyl (hxL k)) φ
    (fun m x => fderiv ℝ (φ m) x e) (fun m => (hφ m).1.continuous)
    (fun m => ((hφ m).1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (fun m w => eq_zero_of_tsupport_subset (hφ m).2.2 fun h => by
      have := h.2; simp [sliceIncl] at this)
    (fun m w r => hasDerivAt_sliceIncl ((hφ m).1.differentiable (by simp)) k w r)
    ?_ ?_ K hK
  · refine hc.congr fun m => ?_
    rw [← eLpNorm_indicator_halfCyl]
    congr 1
    funext x
    by_cases hxH : x ∈ H
    · simp [H, hxH]
    · simp [H, hxH, eq_zero_of_tsupport_subset (hφ m).2.2 hxH]
  · refine (hcx k).congr fun m => ?_
    rw [← eLpNorm_indicator_halfCyl]
    congr 1
    funext x
    by_cases hxH : x ∈ H
    · simp [H, hxH, e]
    · simp [H, hxH, fderiv_eq_zero_of_tsupport_subset (hφ m).2.2 hxH]

/-- **The weak equation for `D_i z`** (any constant `A`): if `z ∈ W^{1,2}_p(Q_T)` solves
`Lz = 0` in `Q_T`, the extension by zero of `D_i z` satisfies `∫ (D_i z) L*ψ = 0` for test
functions `ψ` supported in `Q_T`. -/
theorem integral_indicator_ux_mul_adjOp (hp1 : 1 ≤ p) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {lam : ℝ} {z zt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {zx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {zxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hz : IsW12pSobolev p (neumannCyl k T) z zt zx zxx)
    (hL : ∀ᵐ x ∂volume.restrict (neumannCyl k T),
      modelOp (fun _ => A) zxx x + zt x - (lam : ℂ) * z x = 0) (i : Fin (n + 1))
    (ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ) (hψ : IsTestR ψ)
    (hψQ : tsupport ψ ⊆ {x : ℝ × (Fin (n + 1) → ℝ) | 0 < x.2 k})
    (hψT : tsupport ψ ⊆ halfSpace (n + 1) T) :
    ∫ x in {x : ℝ × (Fin (n + 1) → ℝ) | 0 < x.2 k},
      (neumannCyl k T).indicator (zx i) x * (adjOp A lam ψ x : ℂ) = 0 := by
  set H := neumannCyl k T
  have hHm : MeasurableSet H := measurableSet_neumannCyl k T
  have hψH : tsupport ψ ⊆ H := subset_inter hψT hψQ
  have e1 : (fun x => H.indicator (zx i) x * (adjOp A lam ψ x : ℂ)) =
      H.indicator fun x => zx i x * (adjOp A lam ψ x : ℂ) := by
    funext x
    by_cases hxH : x ∈ H
    · simp [hxH]
    · simp [hxH]
  rw [e1, setIntegral_indicator hHm, inter_eq_right.2 (neumannCyl_subset_halfCyl k T),
    HalfSpaceOblique.IsW12pSobolev.integral_ux_mul_adjOp hp1 (isOpen_neumannCyl k T) hz A lam
      hψ hψH i, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hL] with x hx
  simp [hx]

/-- The weak uniqueness theorems for both `T = −∞` and finite `T`, with the conclusion on
`Q_T`. -/
theorem ae_eq_zero_of_weak_strip_neumannCyl {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) (hp : 1 < p)
    (hp' : p < ⊤) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA4 : IsCh4Coeff κ fun _ : ℝ => A) (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0)
    {lam : ℝ} (hlam : 0 < lam) {Y : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hY : MemLp Y p (volume.restrict {x | 0 < x.2 k}))
    (hweak : ∀ ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ {x | 0 < x.2 k} →
      tsupport ψ ⊆ halfSpace (n + 1) T → ∫ x in {x | 0 < x.2 k}, Y x * (adjOp A lam ψ x : ℂ) = 0)
    (hstrip : ∀ K : Set (ℝ × (Fin (n + 1) → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in {x | 0 < x.2 k} ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖Y x‖)
        (𝓝[>] 0) (𝓝 0)) :
    Y =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  induction T using WithBot.recBotCoe with
  | bot =>
    have := ae_eq_zero_of_weak_eq_strip hκ hp hp' k hA4 hA hlam hY
      (fun ψ hψ hψQ => hweak ψ hψ hψQ
        (by rw [HalfSpaceOblique.halfSpace_bot]; exact subset_univ _)) hstrip
    rwa [neumannCyl_bot k]
  | coe T =>
    have := ae_eq_zero_of_weak_eq_strip_T hκ hp hp' k hA4 hA hlam T hY hweak hstrip
    rwa [inter_comm] at this

end Pieces

/-- **Uniqueness in trace form, block-diagonal coefficients.** -/
theorem ae_eq_zero_of_trace_blockDiag {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) (k : Fin (n + 1)) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA4 : IsCh4Coeff κ fun _ : ℝ => A) (hA : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0)
    {lam : ℝ} (hlam : 0 < lam) (T : WithBot ℝ) {z zt : ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {zx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {zxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hz : IsW12pSobolev p (neumannCyl k T) z zt zx zxx)
    (hL : ∀ᵐ x ∂volume.restrict (neumannCyl k T),
      modelOp (fun _ => A) zxx x + zt x - (lam : ℂ) * z x = 0)
    (hB : IsW01pZero p (neumannCyl k T) (zx k)) :
    z =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  have hY0 := ae_eq_zero_of_weak_strip_neumannCyl hκ hp hp' hA4 hA hlam
    (memLp_indicator_halfCyl hB.1) (integral_indicator_ux_mul_adjOp hp.le hz hL k)
    (tendsto_strip_indicator_of_isW01pZero hp.le hB)
  have hzx : zx k =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
    filter_upwards [hY0, ae_restrict_mem (measurableSet_neumannCyl k T)] with x hx hxH
    simpa [hxH] using hx
  exact IsW12pSobolev.ae_eq_zero_of_dK hp.le hp'.ne hz hzx

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
