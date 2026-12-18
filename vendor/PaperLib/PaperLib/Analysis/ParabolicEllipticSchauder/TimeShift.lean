module

public import PaperLib.Analysis.Holder.Equiv
public import TauCeti.Analysis.PDE.Parabolic.Holder.Backward

import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear

/-!
# Parabolic Time-Translation Symmetries and Temporal Exponential Gauge Automorphisms

Building on `TauCeti.ParabolicSpaceTime`, `TauCeti.HolderSpace`, `TauCeti.ParabolicC1HolderSpace`,
and `TauCeti.ParabolicC2HolderSpace`, this module develops isometric time-translation pullbacks
and temporal exponential gauge conjugations on parabolic Hölder spaces over closed space-time slabs:

1. **Parabolic time-translation symmetries**: the isometric shift `ParabolicSpaceTime.timeShift`,
   its closed-slab restriction `ParabolicSpaceTime.slabTimeShift`, and the induced linear isometric
   equivalences `HolderSpace.slabTimeShiftLIE`, `ParabolicC1HolderSpace.timeShiftLIE`, and
   `ParabolicC2HolderSpace.timeShiftLIE`, preserving spatial derivatives and `timeDerivL` with
   positive sign and intertwining `spatialTrace`, `spatialOperatorL`, `parabolicOperatorL`,
   `backwardParabolicOperatorL`, `euclideanParabolicOperatorL`, and
   `euclideanBackwardParabolicOperatorL`.
2. **Temporal exponential gauge conjugation**: the smooth weight
   `ParabolicC2HolderSpace.expTimeWeight` and continuous linear automorphisms
   `HolderSpace.expTimeGaugeCLE` and `ParabolicC2HolderSpace.expTimeGaugeCLE` multiplying pointwise
   by `(x, t) ↦ exp (μ (t - t₀))`, obeying `E₀ = id`, `E_{μ + ν} = E_μ ∘ E_ν`, and `E_μ⁻¹ = E_{-μ}`,
   preserving initial traces at `t₀`, scaling terminal traces at `t₁`, and shifting the zeroth-order
   coefficient by `-μ` on forward operators and `+μ` on backward operators.

## Main declarations

* `TauCeti.ParabolicSpaceTime.timeShift`, `TauCeti.ParabolicSpaceTime.slabTimeShift`,
  `TauCeti.HolderSpace.slabTimeShiftLIE`, `TauCeti.ParabolicC1HolderSpace.timeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.timeShiftLIE`: parabolic time-translation isometries.
* `TauCeti.ParabolicC2HolderSpace.spatialOperatorL_timeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.parabolicOperatorL_timeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.backwardParabolicOperatorL_timeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_timeShiftLIE`,
  `TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_timeShiftLIE`: operator
  conjugation under time translation.
* `TauCeti.HolderSpace.expTimeGaugeCLE`, `TauCeti.ParabolicC2HolderSpace.expTimeWeight`,
  `TauCeti.ParabolicC2HolderSpace.expTimeGaugeCLE`,
  `TauCeti.ParabolicC2HolderSpace.parabolicOperatorL_expTimeGaugeCLE`,
  `TauCeti.ParabolicC2HolderSpace.backwardParabolicOperatorL_expTimeGaugeCLE`,
  `TauCeti.ParabolicC2HolderSpace.euclideanParabolicOperatorL_expTimeGaugeCLE`,
  `TauCeti.ParabolicC2HolderSpace.euclideanBackwardParabolicOperatorL_expTimeGaugeCLE`: temporal
  exponential gauge automorphisms and zeroth-order shift conjugation.
-/

public section

noncomputable section

open Set Metric
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

/-! ### Parabolic Space-Time Time-Translation Isometries -/

namespace ParabolicSpaceTime

section TimeShift

variable {E : Type*} [PseudoEMetricSpace E]

/-- Forward time translation `(x, t) ↦ (x, t + s)` as an isometric equivalence of
`ParabolicSpaceTime E`, with inverse `(x, t) ↦ (x, t - s)`. -/
def timeShift (s : ℝ) : ParabolicSpaceTime E ≃ᵢ ParabolicSpaceTime E where
  toFun p := ofCoords p.space (p.time + s)
  invFun p := ofCoords p.space (p.time - s)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  isometry_toFun p q := by
    rw [edist_ofCoords, edist_eq, edist_dist (p.time + s), edist_dist p.time,
      Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub]

/-- Definitional unfolding of `timeShift s` as `p ↦ ofCoords p.space (p.time + s)`. -/
theorem timeShift_def (s : ℝ) (p : ParabolicSpaceTime E) :
    timeShift s p = ofCoords p.space (p.time + s) := by rfl

/-- `timeShift s` preserves the spatial coordinate of `p`. -/
@[simp, grind =] theorem space_timeShift (s : ℝ) (p : ParabolicSpaceTime E) :
    (timeShift s p).space = p.space := by rw [timeShift_def, space_ofCoords]

/-- `timeShift s` translates the time coordinate of `p` by `+ s`. -/
@[simp, grind =] theorem time_timeShift (s : ℝ) (p : ParabolicSpaceTime E) :
    (timeShift s p).time = p.time + s := by rw [timeShift_def, time_ofCoords]

/-- Action of `timeShift s` on coordinate pairs `ofCoords x t`. -/
@[simp] theorem timeShift_ofCoords (s : ℝ) (x : E) (t : ℝ) :
    timeShift s (ofCoords x t) = ofCoords x (t + s) := by
  rw [timeShift_def, space_ofCoords, time_ofCoords]

/-- The inverse of `timeShift s` is `timeShift (-s)`. -/
@[simp] theorem timeShift_symm (s : ℝ) :
    (timeShift (E := E) s).symm = timeShift (-s) := by
  ext p : 1; change ofCoords p.space (p.time - s) = timeShift (-s) p
  rw [timeShift_def, sub_eq_add_neg]

/-- Zero time shift is the identity isometric equivalence. -/
@[simp] theorem timeShift_zero :
    timeShift (E := E) 0 = IsometryEquiv.refl (ParabolicSpaceTime E) := by
  ext p : 1; change timeShift 0 p = p; apply ParabolicSpaceTime.ext <;> simp

/-- Additive composition law for `timeShift`. -/
@[simp] theorem timeShift_timeShift (s₁ s₂ : ℝ) (p : ParabolicSpaceTime E) :
    timeShift s₁ (timeShift s₂ p) = timeShift (s₁ + s₂) p :=
  ParabolicSpaceTime.ext (by simp) (by simp only [time_timeShift]; ring)

/-- Preimage of the closed slab `E × [a, b]` under `timeShift s` is `E × [a - s, b - s]`. -/
theorem preimage_timeShift_slab (s a b : ℝ) :
    timeShift s ⁻¹' slab (E := E) a b = slab (a - s) (b - s) := by
  ext p; simp only [mem_preimage, mem_slab, time_timeShift, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Forward time translation `(x, t) ↦ (x, t + s)` as an isometric equivalence from the closed
slab `E × [a', b']` onto `E × [a, b]`, where `a' = a - s` and `b' = b - s`. -/
def slabTimeShift (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    slab (E := E) a' b' ≃ᵢ slab (E := E) a b where
  toFun p := ⟨timeShift s p, by
    rw [← mem_preimage, preimage_timeShift_slab, ← ha, ← hb]; exact p.2⟩
  invFun q := ⟨timeShift (-s) q, by
    obtain ⟨hq₁, hq₂⟩ := mem_slab.mp q.2
    rw [mem_slab, time_timeShift, mem_Icc]; subst ha hb; exact ⟨by linarith, by linarith⟩⟩
  left_inv p := Subtype.ext (by
    change timeShift (-s) (timeShift s (p : ParabolicSpaceTime E)) = p
    rw [timeShift_timeShift, neg_add_cancel, timeShift_zero]; rfl)
  right_inv q := Subtype.ext (by
    change timeShift s (timeShift (-s) (q : ParabolicSpaceTime E)) = q
    rw [timeShift_timeShift, add_neg_cancel, timeShift_zero]; rfl)
  isometry_toFun p q := (timeShift s).edist_eq (p : ParabolicSpaceTime E) q

/-- Definitional unfolding of `slabTimeShift s` on a slab point `p`. -/
theorem slabTimeShift_def (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    (p : slab (E := E) a' b') :
    slabTimeShift s ha hb p = ⟨timeShift s p, by
      rw [← mem_preimage, preimage_timeShift_slab, ← ha, ← hb]; exact p.2⟩ := by rfl

/-- Coercion of `slabTimeShift s ha hb p` to `ParabolicSpaceTime E` equals `timeShift s p`. -/
@[simp, grind =] theorem coe_slabTimeShift (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) (p : slab (E := E) a' b') :
    (slabTimeShift s ha hb p : ParabolicSpaceTime E) = timeShift s p := by rfl

/-- Action of `slabTimeShift s` on a slab coordinate pair `slabMk x t`. -/
@[simp, grind =] theorem slabTimeShift_slabMk (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) (x : E) (t : Icc a' b') :
    slabTimeShift s ha hb (slabMk x t) = slabMk x ⟨(t : ℝ) + s, by
      obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ := by
  apply Subtype.ext; apply ParabolicSpaceTime.ext <;> simp

/-- The inverse of `slabTimeShift s` is `slabTimeShift (-s)`. -/
@[simp] theorem slabTimeShift_symm (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    (slabTimeShift (E := E) s ha hb).symm = slabTimeShift (-s) (by linarith) (by linarith) := by
  ext q : 1; apply Subtype.ext
  change timeShift (-s) (q : ParabolicSpaceTime E) = _; rw [coe_slabTimeShift]

end TimeShift

end ParabolicSpaceTime

/-! ### Slab Hölder Time-Shift Equivalences, Stationary Lifts, and Exponential Gauge -/

namespace HolderSpace

open ParabolicSpaceTime

section SlabOperations

variable {α : ℝ≥0} {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linear isometric equivalence between parabolic `α`-Hölder spaces on translated closed slabs
`E × [a, b]` and `E × [a', b']` (`a' = a - s`, `b' = b - s`) via `compIsometryLIE`. -/
def slabTimeShiftLIE (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    HolderSpace α (slab (E := E) a b) F ≃ₗᵢ[ℝ] HolderSpace α (slab (E := E) a' b') F :=
  compIsometryLIE (slabTimeShift s ha hb)

/-- Definitional unfolding of `slabTimeShiftLIE` via `compIsometryLIE`. -/
theorem slabTimeShiftLIE_def (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    slabTimeShiftLIE (α := α) (E := E) (F := F) s ha hb =
      compIsometryLIE (slabTimeShift s ha hb) := by rfl

/-- Pointwise evaluation of `slabTimeShiftLIE s ha hb f` at `p`. -/
@[simp, grind =] theorem slabTimeShiftLIE_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s)
    (f : HolderSpace α (slab (E := E) a b) F) (p : slab (E := E) a' b') :
    slabTimeShiftLIE s ha hb f p = f (slabTimeShift s ha hb p) := by
  rw [slabTimeShiftLIE_def, compIsometryLIE_apply]

/-- Pointwise evaluation of `(slabTimeShiftLIE s ha hb).symm f` at `p`. -/
@[simp, grind =] theorem slabTimeShiftLIE_symm_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s)
    (f : HolderSpace α (slab (E := E) a' b') F) (p : slab (E := E) a b) :
    (slabTimeShiftLIE s ha hb).symm f p =
      f (slabTimeShift (-s) (by linarith) (by linarith) p) := by
  rw [slabTimeShiftLIE_def, compIsometryLIE_symm_apply, slabTimeShift_symm]

/-- The inverse of `slabTimeShiftLIE s` is `slabTimeShiftLIE (-s)`. -/
theorem slabTimeShiftLIE_symm (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s) :
    (slabTimeShiftLIE (α := α) (E := E) (F := F) s ha hb).symm =
      slabTimeShiftLIE (-s) (by linarith) (by linarith) := by ext f p; simp


private theorem exp_mul_time_sub_le {t₀ t₁ : ℝ} (μ : ℝ) {τ : ℝ} (hτ : τ ∈ Icc t₀ t₁) :
    Real.exp (μ * (τ - t₀)) ≤ Real.exp (max 0 (μ * (t₁ - t₀))) := by
  apply Real.exp_le_exp.mpr
  rcases le_or_gt 0 μ with hμ | hμ
  · exact (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hμ).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hμ.le (by linarith [hτ.1])).trans (le_max_left _ _)

private theorem holderWith_exp_time_sub {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ) :
    let M : ℝ≥0 := ⟨Real.exp (max 0 (μ * (t₁ - t₀))), (Real.exp_pos _).le⟩
    HolderWith ((‖μ‖₊ + 2) * M) α
      (fun p : slab (E := E) t₀ t₁ ↦ Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀))) := by
  intro M
  have hbound : ∀ τ ∈ Icc t₀ t₁, Real.exp (μ * (τ - t₀)) ≤ M := fun _ hτ ↦
    exp_mul_time_sub_le μ hτ
  have hlipIcc : LipschitzOnWith (‖μ‖₊ * M)
      (fun τ : ℝ ↦ Real.exp (μ * (τ - t₀))) (Icc t₀ t₁) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun τ _ ↦ by fun_prop)
      (fun τ hτ ↦ ?_) (convex_Icc t₀ t₁)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * (s - t₀)))
        (Real.exp (μ * (τ - t₀)) * (μ * 1)) τ :=
      (((hasDerivAt_id τ).sub_const t₀).const_mul μ).exp
    rw [hd.deriv, mul_one, nnNorm_mul, Real.nnNorm_of_nonneg (Real.exp_pos _).le, mul_comm]
    gcongr; exact hbound τ hτ
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun p _ q _ ↦ ?_)
  rcases le_or_gt (dist p q) 1 with hpq | hpq
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hd0 | hdpos
    · rw [dist_eq_zero.mp hd0.symm, dist_self]; positivity
    · have ht := abs_time_sub_le_dist_of_dist_le_one (p : ParabolicSpaceTime E) q hpq
      have h1 := hlipIcc.dist_le_mul _ (mem_slab.mp p.2) _ (mem_slab.mp q.2)
      rw [Real.dist_eq] at h1
      calc dist (Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)))
            (Real.exp (μ * ((q : ParabolicSpaceTime E).time - t₀)))
          ≤ (‖μ‖₊ * M : ℝ≥0) * dist p q :=
            h1.trans (mul_le_mul_of_nonneg_left ht (NNReal.coe_nonneg _))
        _ ≤ (‖μ‖₊ * M : ℝ≥0) * dist p q ^ (α : ℝ) := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_ge hdpos hpq (NNReal.coe_le_coe.mpr hα)
        _ ≤ (((‖μ‖₊ + 2) * M : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
            push_cast; gcongr; linarith
  · calc dist (Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)))
          (Real.exp (μ * ((q : ParabolicSpaceTime E).time - t₀)))
        ≤ ‖Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀))‖ +
          ‖Real.exp (μ * ((q : ParabolicSpaceTime E).time - t₀))‖ := dist_le_norm_add_norm _ _
      _ ≤ (M : ℝ) + M := add_le_add
          (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hbound _ (mem_slab.mp p.2))
          (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hbound _ (mem_slab.mp q.2))
      _ = (2 * (M : ℝ)) * 1 := by ring
      _ ≤ (((‖μ‖₊ + 2) * M : ℝ≥0) : ℝ) * dist p q ^ (α : ℝ) := by
          push_cast
          refine mul_le_mul ?_ (Real.one_le_rpow hpq.le α.coe_nonneg) zero_le_one (by positivity)
          nlinarith [M.coe_nonneg, norm_nonneg μ]

private def expTimeHolder {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ) :
    HolderSpace α (slab (E := E) t₀ t₁) ℝ :=
  ofBoundedContinuousFunction
    (BoundedContinuousFunction.ofNormedAddCommGroup
      (fun p : slab (E := E) t₀ t₁ ↦ Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)))
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_time.comp continuous_subtype_val).sub continuous_const)))
      (Real.exp (max 0 (μ * (t₁ - t₀))))
      (fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact exp_mul_time_sub_le μ (mem_slab.mp p.2)))
    (by
      rw [BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact (holderWith_exp_time_sub hα μ).memHolder)

@[simp] private theorem expTimeHolder_apply {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ)
    (p : slab (E := E) t₀ t₁) :
    expTimeHolder hα μ p = Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) := by
  rw [expTimeHolder, ofBoundedContinuousFunction_apply,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Continuous `ℝ`-linear equivalence on `HolderSpace α (slab t₀ t₁) F` (`α ≤ 1`) given by
pointwise multiplication by `p ↦ exp (μ (p.time - t₀))`, with inverse parameter `-μ`. -/
def expTimeGaugeCLE {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ) :
    HolderSpace α (slab (E := E) t₀ t₁) F ≃L[ℝ] HolderSpace α (slab (E := E) t₀ t₁) F :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compHolder₂ (expTimeHolder hα μ))
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compHolder₂ (expTimeHolder hα (-μ)))
    (fun f ↦ by
      ext p; simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        expTimeHolder_apply, smul_smul, ← Real.exp_add]
      have hexp : -μ * ((p : ParabolicSpaceTime E).time - t₀) +
          μ * ((p : ParabolicSpaceTime E).time - t₀) = 0 := by ring
      rw [hexp, Real.exp_zero, one_smul])
    (fun f ↦ by
      ext p; simp only [ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.lsmul_apply,
        expTimeHolder_apply, smul_smul, ← Real.exp_add]
      have hexp : μ * ((p : ParabolicSpaceTime E).time - t₀) +
          -μ * ((p : ParabolicSpaceTime E).time - t₀) = 0 := by ring
      rw [hexp, Real.exp_zero, one_smul])

/-- Definitional unfolding of `HolderSpace.expTimeGaugeCLE hα μ f` as a function on the slab. -/
theorem expTimeGaugeCLE_def {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ)
    (f : HolderSpace α (slab (E := E) t₀ t₁) F) :
    (expTimeGaugeCLE hα μ f : slab (E := E) t₀ t₁ → F) = fun p : slab (E := E) t₀ t₁ ↦
      Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) • f p := by
  ext p
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compHolder₂ (expTimeHolder hα μ) f p = _
  simp

/-- Pointwise evaluation of `HolderSpace.expTimeGaugeCLE hα μ f` at `p`. -/
@[simp, grind =] theorem expTimeGaugeCLE_apply {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ)
    (f : HolderSpace α (slab (E := E) t₀ t₁) F) (p : slab (E := E) t₀ t₁) :
    expTimeGaugeCLE hα μ f p = Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) • f p :=
  congrFun (expTimeGaugeCLE_def hα μ f) p

/-- Pointwise evaluation of `(HolderSpace.expTimeGaugeCLE hα μ).symm f` at `p`. -/
@[simp, grind =] theorem expTimeGaugeCLE_symm_apply {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ)
    (f : HolderSpace α (slab (E := E) t₀ t₁) F) (p : slab (E := E) t₀ t₁) :
    (expTimeGaugeCLE hα μ).symm f p =
      Real.exp (-μ * ((p : ParabolicSpaceTime E).time - t₀)) • f p := by
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compHolder₂ (expTimeHolder hα (-μ)) f p = _
  simp

/-- The inverse of `HolderSpace.expTimeGaugeCLE hα μ` is `expTimeGaugeCLE hα (-μ)`. -/
theorem expTimeGaugeCLE_symm {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ : ℝ) :
    (expTimeGaugeCLE (E := E) (F := F) (t₀ := t₀) (t₁ := t₁) hα μ).symm =
      expTimeGaugeCLE hα (-μ) := by ext; simp

/-- At parameter `μ = 0`, `HolderSpace.expTimeGaugeCLE` is the identity equivalence. -/
@[simp] theorem expTimeGaugeCLE_zero {t₀ t₁ : ℝ} (hα : α ≤ 1) :
    expTimeGaugeCLE (α := α) (E := E) (F := F) (t₀ := t₀) (t₁ := t₁) hα 0 =
      ContinuousLinearEquiv.refl ℝ (HolderSpace α (slab (E := E) t₀ t₁) F) := by ext f p; simp

/-- Group law `E_{μ + ν} = E_μ ∘ E_ν` for `HolderSpace.expTimeGaugeCLE`. -/
theorem expTimeGaugeCLE_add {t₀ t₁ : ℝ} (hα : α ≤ 1) (μ ν : ℝ) :
    expTimeGaugeCLE (α := α) (E := E) (F := F) (t₀ := t₀) (t₁ := t₁) hα (μ + ν) =
      (expTimeGaugeCLE hα ν).trans (expTimeGaugeCLE hα μ) := by
  ext f p
  simp only [expTimeGaugeCLE_apply, ContinuousLinearEquiv.trans_apply, smul_smul, ← Real.exp_add]
  congr 2; ring

end SlabOperations

end HolderSpace

/-! ### Order-One Parabolic Hölder Time Shifts and Stationary Embeddings -/

namespace ParabolicC1HolderSpace

open ParabolicSpaceTime

section OrderOne

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section TimeShift

variable {a b a' b' : ℝ}

private def shiftIcc (s : ℝ) (ha : a' = a - s) (hb : b' = b - s) (t : Icc a' b') : Icc a b :=
  ⟨(t : ℝ) + s, by obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩

private theorem lipschitzWith_shiftIcc (s : ℝ) (ha : a' = a - s) (hb : b' = b - s) :
    LipschitzWith 1 (shiftIcc s ha hb) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by simp [shiftIcc, Subtype.dist_eq]

private def shiftAux (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) : ParabolicC1HolderSpace α E F a' b' :=
  mk ((valueL f).compContinuous ⟨_, (slabTimeShift s ha hb).continuous⟩)
    (HolderSpace.slabTimeShiftLIE s ha hb (spatialFDerivL f))
    (fun t x ↦ by simpa [shiftIcc] using f.hasSpatialFDerivAt (shiftIcc s ha hb t) x)
    ((timeEHolderNorm_le_of_lipschitzWith (lipschitzWith_shiftIcc s ha hb)
      fun x t ↦ by simp [shiftIcc]).trans_lt f.timeEHolderNorm_lt_top)

private theorem shiftAux_apply (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) (p : slab (E := E) a' b') :
    shiftAux s ha hb f p = f (slabTimeShift s ha hb p) := by
  rw [shiftAux, mk_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    valueL_apply]

private theorem timeSliceL_shiftAux (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) (x : E) :
    timeSliceL (shiftAux s ha hb f) x =
      HolderSpace.compLipschitzL _ (lipschitzWith_shiftIcc s ha hb) (timeSliceL f x) :=
  HolderSpace.ext fun t ↦ by
    rw [timeSliceL_apply, HolderSpace.compLipschitzL_apply, timeSliceL_apply, shiftAux_apply,
      slabTimeShift_slabMk]; rfl

private theorem norm_shiftAux_le (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) : ‖shiftAux s ha hb f‖ ≤ ‖f‖ := by
  have hT := HolderSpace.norm_compLipschitzL_le_one (α := (1 + α) / 2) (Y := F)
    (lipschitzWith_shiftIcc s ha hb)
  rw [norm_eq, norm_eq f]; gcongr
  · rw [shiftAux, valueL_mk]; exact BoundedContinuousFunction.norm_compContinuous_le _ _
  · rw [shiftAux, spatialFDerivL_mk, LinearIsometryEquiv.norm_map]
  · refine lp.norm_le_of_forall_le (norm_nonneg _) fun x ↦ ?_
    rw [timeSliceL_shiftAux]
    exact ((HolderSpace.compLipschitzL _ _).le_of_opNorm_le hT _).trans
      ((one_mul _).trans_le (lp.norm_apply_le_norm ENNReal.top_ne_zero _ x))

/-- Forward time shift `u ↦ u ∘ slabTimeShift s` as a linear isometric equivalence from
`ParabolicC1HolderSpace α E F a b` onto `ParabolicC1HolderSpace α E F a' b'`
(`a' = a - s`, `b' = b - s`). -/
def timeShiftLIE (s : ℝ) (ha : a' = a - s) (hb : b' = b - s) :
    ParabolicC1HolderSpace α E F a b ≃ₗᵢ[ℝ] ParabolicC1HolderSpace α E F a' b' :=
  LinearIsometryEquiv.ofBounds
    { toFun := shiftAux s ha hb
      invFun := shiftAux (-s) (by linarith) (by linarith)
      map_add' f g := by ext p; simp only [shiftAux_apply, add_apply]
      map_smul' c f := by ext p; simp only [shiftAux_apply, smul_apply, RingHom.id_apply]
      left_inv f := by
        ext p; rw [shiftAux_apply, shiftAux_apply, ← slabTimeShift_symm s ha hb,
          IsometryEquiv.apply_symm_apply]
      right_inv g := by
        ext p; rw [shiftAux_apply, shiftAux_apply]
        have hsymm := (slabTimeShift (E := E) s ha hb).symm_apply_apply p
        rw [slabTimeShift_symm] at hsymm; rw [hsymm] }
    (norm_shiftAux_le s ha hb) (norm_shiftAux_le (-s) (by linarith) (by linarith))

private theorem timeShiftLIE_eq_aux (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) : timeShiftLIE s ha hb f = shiftAux s ha hb f := by rfl

/-- Definitional unfolding of `ParabolicC1HolderSpace.timeShiftLIE` as composition with
`slabTimeShift`. -/
theorem timeShiftLIE_def (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) :
    (timeShiftLIE s ha hb f : slab (E := E) a' b' → F) =
      fun p : slab (E := E) a' b' ↦ f (slabTimeShift s ha hb p) :=
  funext (shiftAux_apply s ha hb f)

/-- Pointwise evaluation of `ParabolicC1HolderSpace.timeShiftLIE s ha hb f` at `p`. -/
@[simp, grind =] theorem timeShiftLIE_apply (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) (p : slab (E := E) a' b') :
    timeShiftLIE s ha hb f p = f (slabTimeShift s ha hb p) := shiftAux_apply s ha hb f p

/-- Pointwise evaluation of `(ParabolicC1HolderSpace.timeShiftLIE s ha hb).symm f` at `p`. -/
@[simp, grind =] theorem timeShiftLIE_symm_apply (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a' b') (p : slab (E := E) a b) :
    (timeShiftLIE s ha hb).symm f p =
      f (slabTimeShift (-s) (by linarith) (by linarith) p) :=
  shiftAux_apply (-s) (by linarith) (by linarith) f p

/-- The inverse of `ParabolicC1HolderSpace.timeShiftLIE s` is `timeShiftLIE (-s)`. -/
theorem timeShiftLIE_symm (s : ℝ) (ha : a' = a - s) (hb : b' = b - s) :
    (timeShiftLIE (α := α) (E := E) (F := F) s ha hb).symm =
      timeShiftLIE (-s) (by linarith) (by linarith) := by ext f p; simp

/-- `spatialFDerivL` intertwines `ParabolicC1HolderSpace.timeShiftLIE` with
`HolderSpace.slabTimeShiftLIE`. -/
@[simp] theorem spatialFDerivL_timeShiftLIE (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) :
    spatialFDerivL (timeShiftLIE s ha hb f) =
      HolderSpace.slabTimeShiftLIE s ha hb (spatialFDerivL f) := by
  rw [timeShiftLIE_eq_aux, shiftAux, spatialFDerivL_mk]

/-- Spatial trace at `t ∈ [a', b']` of `timeShiftLIE s ha hb f` equals `f.spatialTrace (t + s)`. -/
@[simp] theorem spatialTrace_timeShiftLIE (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (f : ParabolicC1HolderSpace α E F a b) (t : Icc a' b') :
    (timeShiftLIE s ha hb f).spatialTrace t = f.spatialTrace ⟨(t : ℝ) + s, by
      obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ := by ext x; simp

/-- Initial trace at `a'` of `timeShiftLIE s ha hb f` equals `f.spatialTrace` at `a`. -/
theorem spatialTrace_timeShiftLIE_left (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (hab : a ≤ b) (f : ParabolicC1HolderSpace α E F a b) :
    (timeShiftLIE s ha hb f).spatialTrace ⟨a', left_mem_Icc.mpr (by linarith)⟩ =
      f.spatialTrace ⟨a, left_mem_Icc.mpr hab⟩ := by
  rw [spatialTrace_timeShiftLIE]; congr 1; ext; dsimp only; linarith

/-- Terminal trace at `b'` of `timeShiftLIE s ha hb f` equals `f.spatialTrace` at `b`. -/
theorem spatialTrace_timeShiftLIE_right (s : ℝ) (ha : a' = a - s) (hb : b' = b - s)
    (hab : a ≤ b) (f : ParabolicC1HolderSpace α E F a b) :
    (timeShiftLIE s ha hb f).spatialTrace ⟨b', right_mem_Icc.mpr (by linarith)⟩ =
      f.spatialTrace ⟨b, right_mem_Icc.mpr hab⟩ := by
  rw [spatialTrace_timeShiftLIE]; congr 1; ext; dsimp only; linarith

end TimeShift

end OrderOne

end ParabolicC1HolderSpace

/-! ### Order-Two Time Shifts, Stationary Splitting, Intertwining, and Exponential Gauge -/

namespace ParabolicC2HolderSpace

open ParabolicSpaceTime

section TimeShift

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Local shortcut for Hessian norm synthesis in second-order operator coefficient spaces. -/
local instance instNormedAddCommGroupHessianShift :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- Local shortcut for scalar operations on Hessians in second-order operator coefficient spaces. -/
local instance instNormedSpaceHessianShift :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

private def shiftAux (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ParabolicC2HolderSpace α E F hab' :=
  mk ((valueL f).compContinuous ⟨_, (slabTimeShift s ha hb).continuous⟩)
    ((spatialFDerivL f).compContinuous ⟨_, (slabTimeShift s ha hb).continuous⟩)
    (HolderSpace.slabTimeShiftLIE s ha hb (spatialSecondFDerivL f))
    (HolderSpace.slabTimeShiftLIE s ha hb (timeDerivL f))
    (fun t x ↦ by
      simpa using f.hasSpatialFDerivAt ⟨(t : ℝ) + s, by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ x)
    (fun t x ↦ by
      simpa using f.hasSpatialSecondFDerivAt ⟨(t : ℝ) + s, by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ x)
    (fun x t ↦ by
      have ht_mem : (t : ℝ) + s ∈ Icc a b := by
        obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩
      have hcomp := HasDerivWithinAt.scomp (t : ℝ)
        (f.hasTimeDerivWithinAt x ⟨(t : ℝ) + s, ht_mem⟩)
        ((hasDerivWithinAt_id (t : ℝ) (Icc a' b')).add_const s)
        (fun τ hτ ↦ by dsimp only [id]; subst ha hb; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
      rw [one_smul] at hcomp; rw [HolderSpace.slabTimeShiftLIE_apply, slabTimeShift_slabMk]
      refine hcomp.congr_of_mem (fun τ hτ ↦ ?_) t.2
      have hτ_mem : τ + s ∈ Icc a b := by
        subst ha hb; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      simp [timeExtension_def, projIcc_of_mem hab'.le hτ, projIcc_of_mem hab.le hτ_mem])

private theorem shiftAux_apply (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab)
    (p : slab (E := E) a' b') :
    shiftAux s ha hb hab' f p = f (slabTimeShift s ha hb p) := by
  rw [shiftAux, mk_apply, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    valueL_apply]

private theorem norm_shiftAux_le (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    ‖shiftAux s ha hb hab' f‖ ≤ ‖f‖ := by
  rw [norm_eq, norm_eq f, shiftAux, valueL_mk, spatialFDerivL_mk, spatialSecondFDerivL_mk,
    timeDerivL_mk, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  gcongr <;> exact BoundedContinuousFunction.norm_compContinuous_le _ _

/-- Forward time translation `u ↦ u ∘ slabTimeShift s` as a linear isometric equivalence from
`ParabolicC2HolderSpace α E F hab` onto `ParabolicC2HolderSpace α E F hab'`
(`a' = a - s`, `b' = b - s`, `hab' : a' < b'`), preserving spatial derivatives and `timeDerivL`
with positive sign. -/
def timeShiftLIE (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') :
    ParabolicC2HolderSpace α E F hab ≃ₗᵢ[ℝ] ParabolicC2HolderSpace α E F hab' :=
  LinearIsometryEquiv.ofBounds
    { toFun := shiftAux s ha hb hab'
      invFun := shiftAux (-s) (by linarith) (by linarith) hab
      map_add' f g := by ext p; simp only [shiftAux_apply, add_apply]
      map_smul' c f := by ext p; simp only [shiftAux_apply, smul_apply, RingHom.id_apply]
      left_inv f := by
        ext p; rw [shiftAux_apply, shiftAux_apply, ← slabTimeShift_symm s ha hb,
          IsometryEquiv.apply_symm_apply]
      right_inv g := by
        ext p; rw [shiftAux_apply, shiftAux_apply]
        have hsymm := (slabTimeShift (E := E) s ha hb).symm_apply_apply p
        rw [slabTimeShift_symm] at hsymm; rw [hsymm] }
    (norm_shiftAux_le s ha hb hab') (norm_shiftAux_le (-s) (by linarith) (by linarith) hab)

private theorem timeShiftLIE_eq_aux (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    timeShiftLIE s ha hb hab' f = shiftAux s ha hb hab' f := by rfl

/-- Definitional unfolding of `ParabolicC2HolderSpace.timeShiftLIE` as composition with
`slabTimeShift`. -/
theorem timeShiftLIE_def (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') (f : ParabolicC2HolderSpace α E F hab) :
    (timeShiftLIE s ha hb hab' f : slab (E := E) a' b' → F) =
      fun p : slab (E := E) a' b' ↦ f (slabTimeShift s ha hb p) :=
  funext (shiftAux_apply s ha hb hab' f)

/-- Pointwise evaluation of `ParabolicC2HolderSpace.timeShiftLIE s ha hb hab' f` at `p`. -/
@[simp, grind =] theorem timeShiftLIE_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a' b') :
    timeShiftLIE s ha hb hab' f p = f (slabTimeShift s ha hb p) :=
  shiftAux_apply s ha hb hab' f p

/-- Pointwise evaluation of `(ParabolicC2HolderSpace.timeShiftLIE s ha hb hab').symm f` at `p`. -/
@[simp, grind =] theorem timeShiftLIE_symm_apply (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab') (p : slab (E := E) a b) :
    (timeShiftLIE (hab := hab) s ha hb hab').symm f p =
      f (slabTimeShift (-s) (by linarith) (by linarith) p) :=
  shiftAux_apply (-s) (by linarith) (by linarith) hab f p

/-- The inverse of `ParabolicC2HolderSpace.timeShiftLIE s` is `timeShiftLIE (-s)`. -/
theorem timeShiftLIE_symm (s : ℝ) {a b a' b' : ℝ} (ha : a' = a - s) (hb : b' = b - s)
    {hab : a < b} (hab' : a' < b') :
    (timeShiftLIE (α := α) (E := E) (F := F) (hab := hab) s ha hb hab').symm =
      timeShiftLIE (-s) (by linarith) (by linarith) hab := by ext f p; simp

/-- Pointwise action of `spatialFDerivL` on a time-shifted `ParabolicC2HolderSpace` function. -/
@[simp] theorem spatialFDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a' b') :
    spatialFDerivL (timeShiftLIE s ha hb hab' f) p =
      spatialFDerivL f (slabTimeShift s ha hb p) := by
  rw [timeShiftLIE_eq_aux, shiftAux, spatialFDerivL_mk,
    BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk]

/-- `spatialSecondFDerivL` intertwines `ParabolicC2HolderSpace.timeShiftLIE` with
`HolderSpace.slabTimeShiftLIE`. -/
@[simp] theorem spatialSecondFDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    spatialSecondFDerivL (timeShiftLIE s ha hb hab' f) =
      HolderSpace.slabTimeShiftLIE s ha hb (spatialSecondFDerivL f) := by
  rw [timeShiftLIE_eq_aux, shiftAux, spatialSecondFDerivL_mk]

/-- Forward time translation preserves `timeDerivL` with positive sign. -/
@[simp] theorem timeDerivL_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    timeDerivL (timeShiftLIE s ha hb hab' f) =
      HolderSpace.slabTimeShiftLIE s ha hb (timeDerivL f) := by
  rw [timeShiftLIE_eq_aux, shiftAux, timeDerivL_mk]

/-- Spatial trace at `t ∈ [a', b']` of `timeShiftLIE s ha hb hab' f` equals `f.spatialTrace` at
`t + s ∈ [a, b]`. -/
@[simp] theorem spatialTrace_timeShiftLIE (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) (t : Icc a' b') :
    (timeShiftLIE s ha hb hab' f).spatialTrace t = f.spatialTrace ⟨(t : ℝ) + s, by
      obtain ⟨h₁, h₂⟩ := t.2; subst ha hb; exact ⟨by linarith, by linarith⟩⟩ := by ext x; simp

/-- Initial trace at `a'` of `timeShiftLIE s ha hb hab' f` equals `f.spatialTrace` at `a`. -/
theorem spatialTrace_timeShiftLIE_left (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    (timeShiftLIE s ha hb hab' f).spatialTrace ⟨a', left_mem_Icc.mpr hab'.le⟩ =
      f.spatialTrace ⟨a, left_mem_Icc.mpr hab.le⟩ := by
  rw [spatialTrace_timeShiftLIE]; congr 1; ext; dsimp only; linarith

/-- Terminal trace at `b'` of `timeShiftLIE s ha hb hab' f` equals `f.spatialTrace` at `b`. -/
theorem spatialTrace_timeShiftLIE_right (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (f : ParabolicC2HolderSpace α E F hab) :
    (timeShiftLIE s ha hb hab' f).spatialTrace ⟨b', right_mem_Icc.mpr hab'.le⟩ =
      f.spatialTrace ⟨b, right_mem_Icc.mpr hab.le⟩ := by
  rw [spatialTrace_timeShiftLIE]; congr 1; ext; dsimp only; linarith

/-- `spatialOperatorL` intertwines `timeShiftLIE` and `HolderSpace.slabTimeShiftLIE`. -/
theorem spatialOperatorL_timeShiftLIE (hα : α ≤ 1) (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (A : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) a b) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F hab) :
    spatialOperatorL (ht := hab') hα
        (HolderSpace.slabTimeShiftLIE s ha hb A)
        (HolderSpace.slabTimeShiftLIE s ha hb B)
        (HolderSpace.slabTimeShiftLIE s ha hb C)
        (timeShiftLIE s ha hb hab' u) =
      HolderSpace.slabTimeShiftLIE s ha hb (spatialOperatorL (ht := hab) hα A B C u) := by
  ext p; simp

/-- `parabolicOperatorL` intertwines `timeShiftLIE` and `HolderSpace.slabTimeShiftLIE` without
sign change. -/
theorem parabolicOperatorL_timeShiftLIE (hα : α ≤ 1) (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (A : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) a b) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F hab) :
    parabolicOperatorL (ht := hab') hα
        (HolderSpace.slabTimeShiftLIE s ha hb A)
        (HolderSpace.slabTimeShiftLIE s ha hb B)
        (HolderSpace.slabTimeShiftLIE s ha hb C)
        (timeShiftLIE s ha hb hab' u) =
      HolderSpace.slabTimeShiftLIE s ha hb (parabolicOperatorL (ht := hab) hα A B C u) := by
  ext p; simp

/-- `backwardParabolicOperatorL` intertwines `timeShiftLIE` and `HolderSpace.slabTimeShiftLIE`
without sign change. -/
theorem backwardParabolicOperatorL_timeShiftLIE (hα : α ≤ 1) (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (A : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) a b) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) a b) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F hab) :
    backwardParabolicOperatorL (ht := hab') hα
        (HolderSpace.slabTimeShiftLIE s ha hb A)
        (HolderSpace.slabTimeShiftLIE s ha hb B)
        (HolderSpace.slabTimeShiftLIE s ha hb C)
        (timeShiftLIE s ha hb hab' u) =
      HolderSpace.slabTimeShiftLIE s ha hb
        (backwardParabolicOperatorL (ht := hab) hα A B C u) := by ext p; simp

end TimeShift

section EuclideanTimeShift

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `euclideanParabolicOperatorL` intertwines `timeShiftLIE` and `HolderSpace.slabTimeShiftLIE`
for scalar Euclidean coefficients. -/
theorem euclideanParabolicOperatorL_timeShiftLIE (hα : α ≤ 1) (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (A : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (B : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (C : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hab) :
    euclideanParabolicOperatorL (ht := hab') hα
        (fun i j ↦ HolderSpace.slabTimeShiftLIE s ha hb (A i j))
        (fun i ↦ HolderSpace.slabTimeShiftLIE s ha hb (B i))
        (HolderSpace.slabTimeShiftLIE s ha hb C)
        (timeShiftLIE s ha hb hab' u) =
      HolderSpace.slabTimeShiftLIE s ha hb
        (euclideanParabolicOperatorL (ht := hab) hα A B C u) := by ext p; simp

/-- `euclideanBackwardParabolicOperatorL` intertwines `timeShiftLIE` and
`HolderSpace.slabTimeShiftLIE` for scalar Euclidean coefficients. -/
theorem euclideanBackwardParabolicOperatorL_timeShiftLIE (hα : α ≤ 1) (s : ℝ) {a b a' b' : ℝ}
    (ha : a' = a - s) (hb : b' = b - s) {hab : a < b} (hab' : a' < b')
    (A : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (B : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (C : HolderSpace α (slab (E := EuclideanSpace ℝ ι) a b) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hab) :
    euclideanBackwardParabolicOperatorL (ht := hab') hα
        (fun i j ↦ HolderSpace.slabTimeShiftLIE s ha hb (A i j))
        (fun i ↦ HolderSpace.slabTimeShiftLIE s ha hb (B i))
        (HolderSpace.slabTimeShiftLIE s ha hb C)
        (timeShiftLIE s ha hb hab' u) =
      HolderSpace.slabTimeShiftLIE s ha hb
        (euclideanBackwardParabolicOperatorL (ht := hab) hα A B C u) := by ext p; simp

end EuclideanTimeShift

/-! ### Temporal Exponential Gauge Conjugation and Non-Vacuity Witnesses -/

section ExpTimeGauge

variable {α : ℝ≥0} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- Local shortcut for Hessian norm synthesis in gauge-conjugated operator spaces. -/
local instance instNormedAddCommGroupHessianGauge :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- Local shortcut for scalar operations on Hessians in gauge-conjugated operator spaces. -/
local instance instNormedSpaceHessianGauge :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance

/-- Smooth temporal exponential weight `p ↦ exp (μ (p.time - t₀))` in
`ParabolicC2HolderSpace α E ℝ ht` (`α ≤ 1`), with vanishing spatial derivatives and
`timeDerivL` equal to `p ↦ μ * exp (μ (p.time - t₀))`. -/
def expTimeWeight (hα : α ≤ 1) (μ : ℝ) : ParabolicC2HolderSpace α E ℝ ht :=
  let w₀ := HolderSpace.expTimeGaugeCLE (E := E) (F := ℝ) (t₀ := t₀) (t₁ := t₁) hα μ
    (HolderSpace.const 1)
  mk w₀.toBoundedContinuousFunction 0 0 (μ • w₀)
    (fun t x ↦ by
      have hfun : (fun y : E ↦ w₀.toBoundedContinuousFunction (slabMk y t)) =
          fun _ ↦ Real.exp (μ * ((t : ℝ) - t₀)) := funext fun y ↦ by simp [w₀]
      rw [hfun]; simpa using hasFDerivAt_const (x := x) (c := Real.exp (μ * ((t : ℝ) - t₀))))
    (fun _ x ↦ by simpa using hasFDerivAt_const (x := x) (c := (0 : E →L[ℝ] ℝ)))
    (fun x t ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (μ * (s - t₀)))
          (μ * Real.exp (μ * ((t : ℝ) - t₀))) t := by
        simpa [mul_comm] using (((hasDerivAt_id (t : ℝ)).sub_const t₀).const_mul μ).exp
      have hval : (μ • w₀) (slabMk x t) = μ * Real.exp (μ * ((t : ℝ) - t₀)) := by simp [w₀]
      rw [hval]; refine hd.hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) t.2
      simp [w₀, timeExtension_def, projIcc_of_mem ht.le hs])

/-- Definitional unfolding of `expTimeWeight hα μ` as `p ↦ exp (μ (p.time - t₀))`. -/
theorem expTimeWeight_def (hα : α ≤ 1) (μ : ℝ) :
    (expTimeWeight (E := E) (ht := ht) hα μ : slab (E := E) t₀ t₁ → ℝ) =
      fun p : slab (E := E) t₀ t₁ ↦ Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) := by
  ext p; rw [expTimeWeight, mk_apply]; simp

/-- Pointwise evaluation of `expTimeWeight hα μ` at `p`. -/
@[simp, grind =] theorem expTimeWeight_apply (hα : α ≤ 1) (μ : ℝ) (p : slab (E := E) t₀ t₁) :
    expTimeWeight (E := E) (ht := ht) hα μ p =
      Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) :=
  congrFun (expTimeWeight_def hα μ) p

/-- The first spatial Fréchet derivative of `expTimeWeight hα μ` vanishes identically. -/
@[simp] theorem spatialFDerivL_expTimeWeight (hα : α ≤ 1) (μ : ℝ) :
    spatialFDerivL (expTimeWeight (E := E) (ht := ht) hα μ) = 0 :=
  spatialFDerivL_mk _ _ _ _ _ _ _

/-- The second spatial Fréchet derivative of `expTimeWeight hα μ` vanishes identically. -/
@[simp] theorem spatialSecondFDerivL_expTimeWeight (hα : α ≤ 1) (μ : ℝ) :
    spatialSecondFDerivL (expTimeWeight (E := E) (ht := ht) hα μ) = 0 :=
  spatialSecondFDerivL_mk _ _ _ _ _ _ _

/-- Pointwise time derivative of `expTimeWeight hα μ` at `p`. -/
@[simp] theorem timeDerivL_expTimeWeight_apply (hα : α ≤ 1) (μ : ℝ) (p : slab (E := E) t₀ t₁) :
    timeDerivL (expTimeWeight (E := E) (ht := ht) hα μ) p =
      μ * Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) := by
  rw [expTimeWeight, timeDerivL_mk]; simp

/-- Continuous `ℝ`-linear equivalence on `ParabolicC2HolderSpace α E F ht` (`α ≤ 1`) multiplying
pointwise by `p ↦ exp (μ (p.time - t₀))`, with inverse given by `-μ`. -/
def expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ) :
    ParabolicC2HolderSpace α E F ht ≃L[ℝ] ParabolicC2HolderSpace α E F ht :=
  ContinuousLinearEquiv.equivOfInverse
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compParabolicC2Holder₂ hα
      (expTimeWeight (E := E) (ht := ht) hα μ))
    ((ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compParabolicC2Holder₂ hα
      (expTimeWeight (E := E) (ht := ht) hα (-μ)))
    (fun u ↦ by
      ext p; simp only [ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.lsmul_apply, expTimeWeight_apply, smul_smul, ← Real.exp_add]
      have hexp : -μ * ((p : ParabolicSpaceTime E).time - t₀) +
          μ * ((p : ParabolicSpaceTime E).time - t₀) = 0 := by ring
      rw [hexp, Real.exp_zero, one_smul])
    (fun u ↦ by
      ext p; simp only [ContinuousLinearMap.compParabolicC2Holder₂_apply,
        ContinuousLinearMap.lsmul_apply, expTimeWeight_apply, smul_smul, ← Real.exp_add]
      have hexp : μ * ((p : ParabolicSpaceTime E).time - t₀) +
          -μ * ((p : ParabolicSpaceTime E).time - t₀) = 0 := by ring
      rw [hexp, Real.exp_zero, one_smul])

private theorem expTimeGaugeCLE_eq_aux (hα : α ≤ 1) (μ : ℝ) (u : ParabolicC2HolderSpace α E F ht) :
    expTimeGaugeCLE hα μ u =
      (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compParabolicC2Holder₂ hα
        (expTimeWeight (E := E) (ht := ht) hα μ) u := by rfl

/-- Definitional unfolding of `ParabolicC2HolderSpace.expTimeGaugeCLE hα μ u` as a function on
the slab. -/
theorem expTimeGaugeCLE_def (hα : α ≤ 1) (μ : ℝ) (u : ParabolicC2HolderSpace α E F ht) :
    (expTimeGaugeCLE hα μ u : slab (E := E) t₀ t₁ → F) = fun p : slab (E := E) t₀ t₁ ↦
      Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) • u p := by
  ext p; rw [expTimeGaugeCLE_eq_aux]; simp

/-- Pointwise evaluation of `ParabolicC2HolderSpace.expTimeGaugeCLE hα μ u` at `p`. -/
@[simp, grind =] theorem expTimeGaugeCLE_apply (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) (p : slab (E := E) t₀ t₁) :
    expTimeGaugeCLE hα μ u p =
      Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) • u p :=
  congrFun (expTimeGaugeCLE_def hα μ u) p

/-- Pointwise evaluation of `(ParabolicC2HolderSpace.expTimeGaugeCLE hα μ).symm u` at `p`. -/
@[simp, grind =] theorem expTimeGaugeCLE_symm_apply (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) (p : slab (E := E) t₀ t₁) :
    (expTimeGaugeCLE hα μ).symm u p =
      Real.exp (-μ * ((p : ParabolicSpaceTime E).time - t₀)) • u p := by
  change (ContinuousLinearMap.lsmul ℝ ℝ (E := F)).compParabolicC2Holder₂ hα
      (expTimeWeight (E := E) (ht := ht) hα (-μ)) u p = _; simp

/-- The inverse of `ParabolicC2HolderSpace.expTimeGaugeCLE hα μ` is `expTimeGaugeCLE hα (-μ)`. -/
theorem expTimeGaugeCLE_symm (hα : α ≤ 1) (μ : ℝ) :
    (expTimeGaugeCLE (E := E) (F := F) (ht := ht) hα μ).symm = expTimeGaugeCLE hα (-μ) := by
  ext u p; simp

/-- At parameter `μ = 0`, `ParabolicC2HolderSpace.expTimeGaugeCLE` is the identity equivalence. -/
@[simp] theorem expTimeGaugeCLE_zero (hα : α ≤ 1) :
    expTimeGaugeCLE (α := α) (E := E) (F := F) (ht := ht) hα 0 =
      ContinuousLinearEquiv.refl ℝ (ParabolicC2HolderSpace α E F ht) := by ext u p; simp

/-- Group law `E_{μ + ν} = E_μ ∘ E_ν` for `ParabolicC2HolderSpace.expTimeGaugeCLE`. -/
theorem expTimeGaugeCLE_add (hα : α ≤ 1) (μ ν : ℝ) :
    expTimeGaugeCLE (α := α) (E := E) (F := F) (ht := ht) hα (μ + ν) =
      (expTimeGaugeCLE hα ν).trans (expTimeGaugeCLE hα μ) := by
  ext u p
  simp only [expTimeGaugeCLE_apply, ContinuousLinearEquiv.trans_apply, smul_smul, ← Real.exp_add]
  congr 2; ring

/-- Pointwise first spatial Fréchet derivative of `expTimeGaugeCLE hα μ u`. -/
@[simp] theorem spatialFDerivL_expTimeGaugeCLE_apply (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) (p : slab (E := E) t₀ t₁) :
    spatialFDerivL (expTimeGaugeCLE hα μ u) p =
      Real.exp (μ * ((p : ParabolicSpaceTime E).time - t₀)) • spatialFDerivL u p := by
  ext v; rw [expTimeGaugeCLE_eq_aux]; simp

/-- `spatialSecondFDerivL` intertwines `ParabolicC2HolderSpace.expTimeGaugeCLE` with
`HolderSpace.expTimeGaugeCLE`. -/
@[simp] theorem spatialSecondFDerivL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) :
    spatialSecondFDerivL (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ (spatialSecondFDerivL u) := by
  ext p v w; rw [expTimeGaugeCLE_eq_aux]; simp

/-- Product rule for `timeDerivL` under `expTimeGaugeCLE hα μ`, shifting `∂ₜ u` by `μ u`. -/
@[simp] theorem timeDerivL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) :
    timeDerivL (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ (timeDerivL u + μ • valueHolderL hα u) := by
  ext p; rw [expTimeGaugeCLE_eq_aux]
  simp only [ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.lsmul_apply, expTimeWeight_apply, timeDerivL_expTimeWeight_apply,
    mul_smul, HolderSpace.expTimeGaugeCLE_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    valueHolderL_apply, smul_add]
  rw [smul_comm]

/-- Spatial trace at `t ∈ [t₀, t₁]` of `expTimeGaugeCLE hα μ u` scales `u.spatialTrace t` by
`exp (μ (t - t₀))`. -/
@[simp] theorem spatialTrace_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) (t : Icc t₀ t₁) :
    (expTimeGaugeCLE hα μ u).spatialTrace t =
      Real.exp (μ * ((t : ℝ) - t₀)) • u.spatialTrace t := by ext x; simp

/-- Initial trace invariance: at `t₀`, `expTimeGaugeCLE hα μ` preserves the spatial trace. -/
theorem spatialTrace_expTimeGaugeCLE_left (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) :
    (expTimeGaugeCLE hα μ u).spatialTrace ⟨t₀, left_mem_Icc.mpr ht.le⟩ =
      u.spatialTrace ⟨t₀, left_mem_Icc.mpr ht.le⟩ := by simp

/-- Terminal trace scaling: at `t₁`, `expTimeGaugeCLE hα μ` scales the spatial trace by
`exp (μ (t₁ - t₀))`. -/
theorem spatialTrace_expTimeGaugeCLE_right (hα : α ≤ 1) (μ : ℝ)
    (u : ParabolicC2HolderSpace α E F ht) :
    (expTimeGaugeCLE hα μ u).spatialTrace ⟨t₁, right_mem_Icc.mpr ht.le⟩ =
      Real.exp (μ * (t₁ - t₀)) • u.spatialTrace ⟨t₁, right_mem_Icc.mpr ht.le⟩ := by simp

/-- Temporal exponential gauge conjugation of `parabolicOperatorL`: multiplying `u` by
`exp (μ (t - t₀))` shifts the zeroth-order operator coefficient `C` by `-μ • id`. -/
theorem parabolicOperatorL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F ht) :
    parabolicOperatorL hα A B C (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ
        (parabolicOperatorL hα A B (C - HolderSpace.const (μ • ContinuousLinearMap.id ℝ F)) u) := by
  ext p
  simp only [parabolicOperatorL_apply, timeDerivL_expTimeGaugeCLE,
    HolderSpace.expTimeGaugeCLE_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    valueHolderL_apply, spatialSecondFDerivL_expTimeGaugeCLE, spatialFDerivL_expTimeGaugeCLE_apply,
    expTimeGaugeCLE_apply, map_smul, smul_sub, smul_add, HolderSpace.sub_apply,
    HolderSpace.const_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.id_apply]
  abel

/-- Gauge-equivalent solvability criterion for `parabolicOperatorL`. -/
theorem parabolicOperatorL_expTimeGaugeCLE_eq_iff (hα : α ≤ 1) (μ : ℝ)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F ht)
    (f : HolderSpace α (slab (E := E) t₀ t₁) F) :
    parabolicOperatorL hα A B C (expTimeGaugeCLE hα μ u) = f ↔
      parabolicOperatorL hα A B (C - HolderSpace.const (μ • ContinuousLinearMap.id ℝ F)) u =
        (HolderSpace.expTimeGaugeCLE hα μ).symm f := by
  rw [parabolicOperatorL_expTimeGaugeCLE]
  exact ((HolderSpace.expTimeGaugeCLE hα μ).toEquiv.eq_symm_apply).symm

/-- Temporal exponential gauge conjugation of `backwardParabolicOperatorL`: multiplying `u` by
`exp (μ (t - t₀))` shifts the zeroth-order operator coefficient `C` to `C + μ • id`. -/
theorem backwardParabolicOperatorL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (A : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] E →L[ℝ] F) →L[ℝ] F))
    (B : HolderSpace α (slab (E := E) t₀ t₁) ((E →L[ℝ] F) →L[ℝ] F))
    (C : HolderSpace α (slab (E := E) t₀ t₁) (F →L[ℝ] F))
    (u : ParabolicC2HolderSpace α E F ht) :
    backwardParabolicOperatorL hα A B C (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ
        (backwardParabolicOperatorL hα A B
          (C + HolderSpace.const (μ • ContinuousLinearMap.id ℝ F)) u) := by
  ext p
  simp only [backwardParabolicOperatorL_apply, timeDerivL_expTimeGaugeCLE,
    HolderSpace.expTimeGaugeCLE_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    valueHolderL_apply, spatialSecondFDerivL_expTimeGaugeCLE, spatialFDerivL_expTimeGaugeCLE_apply,
    expTimeGaugeCLE_apply, map_smul, smul_add, HolderSpace.const_apply, _root_.add_apply,
    _root_.smul_apply, ContinuousLinearMap.id_apply]
  abel

end ExpTimeGauge

section EuclideanExpTimeGauge

variable {α : ℝ≥0} {ι : Type*} [Fintype ι] [DecidableEq ι] {t₀ t₁ : ℝ} {ht : t₀ < t₁}

/-- Euclidean scalar specialization of temporal exponential gauge conjugation: multiplying `u` by
`exp (μ (t - t₀))` shifts the scalar zeroth-order coefficient `c` to `c - μ`. -/
theorem euclideanParabolicOperatorL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanParabolicOperatorL hα a b c (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ
        (euclideanParabolicOperatorL hα a b (c - HolderSpace.const μ) u) := by
  ext p
  set E_val := Real.exp (μ * ((p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - t₀))
  simp only [euclideanParabolicOperatorL_apply, timeDerivL_expTimeGaugeCLE,
    HolderSpace.expTimeGaugeCLE_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    valueHolderL_apply, spatialSecondFDerivL_expTimeGaugeCLE, spatialFDerivL_expTimeGaugeCLE_apply,
    expTimeGaugeCLE_apply, HolderSpace.sub_apply, HolderSpace.const_apply, _root_.smul_apply,
    smul_eq_mul]
  have hA : ∑ i, ∑ j, a i j p *
      (E_val * spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      E_val * ∑ i, ∑ j, a i j p *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hB : ∑ i, b i p * (E_val * spatialFDerivL u p (EuclideanSpace.single i 1)) =
      E_val * ∑ i, b i p * spatialFDerivL u p (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hA, hB]; ring

/-- Gauge-equivalent solvability criterion for `euclideanParabolicOperatorL`. -/
theorem euclideanParabolicOperatorL_expTimeGaugeCLE_eq_iff (hα : α ≤ 1) (μ : ℝ)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht)
    (f : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ) :
    euclideanParabolicOperatorL hα a b c (expTimeGaugeCLE hα μ u) = f ↔
      euclideanParabolicOperatorL hα a b (c - HolderSpace.const μ) u =
        (HolderSpace.expTimeGaugeCLE hα μ).symm f := by
  rw [euclideanParabolicOperatorL_expTimeGaugeCLE]
  exact ((HolderSpace.expTimeGaugeCLE hα μ).toEquiv.eq_symm_apply).symm

/-- Euclidean scalar specialization of backward temporal exponential gauge conjugation: multiplying
`u` by `exp (μ (t - t₀))` shifts the scalar zeroth-order coefficient `c` to `c + μ`. -/
theorem euclideanBackwardParabolicOperatorL_expTimeGaugeCLE (hα : α ≤ 1) (μ : ℝ)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) t₀ t₁) ℝ)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ ht) :
    euclideanBackwardParabolicOperatorL hα a b c (expTimeGaugeCLE hα μ u) =
      HolderSpace.expTimeGaugeCLE hα μ
        (euclideanBackwardParabolicOperatorL hα a b (c + HolderSpace.const μ) u) := by
  ext p
  set E_val := Real.exp (μ * ((p : ParabolicSpaceTime (EuclideanSpace ℝ ι)).time - t₀))
  simp only [euclideanBackwardParabolicOperatorL_apply, timeDerivL_expTimeGaugeCLE,
    HolderSpace.expTimeGaugeCLE_apply, HolderSpace.add_apply, HolderSpace.smul_apply,
    valueHolderL_apply, spatialSecondFDerivL_expTimeGaugeCLE, spatialFDerivL_expTimeGaugeCLE_apply,
    expTimeGaugeCLE_apply, HolderSpace.const_apply, _root_.smul_apply, smul_eq_mul]
  have hA : ∑ i, ∑ j, a i j p *
      (E_val * spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
      E_val * ∑ i, ∑ j, a i j p *
        spatialSecondFDerivL u p (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hB : ∑ i, b i p * (E_val * spatialFDerivL u p (EuclideanSpace.single i 1)) =
      E_val * ∑ i, b i p * spatialFDerivL u p (EuclideanSpace.single i 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hA, hB]; ring

end EuclideanExpTimeGauge

section Witnesses

/-- Active separating witnesses on `EuclideanSpace ℝ (Fin 1) × [0, 1]` exercising both
`timeShiftLIE` and `expTimeGaugeCLE` (`u₁ = expTimeWeight hα 1` has `timeDerivL u₁ ≠ 0`, whereas
`expTimeGaugeCLE hα (-1) u₁` is stationary with `timeDerivL = 0`). -/
theorem exists_timeShift_and_expTimeGauge_witness {α : ℝ≥0} (hα : α ≤ 1) :
    let E := EuclideanSpace ℝ (Fin 1)
    let u₁ : ParabolicC2HolderSpace α E ℝ zero_lt_one :=
      expTimeWeight (E := E) (ht := zero_lt_one) hα 1
    u₁ ≠ 0 ∧ timeDerivL u₁ ≠ 0 ∧
      timeDerivL (expTimeGaugeCLE hα (-1) u₁) = 0 ∧
      (timeShiftLIE (α := α) (E := E) (F := ℝ) 0 (sub_zero 0).symm (sub_zero 1).symm
        zero_lt_one u₁) = u₁ := by
  intro E u₁
  let p₀ : slab (E := E) 0 1 := slabMk 0 ⟨0, left_mem_Icc.mpr zero_le_one⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    have hp : u₁ p₀ = 0 := by rw [h0, zero_apply]
    simp [u₁, p₀] at hp
  · intro hdt
    have hp : timeDerivL u₁ p₀ = 0 := by rw [hdt, HolderSpace.zero_apply]
    simp [u₁, p₀] at hp
  · have hg : expTimeGaugeCLE hα (-1) u₁ = const 1 := by
      ext p
      simp only [u₁, expTimeGaugeCLE_apply, expTimeWeight_apply, const_apply, sub_zero,
        smul_eq_mul, ← Real.exp_add]
      have hexp : -1 * (p : ParabolicSpaceTime E).time +
          1 * (p : ParabolicSpaceTime E).time = 0 := by ring
      rw [hexp, Real.exp_zero]
    rw [hg, timeDerivL_const]
  · ext p; rw [timeShiftLIE_apply]; congr 1; apply Subtype.ext; simp; rfl

end Witnesses

end ParabolicC2HolderSpace

end TauCeti

end
