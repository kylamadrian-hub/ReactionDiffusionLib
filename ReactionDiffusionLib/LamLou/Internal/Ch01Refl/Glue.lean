/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.HyperplaneReflection
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weak derivatives of continuous functions across a hyperplane (internal)

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `ℓ` a
continuous linear functional and `ν` a vector with `ℓ ν = 1`. If `g` is continuous on an open set
`O`, `h` is locally integrable on `O`, and `h` is the weak derivative of `g` in a direction `w` on
`O ∩ {ℓ ≠ 0}`, then `h` is the weak derivative of `g` in the direction `w` on all of `O`
(`hasWeakLineDerivOn_glue`). No condition on `w` is needed: continuity of `g` across the
hyperplane `{ℓ = 0}` removes the boundary layer.

The proof tests against `χ_m φ` with the even cut-off `χ_m = θ(((m + 1) ℓ)² − 1)`
(`θ` the smooth transition). The boundary-layer term `∫ φ ∂_w χ_m g` is odd under the reflection
`σ = hdil ℓ ν (-1)`, so it equals half of `∫ ∂_w χ_m (G − G ∘ σ)` with `G = φ g`; the integrand is
`O(m · ω(1/m))` on a slab of measure `O(1/m)` (`measure_slab_le`, by the normal dilation), where
`ω` is the modulus of uniform continuity of `G`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Refl.hasWeakLineDerivOn_glue`

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.4.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Refl

open MeasureTheory Set Filter TopologicalSpace TauCeti Metric
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology ContDiff Distributions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ℓ : E →L[ℝ] ℝ} {ν : E}

/-- The open set `{ℓ ≠ 0}`. -/
def offHyp (ℓ : E →L[ℝ] ℝ) : Opens E :=
  ⟨{y | ℓ y ≠ 0}, isOpen_ne_fun ℓ.continuous continuous_const⟩

/-- The even cut-off `θ(((m + 1) ℓ)² − 1)`: zero where `((m + 1) ℓ)² ≤ 1`, one where
`((m + 1) ℓ)² ≥ 2`. -/
def ecut (ℓ : E →L[ℝ] ℝ) (m : ℕ) (y : E) : ℝ :=
  Real.smoothTransition ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1)

/-- The derivative of the cut-off in the direction `w`. -/
def ecutD (ℓ : E →L[ℝ] ℝ) (m : ℕ) (w y : E) : ℝ :=
  deriv Real.smoothTransition ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1) *
    (2 * (((m : ℝ) + 1) * ℓ y) * (((m : ℝ) + 1) * ℓ w))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_ecut (m : ℕ) : ContDiff ℝ ∞ (ecut ℓ m) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul ℓ.contDiff).pow 2).sub contDiff_const)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasLineDerivAt_ecut (m : ℕ) (y w : E) :
    HasLineDerivAt ℝ (ecut ℓ m) (ecutD ℓ m w y) y w := by
  have h1 : HasDerivAt (fun s : ℝ => (((m : ℝ) + 1) * ℓ (y + s • w)) ^ 2 - 1)
      (2 * (((m : ℝ) + 1) * ℓ y) * (((m : ℝ) + 1) * ℓ w)) 0 := by
    have hl : HasDerivAt (fun s : ℝ => ((m : ℝ) + 1) * ℓ (y + s • w))
        (((m : ℝ) + 1) * ℓ w) 0 := by
      have : (fun s : ℝ => ((m : ℝ) + 1) * ℓ (y + s • w)) =
          fun s => ((m : ℝ) + 1) * ℓ y + s * (((m : ℝ) + 1) * ℓ w) := by
        funext s; simp [map_add, map_smul]; ring
      rw [this]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (((m : ℝ) + 1) * ℓ w)).const_add
        (((m : ℝ) + 1) * ℓ y)
    have := (hl.pow 2).sub_const 1
    simpa using this
  have h2 := (Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num)
    ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1)
  have ha0 : (((m : ℝ) + 1) * ℓ (y + (0 : ℝ) • w)) ^ 2 - 1 = (((m : ℝ) + 1) * ℓ y) ^ 2 - 1 := by
    simp
  have h2' : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1))
      ((((m : ℝ) + 1) * ℓ (y + (0 : ℝ) • w)) ^ 2 - 1) := by
    rw [ha0]; exact h2.hasDerivAt
  have h3 := h2'.comp (0 : ℝ) h1
  unfold HasLineDerivAt ecut ecutD
  simpa [Function.comp_def] using h3

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ecut_eq_zero {m : ℕ} {y : E} (hy : (((m : ℝ) + 1) * ℓ y) ^ 2 ≤ 1) : ecut ℓ m y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_ecut_le (m : ℕ) (y : E) : ‖ecut ℓ m y‖ ≤ 1 := by
  unfold ecut
  rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tsupport_ecut_subset (m : ℕ) : tsupport (ecut ℓ m) ⊆ {y | ℓ y ≠ 0} := by
  have hcl : IsClosed {y : E | 1 ≤ (((m : ℝ) + 1) * ℓ y) ^ 2} :=
    isClosed_le continuous_const ((continuous_const.mul ℓ.continuous).pow 2)
  have hsub : tsupport (ecut ℓ m) ⊆ {y : E | 1 ≤ (((m : ℝ) + 1) * ℓ y) ^ 2} := by
    refine closure_minimal (fun y hy => ?_) hcl
    by_contra h
    exact hy (ecut_eq_zero (le_of_lt (not_le.1 h)))
  intro y hy h0
  have := hsub hy
  simp only [mem_ofPred_eq, h0, mul_zero] at this
  norm_num at this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem eventually_ecut_eq_one {y : E} (hy : ℓ y ≠ 0) : ∀ᶠ m : ℕ in atTop, ecut ℓ m y = 1 := by
  have hpos : 0 < ℓ y ^ 2 := by positivity
  have h : Tendsto (fun m : ℕ => (((m : ℝ) + 1) ^ 2) * ℓ y ^ 2) atTop atTop :=
    Tendsto.atTop_mul_const hpos (tendsto_pow_atTop (two_ne_zero) |>.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  filter_upwards [h.eventually_ge_atTop 2] with m hm
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ecutD_hdil_neg (hℓν : ℓ ν = 1) (m : ℕ) (w y : E) :
    ecutD ℓ m w (hdil ℓ ν (-1) y) = -ecutD ℓ m w y := by
  simp only [ecutD, ell_hdil hℓν]
  ring_nf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_ecutD_le {B : ℝ} (hB : ∀ τ, ‖deriv Real.smoothTransition τ‖ ≤ B) (m : ℕ) (w y : E) :
    |ecutD ℓ m w y| ≤ 4 * B * ((m : ℝ) + 1) * |ℓ w| ∧
      (ecutD ℓ m w y ≠ 0 → |ℓ y| ≤ 2 / ((m : ℝ) + 1)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  by_cases h2 : 2 < (((m : ℝ) + 1) * ℓ y) ^ 2
  · have h0 : ecutD ℓ m w y = 0 := by
      simp [ecutD, Real.smoothTransition.deriv_of_one_lt (by linarith : 1 <
        (((m : ℝ) + 1) * ℓ y) ^ 2 - 1)]
    refine ⟨by rw [h0, abs_zero]; positivity, fun h => absurd h0 h⟩
  push Not at h2
  have hab : |((m : ℝ) + 1) * ℓ y| ≤ 2 := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    calc Real.sqrt ((((m : ℝ) + 1) * ℓ y) ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hab' : ((m : ℝ) + 1) * |ℓ y| ≤ 2 := by rwa [abs_mul, abs_of_pos hm] at hab
  refine ⟨?_, fun _ => ?_⟩
  · have hd := hB ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1)
    rw [Real.norm_eq_abs] at hd
    simp only [ecutD, abs_mul, abs_two, abs_of_pos hm]
    calc |deriv Real.smoothTransition ((((m : ℝ) + 1) * ℓ y) ^ 2 - 1)| *
          (2 * (((m : ℝ) + 1) * |ℓ y|) * (((m : ℝ) + 1) * |ℓ w|))
        ≤ B * (2 * 2 * (((m : ℝ) + 1) * |ℓ w|)) := by gcongr
      _ = 4 * B * ((m : ℝ) + 1) * |ℓ w| := by ring
  · rw [le_div_iff₀ hm]; linarith

/-! ### The slab estimate -/

variable (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The bounded "slab cylinder" `{‖y − ℓ y ν‖ ≤ ρ, |ℓ y| ≤ 1}`. -/
def slabCyl (ℓ : E →L[ℝ] ℝ) (ν : E) (ρ : ℝ) : Set E :=
  {y | ‖y - ℓ y • ν‖ ≤ ρ ∧ |ℓ y| ≤ 1}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slabCyl_subset (ρ : ℝ) : slabCyl ℓ ν ρ ⊆ closedBall 0 (ρ + ‖ν‖) := by
  intro y ⟨h1, h2⟩
  rw [mem_closedBall, dist_zero_right]
  calc ‖y‖ = ‖(y - ℓ y • ν) + ℓ y • ν‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - ℓ y • ν‖ + |ℓ y| * ‖ν‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul]; exact norm_add_le _ _
    _ ≤ ρ + 1 * ‖ν‖ := by gcongr
    _ = ρ + ‖ν‖ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem isClosed_slabCyl (ρ : ℝ) : IsClosed (slabCyl ℓ ν ρ) :=
  (isClosed_le (continuous_id.sub (ℓ.continuous.smul continuous_const)).norm continuous_const).inter
    (isClosed_le (continuous_abs.comp ℓ.continuous) continuous_const)

omit [BorelSpace E] in
theorem measure_slabCyl_ne_top (ρ : ℝ) : μ (slabCyl ℓ ν ρ) ≠ ⊤ :=
  ((measure_mono (slabCyl_subset ρ)).trans_lt measure_closedBall_lt_top).ne

/-- **Slab estimate.** `μ (B̄_R ∩ {|ℓ| ≤ τ}) ≤ τ μ (slabCyl ℓ ν (R (1 + ‖ℓ‖ ‖ν‖)))`. -/
theorem measure_slab_le (hℓν : ℓ ν = 1) {R τ : ℝ} (hτ : 0 < τ) :
    μ (closedBall 0 R ∩ {y | |ℓ y| ≤ τ}) ≤
      ENNReal.ofReal τ * μ (slabCyl ℓ ν (R * (1 + ‖ℓ‖ * ‖ν‖))) := by
  have hsub : closedBall 0 R ∩ {y | |ℓ y| ≤ τ} ⊆
      hdil ℓ ν τ⁻¹ ⁻¹' slabCyl ℓ ν (R * (1 + ‖ℓ‖ * ‖ν‖)) := by
    intro y ⟨hy, hyτ⟩
    rw [mem_closedBall, dist_zero_right] at hy
    simp only [mem_ofPred_eq] at hyτ
    refine ⟨?_, ?_⟩
    · rw [ell_hdil hℓν]
      have : hdil ℓ ν τ⁻¹ y - (τ⁻¹ * ℓ y) • ν = y - ℓ y • ν := by
        rw [hdil_apply]; module
      rw [this]
      calc ‖y - ℓ y • ν‖ ≤ ‖y‖ + ‖ℓ y • ν‖ := norm_sub_le _ _
        _ ≤ ‖y‖ + ‖ℓ‖ * ‖y‖ * ‖ν‖ := by
            rw [norm_smul]; gcongr; exact ℓ.le_opNorm y
        _ ≤ R + ‖ℓ‖ * R * ‖ν‖ := by gcongr
        _ = R * (1 + ‖ℓ‖ * ‖ν‖) := by ring
    · rw [ell_hdil hℓν, abs_mul, abs_inv, abs_of_pos hτ]
      rw [inv_mul_le_iff₀ hτ]; linarith
  refine (measure_mono hsub).trans (le_of_eq ?_)
  rw [← Measure.map_apply (hdil ℓ ν τ⁻¹).continuous.measurable
    (isClosed_slabCyl _).measurableSet, map_hdil μ hℓν (inv_ne_zero hτ.ne'), inv_inv,
    abs_of_pos hτ]
  rfl

/-! ### Gluing -/

/-- **Gluing a weak derivative across a hyperplane.** If `g` is continuous on the open set `O`,
`h` is locally integrable on `O`, and `h` is the weak derivative of `g` in the direction `w` on
`O ∩ {ℓ ≠ 0}`, then it is the weak derivative of `g` in the direction `w` on `O`. -/
theorem hasWeakLineDerivOn_glue (hℓν : ℓ ν = 1) [CompleteSpace F] {O : Opens E} {g h : E → F}
    {w : E} (hgc : ContinuousOn g O) (hh : LocallyIntegrableOn h O μ)
    (hW : HasWeakLineDerivOn μ (O ⊓ offHyp ℓ) g h w) : HasWeakLineDerivOn μ O g h w := by
  have hgl : LocallyIntegrableOn g O μ := hgc.locallyIntegrableOn O.isOpen.measurableSet
  refine (hasWeakLineDerivOn_iff hgl hh).2 fun φ hφ hφc hφO => ?_
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  set φ' : 𝓓(O, ℝ) := ⟨φ, hφ, hφc, hφO⟩
  have I1 : Integrable (fun y => lineDeriv ℝ φ y w • g y) μ :=
    integrable_lineDeriv_smul_of_locallyIntegrableOn hgl φ' w
  have I3 : Integrable (fun y => φ y • h y) μ := φ'.integrable_smul hh
  set G : E → F := fun y => φ y • g y with hG
  have hGc : Continuous G := (hφ.continuous.continuousOn.smul hgc).continuous_of_tsupport_subset
    O.isOpen ((tsupport_smul_subset_left _ _).trans hφO)
  have hGcs : HasCompactSupport G := hφc.smul_right
  set σ : E →L[ℝ] E := hdil ℓ ν (-1) with hσ
  have hσσ : ∀ y, σ (σ y) = y := fun y => by
    rw [hσ, hdil_hdil hℓν]; norm_num [hdil_one]
  have hGσc : Continuous fun y => G (σ y) := hGc.comp σ.continuous
  have hGσcs : HasCompactSupport fun y => G (σ y) :=
    hGcs.comp_homeomorph (hdilEquiv hℓν (by norm_num : (-1 : ℝ) ≠ 0)).toHomeomorph
  -- the identity tested against `ecut m * φ`
  have hD (m : ℕ) : Continuous (ecutD ℓ m w) := by
    have hdst : Continuous (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
    unfold ecutD
    fun_prop
  have I2 (m : ℕ) : Integrable (fun y => ecutD ℓ m w y • G y) μ :=
    ((hD m).smul hGc).integrable_of_hasCompactSupport hGcs.smul_left
  have I1' (m : ℕ) : Integrable (fun y => ecut ℓ m y • (lineDeriv ℝ φ y w • g y)) μ := by
    refine I1.bdd_smul 1 (contDiff_ecut m).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => norm_ecut_le m y)
  have I3' (m : ℕ) : Integrable (fun y => ecut ℓ m y • (φ y • h y)) μ :=
    I3.bdd_smul 1 (contDiff_ecut m).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y => norm_ecut_le m y)
  have key (m : ℕ) : (∫ y, ecut ℓ m y • (lineDeriv ℝ φ y w • g y) ∂μ) +
      ∫ y, ecutD ℓ m w y • G y ∂μ = -∫ y, ecut ℓ m y • (φ y • h y) ∂μ := by
    have hθs : tsupport (ecut ℓ m * φ) ⊆ ((O ⊓ offHyp ℓ : Opens E) : Set E) := by
      intro y hy
      exact ⟨hφO (tsupport_mul_subset_right hy),
        tsupport_ecut_subset m (tsupport_mul_subset_left hy)⟩
    let θ : 𝓓(O ⊓ offHyp ℓ, ℝ) := ⟨ecut ℓ m * φ, (contDiff_ecut m).mul hφ, hφc.mul_left, hθs⟩
    have hθ := hW.integral_lineDeriv_smul_eq_neg_integral_smul θ
    have hcoe : ((θ : 𝓓(O ⊓ offHyp ℓ, ℝ)) : E → ℝ) = ecut ℓ m * φ := by
      simp [θ, TestFunction.coe_mk]
    have hld (y : E) : lineDeriv ℝ (ecut ℓ m * φ) y w =
        ecut ℓ m y * lineDeriv ℝ φ y w + ecutD ℓ m w y * φ y := by
      have he := ((contDiff_ecut (ℓ := ℓ) m).differentiable (by simp) y)
      have h3 := (he.hasFDerivAt.mul (hφd y).hasFDerivAt).hasLineDerivAt w
      have h4 : lineDeriv ℝ (ecut ℓ m) y w = ecutD ℓ m w y := (hasLineDerivAt_ecut m y w).lineDeriv
      rw [he.lineDeriv_eq_fderiv] at h4
      rw [h3.lineDeriv, (hφd y).lineDeriv_eq_fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul, h4]
      ring
    simp only [hcoe, hld, Pi.mul_apply] at hθ
    rw [← integral_add (I1' m) (I2 m)]
    convert hθ using 2
    · funext y; simp only [hG, smul_smul, add_smul]
    · congr 1; funext y; rw [smul_smul]
  -- limits of the two outer integrals
  have hae : ∀ᵐ y ∂μ, ℓ y ≠ 0 := by
    have h0 := measure_ell_eq_zero μ hℓν
    rw [ae_iff]; simpa using h0
  have hlim {f : E → F} (hf : Integrable f μ) :
      Tendsto (fun m : ℕ => ∫ y, ecut ℓ m y • f y ∂μ) atTop (𝓝 (∫ y, f y ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun m => (contDiff_ecut m).continuous.aestronglyMeasurable.smul hf.aestronglyMeasurable)
      hf.norm (fun m => Eventually.of_forall fun y => ?_) (hae.mono fun y hy => ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_ecut_le m y)
    · exact tendsto_const_nhds.congr' <| (eventually_ecut_eq_one hy).mono fun m hm => by
        simp [hm]
  -- the boundary layer
  have h2 : Tendsto (fun m : ℕ => ∫ y, ecutD ℓ m w y • G y ∂μ) atTop (𝓝 0) := by
    obtain ⟨B, hB⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    obtain ⟨R₁, hR₁⟩ := hGcs.isCompact.isBounded.subset_closedBall 0
    set Rk : ℝ := max R₁ 0 * (1 + ‖σ‖) with hRk
    have hRk0 : 0 ≤ Rk := by positivity
    set Sv : ℝ := (μ (slabCyl ℓ ν (Rk * (1 + ‖ℓ‖ * ‖ν‖)))).toReal with hSv
    have hSv0 : 0 ≤ Sv := ENNReal.toReal_nonneg
    -- symmetrisation
    have hsym (m : ℕ) : ∫ y, ecutD ℓ m w y • G y ∂μ =
        (1 / 2 : ℝ) • ∫ y, ecutD ℓ m w y • (G y - G (σ y)) ∂μ := by
      have hcv : ∫ y, ecutD ℓ m w y • G y ∂μ = ∫ y, ecutD ℓ m w (σ y) • G (σ y) ∂μ := by
        have := setIntegral_comp_hdil μ hℓν (by norm_num : (-1 : ℝ) ≠ 0)
          (fun y => ecutD ℓ m w y • G y) univ
        simpa using this.symm
      have hneg : ∫ y, ecutD ℓ m w (σ y) • G (σ y) ∂μ =
          -∫ y, ecutD ℓ m w y • G (σ y) ∂μ := by
        rw [← integral_neg]; congr 1; funext y; rw [hσ, ecutD_hdil_neg hℓν, neg_smul]
      have I4 : Integrable (fun y => ecutD ℓ m w y • G (σ y)) μ :=
        ((hD m).smul hGσc).integrable_of_hasCompactSupport hGσcs.smul_left
      simp_rw [smul_sub]
      rw [integral_sub (I2 m) I4]
      have : ∫ y, ecutD ℓ m w y • G y ∂μ = -∫ y, ecutD ℓ m w y • G (σ y) ∂μ := by
        rw [hcv, hneg]
      rw [this]; module
    rw [Metric.tendsto_atTop]
    intro ε hε
    set ε' : ℝ := ε / (2 * (8 * B * (|ℓ w| + 1) * (Sv + 1) + 1)) with hε'
    have hε'0 : 0 < ε' := by positivity
    obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
      (hGcs.uniformContinuous_of_continuous hGc) ε' hε'0
    obtain ⟨N, hN⟩ := exists_nat_gt (4 * ‖ν‖ / δ)
    refine ⟨N, fun m hm => ?_⟩
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmN : 4 * ‖ν‖ / ((m : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ hm0]
      rw [div_lt_iff₀ hδ] at hN
      have : (N : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [norm_nonneg ν]
    set S : Set E := closedBall 0 Rk ∩ {y | |ℓ y| ≤ 2 / ((m : ℝ) + 1)} with hS
    have hSm : MeasurableSet S := measurableSet_closedBall.inter
      (measurableSet_le (continuous_abs.comp ℓ.continuous).measurable measurable_const)
    have hSμ : μ S ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt
      measure_closedBall_lt_top).ne
    set c : ℝ := 4 * B * ((m : ℝ) + 1) * |ℓ w| * ε' with hc
    have hpt : ∀ y, ‖ecutD ℓ m w y • (G y - G (σ y))‖ ≤ S.indicator (fun _ => c) y := by
      intro y
      obtain ⟨hD1, hD2⟩ := abs_ecutD_le (ℓ := ℓ) hB m w y
      by_cases hd0 : ecutD ℓ m w y = 0
      · rw [hd0, zero_smul, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) y
      have hyl := hD2 hd0
      by_cases hyR : y ∈ closedBall (0 : E) Rk
      · rw [indicator_of_mem (show y ∈ S from ⟨hyR, hyl⟩), norm_smul, Real.norm_eq_abs, hc]
        have hdist : dist y (σ y) < δ := by
          have : y - σ y = (2 * ℓ y) • ν := by rw [hσ, hdil_apply]; module
          rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_mul, abs_two]
          calc 2 * |ℓ y| * ‖ν‖ ≤ 2 * (2 / ((m : ℝ) + 1)) * ‖ν‖ := by gcongr
            _ = 4 * ‖ν‖ / ((m : ℝ) + 1) := by ring
            _ < δ := hmN
        have := hunif hdist
        rw [dist_eq_norm] at this
        exact mul_le_mul hD1 this.le (norm_nonneg _) (by positivity)
      · have hy1 : G y = 0 := by
          by_contra hne
          exact hyR (closedBall_subset_closedBall (by
            rw [hRk]; nlinarith [norm_nonneg σ, le_max_left R₁ 0, le_max_right R₁ 0])
            (hR₁ (subset_tsupport _ hne)))
        have hy2 : G (σ y) = 0 := by
          by_contra hne
          apply hyR
          have h1 := hR₁ (subset_tsupport _ hne)
          rw [mem_closedBall, dist_zero_right] at h1 ⊢
          calc ‖y‖ = ‖σ (σ y)‖ := by rw [hσσ]
            _ ≤ ‖σ‖ * ‖σ y‖ := σ.le_opNorm _
            _ ≤ ‖σ‖ * max R₁ 0 := by gcongr; exact h1.trans (le_max_left _ _)
            _ ≤ Rk := by rw [hRk]; nlinarith [norm_nonneg σ, le_max_right R₁ 0]
        rw [hy1, hy2, sub_zero, smul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) y
    have hint : ‖∫ y, ecutD ℓ m w y • (G y - G (σ y)) ∂μ‖ ≤ c * (μ S).toReal := by
      refine (norm_integral_le_of_norm_le
        ((integrableOn_const hSμ).integrable_indicator hSm)
        (Eventually.of_forall hpt)).trans (le_of_eq ?_)
      · rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm, measureReal_def]
    have hslab : (μ S).toReal ≤ 2 / ((m : ℝ) + 1) * Sv := by
      have h := measure_slab_le μ hℓν (R := Rk) (by positivity : (0 : ℝ) < 2 / ((m : ℝ) + 1))
      have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_slabCyl_ne_top μ _)) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h'
    rw [dist_zero_right, hsym, norm_smul]
    calc ‖(1 / 2 : ℝ)‖ * ‖∫ y, ecutD ℓ m w y • (G y - G (σ y)) ∂μ‖
        ≤ 1 * (c * (2 / ((m : ℝ) + 1) * Sv)) := by
          gcongr
          · norm_num
          · exact hint.trans (mul_le_mul_of_nonneg_left hslab (by positivity))
      _ = 8 * B * |ℓ w| * Sv * ε' := by rw [hc]; field_simp; ring
      _ ≤ (8 * B * (|ℓ w| + 1) * (Sv + 1) + 1) * ε' := by
          gcongr; nlinarith [mul_nonneg hB0 hSv0, mul_nonneg (mul_nonneg hB0 hSv0)
            (abs_nonneg (ℓ w)), abs_nonneg (ℓ w)]
      _ = ε / 2 := by rw [hε']; field_simp
      _ < ε := by linarith
  have hl := (hlim I1).add h2
  rw [add_zero] at hl
  exact tendsto_nhds_unique (hl.congr key) (hlim I3).neg

end ReactionDiffusionLib.LamLou.Internal.Ch01Refl

end
