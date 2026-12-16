/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.TheoremAssembly
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.LatticePartition
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.BoundaryValue
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Cover
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Package
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# The lift of the boundary data: interior part and gluing

The interior part `χ g ∈ W̊^{0,1}_p(Q_T)` and the lift from chart-wise lifts.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Interior part of the boundary data: `χ g ∈ W̊^{0,1}_p(Q_T)`
* The lift of the boundary data from chart-wise lifts

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Interior part of the boundary data: `χ g ∈ W̊^{0,1}_p(Q_T)`

Let `Q_T = (T, ∞) × Ω`, `T ∈ [−∞, ∞)`, and let `χ` be a smooth function of `x` alone whose
support is a compact subset of `Ω`. If `h ∈ L_p(Q_T)` has `x`-derivatives `h_x ∈ L_p(Q_T)` in the
sense of smooth approximation (smooth `ψ_n` with `ψ_n → h`, `D_iψ_n → h_{x,i}` in `L_p(Q_T)`;
e.g. `h = g ∈ G(Q_T)`), then `χ h ∈ W̊^{0,1}_p(Q_T)` with derivatives `D_iχ h + χ h_{x,i}`.
The approximants are `θ_j(t) χ(x) ψ_n(t, x)`, where the smooth time windows `θ_j` have compact
support in `(T, ∞)` and converge to `1` there; only spatial derivatives enter `W̊^{0,1}_p`, so the
time cut-off costs nothing.

### Main statements

* `isW01pZeroWith_spaceCut_mul`, `isW01pZero_spaceCut_mul_of_isLiftClassG`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §2.1 (approximation by smooth functions with compact support).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Time windows -/

/-- The lower end of the `j`-th time window for `T ∈ [−∞, ∞)`. -/
noncomputable def winLo (T : WithBot ℝ) (j : ℕ) : ℝ :=
  T.recBotCoe (-((j : ℝ) + 2)) fun T₀ => T₀ + 1 / ((j : ℝ) + 1)

/-- The lower cut-off: `0` for `t ≤ winLo T j`, `1` far to the right of it. -/
noncomputable def winLow (T : WithBot ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  T.recBotCoe (Real.smoothTransition (t + j + 2)) fun T₀ => timeCutJ T₀ j t

/-- The `j`-th time window `θ_j`: smooth, values in `[0, 1]`, supported in
`[winLo T j, j + 2]`, and `θ_j → 1` pointwise on `(T, ∞)`. -/
noncomputable def timeWin (T : WithBot ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  winLow T j t * Real.smoothTransition ((j : ℝ) + 2 - t)

@[simp] theorem winLow_bot (j : ℕ) (t : ℝ) :
    winLow ⊥ j t = Real.smoothTransition (t + j + 2) := rfl

@[simp] theorem winLow_coe (T₀ : ℝ) (j : ℕ) (t : ℝ) :
    winLow (T₀ : WithBot ℝ) j t = timeCutJ T₀ j t := rfl

@[simp] theorem winLo_bot (j : ℕ) : winLo ⊥ j = -((j : ℝ) + 2) := rfl

@[simp] theorem winLo_coe (T₀ : ℝ) (j : ℕ) :
    winLo (T₀ : WithBot ℝ) j = T₀ + 1 / ((j : ℝ) + 1) := rfl

theorem contDiff_winLow (T : WithBot ℝ) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (winLow T j) := by
  induction T using WithBot.recBotCoe with
  | bot =>
    have e : winLow ⊥ j = fun t => Real.smoothTransition (t + j + 2) := rfl
    rw [e]
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).add contDiff_const)
  | coe T₀ =>
    have e : winLow (T₀ : WithBot ℝ) j = timeCutJ T₀ j := rfl
    rw [e]
    exact contDiff_timeCutJ T₀ j

theorem contDiff_timeWin (T : WithBot ℝ) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (timeWin T j) :=
  (contDiff_winLow T j).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem winLow_nonneg (T : WithBot ℝ) (j : ℕ) (t : ℝ) : 0 ≤ winLow T j t := by
  induction T using WithBot.recBotCoe with
  | bot => rw [winLow_bot]; exact Real.smoothTransition.nonneg _
  | coe T₀ => rw [winLow_coe]; exact timeCutJ_nonneg T₀ j t

theorem winLow_le_one (T : WithBot ℝ) (j : ℕ) (t : ℝ) : winLow T j t ≤ 1 := by
  induction T using WithBot.recBotCoe with
  | bot => rw [winLow_bot]; exact Real.smoothTransition.le_one _
  | coe T₀ => rw [winLow_coe]; exact timeCutJ_le_one T₀ j t

theorem timeWin_nonneg (T : WithBot ℝ) (j : ℕ) (t : ℝ) : 0 ≤ timeWin T j t :=
  mul_nonneg (winLow_nonneg T j t) (Real.smoothTransition.nonneg _)

theorem timeWin_le_one (T : WithBot ℝ) (j : ℕ) (t : ℝ) : timeWin T j t ≤ 1 := by
  have h1 := winLow_le_one T j t
  have h2 := winLow_nonneg T j t
  have h3 := Real.smoothTransition.nonneg ((j : ℝ) + 2 - t)
  have h4 := Real.smoothTransition.le_one ((j : ℝ) + 2 - t)
  unfold timeWin
  nlinarith

theorem abs_timeWin_le_one (T : WithBot ℝ) (j : ℕ) (t : ℝ) : |timeWin T j t| ≤ 1 := by
  rw [abs_of_nonneg (timeWin_nonneg T j t)]
  exact timeWin_le_one T j t

theorem lt_winLo (T : WithBot ℝ) (j : ℕ) : T < (winLo T j : WithBot ℝ) := by
  induction T using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe T₀ =>
    rw [winLo_coe]
    exact WithBot.coe_lt_coe.2 (lt_add_of_pos_right _ (by positivity))

theorem timeWin_eq_zero_of_le {T : WithBot ℝ} {j : ℕ} {t : ℝ} (ht : t ≤ winLo T j) :
    timeWin T j t = 0 := by
  unfold timeWin
  convert zero_mul _
  induction T using WithBot.recBotCoe with
  | bot =>
    rw [winLo_bot] at ht
    rw [winLow_bot]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  | coe T₀ =>
    rw [winLo_coe] at ht
    rw [winLow_coe]
    exact timeCutJ_eq_zero ht

theorem timeWin_eq_zero_of_ge {T : WithBot ℝ} {j : ℕ} {t : ℝ} (ht : (j : ℝ) + 2 ≤ t) :
    timeWin T j t = 0 := by
  unfold timeWin
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem tendsto_timeWin {T : WithBot ℝ} {t : ℝ} (ht : T < (t : WithBot ℝ)) :
    Tendsto (fun j : ℕ => timeWin T j t) atTop (𝓝 1) := by
  have hhi : Tendsto (fun j : ℕ => Real.smoothTransition ((j : ℝ) + 2 - t)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt t
    filter_upwards [eventually_ge_atTop N] with j hj
    have : (N : ℝ) ≤ j := by exact_mod_cast hj
    exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
  have hlo : Tendsto (fun j : ℕ => winLow T j t) atTop (𝓝 1) := by
    induction T using WithBot.recBotCoe with
    | bot =>
      simp only [winLow_bot]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (-t)
      filter_upwards [eventually_ge_atTop N] with j hj
      have : (N : ℝ) ≤ j := by exact_mod_cast hj
      exact (Real.smoothTransition.one_of_one_le (by linarith)).symm
    | coe T₀ =>
      simp only [winLow_coe]
      exact tendsto_timeCutJ (WithBot.coe_lt_coe.1 ht)
  simpa [timeWin] using hlo.mul hhi

/-! ### Derivative of a product with a real multiplier -/

/-- `D_v((m)ψ) = (D_v m) ψ + m D_vψ` for a real multiplier `m`. -/
theorem fderiv_ofReal_mul_apply {m : ℝ × (Fin d → ℝ) → ℝ} {ψ : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hm : DifferentiableAt ℝ m z) (hψ : DifferentiableAt ℝ ψ z)
    (v : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun z => (m z : ℂ) * ψ z) z v = (fderiv ℝ m z v : ℂ) * ψ z + (m z : ℂ) *
      fderiv ℝ ψ z v := by
  have hmc : HasFDerivAt (fun z => (m z : ℂ))
      (Complex.ofRealCLM.comp (fderiv ℝ m z)) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z hm.hasFDerivAt
  rw [show (fun z => (m z : ℂ) * ψ z) = (fun z => (m z : ℂ)) * ψ from rfl,
    (hmc.mul hψ.hasFDerivAt).fderiv]
  simp [smul_eq_mul]
  ring

/-- The spatial derivative of `θ(t)χ(x)`: `θ(t) D_iχ(x)`. -/
theorem fderiv_timeSpace_dirX {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ) {χ : (Fin d → ℝ) → ℝ}
    (hχ : Differentiable ℝ χ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun z : ℝ × (Fin d → ℝ) => θ z.1 * χ z.2) z (0, Pi.single i 1) =
      θ z.1 * fderiv ℝ χ z.2 (Pi.single i 1) := by
  have h1 : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => θ z.1)
      ((fderiv ℝ θ z.1).comp (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ))) z :=
    (hθ z.1).hasFDerivAt.comp z (ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)).hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℝ × (Fin d → ℝ) => χ z.2)
      ((fderiv ℝ χ z.2).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) z :=
    (hχ z.2).hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ)).hasFDerivAt
  rw [show (fun z : ℝ × (Fin d → ℝ) => θ z.1 * χ z.2) =
    (fun z : ℝ × (Fin d → ℝ) => θ z.1) * fun z => χ z.2 from rfl, (h1.mul h2).fderiv]
  simp

/-! ### The interior part -/

/-- **`χ h ∈ W̊^{0,1}_p(Q_T)` for a spatial cut-off `χ` with compact support in `Ω`.** -/
theorem isW01pZeroWith_spaceCut_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : WithBot ℝ} {χ : (Fin d → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχΩ : ∀ x ∈ tsupport χ, WithLp.toLp 2 x ∈ Ω)
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict (parabolicCyl Ω T)))
    (hhx : ∀ i, MemLp (hx i) p (volume.restrict (parabolicCyl Ω T)))
    {ψ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hψs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n))
    (hψh : Tendsto (fun n => eLpNorm (ψ n - h) p (volume.restrict (parabolicCyl Ω T)))
      atTop (𝓝 0))
    (hψhx : ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1) -
      hx i z) p (volume.restrict (parabolicCyl Ω T))) atTop (𝓝 0)) :
    IsW01pZeroWith p (parabolicCyl Ω T) (fun z => (χ z.2 : ℂ) * h z)
      (fun i z => (fderiv ℝ χ z.2 (Pi.single i 1) : ℂ) * h z + (χ z.2 : ℂ) * hx i z) := by
  set Q := parabolicCyl Ω T
  set μ := volume.restrict Q
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  -- bounds of `χ` and `Dχ`
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hDχc : ∀ i, Continuous fun x => fderiv ℝ χ x (Pi.single i 1) := fun i =>
    (hχs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDχcs : ∀ i, HasCompactSupport fun x => fderiv ℝ χ x (Pi.single i 1) := fun i =>
    hχc.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)
  obtain ⟨C0, hC0⟩ := hχs.continuous.bounded_above_of_compact_support hχc
  choose C1 hC1 using fun i => (hDχc i).bounded_above_of_compact_support (hDχcs i)
  set C : ℝ := max C0 0 + ∑ i, max (C1 i) 0
  have hC0' : 0 ≤ C := add_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _)
  have hsum : ∀ i, max (C1 i) 0 ≤ ∑ k, max (C1 k) 0 := fun i =>
    Finset.single_le_sum (f := fun k => max (C1 k) 0) (fun k _ => le_max_right _ _)
      (Finset.mem_univ i)
  have hχC : ∀ x, |χ x| ≤ C := fun x => by
    have := hC0 x
    rw [Real.norm_eq_abs] at this
    have h2 := Finset.sum_nonneg (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      le_max_right (C1 k) 0
    linarith [le_max_left C0 0]
  have hDχC : ∀ i x, |fderiv ℝ χ x (Pi.single i 1)| ≤ C := fun i x => by
    have := hC1 i x
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left (C1 i) 0, hsum i, le_max_right C0 0]
  -- measurability
  have hhm : AEStronglyMeasurable h μ := aestronglyMeasurable_of_eLpNorm_ne_top hh.ne
  have hhxm : ∀ i, AEStronglyMeasurable (hx i) μ := fun i =>
    aestronglyMeasurable_of_eLpNorm_ne_top (hhx i).ne
  have hχm : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => ((χ z.2 : ℝ) : ℂ)) μ :=
    (Complex.continuous_ofReal.comp (hχs.continuous.comp continuous_snd)).aestronglyMeasurable
  have hDχm : ∀ i, AEStronglyMeasurable
      (fun z : ℝ × (Fin d → ℝ) => ((fderiv ℝ χ z.2 (Pi.single i 1) : ℝ) : ℂ)) μ := fun i =>
    (Complex.continuous_ofReal.comp ((hDχc i).comp continuous_snd)).aestronglyMeasurable
  -- multiplication by a function bounded by `C`
  have hmulC : ∀ (m : ℝ × (Fin d → ℝ) → ℝ) (f : ℝ × (Fin d → ℝ) → ℂ),
      AEStronglyMeasurable (fun z => (m z : ℂ)) μ → AEStronglyMeasurable f μ →
      (∀ z, |m z| ≤ C) → eLpNorm (fun z => (m z : ℂ) * f z) p μ ≤
        ENNReal.ofReal C * eLpNorm f p μ := by
    intro m f hm hf hmC
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hm.mul hf) (ae_of_all _ fun z => ?_) p
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hmC z) (norm_nonneg _)
  have hmemC : ∀ (m : ℝ × (Fin d → ℝ) → ℝ) (f : ℝ × (Fin d → ℝ) → ℂ),
      AEStronglyMeasurable (fun z => (m z : ℂ)) μ → MemLp f p μ →
      (∀ z, |m z| ≤ C) → MemLp (fun z => (m z : ℂ) * f z) p μ := fun m f hm hf hmC =>
    lt_of_le_of_lt (hmulC m f hm (aestronglyMeasurable_of_eLpNorm_ne_top hf.ne) hmC)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  have hF0 : MemLp (fun z => (χ z.2 : ℂ) * h z) p μ :=
    hmemC (fun z => χ z.2) h hχm hh fun z => hχC z.2
  have hF1 : ∀ i, MemLp (fun z => (fderiv ℝ χ z.2 (Pi.single i 1) : ℂ) * h z) p μ := fun i =>
    hmemC (fun z => fderiv ℝ χ z.2 (Pi.single i 1)) h (hDχm i) hh fun z => hDχC i z.2
  have hF2 : ∀ i, MemLp (fun z => (χ z.2 : ℂ) * hx i z) p μ := fun i =>
    hmemC (fun z => χ z.2) (hx i) hχm (hhx i) fun z => hχC z.2
  -- dominated convergence for the time windows
  set c : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun j z => timeWin T j z.1 - 1 with hc
  have hcc : ∀ j, Continuous (c j) := fun j =>
    ((contDiff_timeWin T j).continuous.comp continuous_fst).sub continuous_const
  have hc1 : ∀ j z, |c j z| ≤ 1 := fun j z => by
    have h0 := timeWin_nonneg T j z.1
    have h1 := timeWin_le_one T j z.1
    rw [abs_le]; constructor <;> simp only [c] <;> linarith
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j => c j z) atTop (𝓝 0) := by
    have hH : ∀ᵐ z ∂volume.restrict (halfSpace d T), z ∈ halfSpace d T :=
      ae_restrict_mem (isOpen_halfSpace d T).measurableSet
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hH] with z hz
    simpa [c] using (tendsto_timeWin hz).sub_const 1
  have hA0 := BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hF0
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have hA1 := fun i => BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp (hF1 i)
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have hA2 := fun i => BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp (hF2 i)
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have hB0 : Tendsto (fun n => ENNReal.ofReal C * eLpNorm (ψ n - h) p μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hψh (Or.inr ENNReal.ofReal_ne_top)
  have hB1 : ∀ i, Tendsto (fun n => ENNReal.ofReal C * eLpNorm (fun z =>
      fderiv ℝ (ψ n) z (0, Pi.single i 1) - hx i z) p μ) atTop (𝓝 0) := fun i => by
    simpa using ENNReal.Tendsto.const_mul (hψhx i) (Or.inr ENNReal.ofReal_ne_top)
  refine isW01pZeroWith_of_approx hF0 (fun i => ?_) fun ε hε => ?_
  · refine lt_of_le_of_lt (eLpNorm_add_le hp1) ?_
    exact ENNReal.add_lt_top.2 ⟨hF1 i, hF2 i⟩
  set δ := ε / 2 / 2 with hδ
  have hδ0 : 0 < δ := ENNReal.half_pos (ENNReal.half_pos hε.ne').ne'
  have hδδ : δ + δ = ε / 2 := ENNReal.add_halves _
  obtain ⟨j, hj0, hj1, hj2⟩ := ((ENNReal.tendsto_nhds_zero.1 hA0 _ hδ0).and
    ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hA1 i) _ hδ0).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hA2 i) _ hδ0))).exists
  obtain ⟨n, hn0, hn1⟩ := ((ENNReal.tendsto_nhds_zero.1 hB0 _ hδ0).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB1 i) _ hδ0)).exists
  set θ := timeWin T j
  have hθd : Differentiable ℝ θ := (contDiff_timeWin T j).differentiable (by simp)
  have hψd : Differentiable ℝ (ψ n) := (hψs n).differentiable (by simp)
  set m : ℝ × (Fin d → ℝ) → ℝ := fun z => θ z.1 * χ z.2 with hm
  have hms : ContDiff ℝ (⊤ : ℕ∞) m :=
    ((contDiff_timeWin T j).comp contDiff_fst).mul (hχs.comp contDiff_snd)
  have hmd : Differentiable ℝ m := hms.differentiable (by simp)
  have hθ1 : ∀ t, |θ t| ≤ 1 := abs_timeWin_le_one T j
  have hmC : ∀ z, |m z| ≤ C := fun z => by
    simp only [m, abs_mul]
    calc |θ z.1| * |χ z.2| ≤ 1 * C :=
          mul_le_mul (hθ1 z.1) (hχC z.2) (abs_nonneg _) zero_le_one
      _ = C := one_mul C
  have hmm : AEStronglyMeasurable (fun z => (m z : ℂ)) μ :=
    (Complex.continuous_ofReal.comp hms.continuous).aestronglyMeasurable
  -- the support of `m` is a compact subset of `Q`
  set S : Set (ℝ × (Fin d → ℝ)) := Icc (winLo T j) ((j : ℝ) + 2) ×ˢ tsupport χ with hS
  have hSc : IsCompact S := isCompact_Icc.prod hχc
  have hmS : tsupport m ⊆ S := by
    refine closure_minimal (fun z hz => ?_) hSc.isClosed
    have hz' : θ z.1 * χ z.2 ≠ 0 := hz
    have hθz : θ z.1 ≠ 0 := left_ne_zero_of_mul hz'
    have hχz : χ z.2 ≠ 0 := right_ne_zero_of_mul hz'
    refine ⟨⟨?_, ?_⟩, subset_tsupport _ hχz⟩
    · by_contra hlt
      exact hθz (timeWin_eq_zero_of_le (not_le.1 hlt).le)
    · by_contra hlt
      exact hθz (timeWin_eq_zero_of_ge (not_le.1 hlt).le)
  have hSQ : S ⊆ Q := fun z hz => by
    refine ⟨?_, hχΩ z.2 hz.2⟩
    exact (lt_winLo T j).trans_le (WithBot.coe_le_coe.2 hz.1.1)
  set A : ℝ × (Fin d → ℝ) → ℂ := fun z => (m z : ℂ) * ψ n z with hA
  have hAs : ContDiff ℝ (⊤ : ℕ∞) A :=
    (Complex.ofRealCLM.contDiff.comp hms).mul (hψs n)
  have hAsupp : tsupport A ⊆ S :=
    (tsupport_mul_subset_left (f := fun z => (m z : ℂ))).trans
      ((tsupport_comp_subset (g := Complex.ofRealCLM) (by simp) m).trans hmS)
  refine ⟨A, hAs, hSc.of_isClosed_subset (isClosed_tsupport _) hAsupp, hAsupp.trans hSQ,
    ?_, fun i => ?_⟩
  · have hsplit : A - (fun z => (χ z.2 : ℂ) * h z) =
        (fun z => (m z : ℂ) * (ψ n - h) z) +
          fun z => (c j z : ℂ) * ((χ z.2 : ℂ) * h z) := by
      funext z; simp only [A, m, c, θ, Pi.sub_apply, Pi.add_apply]; push_cast; ring
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ δ + δ := add_le_add ((hmulC m _ hmm
            ((hψs n).continuous.aestronglyMeasurable.sub hhm) hmC).trans hn0) hj0
      _ ≤ ε := by rw [hδδ]; exact ENNReal.half_le_self
  · have hDA : ∀ z, fderiv ℝ A z (0, Pi.single i 1) =
        ((θ z.1 * fderiv ℝ χ z.2 (Pi.single i 1) : ℝ) : ℂ) * ψ n z +
          (m z : ℂ) * fderiv ℝ (ψ n) z (0, Pi.single i 1) := fun z => by
      rw [fderiv_ofReal_mul_apply (hmd z) (hψd z), fderiv_timeSpace_dirX hθd hχd z i]
    set m' : ℝ × (Fin d → ℝ) → ℝ := fun z => θ z.1 * fderiv ℝ χ z.2 (Pi.single i 1)
    have hm'C : ∀ z, |m' z| ≤ C := fun z => by
      simp only [m', abs_mul]
      calc |θ z.1| * |fderiv ℝ χ z.2 (Pi.single i 1)| ≤ 1 * C :=
            mul_le_mul (hθ1 z.1) (hDχC i z.2) (abs_nonneg _) zero_le_one
        _ = C := one_mul C
    have hm'm : AEStronglyMeasurable (fun z => (m' z : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (((contDiff_timeWin T j).continuous.comp
        continuous_fst).mul ((hDχc i).comp continuous_snd))).aestronglyMeasurable
    have hcm : AEStronglyMeasurable (fun z => (c j z : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (hcc j)).aestronglyMeasurable
    have hDψm : AEStronglyMeasurable (fun z => fderiv ℝ (ψ n) z (0, Pi.single i 1)) μ :=
      (continuous_fderiv_dirX (hψs n) i).aestronglyMeasurable
    have hsplit : (fun z => fderiv ℝ A z (0, Pi.single i 1) -
        ((fderiv ℝ χ z.2 (Pi.single i 1) : ℂ) * h z + (χ z.2 : ℂ) * hx i z)) =
        ((fun z => (m' z : ℂ) * (ψ n - h) z) +
          fun z => (m z : ℂ) * (fderiv ℝ (ψ n) z (0, Pi.single i 1) - hx i z)) +
        ((fun z => (c j z : ℂ) * ((fderiv ℝ χ z.2 (Pi.single i 1) : ℂ) * h z)) +
          fun z => (c j z : ℂ) * ((χ z.2 : ℂ) * hx i z)) := by
      funext z
      simp only [hDA, m', m, c, θ, Pi.sub_apply, Pi.add_apply]
      push_cast; ring
    rw [hsplit]
    have e1 := (hmulC m' _ hm'm ((hψs n).continuous.aestronglyMeasurable.sub hhm) hm'C).trans
      hn0
    have e2 := (hmulC m _ hmm (hDψm.sub (hhxm i)) hmC).trans (hn1 i)
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ (δ + δ) + (δ + δ) := add_le_add
          ((eLpNorm_add_le hp1).trans (add_le_add e1 e2))
          ((eLpNorm_add_le hp1).trans (add_le_add (hj1 i) (hj2 i)))
      _ = ε := by rw [hδδ, ENNReal.add_halves]

/-- **`χ g ∈ W̊^{0,1}_p(Q_T)` for `g ∈ G(Q_T)`** and a smooth spatial cut-off `χ` with compact
support in `Ω`. -/
theorem isW01pZero_spaceCut_mul_of_isLiftClassG {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : WithBot ℝ} {χ : (Fin d → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχΩ : ∀ x ∈ tsupport χ, WithLp.toLp 2 x ∈ Ω)
    {g gt : ℝ × (Fin d → ℝ) → ℂ} {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hg : IsLiftClassG p (parabolicCyl Ω T) g gt gx) :
    IsW01pZero p (parabolicCyl Ω T) (fun z => (χ z.2 : ℂ) * g z) := by
  obtain ⟨hg0, -, hgx, ψ, hψ, hψ0, -, hψx⟩ := hg
  exact (isW01pZeroWith_spaceCut_mul hp1 hp hχs hχc hχΩ hg0 hgx hψ hψ0 hψx).isW01pZero

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The lift of the boundary data from chart-wise lifts

`ObliqueLift p Q β γ` asks, for every `g ∈ G(Q)`, for some `w ∈ W^{1,2}_p(Q)` with
`Bw − g ∈ W̊^{0,1}_p(Q)`. This section reduces it on `Q_T = (T, ∞) × Ω` to lifts of the localised
data `η_x g`, `x` in a finite chart cover of `∂Ω`:
* `obliqueLift_of_local` (any `Q`): if `W̊((1 − Σ_j η_j) g)` and every `η_j g` has a lift, then
  `g` has a lift (`w = Σ_j w_j`);
* `obliqueLift_parabolicCyl_of_local`: on `Q_T`, with `1 − Σ_j η_j = χ` on `Q_T` for a smooth
  spatial `χ` with compact support in `Ω`; the interior part is
  `isW01pZero_spaceCut_mul_of_isLiftClassG`;
* `exists_lift_partition`: such `χ` and `η_x` (`C²`, supported in the chart neighbourhoods
  `W x`) exist for every finite open cover of `∂Ω`;
* `ChartLift`: the chart-wise lift property on one chart neighbourhood;
* `obliqueLift_of_chartLift`: the combination for the cover of `exists_finite_flatPair_cover`.

The chart-wise lifts (`η_x g` for `x ∈ s`) remain an explicit hypothesis.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 and Lemma 9.3.1 (lift of the boundary data; localisation by a partition of unity).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Gluing of local lifts (any `Q`).** -/
theorem obliqueLift_of_local {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {ι : Type*} (s : Finset ι)
    (η : ι → ℝ × (Fin d → ℝ) → ℝ)
    (hloc : ∀ j ∈ s, ∀ g gt gx, IsLiftClassG p Q g gt gx → ∃ w wt wx wxx,
      IsW12pSobolev p Q w wt wx wxx ∧
        IsW01pZero p Q (fun z => obliqueOpB β γ w wx z - (η j z : ℂ) * g z))
    (hint : ∀ g gt gx, IsLiftClassG p Q g gt gx →
      IsW01pZero p Q (fun z => ((1 - ∑ j ∈ s, η j z : ℝ) : ℂ) * g z)) :
    ObliqueLift p Q β γ := by
  classical
  intro g gt gx hg
  have hl : ∀ j, ∃ w wt : ℝ × (Fin d → ℝ) → ℂ, ∃ wx : Fin d → ℝ × (Fin d → ℝ) → ℂ,
      ∃ wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ, j ∈ s → (IsW12pSobolev p Q w wt wx wxx ∧
        IsW01pZero p Q (fun z => obliqueOpB β γ w wx z - (η j z : ℂ) * g z)) := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨w, wt, wx, wxx, h⟩ := hloc j hj g gt gx hg
      exact ⟨w, wt, wx, wxx, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, fun h => absurd h hj⟩
  choose w wt wx wxx hw using hl
  refine ⟨∑ j ∈ s, w j, ∑ j ∈ s, wt j, ∑ j ∈ s, wx j, ∑ j ∈ s, wxx j,
    isW12pSobolev_finsetSum s fun j hj => (hw j hj).1, ?_⟩
  have h1 := Flatten.IsW01pZero.finset_sum s fun j hj => (hw j hj).2
  have h2 := h1.sub (hint g gt gx hg)
  convert h2 using 1
  funext z
  have hB : ∀ (U : ι → ℝ × (Fin d → ℝ) → ℂ) (Ux : ι → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      obliqueOpB β γ (∑ j ∈ s, U j) (∑ j ∈ s, Ux j) z = ∑ j ∈ s, obliqueOpB β γ (U j) (Ux j) z :=
    fun U Ux => by
      simp only [obliqueOpB, Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  rw [hB]
  simp only [Pi.sub_apply]
  push_cast
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- **Gluing on `Q_T`**: the interior part is handled by a smooth spatial cut-off `χ` with
compact support in `Ω`, `χ + Σ_j η_j = 1` on `Q_T`. -/
theorem obliqueLift_parabolicCyl_of_local {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {T : WithBot ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {ι : Type*} (s : Finset ι)
    (η : ι → (Fin d → ℝ) → ℝ) {χ : (Fin d → ℝ) → ℝ}
    (hχs : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hχΩ : ∀ x ∈ tsupport χ, WithLp.toLp 2 x ∈ Ω)
    (hsum : ∀ y, WithLp.toLp 2 y ∈ Ω → χ y + ∑ j ∈ s, η j y = 1)
    (hloc : ∀ j ∈ s, ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx → ∃ w wt wx wxx,
      IsW12pSobolev p (parabolicCyl Ω T) w wt wx wxx ∧
        IsW01pZero p (parabolicCyl Ω T)
          (fun z => obliqueOpB β γ w wx z - (η j z.2 : ℂ) * g z)) :
    ObliqueLift p (parabolicCyl Ω T) β γ := by
  refine obliqueLift_of_local s (fun j z => η j z.2) hloc fun g gt gx hg => ?_
  have h := isW01pZero_spaceCut_mul_of_isLiftClassG hp1 hp hχs hχc hχΩ hg
  refine h.congr_ae ?_
  filter_upwards [ae_restrict_mem (isOpen_parabolicCyl hΩ T).measurableSet] with z hz
  rw [← hsum z.2 hz.2]
  push_cast
  ring

/-- **A lift partition** for a finite open cover `W x` (`x ∈ s`) of `∂Ω`: a smooth `χ` with
compact support in `Ω` and `C²` functions `η_x` with compact support in `W x` such that
`χ + Σ_{x ∈ s} η_x = 1` on `Ω`. Here `η_x = (1 − χ) η̂_x` for the partition `η̂` of
`Flatten.exists_flat_partition`, and `χ = 1` on the support of its interior member. -/
theorem exists_lift_partition {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {s : Finset (EuclideanSpace ℝ (Fin d))}
    {W : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hWo : ∀ x ∈ s, IsOpen (W x)) (hWb : ∀ x ∈ s, Bornology.IsBounded (W x))
    (hcov : frontier Ω ⊆ ⋃ x ∈ s, W x) :
    ∃ (χ : (Fin d → ℝ) → ℝ) (η : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ y ∈ tsupport χ, WithLp.toLp 2 y ∈ Ω) ∧
      (∀ x, ContDiff ℝ 2 (η x)) ∧ (∀ x, HasCompactSupport (η x)) ∧
      (∀ x, ∀ y ∈ tsupport (η x), WithLp.toLp 2 y ∈ W x) ∧
      ∀ y, WithLp.toLp 2 y ∈ Ω → χ y + ∑ x ∈ s, η x y = 1 := by
  classical
  obtain ⟨η₀, hη₀s, hη₀c, -, hnone, hsome, hsum⟩ :=
    Flatten.exists_flat_partition hΩo hΩb hWo hWb hcov
  obtain ⟨V, hVo, hKV, hVΩ, hVc⟩ :=
    exists_open_between_and_isCompact_closure (hη₀c none) hΩo hnone
  obtain ⟨f, hf, -, hfsupp, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo (isClosed_tsupport _) hKV
  set e := (EuclideanSpace.equiv (Fin d) ℝ).symm with he
  have heq : ∀ y : Fin d → ℝ, e y = WithLp.toLp 2 y := fun y => rfl
  have hec : Continuous e := e.continuous
  set χ : (Fin d → ℝ) → ℝ := fun y => f (e y) with hχ
  -- `tsupport (F ∘ e) ⊆ e⁻¹' tsupport F`
  have htsupp : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ, ∀ G : (Fin d → ℝ) → ℝ,
      (∀ y, G y ≠ 0 → F (e y) ≠ 0) → tsupport G ⊆ e ⁻¹' tsupport F := fun F G hG =>
    closure_minimal (fun y hy => subset_tsupport F (hG y hy))
      ((isClosed_tsupport F).preimage hec)
  have hχV : tsupport χ ⊆ e ⁻¹' closure V := by
    refine closure_minimal (fun y hy => subset_closure ?_) (isClosed_closure.preimage hec)
    have : f (e y) ≠ 0 := hy
    rw [← hfsupp]; exact this
  have hcpt : IsCompact (e ⁻¹' closure V) := by
    exact e.toHomeomorph.isCompact_preimage.2 hVc
  set η : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℝ := fun x =>
    if h : x ∈ s then fun y => (1 - f (e y)) * η₀ (some ⟨x, h⟩) (e y) else 0 with hη
  refine ⟨χ, η, hf.comp e.contDiff, hcpt.of_isClosed_subset (isClosed_tsupport _) hχV,
    fun y hy => hVΩ (heq y ▸ hχV hy), fun x => ?_, fun x => ?_, fun x y hy => ?_,
    fun y hy => ?_⟩
  · by_cases h : x ∈ s
    · simp only [η, h, ↓reduceDIte]
      exact (contDiff_const.sub ((hf.comp e.contDiff).of_le (by simp))).mul
        ((hη₀s _).comp e.contDiff)
    · simp only [η, h, ↓reduceDIte]; exact contDiff_const
  · by_cases h : x ∈ s
    · simp only [η, h, ↓reduceDIte]
      have hc : HasCompactSupport fun y => η₀ (some ⟨x, h⟩) (e y) :=
        (hη₀c (some ⟨x, h⟩)).comp_homeomorph e.toHomeomorph
      exact hc.mul_left
    · simp only [η, h, ↓reduceDIte]; exact HasCompactSupport.zero
  · by_cases h : x ∈ s
    · have hsub := htsupp (η₀ (some ⟨x, h⟩)) (η x) fun y hy => by
        simp only [η, h, ↓reduceDIte] at hy
        exact right_ne_zero_of_mul hy
      exact heq y ▸ hsome ⟨x, h⟩ (hsub hy)
    · simp only [η, h, ↓reduceDIte] at hy
      simp at hy
  · have h1 := hsum (e y) (subset_closure (heq y ▸ hy))
    rw [Fintype.sum_option] at h1
    have h2 : ∑ x ∈ s, η x y = ∑ x : s, (1 - f (e y)) * η₀ (some x) (e y) := by
      rw [← Finset.sum_attach s, ← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [η, x.2, ↓reduceDIte]
    have h3 : (1 - f (e y)) * η₀ none (e y) = 0 := by
      by_cases h0 : η₀ none (e y) = 0
      · rw [h0, mul_zero]
      · rw [(hf1 _).1 (subset_tsupport _ h0), sub_self, zero_mul]
    rw [h2, ← Finset.mul_sum]
    simp only [χ]
    linear_combination (1 - f (e y)) * h1 - h3

/-- The lift of the data `η g` on one chart neighbourhood `W`, for every `C²` multiplier `η`
with compact support in `W` (the remaining chart-level input). -/
def ChartLift (p : ℝ≥0∞) (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : WithBot ℝ)
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (W : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ η : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 η → HasCompactSupport η →
    (∀ y ∈ tsupport η, WithLp.toLp 2 y ∈ W) →
    ∀ g gt gx, IsLiftClassG p (parabolicCyl Ω T) g gt gx → ∃ w wt wx wxx,
      IsW12pSobolev p (parabolicCyl Ω T) w wt wx wxx ∧
        IsW01pZero p (parabolicCyl Ω T) (fun z => obliqueOpB β γ w wx z - (η z.2 : ℂ) * g z)

/-- **The lift on `Q_T` from chart lifts**: if every flattening chart neighbourhood `W` of `∂Ω`
carries the chart lift, then every `g ∈ G(Q_T)` has a lift. -/
theorem obliqueLift_of_chartLift {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (hd : 0 < d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω) (T : WithBot ℝ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (hchart : ∀ W : Set (EuclideanSpace ℝ (Fin d)), IsOpen W → Bornology.IsBounded W →
      Flatten.IsFlatChartPair p hd Ω W → ChartLift p Ω T β γ W) :
    ObliqueLift p (parabolicCyl Ω T) β γ := by
  obtain ⟨s, W, hW, hcov⟩ := Flatten.exists_finite_flatPair_cover hp1 hp hd hΩ
  obtain ⟨χ, η, hχs, hχc, hχΩ, hηs, hηc, hηW, hsum⟩ := exists_lift_partition hΩ.isOpen
    hΩ.isBounded (fun x hx => (hW x hx).2.1) (fun x hx => (hW x hx).2.2.1) hcov
  exact obliqueLift_parabolicCyl_of_local hp1 hp hΩ.isOpen s η hχs hχc hχΩ hsum
    fun x hx => hchart (W x) (hW x hx).2.1 (hW x hx).2.2.1 (hW x hx).2.2.2 (η x) (hηs x)
      (hηc x) (hηW x)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
