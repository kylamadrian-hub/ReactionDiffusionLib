/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvTest
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation

/-!
# Translates of test functions in `L_p`

Infrastructure for Krylov, GSM 96, Theorem 2.1.6 (p. 50), `p ∈ [1, ∞)`, and for
Theorem 4.3.8 (ii) (p. 109), where the same argument is used on `ℝ^d` instead of `ℝ^{d+1}`.

For a real continuous linear functional `ℓ` on `L_p(E; ℂ)` (`p < ∞`, `E` a finite-dimensional
real normed space with a translation-invariant measure, finite on compact sets) and a smooth
compactly supported `φ : E → ℂ`, the function `G(y) = ℓ(φ(· + y))` is bounded and continuous,
and its derivative along any direction `e` is `ℓ((∂_e φ)(· + y))`. The proofs use the Lipschitz
estimates `|φ(z + w) − φ(z)| ≤ L|w|` and `|φ(z + he) − φ(z) − h∂_eφ(z)| ≤ L'|e|h²`, which hold
on a fixed compact set containing all supports.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric Asymptotics
open scoped ENNReal NNReal ContDiff Pointwise

/-! ### Functionals applied to functions -/

open Classical in
/-- `ℓ` applied to the class of `g` in `L_p(μ)` (and `0` if `g ∉ L_p(μ)`). -/
noncomputable def lpApply {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℂ p μ)) (g : α → ℂ) : ℝ :=
  if h : MemLp g p μ then ℓ (h.toLp g) else 0

section LpApply

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (ℓ : StrongDual ℝ (Lp ℂ p μ)) {f g : α → ℂ}

theorem lpApply_eq (hg : MemLp g p μ) : lpApply ℓ g = ℓ (hg.toLp g) := by
  simp [lpApply, hg]

theorem lpApply_add (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpApply ℓ (fun z => f z + g z) = lpApply ℓ f + lpApply ℓ g := by
  have h : MemLp (fun z => f z + g z) p μ := hf.add hg
  rw [lpApply_eq ℓ hf, lpApply_eq ℓ hg, lpApply_eq ℓ h, ← map_add]
  rfl

theorem lpApply_sub (hf : MemLp f p μ) (hg : MemLp g p μ) :
    lpApply ℓ (fun z => f z - g z) = lpApply ℓ f - lpApply ℓ g := by
  have h : MemLp (fun z => f z - g z) p μ := hf.sub hg
  rw [lpApply_eq ℓ hf, lpApply_eq ℓ hg, lpApply_eq ℓ h, ← map_sub]
  rfl

theorem lpApply_smul (c : ℝ) (hg : MemLp g p μ) :
    lpApply ℓ (fun z => c • g z) = c * lpApply ℓ g := by
  have h : MemLp (fun z => c • g z) p μ := hg.const_smul c
  rw [lpApply_eq ℓ hg, lpApply_eq ℓ h, ← smul_eq_mul, ← map_smul]
  rfl

theorem lpApply_ofReal_mul (c : ℝ) (hg : MemLp g p μ) :
    lpApply ℓ (fun z => (c : ℂ) * g z) = c * lpApply ℓ g := by
  rw [← lpApply_smul ℓ c hg]
  simp only [Complex.real_smul]

theorem lpApply_sum {ι : Type*} (s : Finset ι) {g : ι → α → ℂ} (hg : ∀ i, MemLp (g i) p μ) :
    lpApply ℓ (fun z => ∑ i ∈ s, g i z) = ∑ i ∈ s, lpApply ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : MemLp (fun _ : α => (0 : ℂ)) p μ := MemLp.zero
    rw [lpApply_eq ℓ h0]
    exact (congrArg ℓ (MemLp.toLp_zero h0)).trans (map_zero ℓ)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [lpApply_add ℓ (hg a) (memLp_finsetSum s fun i _ => hg i), ih]

theorem abs_lpApply_le (hg : MemLp g p μ) :
    |lpApply ℓ g| ≤ ‖ℓ‖ * (eLpNorm g p μ).toReal := by
  rw [lpApply_eq ℓ hg, ← Real.norm_eq_abs, ← Lp.norm_toLp g hg]
  exact ℓ.le_opNorm _

end LpApply

/-! ### Estimates for translates of a test function -/

/-- A translate of a `C_0^∞` function is a `C_0^∞` function. -/
theorem IsTestC.translate {d : ℕ} {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ)
    (y : ℝ × (Fin d → ℝ)) : IsTestC fun z => φ (z + y) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const), hφ.2.comp_homeomorph (Homeomorph.addRight y)⟩

/-- `ofReal a * V ≤ ofReal (a * V.toReal)` for finite `V`. -/
theorem ofReal_mul_le_ofReal_mul_toReal {a : ℝ} (ha : 0 ≤ a) {V : ℝ≥0∞} (hV : V ≠ ⊤) :
    ENNReal.ofReal a * V ≤ ENNReal.ofReal (a * V.toReal) := by
  rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal hV]

theorem abs_le_abs_of_mem_uIcc {r h : ℝ} (hr : r ∈ uIcc 0 h) : |r| ≤ |h| := by
  rcases Set.mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

/-- A quadratic remainder bound gives the derivative. -/
theorem hasDerivAt_of_sq_bound {f : ℝ → ℝ} {c C : ℝ}
    (h : ∀ s, |s| ≤ 1 → |f s - f 0 - s * c| ≤ C * s ^ 2) : HasDerivAt f c 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id (𝕜 := ℝ) one_lt_two)
  refine IsBigO.of_bound C ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
  simp only [zero_add, smul_eq_mul, Real.norm_eq_abs]
  rw [abs_of_nonneg (sq_nonneg s)]
  exact h s hs.le

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem mem_tsupport_add_closedBall {φ : E → ℂ} {z w : E} {r : ℝ}
    (hz : φ (z + w) ≠ 0) (hw : ‖w‖ ≤ r) : z ∈ tsupport φ + closedBall 0 r := by
  refine ⟨z + w, subset_tsupport φ hz, -w, ?_, by simp⟩
  rwa [mem_closedBall, dist_zero_right, norm_neg]

/-- A translate of a smooth compactly supported function is smooth and compactly supported. -/
theorem contDiff_hasCompactSupport_translate {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (y : E) :
    ContDiff ℝ ∞ (fun z => φ (z + y)) ∧ HasCompactSupport fun z => φ (z + y) :=
  ⟨hφ.comp (contDiff_id.add contDiff_const), hφc.comp_homeomorph (Homeomorph.addRight y)⟩

/-- A directional derivative of a smooth compactly supported function is smooth and compactly
supported. -/
theorem contDiff_hasCompactSupport_fderiv_apply {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (e : E) :
    ContDiff ℝ ∞ (fun z => fderiv ℝ φ z e) ∧ HasCompactSupport fun z => fderiv ℝ φ z e :=
  ⟨(hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφc.fderiv_apply (𝕜 := ℝ) e⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

/-- **Lipschitz estimate in `L_p`.** `‖φ(· + w) − φ‖_{L_p} ≤ C|w|` for `|w| ≤ 1`. -/
theorem eLpNorm_translate_sub_le {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : E, ‖w‖ ≤ 1 →
      eLpNorm (fun z => φ (z + w) - φ z) p μ ≤ ENNReal.ofReal (C * ‖w‖) := by
  obtain ⟨L, hL⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by simp)
  set K := tsupport φ + closedBall (0 : E) 1
  have hK : IsCompact K := hφc.isCompact.add (isCompact_closedBall 0 1)
  have hV : μ K ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  refine ⟨L * (μ K ^ (1 / p.toReal)).toReal, by positivity, fun w hw => ?_⟩
  have h := eLpNorm_sub_le_of_dist_bdd μ hp hK.measurableSet.nullMeasurableSet
    (c := L * ‖w‖) (by positivity) (f := fun z => φ (z + w)) (g := φ)
    ((hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.sub
      hφ.continuous.aestronglyMeasurable)
    (fun z => by
      have := hL.dist_le_mul (z + w) z
      rwa [dist_eq_norm (z + w) z, add_sub_cancel_left] at this)
    (fun z hz => mem_tsupport_add_closedBall hz hw)
    (fun z hz => mem_tsupport_add_closedBall (w := 0) (by simpa using hz) (by simp))
  refine h.trans ((ofReal_mul_le_ofReal_mul_toReal (by positivity) hV).trans ?_)
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **Taylor estimate in `L_p`.** `‖φ(· + he) − φ − h∂_eφ‖_{L_p} ≤ Ch²` for `|h| ≤ 1`. -/
theorem eLpNorm_translate_taylor_le {φ : E → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) {p : ℝ≥0∞} (hp : p ≠ ⊤) (e : E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, |h| ≤ 1 →
      eLpNorm (fun z => φ (z + h • e) - (φ z + h • fderiv ℝ φ z e)) p μ ≤
        ENNReal.ofReal (C * h ^ 2) := by
  set D : E → ℂ := fun z => fderiv ℝ φ z e with hD
  obtain ⟨hD1, hD2⟩ := contDiff_hasCompactSupport_fderiv_apply hφ hφc e
  obtain ⟨L, hL⟩ := hD1.lipschitzWith_of_hasCompactSupport hD2 (by simp)
  set K := tsupport φ + closedBall (0 : E) ‖e‖
  have hK : IsCompact K := hφc.isCompact.add (isCompact_closedBall 0 _)
  have hV : μ K ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  refine ⟨L * ‖e‖ * (μ K ^ (1 / p.toReal)).toReal, by positivity, fun h hh => ?_⟩
  have hbound : ∀ z, dist (φ (z + h • e)) (φ z + h • D z) ≤ L * ‖e‖ * h ^ 2 := fun z => by
    set F : ℝ → ℂ := fun r => φ (z + r • e) - r • D z
    have hF : ∀ r ∈ uIcc 0 h, HasDerivWithinAt F (D (z + r • e) - D z) (uIcc 0 h) r :=
      fun r _ => by
        have hl : HasDerivAt (fun r : ℝ => z + r • e) e r := by
          simpa using ((hasDerivAt_id r).smul_const e).const_add z
        have h1 := ((hφ.differentiable (by simp)) (z + r • e)).hasFDerivAt.comp_hasDerivAt r hl
        have h2 := (hasDerivAt_id r).smul_const (D z)
        simp only [id, one_smul] at h2
        exact (h1.sub h2).hasDerivWithinAt
    have hb : ∀ r ∈ uIcc 0 h, ‖D (z + r • e) - D z‖ ≤ L * |h| * ‖e‖ := fun r hr => by
      have := hL.dist_le_mul (z + r • e) z
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
      refine this.trans ?_
      have := abs_le_abs_of_mem_uIcc hr
      have : |r| * ‖e‖ ≤ |h| * ‖e‖ := mul_le_mul_of_nonneg_right this (norm_nonneg e)
      calc (L : ℝ) * (|r| * ‖e‖) ≤ L * (|h| * ‖e‖) := by gcongr
        _ = L * |h| * ‖e‖ := by ring
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hF hb (convex_uIcc 0 h)
      left_mem_uIcc right_mem_uIcc
    simp only [F, zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at hmv
    rw [dist_eq_norm]
    calc ‖φ (z + h • e) - (φ z + h • D z)‖ = ‖φ (z + h • e) - h • D z - φ z‖ := by
          congr 1
          abel
      _ ≤ L * |h| * ‖e‖ * |h| := hmv
      _ = L * ‖e‖ * h ^ 2 := by rw [← sq_abs h]; ring
  have hsupp2 : (fun z => φ z + h • D z).support ⊆ K := fun z hz => by
    have hz0 : z ∈ tsupport φ := by
      by_contra hzt
      apply hz
      have h1 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzt
      have h2 : fderiv ℝ φ z = 0 :=
        Function.notMem_support.1 fun h' => hzt (support_fderiv_subset ℝ h')
      simp [hD, h1, h2]
    exact ⟨z, hz0, 0, mem_closedBall_self (norm_nonneg e), add_zero z⟩
  have hm := eLpNorm_sub_le_of_dist_bdd μ hp hK.measurableSet.nullMeasurableSet
    (c := L * ‖e‖ * h ^ 2) (by positivity) (f := fun z => φ (z + h • e))
    (g := fun z => φ z + h • D z)
    ((hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable.sub
      (hφ.continuous.add (hD1.continuous.const_smul h)).aestronglyMeasurable)
    hbound
    (fun z hz => mem_tsupport_add_closedBall (w := h • e) hz (by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg e) hh))
    hsupp2
  refine hm.trans ((ofReal_mul_le_ofReal_mul_toReal (by positivity) hV).trans ?_)
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-! ### The function `G(y) = ℓ(φ(· + y))` -/

variable {μ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℂ p μ)) {φ : E → ℂ}

/-- The derivative of `s ↦ ℓ(φ(· + y + se))` at `s = 0` is `ℓ((∂_e φ)(· + y))`. -/
theorem hasDerivAt_lpApply_translate (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hp : p ≠ ⊤) (y e : E) :
    HasDerivAt (fun s : ℝ => lpApply ℓ (fun z => φ (z + (y + s • e))))
      (lpApply ℓ (fun z => fderiv ℝ φ (z + y) e)) 0 := by
  set ψ : E → ℂ := fun z => φ (z + y) with hψdef
  obtain ⟨hψ1, hψ2⟩ := contDiff_hasCompactSupport_translate hφ hφc y
  set D : E → ℂ := fun z => fderiv ℝ ψ z e with hDdef
  obtain ⟨hD1, hD2⟩ := contDiff_hasCompactSupport_fderiv_apply hψ1 hψ2 e
  have hDm : MemLp D p μ := hD1.continuous.memLp_of_hasCompactSupport hD2
  have hψm : MemLp ψ p μ := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  obtain ⟨C, hC0, hC⟩ := eLpNorm_translate_taylor_le μ hψ1 hψ2 hp e
  have hd : (fun z => fderiv ℝ φ (z + y) e) = D := by
    funext z
    simp only [hDdef, hψdef]
    rw [fderiv_comp_add_right]
  rw [hd]
  refine hasDerivAt_of_sq_bound (C := ‖ℓ‖ * C) fun s hs => ?_
  have h1 : (fun z => φ (z + (y + s • e))) = fun z => ψ (z + s • e) := by
    funext z
    simp only [hψdef]
    congr 1
    abel
  have h0 : (fun z => φ (z + (y + (0 : ℝ) • e))) = ψ := by
    funext z
    simp [hψdef]
  have hA : MemLp (fun z => ψ (z + s • e)) p μ := by
    obtain ⟨h1, h2⟩ := contDiff_hasCompactSupport_translate hψ1 hψ2 (s • e)
    exact h1.continuous.memLp_of_hasCompactSupport h2
  have key : lpApply ℓ (fun z => ψ (z + s • e)) - lpApply ℓ ψ - s * lpApply ℓ D =
      lpApply ℓ (fun z => ψ (z + s • e) - (ψ z + s • D z)) := by
    have hsD : MemLp (fun z => s • D z) p μ := hDm.const_smul s
    have hB : MemLp (fun z => ψ z + s • D z) p μ := hψm.add hsD
    rw [lpApply_sub ℓ hA hB, lpApply_add ℓ hψm hsD, lpApply_smul ℓ s hDm]
    ring
  rw [h1, h0, key]
  refine (abs_lpApply_le ℓ (hA.sub (hψm.add (hDm.const_smul s)))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) (hC s hs))
    (norm_nonneg ℓ)

/-- `y ↦ ℓ(φ(· + y))` is continuous. -/
theorem continuous_lpApply_translate (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hp : p ≠ ⊤) : Continuous fun y => lpApply ℓ (fun z => φ (z + y)) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  set ψ : E → ℂ := fun z => φ (z + y) with hψdef
  obtain ⟨hψ1, hψ2⟩ := contDiff_hasCompactSupport_translate hφ hφc y
  obtain ⟨C, hC0, hC⟩ := eLpNorm_translate_sub_le μ hψ1 hψ2 hp
  set A := ‖ℓ‖ * C with hAdef
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg ℓ) hC0
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (A + 1)), by positivity, fun x hx => ?_⟩
  have hx1 : ‖x - y‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact hx.le.trans (min_le_left _ _)
  have hx2 : ‖x - y‖ ≤ ε / (A + 1) := by
    rw [← dist_eq_norm]
    exact hx.le.trans (min_le_right _ _)
  have hG : (fun z => φ (z + x)) = fun z => ψ (z + (x - y)) := by
    funext z
    simp only [hψdef]
    congr 1
    abel
  have hm1 : MemLp (fun z => ψ (z + (x - y))) p μ := by
    obtain ⟨h1, h2⟩ := contDiff_hasCompactSupport_translate hψ1 hψ2 (x - y)
    exact h1.continuous.memLp_of_hasCompactSupport h2
  have hm2 : MemLp ψ p μ := hψ1.continuous.memLp_of_hasCompactSupport hψ2
  rw [Real.dist_eq, hG, ← lpApply_sub ℓ hm1 hm2]
  calc |lpApply ℓ (fun z => ψ (z + (x - y)) - ψ z)|
      ≤ ‖ℓ‖ * (eLpNorm (fun z => ψ (z + (x - y)) - ψ z) p μ).toReal :=
        abs_lpApply_le ℓ (hm1.sub hm2)
    _ ≤ ‖ℓ‖ * (C * ‖x - y‖) := mul_le_mul_of_nonneg_left
        (ENNReal.toReal_le_of_le_ofReal (by positivity) (hC _ hx1)) (norm_nonneg ℓ)
    _ = A * ‖x - y‖ := by ring
    _ ≤ A * (ε / (A + 1)) := mul_le_mul_of_nonneg_left hx2 hA
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

omit [FiniteDimensional ℝ E] in
/-- `|ℓ(φ(· + y))| ≤ ‖ℓ‖ ‖φ‖_{L_p}`. -/
theorem abs_lpApply_translate_le [μ.IsAddRightInvariant] (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (y : E) :
    |lpApply ℓ (fun z => φ (z + y))| ≤ ‖ℓ‖ * (eLpNorm φ p μ).toReal := by
  obtain ⟨h1, h2⟩ := contDiff_hasCompactSupport_translate hφ hφc y
  refine (abs_lpApply_le ℓ (h1.continuous.memLp_of_hasCompactSupport h2)).trans_eq ?_
  have := eLpNorm_comp_measurePreserving (p := p) hφ.continuous.aestronglyMeasurable
    (measurePreserving_add_right μ y)
  rw [← this]
  rfl

end Generic

end ReactionDiffusionLib.Krylov
