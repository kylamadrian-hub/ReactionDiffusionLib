/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.FlatLift
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Lift.HalfSpaceFactor
import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvEst

/-!
# The multiplied half-space lift

Second derivatives of the factor of the half-space lift for smooth data, and the multiplied
half-space lift `M w ∈ W^{1,2}_p`.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Second derivatives of the factor `H = χ(√λ x_k) P_ψ g` for smooth data
* The multiplied half-space lift `M w ∈ W^{1,2}_p`: proof of `FlatMulLiftAll`

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Second derivatives of the factor `H = χ(√λ x_k) P_ψ g` for smooth data

For `g ∈ C³` with compact support, the factor `H = liftH k ψ λ g` of the half-space lift
`w = x_k H` has continuous second spatial derivatives on all of `ℝ^{d+1}`: the derivatives of
`D_j P_ψ g` (`HalfSpaceLift.liftDP`) are again variable-scale mollifications, now of the
second derivatives of `g` (`liftDDP`), so no factor `1 / x_k` appears. Hence `H ∈ W^{1,2}_p(Q)`
on `Q = {t > T, x_k > 0}` with `∂_t H = liftH k ψ λ (∂_t g)`, `D_j H = liftHx`,
`D_i D_j H = liftHxx` (`isW12pSobolev_liftH`). Differentiating `w = x_k H` gives
`D_i w = δ_{ik} H + x_k D_i H` everywhere (`liftWx_eq_liftH`) and
`D_j D_i w = δ_{ik} D_j H + δ_{jk} D_i H + x_k D_j D_i H` on `{x_k > 0}`
(`liftWxx_eq_liftH`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Definition 2.2.1 (the space `W^{1,2}_p`) and
  Lemma 9.3.1 (the lift).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift
open scoped ENNReal

variable {d : ℕ}

/-- `D_i D_j P_ψ g`, written with the second derivatives of `g` (smooth data). -/
noncomputable def liftDDP (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  liftDP k ψ (dXc g j) i z - (kr j k : ℂ) * (2 * (kr i k : ℂ) *
    liftMollify k (sKer ψ) (dTc g) z + 2 * (z.2 k : ℂ) * liftDP k (sKer ψ) (dTc g) i z +
    ∑ l, liftDP k (zKer ψ l) (dXc g l) i z)

/-- `D_i D_j H` (`= D_i liftHx k ψ λ g j`). -/
noncomputable def liftHxx (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (j i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ((kr j k * (Real.sqrt lam * (kr i k * (Real.sqrt lam *
      liftCut2 (Real.sqrt lam * z.2 k)))) : ℝ) : ℂ) * liftMollify k ψ g z +
    ((kr j k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k)) : ℝ) : ℂ) *
      liftDP k ψ g i z +
    ((kr i k * (Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k)) : ℝ) : ℂ) *
      liftDP k ψ g j z +
    (liftCut (Real.sqrt lam * z.2 k) : ℂ) * liftDDP k ψ g j i z

theorem contDiff_dXc_succ {h : ℝ × (Fin d → ℝ) → ℂ} {n : ℕ} (hh : ContDiff ℝ (n + 1) h)
    (l : Fin d) : ContDiff ℝ n (dXc h l) :=
  (hh.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem contDiff_dTc_succ {h : ℝ × (Fin d → ℝ) → ℂ} {n : ℕ} (hh : ContDiff ℝ (n + 1) h) :
    ContDiff ℝ n (dTc h) :=
  (hh.fderiv_right (m := n) le_rfl).clm_apply contDiff_const

theorem continuous_sKer {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ) :
    Continuous (sKer φ) :=
  continuous_fst.mul hφ

theorem continuous_zKer {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ) (l : Fin d) :
    Continuous (zKer φ l) :=
  ((continuous_apply l).comp continuous_snd).mul hφ

theorem hasCompactSupport_sKer {φ : ℝ × (Fin d → ℝ) → ℝ} (hφc : HasCompactSupport φ) :
    HasCompactSupport (sKer φ) :=
  hφc.mul_left

theorem hasCompactSupport_zKer {φ : ℝ × (Fin d → ℝ) → ℝ} (hφc : HasCompactSupport φ)
    (l : Fin d) : HasCompactSupport (zKer φ l) :=
  hφc.mul_left

/-- `D_i liftDP k ψ g j = liftDDP k ψ g j i`, at every point. -/
theorem hasDerivAt_liftDP_line_smooth (k j i : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftDP k ψ g j (z.1, Function.update z.2 i s))
      (liftDDP k ψ g j i z) (z.2 i) := by
  have d1 := hasDerivAt_liftMollify_line k i hψ hψc (contDiff_dXc hg j)
    (hasCompactSupport_dXc hgc j) z
  have d2 := hasDerivAt_liftMollify_line k i (continuous_sKer hψ) (hasCompactSupport_sKer hψc)
    (contDiff_dTc hg) (hasCompactSupport_dTc hgc) z
  have d3 : ∀ l, HasDerivAt (fun s => liftMollify k (zKer ψ l) (dXc g l)
      (z.1, Function.update z.2 i s)) (liftDP k (zKer ψ l) (dXc g l) i z) (z.2 i) := fun l =>
    hasDerivAt_liftMollify_line k i (continuous_zKer hψ l) (hasCompactSupport_zKer hψc l)
      (contDiff_dXc hg l) (hasCompactSupport_dXc hgc l) z
  have dc := (hasDerivAt_coord_line k i z.2 (z.2 i)).ofReal_comp
  have dsum := HasDerivAt.fun_sum (u := Finset.univ) fun l _ => d3 l
  have h := d1.sub (((((dc.const_mul (2 : ℂ)).mul d2)).add dsum).const_mul (kr j k : ℂ))
  refine h.congr_deriv ?_
  simp only [liftDDP, Function.update_eq_self]

/-- `χ'(√λ x_k)` along `e_j`. -/
theorem hasDerivAt_liftCut1_line (k j : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftCut1 (Real.sqrt lam * Function.update z.2 j s k))
      (kr j k * (Real.sqrt lam * liftCut2 (Real.sqrt lam * z.2 k))) (z.2 j) := by
  have hc := hasDerivAt_coord_line k j z.2 (z.2 j)
  have h1 := (hasDerivAt_liftCut1 (Real.sqrt lam * z.2 k)).comp_of_eq (z.2 j)
    (hc.const_mul (Real.sqrt lam)) (by simp)
  refine h1.congr_deriv ?_
  ring

/-- `D_i liftHx k ψ λ g j = liftHxx k ψ λ g j i`, at every point. -/
theorem hasDerivAt_liftHx_line (k j i : Fin d) (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftHx k ψ lam g j (z.1, Function.update z.2 i s))
      (liftHxx k ψ lam g j i z) (z.2 i) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have a1 := (((hasDerivAt_liftCut1_line k i lam z).const_mul (Real.sqrt lam)).const_mul
    (kr j k)).ofReal_comp
  have a0 := (hasDerivAt_liftCut_line k i lam z).ofReal_comp
  have P := hasDerivAt_liftMollify_line k i hψ hψc hg1 hgc z
  have DP := hasDerivAt_liftDP_line_smooth k j i hψ hψc hg hgc z
  have h := (a1.mul P).add (a0.mul DP)
  refine h.congr_deriv ?_
  simp only [liftHxx, Function.update_eq_self]
  push_cast
  ring

/-- `D_i w = δ_{ik} H + x_k D_i H`, at every point. -/
theorem liftWx_eq_liftH (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) :
    liftWx k ψ lam g i z = (kr i k : ℂ) * liftH k ψ lam g z +
      (z.2 k : ℂ) * liftHx k ψ lam g i z := by
  simp only [liftWx, liftMult1, liftMult, liftH, liftHx]
  push_cast
  ring

/-- `D_j D_i w = δ_{ik} D_j H + δ_{jk} D_i H + x_k D_j D_i H` on `{x_k > 0}`. -/
theorem liftWxx_eq_liftH (k : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (lam : ℝ) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) (i j : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : 0 < z.2 k) :
    liftWxx k ψ lam g i j z = (kr i k : ℂ) * liftHx k ψ lam g j z +
      (kr j k : ℂ) * liftHx k ψ lam g i z + (z.2 k : ℂ) * liftHxx k ψ lam g i j z := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have h1 := hasDerivAt_liftWx_line k i j lam hψ hψc hg hgc hz
  have e : (fun s => liftWx k ψ lam g i (z.1, Function.update z.2 j s)) = fun s =>
      (kr i k : ℂ) * liftH k ψ lam g (z.1, Function.update z.2 j s) +
        ((Function.update z.2 j s k : ℝ) : ℂ) *
          liftHx k ψ lam g i (z.1, Function.update z.2 j s) := by
    funext s; rw [liftWx_eq_liftH]
  rw [e] at h1
  have dH := hasDerivAt_liftH_line k j lam hψ.continuous hψc hg1 hgc z
  have dc := (hasDerivAt_coord_line k j z.2 (z.2 j)).ofReal_comp
  have dHx := hasDerivAt_liftHx_line k i j lam hψ.continuous hψc hg hgc z
  have h2 := (dH.const_mul (kr i k : ℂ)).add (dc.mul dHx)
  rw [h1.unique h2]
  simp only [Function.update_eq_self]
  ring

section Smooth

variable {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
  (hψk : IsLiftKernel k ψ) {lam : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}
  (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g)

omit hψ in
theorem continuous_liftDP_of {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : ContDiff ℝ 2 h)
    (hhc : HasCompactSupport h) (i : Fin d) : Continuous (liftDP k φ h i) := by
  have c1 := continuous_liftMollify k hφ hφc (contDiff_dXc hh i) (hasCompactSupport_dXc hhc i)
  have c2 := continuous_liftMollify k (continuous_sKer hφ) (hasCompactSupport_sKer hφc)
    (contDiff_dTc hh) (hasCompactSupport_dTc hhc)
  have c3 := fun l => continuous_liftMollify k (continuous_zKer hφ l)
    (hasCompactSupport_zKer hφc l) (contDiff_dXc hh l) (hasCompactSupport_dXc hhc l)
  have hx := continuous_coord k
  unfold liftDP
  fun_prop

include hψk hg hgc in
omit hψ in
/-- Continuity of `D_i D_j H` for `C³` data. -/
theorem continuous_liftHxx (j i : Fin d) : Continuous (liftHxx k ψ lam g j i) := by
  have hψ0 := hψk.continuous
  have hψc := hψk.hasCompactSupport
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have c0 := continuous_liftMollify k hψ0 hψc hg1 hgc
  have cP := fun l => continuous_liftDP_of (k := k) hψ0 hψc hg2 hgc l
  have cD1 := continuous_liftDP_of (k := k) hψ0 hψc (contDiff_dXc_succ (n := 2) hg j)
    (hasCompactSupport_dXc hgc j) i
  have cS := continuous_liftMollify k (continuous_sKer hψ0) (hasCompactSupport_sKer hψc)
    (contDiff_dTc hg2) (hasCompactSupport_dTc hgc)
  have cD2 := continuous_liftDP_of (k := k) (continuous_sKer hψ0) (hasCompactSupport_sKer hψc)
    (contDiff_dTc_succ (n := 2) hg) (hasCompactSupport_dTc hgc) i
  have cD3 := fun l => continuous_liftDP_of (k := k) (continuous_zKer hψ0 l)
    (hasCompactSupport_zKer hψc l) (contDiff_dXc_succ (n := 2) hg l)
    (hasCompactSupport_dXc hgc l) i
  have hc := continuous_liftCut_comp k lam
  have hc1 : Continuous fun z : ℝ × (Fin d → ℝ) => liftCut1 (Real.sqrt lam * z.2 k) :=
    contDiff_liftCut1.continuous.comp (continuous_const.mul (continuous_coord k))
  have hc2 : Continuous fun z : ℝ × (Fin d → ℝ) => liftCut2 (Real.sqrt lam * z.2 k) :=
    (contDiff_liftCut1.continuous_deriv (by simp)).comp
      (continuous_const.mul (continuous_coord k))
  have hx := continuous_coord k
  have cP0 := cP j
  have cP1 := cP i
  unfold liftHxx liftDDP
  fun_prop

end Smooth

/-! ### Vanishing far away -/

theorem exists_far_of_hasCompactSupport {E : Type*} [Zero E] {f : ℝ × (Fin d → ℝ) → E}
    (hf : HasCompactSupport f) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z, R < ‖z‖ → f z = 0 := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun z hz => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
  have := hR h
  rw [mem_closedBall, dist_zero_right] at this
  linarith [le_max_left R 0]

theorem dXc_eq_zero_of_far {h : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hh : ∀ z, R < ‖z‖ → h z = 0) (l : Fin d) : ∀ z, R < ‖z‖ → dXc h l z = 0 := by
  intro z hz
  have : h =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      using hh y hy
  simp [dXc, this.fderiv_eq]

theorem dTc_eq_zero_of_far {h : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hh : ∀ z, R < ‖z‖ → h z = 0) : ∀ z, R < ‖z‖ → dTc h z = 0 := by
  intro z hz
  have : h =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with y hy
      using hh y hy
  simp [dTc, this.fderiv_eq]

/-- `P_φ (D h)` vanishes far away, for kernels and data vanishing far away (`|x_k| ≤ 1`). -/
theorem liftDP_eq_zero_of_far (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ} {Rφ : ℝ}
    (hφ : ∀ q, Rφ < ‖q‖ → φ q = 0) {h : ℝ × (Fin d → ℝ) → ℂ} {Rh : ℝ}
    (hh : ∀ z, Rh < ‖z‖ → h z = 0) (i : Fin d) {z : ℝ × (Fin d → ℝ)} (hz1 : |z.2 k| ≤ 1)
    (hz : Rh + Rφ < ‖z‖) : liftDP k φ h i z = 0 := by
  have hs : ∀ q, Rφ < ‖q‖ → sKer φ q = 0 := fun q hq => by simp [sKer, hφ q hq]
  have hzk : ∀ l q, Rφ < ‖q‖ → zKer φ l q = 0 := fun l q hq => by simp [zKer, hφ q hq]
  simp [liftDP, liftMollify_eq_zero_of_far k hφ (dXc_eq_zero_of_far hh i) hz1 hz,
    liftMollify_eq_zero_of_far k hs (dTc_eq_zero_of_far hh) hz1 hz,
    fun l => liftMollify_eq_zero_of_far k (hzk l) (dXc_eq_zero_of_far hh l) hz1 hz]

/-- `H`, `∂_t H`, `D H` and `D² H` vanish outside a ball (smooth data, `λ ≥ 1`). -/
theorem exists_liftH_all_eq_zero_of_far {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψc : HasCompactSupport ψ) {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hgc : HasCompactSupport g) : ∃ R : ℝ, ∀ z, R < ‖z‖ →
      liftH k ψ lam g z = 0 ∧ liftH k ψ lam (dTc g) z = 0 ∧
        (∀ j, liftHx k ψ lam g j z = 0) ∧ ∀ j i, liftHxx k ψ lam g j i z = 0 := by
  obtain ⟨Rψ, -, hRψ⟩ := exists_far_of_hasCompactSupport hψc
  obtain ⟨Rg, -, hRg⟩ := exists_far_of_hasCompactSupport hgc
  refine ⟨Rg + Rψ, fun z hz => ?_⟩
  by_cases hk : 1 < |z.2 k|
  · have hc := liftCut_sqrt_mul_eq_zero hlam k hk
    have hc1 := liftCut1_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hk)
    have hc2 := liftCut2_of_one_lt_abs (one_lt_abs_sqrt_mul hlam k hk)
    exact ⟨by simp [liftH, hc], by simp [liftH, hc], fun j => by simp [liftHx, hc, hc1],
      fun j i => by simp [liftHxx, hc, hc1, hc2]⟩
  push Not at hk
  have hs : ∀ q, Rψ < ‖q‖ → sKer ψ q = 0 := fun q hq => by simp [sKer, hRψ q hq]
  have hzk : ∀ l q, Rψ < ‖q‖ → zKer ψ l q = 0 := fun l q hq => by simp [zKer, hRψ q hq]
  have hT := dTc_eq_zero_of_far hRg
  have hX := dXc_eq_zero_of_far hRg
  have e0 := liftMollify_eq_zero_of_far k hRψ hRg hk hz
  have eT := liftMollify_eq_zero_of_far k hRψ hT hk hz
  have eS := liftMollify_eq_zero_of_far k hs hT hk hz
  have eP := fun i => liftDP_eq_zero_of_far k hRψ hRg i hk hz
  have eDD : ∀ j i, liftDDP k ψ g j i z = 0 := fun j i => by
    simp [liftDDP, liftDP_eq_zero_of_far k hRψ (hX j) i hk hz,
      liftDP_eq_zero_of_far k hs hT i hk hz, eS,
      fun l => liftDP_eq_zero_of_far k (hzk l) (hX l) i hk hz]
  exact ⟨by simp [liftH, e0], by simp [liftH, eT], fun j => by simp [liftHx, e0, eP],
    fun j i => by simp [liftHxx, e0, eP, eDD]⟩

/-- **`H ∈ W^{1,2}_p(Q)` for smooth data**, `Q = {t > T, x_k > 0}`, with `∂_t H = liftH (∂_t g)`,
`D_i H = liftHx i`, `D_j D_i H = liftHxx i j`. -/
theorem isW12pSobolev_liftH {p : ℝ≥0∞} {k : Fin d} {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψk : IsLiftKernel k ψ) {lam : ℝ} (hlam : 1 ≤ lam) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 3 g) (hgc : HasCompactSupport g) (T : WithBot ℝ) :
    IsW12pSobolev p (neumannCyl k T) (liftH k ψ lam g) (liftH k ψ lam (dTc g))
      (liftHx k ψ lam g) (liftHxx k ψ lam g) := by
  have hψ0 := hψk.continuous
  have hψc := hψk.hasCompactSupport
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hT2 : ContDiff ℝ 2 (dTc g) := contDiff_dTc_succ (n := 2) hg
  have hTc := hasCompactSupport_dTc hgc
  obtain ⟨R, hR⟩ := exists_liftH_all_eq_zero_of_far hψc hlam hgc
  have c0 : Continuous (liftH k ψ lam g) := by
    have := continuous_liftMollify k hψ0 hψc hg1 hgc
    have hc := continuous_liftCut_comp k lam
    unfold liftH; fun_prop
  have cT : Continuous (liftH k ψ lam (dTc g)) := by
    have := continuous_liftMollify k hψ0 hψc (hT2.of_le (by norm_num)) hTc
    have hc := continuous_liftCut_comp k lam
    unfold liftH; fun_prop
  have cX : ∀ j, Continuous (liftHx k ψ lam g j) := fun j => by
    have := continuous_liftMollify k hψ0 hψc hg1 hgc
    have := continuous_liftDP_of (k := k) hψ0 hψc hg2 hgc j
    have hc := continuous_liftCut_comp k lam
    have hc1 : Continuous fun z : ℝ × (Fin d → ℝ) => liftCut1 (Real.sqrt lam * z.2 k) :=
      contDiff_liftCut1.continuous.comp (continuous_const.mul (continuous_coord k))
    unfold liftHx; fun_prop
  have cXX := fun j i => continuous_liftHxx hψk hg hgc (lam := lam) j i
  have hcs : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, (∀ z, R < ‖z‖ → f z = 0) → HasCompactSupport f :=
    fun hf => HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have mem : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      MemLp f p (volume.restrict (neumannCyl k T)) := fun hf h0 =>
    (hf.memLp_of_hasCompactSupport (hcs h0)).restrict _
  have bdd : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, Continuous f → (∀ z, R < ‖z‖ → f z = 0) →
      IsBddContExtendsToClosure (neumannCyl k T) f := fun hf h0 => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs h0)
    exact ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, _, hf.continuousOn, fun _ _ => rfl⟩
  have hW : IsC12BarWitness (neumannCyl k T) (liftH k ψ lam g) (liftH k ψ lam (dTc g))
      (liftHx k ψ lam g) (liftHxx k ψ lam g) :=
    ⟨fun z _ => (hasDerivAt_liftMollify_time k hψ0 hψc hg1 hgc z.1 z.2).const_mul
        (liftCut (Real.sqrt lam * z.2 k) : ℂ),
      fun i z _ => hasDerivAt_liftH_line k i lam hψ0 hψc hg1 hgc z,
      fun i j z _ => hasDerivAt_liftHx_line k i j lam hψ0 hψc hg2 hgc z,
      bdd c0 fun z hz => (hR z hz).1, bdd cT fun z hz => (hR z hz).2.1,
      fun i => bdd (cX i) fun z hz => (hR z hz).2.2.1 i,
      fun i j => bdd (cXX i j) fun z hz => (hR z hz).2.2.2 i j⟩
  have m0 := mem c0 fun z hz => (hR z hz).1
  have mT := mem cT fun z hz => (hR z hz).2.1
  have mX := fun i => mem (cX i) fun z hz => (hR z hz).2.2.1 i
  have mXX := fun i j => mem (cXX i j) fun z hz => (hR z hz).2.2.2 i j
  exact ⟨m0, mT, mX, mXX, fun _ => _, fun _ => _, fun _ => _, fun _ => _, fun _ => hW,
    fun _ => ⟨m0, mT, mX, mXX⟩, by simp, by simp, fun i => by simp, fun i j => by simp⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The multiplied half-space lift `M w ∈ W^{1,2}_p`: proof of `FlatMulLiftAll`

Let `M = flatMult ψ m k = χ(x_k) E_ψ m(t, |x_k|, x′)` (`θ > ½`) and let `w = x_k H` be the
half-space lift of `g ∈ G(Q)`, `Q = {t > T, x_k > 0}`. Then `M w ∈ W^{1,2}_p(Q)` with
`D_i(M w) = D_i M · w + M D_i w` (`1 ≤ p < ∞`). The singular derivatives of `M` never appear
alone: with the `C¹` function `f = x_k M = χ(x_k) · (x_k E_ψ m)` (`flatProd`, whose spatial
derivatives are Lipschitz) one has `M w = f H`, and for smooth data `H ∈ W^{1,2}_p(Q)`
(`isW12pSobolev_liftH`), so `f H ∈ W^{1,2}_p(Q)` by the `W^{2,∞}`-multiplier lemma
`BoundaryStraightening.isW12pSobolev_mul_extMul`. Rewriting with
`x_k D_j D_i H = D_j D_i w − δ_{ik} D_j H −
δ_{jk} D_i H` and `D_i f = δ_{ik} M + x_k D_i M`, the derivatives of `f H` become

* `∂_t (M w) = M ∂_t w + (∂_t f) H`,  `D_i (M w) = M D_i w + (x_k D_i M) H`,
* `D_j D_i (M w) = M D_j D_i w + (x_k D_j M) D_i H + (x_k D_i M) D_j H + (D_j D_i f) H`,

with the bounded multipliers `M`, `x_k D_i M` (`flatMultW`), `∂_t f` (bounded by `(E3)` since
`θ > ½`) and `D_j D_i f` (bounded by the Lipschitz constant of `D_i f`). These are linear in the
data with bounds by `‖g‖_{G,λ}`, so the closure argument of `exists_halfSpaceLift_factor` passes
to `g ∈ G(Q)` (`flatMulLift_flatMult`), which proves `FlatMulLiftAll p T` for `1 ≤ p < ∞`
(`flatMulLiftAll`) and removes this input from `obliqueLift_of_flatMulLiftAll`
(`obliqueLift_of_frozen_flat`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Definition 2.2.1 (the space `W^{1,2}_p`) and
  Lemma 9.3.1 (the lift).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric
    ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift
open scoped ENNReal

/-! ### Bounded multipliers and `L_p` limits -/

theorem tendsto_eLpNorm_ofReal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {c : α → ℝ} (hc : AEStronglyMeasurable c μ) {B : ℝ} (hB : ∀ z, |c z| ≤ B)
    {f : ℕ → α → ℂ} {F : α → ℂ} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hF : AEStronglyMeasurable F μ) (h : Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => (c z : ℂ) * f n z) - fun z => (c z : ℂ) * F z) p μ)
      atTop (𝓝 0) := by
  have h' := tendsto_eLpNorm_mul_ofReal_of_bdd hf hF h hc (le_max_right B 0)
    fun z => (hB z).trans (le_max_left B 0)
  refine h'.congr fun n => ?_
  congr 1
  funext z
  simp only [Pi.sub_apply]
  ring

theorem tendsto_eLpNorm_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {a b : ℕ → α → ℂ} {A B : α → ℂ}
    (h₁ : Tendsto (fun n => eLpNorm (a n - A) p μ) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (b n - B) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => a n z + b n z) - fun z => A z + B z) p μ) atTop
      (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using h₁.add h₂) (fun _ => zero_le) fun n => ?_
  have e : ((fun z => a n z + b n z) - fun z => A z + B z) = (a n - A) + (b n - B) := by
    funext z; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [e]
  exact eLpNorm_add_le hp1

variable {N : ℕ} {θ K L H : ℝ} {m ψ : ℝ × (Fin N → ℝ) → ℝ}

/-! ### The `C¹` multiplier `f = x_k M` -/

/-- `f = χ(x_k) · (x_k E_ψ m)(t, |x_k|, x′) = x_k M`. -/
noncomputable def flatProd (ψ m : ℝ × (Fin N → ℝ) → ℝ) (k : Fin (N + 1)) :
    ℝ × (Fin (N + 1) → ℝ) → ℝ :=
  extMul ψ m (fun z => liftCut (z.2 k)) k

theorem flatProd_eq (k : Fin (N + 1)) (z : ℝ × (Fin (N + 1) → ℝ)) :
    flatProd ψ m k z = z.2 k * flatMult ψ m k z := by
  simp only [flatProd, extMul]
  exact (coord_mul_flatMult k z).symm

theorem hasFDerivAt_liftCut_coord (k : Fin (N + 1)) (z : ℝ × (Fin (N + 1) → ℝ)) :
    HasFDerivAt (fun z : ℝ × (Fin (N + 1) → ℝ) => liftCut (z.2 k))
      (liftCut1 (z.2 k) • ((ContinuousLinearMap.proj k).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin (N + 1) → ℝ)))) z := by
  have hc : HasFDerivAt (fun z : ℝ × (Fin (N + 1) → ℝ) => z.2 k)
      ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin (N + 1) → ℝ))) z :=
    ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin (N + 1) → ℝ))).hasFDerivAt
  have h2 := (hasDerivAt_liftCut (z.2 k)).comp_hasFDerivAt z hc
  exact h2

theorem contDiff_liftCut_coord (k : Fin (N + 1)) :
    ContDiff ℝ 2 fun z : ℝ × (Fin (N + 1) → ℝ) => liftCut (z.2 k) :=
  (contDiff_liftCut.of_le (by simp)).comp (by fun_prop)

section Deriv

variable (hm : IsBoundaryCoeff θ K L H m) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
  (hψ1 : ∫ q, ψ q = 1)
include hm hψ hψc hψ1

/-- `D_i f = δ_{ik} M + x_k D_i M` (with `x_k D_i M = flatMultW`), at every point. -/
theorem dX_flatProd (hθ : 0 < θ) (k i : Fin (N + 1)) (z : ℝ × (Fin (N + 1) → ℝ)) :
    dX (flatProd ψ m k) i z = kr i k * flatMult ψ m k z + flatMultW ψ m k i z := by
  have hη : Differentiable ℝ fun z : ℝ × (Fin (N + 1) → ℝ) => liftCut (z.2 k) := fun z =>
    (hasFDerivAt_liftCut_coord k z).differentiableAt
  rw [flatProd, dX_extMul hm hθ hψ hψc hψ1 hη]
  have e : dX (fun z : ℝ × (Fin (N + 1) → ℝ) => liftCut (z.2 k)) i z =
      liftCut1 (z.2 k) * kr i k := by
    rw [dX, (hasFDerivAt_liftCut_coord k z).fderiv]
    simp [dirX, kr]
  rw [e, flatMult, flatMultW, extProd_splitMap]
  simp only [kr]
  ring

/-- `∂_t f = χ(x_k) · ∂_t(x_k E_ψ m)`. -/
theorem dT_flatProd (hθ : 0 < θ) (k : Fin (N + 1)) (z : ℝ × (Fin (N + 1) → ℝ)) :
    dT (flatProd ψ m k) z = liftCut (z.2 k) * extProdCt ψ m (splitMap k z) := by
  have hF := (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (splitMap k z)).comp z
    (splitMap k).hasFDerivAt
  have hprod := (hasFDerivAt_liftCut_coord k z).mul hF
  have e : flatProd ψ m k = (fun y => liftCut (y.2 k)) * (extProd ψ m ∘ splitMap k) := rfl
  rw [dT, e, hprod.fderiv]
  simp [extProdDeriv, splitMap_apply, dirT, ← Pi.zero_def]

/-- `|∂_t f| ≤ H ∫ |s|^θ |∂_s ψ|` (`(E3)`, `θ > ½`). -/
theorem abs_dT_flatProd_le (hθ : 1 / 2 < θ) (hH : 0 ≤ H) (k : Fin (N + 1))
    (z : ℝ × (Fin (N + 1) → ℝ)) :
    |dT (flatProd ψ m k) z| ≤ H * ∫ q : ℝ × (Fin N → ℝ), |q.1| ^ θ * |timeKernel ψ q| := by
  have hθ0 : 0 < θ := by linarith
  have hI : 0 ≤ ∫ q : ℝ × (Fin N → ℝ), |q.1| ^ θ * |timeKernel ψ q| :=
    integral_nonneg fun q => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  have hHI := mul_nonneg hH hI
  rw [dT_flatProd hm hψ hψc hψ1 hθ0]
  by_cases h1 : 1 ≤ |z.2 k|
  · rw [liftCut_of_one_le_abs h1, zero_mul, abs_zero]; exact hHI
  push Not at h1
  rcases eq_or_ne (z.2 k) 0 with h0 | h0
  · simp [extProdCt, splitMap_apply, h0, hHI]
  have hρ : 0 < |z.2 k| := abs_pos.2 h0
  have h := abs_mul_timeDeriv_scaleMollify_le_of_half_le hm hθ.le hH hψ hψc hρ h1.le z.1
    (fun j => z.2 (k.succAbove j))
  have heq : |extProdCt ψ m (splitMap k z)| = |(|z.2 k|) * ((|z.2 k| ^ 2)⁻¹ *
      scaleMollify (timeKernel ψ) m z.1 |z.2 k| (fun j => z.2 (k.succAbove j)))| := by
    simp only [extProdCt, splitMap_apply, abs_mul, abs_inv, abs_abs, abs_pow]
    field_simp
  rw [abs_mul, heq, abs_of_nonneg (liftCut_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (liftCut_le_one _)).trans h

end Deriv

/-- `f` is `C¹`. -/
theorem contDiff_flatProd (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (k : Fin (N + 1)) : ContDiff ℝ 1 (flatProd ψ m k) :=
  ((contDiff_liftCut_coord k).of_le (by norm_num)).mul
    ((contDiff_extProd hm hθ hH hL hψ hψc hψ1).comp (splitMap k).contDiff)

/-! ### Smooth data -/

/-- **`M w ∈ W^{1,2}_p(Q)` for smooth data**, with the derivatives written through the bounded
multipliers `M`, `x_k D_i M`, `∂_t f`, `D_j D_i f` (`f = x_k M`). -/
theorem isW12pSobolev_flatMult_liftW (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ)
    (hψ1 : ∫ q, ψ q = 1) (k : Fin (N + 1)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞)
    {φ : ℝ × (Fin (N + 1) → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφk : IsLiftKernel k φ) {lam : ℝ}
    (hlam : 1 ≤ lam) {g : ℝ × (Fin (N + 1) → ℝ) → ℂ} (hg : ContDiff ℝ 3 g)
    (hgc : HasCompactSupport g) (T : WithBot ℝ) :
    IsW12pSobolev p (neumannCyl k T) (fun z => (flatMult ψ m k z : ℂ) * liftW k φ lam g z)
      (fun z => (flatMult ψ m k z : ℂ) * liftW k φ lam (dTc g) z +
        (dT (flatProd ψ m k) z : ℂ) * liftH k φ lam g z)
      (fun i z => (flatMult ψ m k z : ℂ) * liftWx k φ lam g i z +
        (flatMultW ψ m k i z : ℂ) * liftH k φ lam g z)
      (fun i j z => (flatMult ψ m k z : ℂ) * liftWxx k φ lam g i j z +
        (flatMultW ψ m k j z : ℂ) * liftHx k φ lam g i z +
        (flatMultW ψ m k i z : ℂ) * liftHx k φ lam g j z +
        (sliceDeriv (dX (flatProd ψ m k) i) j z : ℂ) * liftH k φ lam g z) := by
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hg2 : ContDiff ℝ 2 g := hg.of_le (by norm_num)
  obtain ⟨R0, hR0⟩ := exists_liftH_all_eq_zero_of_far hφk.hasCompactSupport hlam hgc
  set R := max R0 0
  have hR : ∀ z, R < ‖z‖ → liftH k φ lam g z = 0 ∧ liftH k φ lam (dTc g) z = 0 ∧
      (∀ j, liftHx k φ lam g j z = 0) ∧ ∀ j i, liftHxx k φ lam g j i z = 0 :=
    fun z hz => hR0 z ((le_max_left R0 0).trans_lt hz)
  have hR00 : 0 ≤ R := le_max_right R0 0
  let b : ContDiffBump (0 : ℝ × (Fin (N + 1) → ℝ)) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set η : ℝ × (Fin (N + 1) → ℝ) → ℝ := fun z => b z * liftCut (z.2 k)
  have hη : ContDiff ℝ 2 η := (b.contDiff (n := 2)).mul (contDiff_liftCut_coord k)
  have hηR : ∀ z, R + 2 < ‖z‖ → η z = 0 := fun z hz => by
    have : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    simp [η, this]
  have hηk : ∀ z, 1 ≤ |z.2 k| → η z = 0 := fun z hz => by
    simp [η, liftCut_of_one_le_abs hz]
  have hW := isW12pSobolev_mul_extMul hm hθ hH hL hψ hψc hψ1 hη hηR k hηk hp1 hpt
    (isW12pSobolev_liftH (p := p) hφk hlam hg hgc T)
  -- near the support of the data, `η ⋅ (x_k E) = f`
  have hnear : ∀ z : ℝ × (Fin (N + 1) → ℝ), ‖z‖ < R + 1 →
      extMul ψ m η k =ᶠ[𝓝 z] flatProd ψ m k := fun z hz => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
    have hb : b y = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; exact hy.le)
    simp only [extMul, flatProd, η, hb, one_mul]
  have hT : ∀ z, ‖z‖ < R + 1 → dT (extMul ψ m η k) z = dT (flatProd ψ m k) z :=
    fun z hz => by simp only [dT]; rw [(hnear z hz).fderiv_eq]
  have hX : ∀ z, ‖z‖ < R + 1 → ∀ i,
      dX (extMul ψ m η k) i =ᶠ[𝓝 z] dX (flatProd ψ m k) i := fun z hz i =>
    ((hnear z hz).fderiv (𝕜 := ℝ)).mono fun y hy => by rw [dX, dX, hy]
  have hS : ∀ z, ‖z‖ < R + 1 → ∀ i j,
      sliceDeriv (dX (extMul ψ m η k) i) j z = sliceDeriv (dX (flatProd ψ m k) i) j z := by
    intro z hz i j
    have hsl : (fun x => dX (extMul ψ m η k) i (z.1, x)) =ᶠ[𝓝 z.2]
        fun x => dX (flatProd ψ m k) i (z.1, x) :=
      (hX z hz i).comp_tendsto ((continuous_const.prodMk continuous_id).tendsto' z.2 z rfl)
    simp only [sliceDeriv]
    rw [hsl.fderiv_eq]
  have hval : ∀ z, ‖z‖ < R + 1 → extMul ψ m η k z = z.2 k * flatMult ψ m k z := fun z hz =>
    ((hnear z hz).eq_of_nhds).trans (flatProd_eq k z)
  have hdX := dX_flatProd hm hψ1' hψc hψ1 hθ0 k
  have hQ := measurableSet_neumannCyl k T
  refine IsW12pSobolev.congr_ae hW ?_ ?_ (fun i => ?_) (fun i j => ?_)
  · filter_upwards [ae_restrict_mem hQ] with z hzQ
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [hval z (by linarith), liftW_eq_coord_mul_liftH]; push_cast; ring
    · simp [liftW_eq_coord_mul_liftH, (hR z hz).1]
  · filter_upwards [ae_restrict_mem hQ] with z hzQ
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [hval z (by linarith), hT z (by linarith), liftW_eq_coord_mul_liftH]; push_cast; ring
    · simp [liftW_eq_coord_mul_liftH, (hR z hz).1, (hR z hz).2.1]
  · filter_upwards [ae_restrict_mem hQ] with z hzQ
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [hval z (by linarith), (hX z (by linarith) i).eq_of_nhds, hdX, liftWx_eq_liftH]
      push_cast; ring
    · simp [liftWx_eq_liftH, (hR z hz).1, (hR z hz).2.2.1]
  · filter_upwards [ae_restrict_mem hQ] with z hzQ
    have hzk : 0 < z.2 k := hzQ.2
    rw [liftWxx_eq_liftH k hφ hφk.hasCompactSupport lam hg2 hgc i j hzk]
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [hval z (by linarith), (hX z (by linarith) i).eq_of_nhds,
        (hX z (by linarith) j).eq_of_nhds, hS z (by linarith) i j, hdX, hdX]
      push_cast; ring
    · simp [(hR z hz).1, (hR z hz).2.2.1, (hR z hz).2.2.2]

/-! ### Closure -/

/-- **The multiplied half-space lift.** For `1 ≤ p < ∞`, `θ > ½`, a boundary coefficient
`m ∈ M_θ(K, L, H)` and a `C²` kernel `ψ` with compact support and `∫ ψ = 1`, the multiplier
`M = flatMult ψ m k` satisfies `FlatMulLift`: every `g ∈ G(Q)` has a half-space lift `w`
(with the factor `w = x_k H`) such that `M w ∈ W^{1,2}_p(Q)` with the Leibniz derivatives
`D_i(M w) = (x_k D_i M / x_k) w + M D_i w`. -/
theorem flatMulLift_flatMult (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 < θ) (hH : 0 ≤ H)
    (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1)
    (k : Fin (N + 1)) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (T : WithBot ℝ) :
    FlatMulLift p k T (flatMult ψ m k) (fun i z => flatMultW ψ m k i z / z.2 k) := by
  intro g gt gx hG
  have hθ0 : 0 < θ := by linarith
  have hψ1' : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, 1 ≤ lam := ⟨1, le_rfl⟩
  obtain ⟨φ, hφ, hφc, -, hφ1, hφs⟩ := exists_liftKernel k
  have hφk : IsLiftKernel k φ := ⟨hφ.continuous, hφc, hφs⟩
  have hφ' : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  obtain ⟨N0, hN0, hN⟩ := exists_wNormLam_liftW_le hp1 hpt k hφ hφk
  set Q := neumannCyl k T
  have hQ : MeasurableSet Q := measurableSet_neumannCyl k T
  obtain ⟨gs, hgs, he⟩ := exists_fast_smooth_data hp1 hpt lam hG
  have hgs2 : ∀ n, ContDiff ℝ 2 (gs n) := fun n => (hgs n).1.of_le (by simp)
  have hgs3 : ∀ n, ContDiff ℝ 3 (gs n) := fun n => (hgs n).1.of_le (by simp)
  set u : ℕ → ℝ × (Fin (N + 1) → ℝ) → ℂ := fun n => liftW k φ lam (gs n)
  set ut : ℕ → ℝ × (Fin (N + 1) → ℝ) → ℂ := fun n => liftW k φ lam (dTc (gs n))
  set ux : ℕ → Fin (N + 1) → ℝ × (Fin (N + 1) → ℝ) → ℂ := fun n => liftWx k φ lam (gs n)
  set uxx : ℕ → Fin (N + 1) → Fin (N + 1) → ℝ × (Fin (N + 1) → ℝ) → ℂ :=
    fun n => liftWxx k φ lam (gs n)
  have hW : ∀ n, IsW12pSobolev p Q (u n) (ut n) (ux n) (uxx n) := fun n =>
    isW12pSobolev_liftW hφ hφk hlam (hgs2 n) (hgs n).2 T
  have hB : ∀ n, IsW01pZeroWith p Q (fun z => ux n k z - gs n z)
      (fun i z => uxx n k i z - dXc (gs n) i z) := fun n =>
    isW01pZeroWith_liftWx_sub hp1 hpt hφ hφk hφ1 hlam (hgs2 n) (hgs n).2 T
  have hcau : ∀ n n', wNormLam p Q lam (u n - u n') (ut n - ut n') (ux n - ux n')
      (uxx n - uxx n') ≤ N0 * ((1 / 2) ^ n + (1 / 2) ^ n') := fun n n' =>
    (wNormLam_lift_sub_le hp1 T hφ hφk hN hlam (hgs2 n) (hgs2 n')).trans
      (mul_le_mul' le_rfl (add_le_add (he n) (he n')))
  obtain ⟨U, hUm, hU⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).1) hN0
    fun n n' => (eLpNorm_le_wNormLam_0 hlam _ _ _ _).trans (hcau n n')
  obtain ⟨Ut, hUtm, hUt⟩ := exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.1) hN0
    fun n n' => (eLpNorm_le_wNormLam_t _ _ _ _).trans (hcau n n')
  have hx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.1 i) hN0
    fun n n' => (eLpNorm_le_wNormLam_x hlam _ _ _ _ i).trans (hcau n n')
  choose Ux hUxm hUx using hx
  have hxx := fun i j => exists_tendsto_of_eLpNorm_sub_le hp1 (fun n => (hW n).2.2.2.1 i j)
    hN0 fun n n' => (eLpNorm_le_wNormLam_xx _ _ _ _ i j).trans (hcau n n')
  choose Uxx hUxxm hUxx using hxx
  -- data errors
  have hpow : Tendsto (fun n : ℕ => ((1 : ℝ≥0∞) / 2) ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hs1 : 1 ≤ ENNReal.ofReal (Real.sqrt lam) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have hg0 : ∀ n, eLpNorm (gs n - g) p (volume.restrict Q) ≤ (1 / 2) ^ n := fun n =>
    ((le_mul_of_one_le_left zero_le hs1).trans (le_add_right le_add_self)).trans (he n)
  have hgx0 : ∀ n i, eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q) ≤ (1 / 2) ^ n :=
    fun n i => ((Finset.single_le_sum
      (f := fun i => eLpNorm (dXc (gs n) i - gx i) p (volume.restrict Q)) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (le_add_right (le_add_right le_rfl))).trans (he n)
  have sq : ∀ {a : ℕ → ℝ≥0∞}, (∀ n, a n ≤ (1 / 2) ^ n) → Tendsto a atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow (fun _ => zero_le) h
  have hsub : ∀ {a b : ℕ → ℝ × (Fin (N + 1) → ℝ) → ℂ} {F G : ℝ × (Fin (N + 1) → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (a n - F) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (b n - G) p (volume.restrict Q)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => a n z - b n z) - fun z => F z - G z) p
        (volume.restrict Q)) atTop (𝓝 0) := fun {a b F G} ha hb => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ha.add hb) (fun _ => zero_le) fun n => ?_
    have : ((fun z => a n z - b n z) - fun z => F z - G z) = (a n - F) - (b n - G) := by
      funext z; simp only [Pi.sub_apply]; ring
    rw [this]
    exact eLpNorm_sub_le hp1
  have hBlim : IsW01pZeroWith p Q (fun z => Ux k z - g z) (fun i z => Uxx k i z - gx i z) :=
    IsW01pZeroWith.of_tendsto hp1 hB ((hUxm k).sub hG.1) (fun i => (hUxxm k i).sub (hG.2.2.1 i))
      (hsub (hUx k) (sq hg0))
      (fun i => hsub (hUxx k i) (sq fun n => hgx0 n i))
  have hU0 : IsW01pZeroWith p Q U Ux := IsW01pZeroWith.of_tendsto hp1
    (fun n => isW01pZeroWith_liftW hp1 hpt hφ hφk hlam (hgs2 n) (hgs n).2 T) hUm hUxm hU hUx
  have hUj : ∀ j, j ≠ k → IsW01pZeroWith p Q (Ux j) (Uxx j) := fun j hj =>
    IsW01pZeroWith.of_tendsto hp1
      (fun n => isW01pZeroWith_liftWx_of_ne hp1 hpt hφ hφk hlam (hgs2 n) (hgs n).2 hj T)
      (hUxm j) (hUxxm j) (hUx j) (hUxx j)
  -- the factor `H = χ(√λ x_k) P_φ g`
  set μ := volume.restrict Q
  obtain ⟨Kk, hKt, hK⟩ := exists_liftKernels_bound hφ hφk
  obtain ⟨B, -, hBc⟩ := exists_liftCut_bound
  have hcs : ∀ {f : ℝ × (Fin (N + 1) → ℝ) → ℂ} {R : ℝ}, (∀ z, R < ‖z‖ → f z = 0) →
      HasCompactSupport f := fun {f R} hf =>
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun z hz => hf z (by
      rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz)
  have memQ : ∀ {f : ℝ × (Fin (N + 1) → ℝ) → ℂ} {R : ℝ}, Continuous f →
      (∀ z, R < ‖z‖ → f z = 0) → MemLp f p μ := fun hf h0 =>
    (hf.memLp_of_hasCompactSupport (hcs h0)).restrict _
  have bdd : ∀ {f : ℝ × (Fin (N + 1) → ℝ) → ℂ} {R : ℝ}, Continuous f →
      (∀ z, R < ‖z‖ → f z = 0) → IsBddContExtendsToClosure (halfCyl k) f := fun hf h0 => by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support (hcs h0)
    exact ⟨⟨C, fun z _ => hC z⟩, hf.continuousOn, _, hf.continuousOn, fun _ _ => rfl⟩
  have hcont := fun n => continuous_liftH_liftHx hφ hφk (lam := lam) (hgs2 n) (hgs n).2
  have hfar := fun n => exists_liftH_eq_zero_of_far hφ hφk (g := gs n) (hgs n).2 hlam
  choose R hR using hfar
  have hHn : ∀ n, MemLp (liftH k φ lam (gs n)) p μ := fun n =>
    memQ (hcont n).1 fun z hz => (hR n z hz).1
  have hHxn : ∀ n i, MemLp (liftHx k φ lam (gs n) i) p μ := fun n i =>
    memQ ((hcont n).2 i) fun z hz => (hR n z hz).2 i
  have hd12 : ∀ n n', ContDiff ℝ 1 (gs n - gs n') := fun n n' =>
    ((hgs2 n).sub (hgs2 n')).of_le (by norm_num)
  have hgN : ∀ n n', liftGNorm p k T lam (gs n - gs n') ≤ (1 / 2) ^ n + (1 / 2) ^ n' :=
    fun n n' => (liftGNorm_sub_le hp1 k T lam (g := g) (gt := gt) (gx := gx)
      ((hgs2 n).of_le (by norm_num)) ((hgs2 n').of_le (by norm_num))).trans
      (add_le_add (he n) (he n'))
  obtain ⟨Hf, hHm, hH'⟩ := exists_tendsto_of_eLpNorm_sub_le hp1
    (f := fun n => liftH k φ lam (gs n)) hHn hKt fun n n' => by
      rw [← liftH_sub (hg := hgs2 n) (hψk := hφk) (hg₂ := hgs2 n')]
      exact (eLpNorm_liftH_le hp1 hpt T hφ hφk hK hlam (hd12 n n')).trans
        (mul_le_mul_right (hgN n n') _)
  have hCt : (ENNReal.ofReal B + 4) * Kk ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, by norm_num⟩) hKt
  have hHx := fun i => exists_tendsto_of_eLpNorm_sub_le hp1
    (f := fun n => liftHx k φ lam (gs n) i) (fun n => hHxn n i) hCt fun n n' => by
      rw [← liftHx_sub (hψ := hφ) (hψk := hφk) (hg := hgs2 n) (hg₂ := hgs2 n')]
      exact (eLpNorm_liftHx_le hp1 hpt T hφ hφk hK hlam (hd12 n n') (fun r => (hBc r).1)
        i).trans (mul_le_mul_right (hgN n n') _)
  choose Hfx hHxm hHx using hHx
  -- smooth approximants of `H`
  have happ : ∀ n : ℕ, ∃ χ : ℝ × (Fin (N + 1) → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      HasCompactSupport χ ∧
      eLpNorm (χ - liftH k φ lam (gs n)) p (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ χ z (dirX i) - liftHx k φ lam (gs n) i z) p
        (volume.restrict (halfCyl k)) ≤ (n : ℝ≥0∞)⁻¹ := fun n =>
    exists_smooth_approx_reflect hp1 hpt (bdd (hcont n).1 fun z hz => (hR n z hz).1)
      (fun i => bdd ((hcont n).2 i) fun z hz => (hR n z hz).2 i)
      (fun i z _ => hasDerivAt_liftH_line k i lam hφ.continuous hφc
        ((hgs n).1.of_le (by simp)) (hgs n).2 z)
      (fun z _ hz => (hR n z hz).1) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose χs hχs hχc hχ0 hχ1 using happ
  have hμν : μ ≤ volume.restrict (halfCyl k) := Measure.restrict_mono
    (inter_subset_right : neumannCyl k T ⊆ {z | 0 < z.2 k}) le_rfl
  have key : ∀ {a b c : ℝ × (Fin (N + 1) → ℝ) → ℂ}, eLpNorm (fun z => a z - c z) p μ ≤
      eLpNorm (fun z => a z - b z) p (volume.restrict (halfCyl k)) +
        eLpNorm (fun z => b z - c z) p μ := fun {a b c} => by
    calc eLpNorm (fun z => a z - c z) p μ =
          eLpNorm ((fun z => a z - b z) + fun z => b z - c z) p μ := by
          congr 1; funext z; simp
      _ ≤ eLpNorm (fun z => a z - b z) p μ + eLpNorm (fun z => b z - c z) p μ :=
          eLpNorm_add_le hp1
      _ ≤ _ := add_le_add (eLpNorm_mono_measure _ hμν) le_rfl
  have lim : ∀ {e : ℕ → ℝ≥0∞} {f : ℕ → ℝ≥0∞}, (∀ n, e n ≤ (n : ℝ≥0∞)⁻¹ + f n) →
      Tendsto f atTop (𝓝 0) → Tendsto e atTop (𝓝 0) := fun {e f} h hf =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_inv_nat_nhds_zero.add hf) (fun _ => zero_le) h
  -- `U = x_k H` a.e.
  have hUH : U =ᵐ[μ] fun z => (z.2 k : ℂ) * Hf z := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0 hU).exists_seq_tendsto_ae
    obtain ⟨ms, hms, hae2⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
      (f := fun i => liftH k φ lam (gs (ns i))) (hH'.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hae, hae2] with z hz1 hz2
    refine tendsto_nhds_unique (hz1.comp hms.tendsto_atTop) ?_
    exact (hz2.const_mul (z.2 k : ℂ)).congr fun i =>
      (liftW_eq_coord_mul_liftH k φ lam (gs (ns (ms i))) z).symm
  -- the multipliers
  obtain ⟨KM, LM, hMl⟩ := isLipMult_flatMult hm hθ.le hH hL hψ hψc k
  choose KW LW hWl using fun i => isLipMult_flatMultW hm hθ.le hH hL hψ hψc k i
  have hdX := dX_flatProd hm hψ1' hψc hψ1 hθ0 k
  have hSb : ∀ i, ∃ C, ∀ j z, |sliceDeriv (dX (flatProd ψ m k) i) j z| ≤ C := fun i => by
    have hl := (((IsLipMult.const (d := N + 1) (kr i k)).mul hMl).add (hWl i)).abs_L
    obtain ⟨Ll, hLl0, hlip⟩ : ∃ Ll : ℝ, 0 ≤ Ll ∧ ∀ t (x y : Fin (N + 1) → ℝ),
        |dX (flatProd ψ m k) i (t, x) - dX (flatProd ψ m k) i (t, y)| ≤ Ll * ‖x - y‖ :=
      ⟨_, abs_nonneg _, fun t x y => by rw [hdX, hdX]; exact hl.lip t x y⟩
    exact ⟨Ll, fun j z => abs_sliceDeriv_le hLl0 hlip j z⟩
  choose CS hCS using hSb
  have hFt := abs_dT_flatProd_le hm hψ1' hψc hψ1 hθ hH k
  have hfC1 := contDiff_flatProd hm hθ hH hL hψ1' hψc hψ1 k
  have hFtm : AEStronglyMeasurable (dT (flatProd ψ m k)) μ :=
    ((hfC1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  have hSm : ∀ i j, AEStronglyMeasurable (sliceDeriv (dX (flatProd ψ m k) i) j) μ := fun i j =>
    (measurable_fderiv_apply_const_with_param ℝ
      (f := fun t x => dX (flatProd ψ m k) i (t, x))
      ((hfC1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (Pi.single j 1)).aestronglyMeasurable
  have hMm : AEStronglyMeasurable (flatMult ψ m k) μ := hMl.continuous.aestronglyMeasurable
  have hWm : ∀ i, AEStronglyMeasurable (flatMultW ψ m k i) μ := fun i =>
    (hWl i).continuous.aestronglyMeasurable
  have hn : ∀ n, IsW12pSobolev p Q (fun z => (flatMult ψ m k z : ℂ) * u n z)
      (fun z => (flatMult ψ m k z : ℂ) * ut n z +
        (dT (flatProd ψ m k) z : ℂ) * liftH k φ lam (gs n) z)
      (fun i z => (flatMult ψ m k z : ℂ) * ux n i z +
        (flatMultW ψ m k i z : ℂ) * liftH k φ lam (gs n) z)
      (fun i j z => (flatMult ψ m k z : ℂ) * uxx n i j z +
        (flatMultW ψ m k j z : ℂ) * liftHx k φ lam (gs n) i z +
        (flatMultW ψ m k i z : ℂ) * liftHx k φ lam (gs n) j z +
        (sliceDeriv (dX (flatProd ψ m k) i) j z : ℂ) * liftH k φ lam (gs n) z) := fun n =>
    isW12pSobolev_flatMult_liftW hm hθ hH hL hψ hψc hψ1 k hp1 hpt hφ' hφk hlam (hgs3 n)
      (hgs n).2 T
  have mul : ∀ {c : ℝ × (Fin (N + 1) → ℝ) → ℝ} {C : ℝ} {F : ℝ × (Fin (N + 1) → ℝ) → ℂ},
      AEStronglyMeasurable c μ → (∀ z, |c z| ≤ C) → MemLp F p μ →
      MemLp (fun z => (c z : ℂ) * F z) p μ := fun hc hC hF =>
    BoundaryStraightening.memLp_ofReal_mul hc (ae_of_all _ hC) hF
  have tm : ∀ {c : ℝ × (Fin (N + 1) → ℝ) → ℝ} {C : ℝ} {f : ℕ → ℝ × (Fin (N + 1) → ℝ) → ℂ}
      {F : ℝ × (Fin (N + 1) → ℝ) → ℂ}, AEStronglyMeasurable c μ → (∀ z, |c z| ≤ C) →
      (∀ n, MemLp (f n) p μ) → MemLp F p μ →
      Tendsto (fun n => eLpNorm (f n - F) p μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => (c z : ℂ) * f n z) - fun z => (c z : ℂ) * F z) p μ)
        atTop (𝓝 0) := fun hc hC hf hF h =>
    tendsto_eLpNorm_ofReal_mul hc hC (fun n => (hf n).aestronglyMeasurable)
      hF.aestronglyMeasurable h
  have ad := fun {a b : ℕ → ℝ × (Fin (N + 1) → ℝ) → ℂ} {A B : ℝ × (Fin (N + 1) → ℝ) → ℂ}
    (h₁ : Tendsto (fun n => eLpNorm (a n - A) p μ) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (b n - B) p μ) atTop (𝓝 0)) =>
    tendsto_eLpNorm_add_sub hp1 h₁ h₂
  have c0 := tm hMm hMl.abs_le (fun n => (hW n).1) hUm hU
  have ct := ad (tm hMm hMl.abs_le (fun n => (hW n).2.1) hUtm hUt) (tm hFtm hFt hHn hHm hH')
  have cx := fun i => ad (tm hMm hMl.abs_le (fun n => (hW n).2.2.1 i) (hUxm i) (hUx i))
    (tm (hWm i) (hWl i).abs_le hHn hHm hH')
  have cxx := fun i j => ad (ad (ad
    (tm hMm hMl.abs_le (fun n => (hW n).2.2.2.1 i j) (hUxxm i j) (hUxx i j))
    (tm (hWm j) (hWl j).abs_le (fun n => hHxn n i) (hHxm i) (hHx i)))
    (tm (hWm i) (hWl i).abs_le (fun n => hHxn n j) (hHxm j) (hHx j)))
    (tm (hSm i j) (hCS i j) hHn hHm hH')
  have hVlim := BoundaryStraightening.IsW12pSobolev.of_tendsto_p hp1 hpt
    (ut := fun z => (flatMult ψ m k z : ℂ) * Ut z + (dT (flatProd ψ m k) z : ℂ) * Hf z)
    (ux := fun i z => (flatMult ψ m k z : ℂ) * Ux i z + (flatMultW ψ m k i z : ℂ) * Hf z)
    (uxx := fun i j z => (flatMult ψ m k z : ℂ) * Uxx i j z +
      (flatMultW ψ m k j z : ℂ) * Hfx i z + (flatMultW ψ m k i z : ℂ) * Hfx j z +
      (sliceDeriv (dX (flatProd ψ m k) i) j z : ℂ) * Hf z) hn (mul hMm hMl.abs_le hUm)
    ((mul hMm hMl.abs_le hUtm).add (mul hFtm hFt hHm))
    (fun i => (mul hMm hMl.abs_le (hUxm i)).add (mul (hWm i) (hWl i).abs_le hHm))
    (fun i j => (((mul hMm hMl.abs_le (hUxxm i j)).add
      (mul (hWm j) (hWl j).abs_le (hHxm i))).add (mul (hWm i) (hWl i).abs_le (hHxm j))).add
      (mul (hSm i j) (hCS i j) hHm)) (by
        unfold w12pNorm
        simpa using ((c0.add ct).add (tendsto_finsetSum Finset.univ fun i _ => cx i)).add
          (tendsto_finsetSum Finset.univ fun i _ =>
            tendsto_finsetSum Finset.univ fun j _ => cxx i j))
  refine ⟨U, Ux, hBlim.isW01pZero, hU0.isW01pZero, fun j hj => (hUj j hj).isW01pZero,
    ⟨Hf, Hfx, hHm, hHxm, hUH, χs, hχs, hχc,
      lim (fun n => (key (b := liftH k φ lam (gs n))).trans (add_le_add (hχ0 n) le_rfl)) hH',
      fun i => lim (fun n => (key (b := liftHx k φ lam (gs n) i)).trans
        (add_le_add (hχ1 n i) le_rfl)) (hHx i)⟩, _, _,
    ReactionDiffusionLib.Krylov.IsW12pSobolev.congr_ae hVlim EventuallyEq.rfl EventuallyEq.rfl
      (fun i => ?_) (fun i j => EventuallyEq.rfl)⟩
  filter_upwards [hUH, ae_restrict_mem hQ] with z hz hzQ
  have hz0 : (z.2 k : ℂ) ≠ 0 := by exact_mod_cast (hzQ.2 : 0 < z.2 k).ne'
  simp only [hz]
  push_cast
  field_simp
  ring

/-- **`FlatMulLiftAll` holds** for `1 ≤ p < ∞` and every `T`. -/
theorem flatMulLiftAll {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (T : WithBot ℝ) :
    FlatMulLiftAll p T := by
  intro n θ K L H ψ m hm hθ hL hH hψ hψc _ hψ1
  exact flatMulLift_flatMult hm hθ hH hL (hψ.of_le (by simp)) hψc hψ1 _ hp1 hpt T

open scoped NNReal in
/-- **The oblique lift on `Q_T = (T, ∞) × Ω` for every `T`** under the hypotheses of the target
theorem on `β` and `γ` (`obliqueLift_of_flatMulLiftAll` with its input `FlatMulLiftAll` discharged
by `flatMulLiftAll`). -/
theorem obliqueLift_of_frozen_flat {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsC11Domain hd Ω)
    {K δ θ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hθ : 1 / 2 < θ)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    (hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K)
    (hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y)
    (hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
      |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ)
    (hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K)
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal hd Ω x i|) :
    ∀ T : WithBot ℝ, ObliqueLift p (parabolicCyl Ω T) β γ :=
  obliqueLift_of_flatMulLiftAll hp1 hp hd hΩ hK hδ hθ hβ_lipx hβ_holt hβ_bdd hγ_lipx hγ_holt
    hγ_bdd hobl fun T => flatMulLiftAll hp1 hp T

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
