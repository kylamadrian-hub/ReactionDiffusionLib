/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Products of `C^{1,2}(Ω̄)` functions with smooth functions; scaled cut-offs

Infrastructure for Krylov, GSM 96, Definition 2.2.1 (p. 51): "the set `C_0^{r,k+2r}(ℝ^{d+1}_T)`
turns out to be dense in `W^{r,k+2r}_p(ℝ^{d+1}_T)`". The proof multiplies the defining sequence
by cut-offs `ζ(c z)`, `c ↓ 0`.

* `IsC12BarWitness.mul_smooth`: Leibniz rule for `v ζ`, `v ∈ C^{1,2}(Ω̄)`, `ζ ∈ C^2` with
  bounded derivatives up to the order used.
* `cutoff`: `ζ_c(z) = b(c z)` for a fixed bump `b` equal to `1` on the unit ball, with the
  bounds `|∂_t ζ_c|, |D_i ζ_c| ≤ c C`, `|D_j D_i ζ_c| ≤ c² C`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff

variable {d : ℕ}

/-- The direction `(1, 0)` of the time axis. -/
def dirT : ℝ × (Fin d → ℝ) := ((1 : ℝ), 0)

/-- The direction `(0, e_i)` of the `i`-th spatial axis. -/
def dirX (i : Fin d) : ℝ × (Fin d → ℝ) := ((0 : ℝ), Pi.single i 1)

/-- `∂_t φ`. -/
noncomputable def dT (φ : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ := fderiv ℝ φ z dirT

/-- `D_i φ`. -/
noncomputable def dX (φ : ℝ × (Fin d → ℝ) → ℝ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ φ z (dirX i)

/-- `D_j D_i φ`. -/
noncomputable def dXX (φ : ℝ × (Fin d → ℝ) → ℝ) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  fderiv ℝ (dX φ i) z (dirX j)

theorem hasDerivAt_timeLine (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => ((s, z.2) : ℝ × (Fin d → ℝ))) dirT z.1 :=
  HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2)

theorem hasDerivAt_spaceLine (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    HasDerivAt (fun s : ℝ => ((z.1, Function.update z.2 i s) : ℝ × (Fin d → ℝ))) (dirX i)
      (z.2 i) :=
  HasDerivAt.prodMk (hasDerivAt_const (z.2 i) z.1) (hasDerivAt_update z.2 i (z.2 i))

/-- Derivatives of a differentiable real function along the coordinate lines, as complex
derivatives. -/
theorem hasDerivAt_time_of_diff {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => (φ (s, z.2) : ℂ)) (dT φ z : ℂ) z.1 :=
  ((hφ z).hasFDerivAt.comp_hasDerivAt_of_eq z.1 (hasDerivAt_timeLine z) rfl).ofReal_comp

theorem hasDerivAt_space_of_diff {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    HasDerivAt (fun s : ℝ => (φ (z.1, Function.update z.2 i s) : ℂ)) (dX φ i z : ℂ) (z.2 i) :=
  ((hφ z).hasFDerivAt.comp_hasDerivAt_of_eq (z.2 i) (hasDerivAt_spaceLine z i)
    (by simp)).ofReal_comp

/-- A `C^2` function and its derivatives `∂_t φ`, `D_i φ`, `D_j D_i φ` are bounded. -/
def IsC2Bdd (φ : ℝ × (Fin d → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ (∃ C, ∀ z, |φ z| ≤ C) ∧ (∃ C, ∀ z, |dT φ z| ≤ C) ∧
    (∀ i, ∃ C, ∀ z, |dX φ i z| ≤ C) ∧ ∀ i j, ∃ C, ∀ z, |dXX φ i j z| ≤ C

theorem IsC2Bdd.differentiable_dX {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) (i : Fin d) :
    ContDiff ℝ 1 (dX φ i) :=
  (hφ.1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem IsC2Bdd.continuous_dT {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) :
    Continuous (dT φ) :=
  (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem IsC2Bdd.continuous_dXX {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) (i j : Fin d) :
    Continuous (dXX φ i j) :=
  ((hφ.differentiable_dX i).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- A bounded continuous complex function times a function in `C^{1,2}(Ω̄)`'s component class. -/
theorem IsBddContExtendsToClosure.mul_bdd {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψb : ∃ C, ∀ z, |ψ z| ≤ C) :
    IsBddContExtendsToClosure Ω (fun z => g z * ψ z) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  obtain ⟨D, hD⟩ := hψb
  have hψc : Continuous fun z => (ψ z : ℂ) := Complex.continuous_ofReal.comp hψ
  refine ⟨⟨C * D, fun z hz => ?_⟩, hgc.mul hψc.continuousOn, fun z => G z * ψ z,
    hGc.mul hψc.continuousOn, fun z hz => by simp [hGe hz]⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hC z hz) (hD z) (abs_nonneg _) ((norm_nonneg _).trans (hC z hz))

/-- **Leibniz rule in `C^{1,2}(Ω̄)`**: `v ζ` with `(vζ)_t = v_t ζ + v ζ_t`,
`D_i(vζ) = (D_i v) ζ + v D_i ζ`,
`D_j D_i (vζ) = (D_j D_i v) ζ + (D_i v)(D_j ζ) + (D_j v)(D_i ζ) + v D_j D_i ζ`. -/
theorem IsC12BarWitness.mul_smooth {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : IsC2Bdd φ) :
    IsC12BarWitness Ω (fun z => v z * φ z) (fun z => vt z * φ z + v z * dT φ z)
      (fun i z => vx i z * φ z + v z * dX φ i z)
      (fun i j z => vxx i j z * φ z + vx i z * dX φ j z + (vx j z * dX φ i z +
        v z * dXX φ i j z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  have hd : Differentiable ℝ φ := hφ.1.differentiable (by norm_num)
  have hdx : ∀ i, Differentiable ℝ (dX φ i) := fun i =>
    (hφ.differentiable_dX i).differentiable (by norm_num)
  have hcx : ∀ i, Continuous (dX φ i) := fun i => (hφ.differentiable_dX i).continuous
  have hct := hφ.continuous_dT
  have hcxx := hφ.continuous_dXX
  obtain ⟨-, hb0, hbt, hbx, hbxx⟩ := hφ
  refine ⟨fun z hz => ?_, fun i z hz => ?_, fun i j z hz => ?_, h4.mul_bdd hd.continuous hb0,
    (h5.mul_bdd hd.continuous hb0).add (h4.mul_bdd hct hbt),
    fun i => ((h6 i).mul_bdd hd.continuous hb0).add (h4.mul_bdd (hcx i) (hbx i)),
    fun i j => (((h7 i j).mul_bdd hd.continuous hb0).add ((h6 i).mul_bdd (hcx j) (hbx j))).add
      (((h6 j).mul_bdd (hcx i) (hbx i)).add (h4.mul_bdd (hcxx i j) (hbxx i j)))⟩
  · exact (h1 z hz).fun_mul (hasDerivAt_time_of_diff hd z)
  · simpa using (h2 i z hz).fun_mul (hasDerivAt_space_of_diff hd z i)
  · have ha := (h3 i j z hz).fun_mul (hasDerivAt_space_of_diff hd z j)
    have hb := (h2 j z hz).fun_mul (hasDerivAt_space_of_diff (hdx i) z j)
    convert ha.fun_add hb using 1
    simp only [Function.update_eq_self, Prod.mk.eta, dXX, dX]

/-! ### Scaled cut-offs -/

/-- `fderiv (w ↦ g (c w)) z e = c · fderiv g (c z) e`. -/
theorem fderiv_comp_smul_apply {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (c : ℝ)
    (z e : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun w => g (c • w)) z e = c * fderiv ℝ g (c • z) e := by
  have h : HasFDerivAt (fun w => g (c • w))
      ((fderiv ℝ g (c • z)).comp (c • ContinuousLinearMap.id ℝ _)) z :=
    (hg (c • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul c)
  rw [h.fderiv]
  simp

/-- A fixed bump function on `ℝ^{d+1}`: `1` on the closed unit ball, `0` outside the ball of
radius `2`. -/
noncomputable def bump0 : ContDiffBump (0 : ℝ × (Fin d → ℝ)) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cut-off `ζ_c(z) = b(c z)`. -/
noncomputable def cutoff (c : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ := bump0 (d := d) (c • z)

theorem contDiff_bump0 : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) => bump0 (d := d) z :=
  ContDiffBump.contDiff _

theorem dT_cutoff (c : ℝ) :
    dT (cutoff (d := d) c) = fun z => c * dT (fun w => bump0 (d := d) w) (c • z) := by
  funext z
  exact fderiv_comp_smul_apply (contDiff_bump0.differentiable (by simp)) c z dirT

theorem dX_cutoff (c : ℝ) (i : Fin d) :
    dX (cutoff (d := d) c) i = fun z => c * dX (fun w => bump0 (d := d) w) i (c • z) := by
  funext z
  exact fderiv_comp_smul_apply (contDiff_bump0.differentiable (by simp)) c z (dirX i)

theorem dXX_cutoff (c : ℝ) (i j : Fin d) :
    dXX (cutoff (d := d) c) i j =
      fun z => c * (c * dXX (fun w => bump0 (d := d) w) i j (c • z)) := by
  have hdx : Differentiable ℝ (dX (fun w : ℝ × (Fin d → ℝ) => bump0 (d := d) w) i) :=
    ((contDiff_bump0.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by norm_num)
  funext z
  simp only [dXX, dX_cutoff]
  rw [fderiv_const_mul (a := fun w => dX (fun w => bump0 (d := d) w) i (c • w))
    ((hdx.comp (differentiable_id.const_smul c)) z) c]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_comp_smul_apply hdx]

/-- Bounds of the bump function and its derivatives. -/
theorem isC2Bdd_bump0 : IsC2Bdd fun z : ℝ × (Fin d → ℝ) => bump0 (d := d) z := by
  set b : ℝ × (Fin d → ℝ) → ℝ := fun z => bump0 (d := d) z
  have hb : ContDiff ℝ ∞ b := contDiff_bump0
  have hs : HasCompactSupport b := ContDiffBump.hasCompactSupport _
  have hdx : ∀ i, ContDiff ℝ 1 (dX b i) := fun i =>
    (hb.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have hsT : HasCompactSupport (dT b) := hs.fderiv_apply (𝕜 := ℝ) dirT
  have hsX : ∀ i, HasCompactSupport (dX b i) := fun i => hs.fderiv_apply (𝕜 := ℝ) (dirX i)
  have hsXX : ∀ i j, HasCompactSupport (dXX b i j) := fun i j =>
    (hsX i).fderiv_apply (𝕜 := ℝ) (dirX j)
  have bnd : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Continuous f → HasCompactSupport f →
      ∃ C, ∀ z, |f z| ≤ C := fun hf hfs => by
    obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf
    exact ⟨C, fun z => by simpa [Real.norm_eq_abs] using hC z⟩
  refine ⟨hb.of_le (by simp), ⟨1, fun z => ?_⟩, bnd ((hb.continuous_fderiv (by simp)).clm_apply
    continuous_const) hsT, fun i => bnd (hdx i).continuous (hsX i), fun i j =>
    bnd (((hdx i).continuous_fderiv (by norm_num)).clm_apply continuous_const) (hsXX i j)⟩
  rw [abs_of_nonneg (ContDiffBump.nonneg' _ _)]
  exact ContDiffBump.le_one _

/-- The cut-off `ζ_c` for `0 < c ≤ 1`: values in `[0, 1]`, `ζ_c(z) = 1` for `‖c z‖ ≤ 1`, and its
derivatives are bounded by `c C`, `c C`, `c² C` with `C` independent of `c`. -/
theorem cutoff_props : ∃ C : ℝ, 0 ≤ C ∧ ∀ c : ℝ, 0 ≤ c →
    IsC2Bdd (cutoff (d := d) c) ∧ (∀ z, 0 ≤ cutoff (d := d) c z ∧ cutoff (d := d) c z ≤ 1) ∧
    (∀ z, ‖c • z‖ ≤ 1 → cutoff (d := d) c z = 1) ∧ (∀ z, ‖c • z‖ ≥ 2 → cutoff (d := d) c z = 0) ∧
    (∀ z, |dT (cutoff (d := d) c) z| ≤ c * C) ∧ (∀ i z, |dX (cutoff (d := d) c) i z| ≤ c * C) ∧
    ∀ i j z, |dXX (cutoff (d := d) c) i j z| ≤ c * (c * C) := by
  obtain ⟨-, -, ⟨C1, h1⟩, h2, h3⟩ := (isC2Bdd_bump0 (d := d))
  choose C2 hC2 using h2
  choose C3 hC3 using h3
  set C := max (max C1 0) (max (∑ i, |C2 i|) (∑ i, ∑ j, |C3 i j|))
  have hC2' : ∀ i z, |dX (fun w : ℝ × (Fin d → ℝ) => bump0 (d := d) w) i z| ≤ C := fun i z =>
    (hC2 i z).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C2 i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans ((le_max_left _ _).trans
        (le_max_right _ _))))
  have hC3' : ∀ i j z, |dXX (fun w : ℝ × (Fin d → ℝ) => bump0 (d := d) w) i j z| ≤ C := fun i j z =>
    (hC3 i j z).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C3 i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans ((Finset.single_le_sum
        (f := fun i => ∑ j, |C3 i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hC1' : ∀ z, |dT (fun w : ℝ × (Fin d → ℝ) => bump0 (d := d) w) z| ≤ C := fun z =>
    (h1 z).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hC0 : 0 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C, hC0, fun c hc => ⟨⟨contDiff_bump0.comp (contDiff_id.const_smul c) |>.of_le
    (by simp), ⟨1, fun z => ?_⟩, ⟨c * C, fun z => ?_⟩, fun i => ⟨c * C, fun z => ?_⟩,
    fun i j => ⟨c * (c * C), fun z => ?_⟩⟩, fun z => ⟨ContDiffBump.nonneg' _ _,
    ContDiffBump.le_one _⟩, fun z hz => ?_, fun z hz => ?_, fun z => ?_, fun i z => ?_,
    fun i j z => ?_⟩⟩
  · simp only [cutoff]
    rw [abs_of_nonneg (ContDiffBump.nonneg' _ _)]
    exact ContDiffBump.le_one _
  all_goals first
    | (rw [dT_cutoff, abs_mul, abs_of_nonneg hc]
       exact mul_le_mul_of_nonneg_left (hC1' _) hc)
    | (rw [dX_cutoff, abs_mul, abs_of_nonneg hc]
       exact mul_le_mul_of_nonneg_left (hC2' _ _) hc)
    | (rw [dXX_cutoff, abs_mul, abs_mul, abs_of_nonneg hc]
       exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC3' _ _ _) hc) hc)
    | exact ContDiffBump.one_of_mem_closedBall _ (by simpa [bump0] using hz)
    | exact ContDiffBump.zero_of_le_dist _ (by simpa [bump0] using hz)

end ReactionDiffusionLib.Krylov

end
