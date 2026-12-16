/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.SolvCorr
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Theorem2_2_12
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Cutoff

/-!
# Test functions and the heat operator `∂_t + Δ − λ`

Infrastructure for Krylov, GSM 96, Theorem 2.1.6 (p. 50) and Theorem 2.2.8 (p. 54).

* `heatOpC λ φ = ∂_t φ + Δφ − λφ` for complex `φ ∈ C_0^∞(ℝ^{d+1})`, written with `fderiv`;
  it is additive and homogeneous, and real test functions are mapped to real functions.
* A complex `φ ∈ C_0^∞(ℝ^{d+1})` is in `C^{1,2}(Ω̄)` with its classical derivatives, vanishes
  for large `|t| + |x|`, and lies in `L_2` together with its derivatives.
* For `g ∈ L_2(ℝ^{d+1})` and a real `ψ ∈ C_0^∞(ℝ^{d+1})`, the correlation `corr g ψ` is in
  `W^{1,2}_2` with derivatives `corr g (∂ψ)`.
* The identity matrix is an admissible coefficient (`isCh4Coeff_one`), `L = Δ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod volume_isAddHaarMeasure_prod

/-! ### The identity coefficient -/

theorem modelOp_one (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) uxx z = ∑ i, uxx i i z := by
  simp [modelOp, Matrix.one_apply, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]

/-- The identity matrix satisfies the conditions of §2.1 with `κ = 1/2`. -/
theorem isCh4Coeff_one : IsCh4Coeff (1 / 2) (fun _ : ℝ => (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ⟨fun i j => aemeasurable_const, fun t i j => ?_, fun t ξ => ?_⟩
  · simp [Matrix.one_apply, eq_comm]
  · have h : ∑ i, ∑ j, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j = ∑ i, ξ i ^ 2 := by
      simp [Matrix.one_apply, sq]
    have h0 : 0 ≤ ∑ i, ξ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [h]
    constructor <;> nlinarith

/-! ### Real test functions -/

/-- `ψ ∈ C_0^∞(ℝ^{d+1})`, real-valued. -/
def IsTestR (ψ : ℝ × (Fin d → ℝ) → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

theorem IsTestR.fderiv_apply {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) (e : ℝ × (Fin d → ℝ)) :
    IsTestR fun z => fderiv ℝ ψ z e :=
  ⟨(hψ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hψ.2.fderiv_apply (𝕜 := ℝ) e⟩

theorem IsTestR.dT {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) : IsTestR (dT ψ) :=
  hψ.fderiv_apply dirT

theorem IsTestR.dX {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) (i : Fin d) : IsTestR (dX ψ i) :=
  hψ.fderiv_apply (dirX i)

theorem IsTestR.dXX {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) (i j : Fin d) :
    IsTestR (dXX ψ i j) :=
  (hψ.dX i).fderiv_apply (dirX j)

theorem IsTestR.continuous {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) : Continuous ψ :=
  hψ.1.continuous

theorem IsTestR.hasDerivAt_line {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ)
    (e u : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => ψ (u + s • e)) (fderiv ℝ ψ u e) 0 := by
  have hl : HasDerivAt (fun s : ℝ => u + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add u
  exact ((hψ.1.differentiable (by simp)) u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)

theorem IsTestR.comp_add {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) (y : ℝ × (Fin d → ℝ)) :
    IsTestR fun w => ψ (w + y) :=
  ⟨hψ.1.comp (contDiff_id.add contDiff_const), hψ.2.comp_homeomorph (Homeomorph.addRight y)⟩

/-- `∂_t ψ + Δψ − λψ` for a real function. -/
noncomputable def heatR (lam : ℝ) (ψ : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  dT ψ z + ∑ i, dXX ψ i i z - lam * ψ z

theorem fderiv_comp_add_apply (ψ : ℝ × (Fin d → ℝ) → ℝ) (y e : ℝ × (Fin d → ℝ)) :
    (fun z => fderiv ℝ (fun w => ψ (w + y)) z e) = fun z => fderiv ℝ ψ (z + y) e := by
  funext z
  rw [fderiv_comp_add_right]

theorem heatR_comp_add (lam : ℝ) (ψ : ℝ × (Fin d → ℝ) → ℝ) (y : ℝ × (Fin d → ℝ)) :
    heatR lam (fun w => ψ (w + y)) = fun w => heatR lam ψ (w + y) := by
  funext z
  have hx : ∀ i, dX (fun w => ψ (w + y)) i = fun w => dX ψ i (w + y) := fun i =>
    fderiv_comp_add_apply ψ y (dirX i)
  have hxx : ∀ i, dXX (fun w => ψ (w + y)) i i z = dXX ψ i i (z + y) := fun i => by
    simp only [dXX, hx i]
    exact congrFun (fderiv_comp_add_apply (dX ψ i) y (dirX i)) z
  simp only [heatR, hxx]
  congr 2
  exact congrFun (fderiv_comp_add_apply ψ y dirT) z

/-! ### Complex test functions -/

/-- `∂_t φ`, `D_i φ`, `D_j D_i φ` of a complex function, by `fderiv`. -/
noncomputable def dTcF (φ : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ φ z dirT

noncomputable def dXcF (φ : ℝ × (Fin d → ℝ) → ℂ) (i : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ φ z (dirX i)

noncomputable def dXXcF (φ : ℝ × (Fin d → ℝ) → ℂ) (i j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ (dXcF φ i) z (dirX j)

/-- `(∂_t + Δ − λ) φ` for a complex function. -/
noncomputable def heatOpC (lam : ℝ) (φ : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  dTcF φ z + ∑ i, dXXcF φ i i z - (lam : ℂ) * φ z

/-- `φ ∈ C_0^∞(ℝ^{d+1})`, complex-valued. -/
def IsTestC (φ : ℝ × (Fin d → ℝ) → ℂ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

theorem IsTestC.fderiv_apply {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (e : ℝ × (Fin d → ℝ)) :
    IsTestC fun z => fderiv ℝ φ z e :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, hφ.2.fderiv_apply (𝕜 := ℝ) e⟩

theorem IsTestC.add {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (hψ : IsTestC ψ) :
    IsTestC (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

theorem IsTestC.const_smul {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (c : ℂ) :
    IsTestC (c • φ) :=
  ⟨hφ.1.const_smul c, hφ.2.smul_left⟩

theorem IsTestC.zero : IsTestC (0 : ℝ × (Fin d → ℝ) → ℂ) :=
  ⟨contDiff_const, HasCompactSupport.zero⟩

theorem IsTestC.differentiable {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) :
    Differentiable ℝ φ :=
  hφ.1.differentiable (by simp)

theorem fderiv_add_apply' {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (hψ : Differentiable ℝ ψ) (e : ℝ × (Fin d → ℝ)) :
    (fun z => fderiv ℝ (φ + ψ) z e) = (fun z => fderiv ℝ φ z e) + fun z => fderiv ℝ ψ z e := by
  funext z
  rw [fderiv_add (hφ z) (hψ z)]
  rfl

theorem fderiv_smul_apply' {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ) (c : ℂ)
    (e : ℝ × (Fin d → ℝ)) :
    (fun z => fderiv ℝ (c • φ) z e) = c • fun z => fderiv ℝ φ z e := by
  funext z
  rw [fderiv_const_smul (hφ z)]
  rfl

theorem heatOpC_add (lam : ℝ) {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (hψ : IsTestC ψ) :
    heatOpC lam (φ + ψ) = heatOpC lam φ + heatOpC lam ψ := by
  funext z
  have hx : ∀ i, dXcF (φ + ψ) i = dXcF φ i + dXcF ψ i := fun i =>
    fderiv_add_apply' hφ.differentiable hψ.differentiable (dirX i)
  have hxx : ∀ i, dXXcF (φ + ψ) i i z = dXXcF φ i i z + dXXcF ψ i i z := fun i => by
    simp only [dXXcF, hx i]
    exact congrFun (fderiv_add_apply' (hφ.fderiv_apply (dirX i)).differentiable
      (hψ.fderiv_apply (dirX i)).differentiable (dirX i)) z
  have ht : dTcF (φ + ψ) z = dTcF φ z + dTcF ψ z :=
    congrFun (fderiv_add_apply' hφ.differentiable hψ.differentiable dirT) z
  simp only [heatOpC, Pi.add_apply, ht, hxx, Finset.sum_add_distrib]
  ring

theorem heatOpC_smul (lam : ℝ) {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (c : ℂ) :
    heatOpC lam (c • φ) = c • heatOpC lam φ := by
  funext z
  have hx : ∀ i, dXcF (c • φ) i = c • dXcF φ i := fun i =>
    fderiv_smul_apply' hφ.differentiable c (dirX i)
  have hxx : ∀ i, dXXcF (c • φ) i i z = c * dXXcF φ i i z := fun i => by
    simp only [dXXcF, hx i]
    exact congrFun (fderiv_smul_apply' (hφ.fderiv_apply (dirX i)).differentiable c (dirX i)) z
  have ht : dTcF (c • φ) z = c * dTcF φ z :=
    congrFun (fderiv_smul_apply' hφ.differentiable c dirT) z
  simp only [heatOpC, Pi.smul_apply, smul_eq_mul, ht, hxx, ← Finset.mul_sum]
  ring

theorem fderiv_ofReal_apply {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (e : ℝ × (Fin d → ℝ)) :
    (fun z => fderiv ℝ (fun w => (ψ w : ℂ)) z e) = fun z => ((fderiv ℝ ψ z e : ℝ) : ℂ) := by
  funext z
  change fderiv ℝ (Complex.ofRealCLM ∘ ψ) z e = _
  rw [(Complex.ofRealCLM.hasFDerivAt.comp z (hψ z).hasFDerivAt).fderiv]
  rfl

theorem IsTestR.ofReal {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) :
    IsTestC fun z => (ψ z : ℂ) :=
  ⟨Complex.ofRealCLM.contDiff.comp hψ.1, hψ.2.comp_left Complex.ofReal_zero⟩

/-- On real test functions, `heatOpC` is `heatR`. -/
theorem heatOpC_ofReal (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : IsTestR ψ) :
    heatOpC lam (fun z => (ψ z : ℂ)) = fun z => (heatR lam ψ z : ℂ) := by
  funext z
  have hd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hx : ∀ i, dXcF (fun z => (ψ z : ℂ)) i = fun z => (dX ψ i z : ℂ) := fun i =>
    fderiv_ofReal_apply hd (dirX i)
  have hxx : ∀ i, dXXcF (fun z => (ψ z : ℂ)) i i z = (dXX ψ i i z : ℂ) := fun i => by
    simp only [dXXcF, hx i]
    exact congrFun (fderiv_ofReal_apply ((hψ.dX i).1.differentiable (by simp)) (dirX i)) z
  have ht : dTcF (fun z => (ψ z : ℂ)) z = (dT ψ z : ℂ) :=
    congrFun (fderiv_ofReal_apply hd dirT) z
  simp only [heatOpC, heatR, ht, hxx]
  push_cast
  ring

/-! ### `C_0^∞` functions in `C^{1,2}(Ω̄)` -/

theorem isBddContExtendsToClosure_of_continuous {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) (hb : ∃ C, ∀ z, ‖g z‖ ≤ C) :
    IsBddContExtendsToClosure Ω g :=
  ⟨⟨hb.choose, fun z _ => hb.choose_spec z⟩, hg.continuousOn, g, hg.continuousOn,
    fun _ _ => rfl⟩

theorem IsTestC.isBddContExtendsToClosure {Ω : Set (ℝ × (Fin d → ℝ))}
    {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) : IsBddContExtendsToClosure Ω φ :=
  isBddContExtendsToClosure_of_continuous hφ.1.continuous
    (hφ.2.exists_bound_of_continuous hφ.1.continuous)

theorem hasDerivAt_timeLine_c {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (z : ℝ × (Fin d → ℝ)) : HasDerivAt (fun s : ℝ => φ (s, z.2)) (dTcF φ z) z.1 :=
  (hφ z).hasFDerivAt.comp_hasDerivAt_of_eq z.1 (hasDerivAt_timeLine z) rfl

theorem hasDerivAt_spaceLine_c {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : Differentiable ℝ φ)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    HasDerivAt (fun s : ℝ => φ (z.1, Function.update z.2 i s)) (dXcF φ i z) (z.2 i) :=
  (hφ z).hasFDerivAt.comp_hasDerivAt_of_eq (z.2 i) (hasDerivAt_spaceLine z i) (by simp)

/-- A complex `C_0^∞` function is in `C^{1,2}(Ω̄)` with its classical derivatives. -/
theorem IsTestC.isC12BarWitness (Ω : Set (ℝ × (Fin d → ℝ))) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : IsTestC φ) : IsC12BarWitness Ω φ (dTcF φ) (dXcF φ) (dXXcF φ) :=
  ⟨fun z _ => hasDerivAt_timeLine_c hφ.differentiable z,
    fun i z _ => hasDerivAt_spaceLine_c hφ.differentiable z i,
    fun i j z _ => hasDerivAt_spaceLine_c (hφ.fderiv_apply (dirX i)).differentiable z j,
    hφ.isBddContExtendsToClosure, (hφ.fderiv_apply dirT).isBddContExtendsToClosure,
    fun i => (hφ.fderiv_apply (dirX i)).isBddContExtendsToClosure,
    fun i j => ((hφ.fderiv_apply (dirX i)).fderiv_apply (dirX j)).isBddContExtendsToClosure⟩

theorem IsTestC.memLp {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) (p : ℝ≥0∞)
    (μ : Measure (ℝ × (Fin d → ℝ))) [IsFiniteMeasureOnCompacts μ] : MemLp φ p μ :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2

/-- A complex `C_0^∞` function vanishes for large `|t| + |x|`. -/
theorem IsTestC.eventually_zero {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : IsTestC φ) :
    ∃ R : ℝ, ∀ z : ℝ × (Fin d → ℝ), R < |z.1| + ‖z.2‖ → φ z = 0 := by
  obtain ⟨R, hR⟩ := hφ.2.isCompact.isBounded.subset_closedBall 0
  refine ⟨2 * R, fun z hz => ?_⟩
  by_contra hne
  have h1 := hR (subset_tsupport _ hne)
  rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs] at h1
  have := le_max_left |z.1| ‖z.2‖
  have := le_max_right |z.1| ‖z.2‖
  linarith

/-! ### Correlations with real test functions are in `W^{1,2}_2` -/

section Corr

variable {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g 2 volume) {ψ : ℝ × (Fin d → ℝ) → ℝ}
  (hψ : IsTestR ψ)
include hg hψ

theorem hasDerivAt_corr_dir (e y : ℝ × (Fin d → ℝ)) (s0 : ℝ) :
    HasDerivAt (fun s : ℝ => corr volume g ψ (y + s • e))
      (corr volume g (fun u => fderiv ℝ ψ u e) (y + s0 • e)) s0 :=
  hasDerivAt_corr hg hψ.continuous hψ.2 (hψ.fderiv_apply e).continuous (hψ.fderiv_apply e).2
    (hψ.hasDerivAt_line e) y s0

theorem hasDerivAt_corr_time (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => corr volume g ψ (s, z.2)) (corr volume g (dT ψ) z) z.1 := by
  have h := hasDerivAt_corr_dir hg hψ dirT ((0 : ℝ), z.2) z.1
  have e1 : ((0 : ℝ), z.2) + z.1 • (dirT : ℝ × (Fin d → ℝ)) = z := by
    ext <;> simp [dirT]
  rw [e1] at h
  have hf : (fun s : ℝ => corr volume g ψ (s, z.2)) =
      fun s : ℝ => corr volume g ψ (((0 : ℝ), z.2) + s • dirT) := by
    funext s
    congr 1
    ext <;> simp [dirT]
  rw [hf]
  exact h

theorem hasDerivAt_corr_space (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    HasDerivAt (fun s : ℝ => corr volume g ψ (z.1, Function.update z.2 i s))
      (corr volume g (dX ψ i) z) (z.2 i) := by
  have h := hasDerivAt_corr_dir hg hψ (dirX i) (z.1, Function.update z.2 i 0) (z.2 i)
  have key : ∀ s : ℝ, (z.1, Function.update z.2 i 0) + s • (dirX i : ℝ × (Fin d → ℝ)) =
      (z.1, Function.update z.2 i s) := by
    intro s
    ext j
    · simp [dirX]
    · by_cases hj : j = i
      · subst hj; simp [dirX]
      · simp [dirX, hj]
  rw [key, Function.update_eq_self] at h
  have hf : (fun s : ℝ => corr volume g ψ (z.1, Function.update z.2 i s)) =
      fun s : ℝ => corr volume g ψ ((z.1, Function.update z.2 i 0) + s • dirX i) := by
    funext s
    rw [key]
  rw [hf]
  exact h

omit hψ in
theorem continuous_corr' (h : ℝ × (Fin d → ℝ) → ℝ) (hh : IsTestR h) :
    Continuous (corr volume g h) :=
  continuous_corr hg hh.continuous hh.2

/-- **The correlation is in `C^{1,2}(Ω̄)`**, with derivatives falling on the kernel. -/
theorem isC12BarWitness_corr (Ω : Set (ℝ × (Fin d → ℝ))) :
    IsC12BarWitness Ω (corr volume g ψ) (corr volume g (dT ψ)) (fun i => corr volume g (dX ψ i))
      (fun i j => corr volume g (dXX ψ i j)) := by
  have hb : ∀ h : ℝ × (Fin d → ℝ) → ℝ, IsTestR h → IsBddContExtendsToClosure Ω (corr volume g h) :=
    fun h hh => isBddContExtendsToClosure_of_continuous (continuous_corr' hg h hh)
      (exists_bound_corr hg hh.continuous hh.2)
  exact ⟨fun z _ => hasDerivAt_corr_time hg hψ z, fun i z _ => hasDerivAt_corr_space hg hψ z i,
    fun i j z _ => hasDerivAt_corr_space hg (hψ.dX i) z j, hb _ hψ, hb _ hψ.dT,
    fun i => hb _ (hψ.dX i), fun i j => hb _ (hψ.dXX i j)⟩

omit hψ in
theorem memLp_corr' (h : ℝ × (Fin d → ℝ) → ℝ) (hh : IsTestR h) (Ω : Set (ℝ × (Fin d → ℝ))) :
    MemLp (corr volume g h) 2 (volume.restrict Ω) :=
  (memLp_corr hg hh.continuous hh.2).restrict Ω

/-- **The correlation is in `W^{1,2}_2(Ω)`.** -/
theorem isW12pSobolev_corr (Ω : Set (ℝ × (Fin d → ℝ))) :
    IsW12pSobolev 2 Ω (corr volume g ψ) (corr volume g (dT ψ)) (fun i => corr volume g (dX ψ i))
      (fun i j => corr volume g (dXX ψ i j)) := by
  have hL := fun h hh => memLp_corr' hg h hh Ω
  refine ⟨hL _ hψ, hL _ hψ.dT, fun i => hL _ (hψ.dX i), fun i j => hL _ (hψ.dXX i j),
    fun _ => corr volume g ψ, fun _ => corr volume g (dT ψ), fun _ i => corr volume g (dX ψ i),
    fun _ i j => corr volume g (dXX ψ i j), fun _ => isC12BarWitness_corr hg hψ Ω,
    fun _ => ⟨hL _ hψ, hL _ hψ.dT, fun i => hL _ (hψ.dX i), fun i j => hL _ (hψ.dXX i j)⟩,
    ?_, ?_, fun i => ?_, fun i j => ?_⟩ <;> simp

/-- `(∂_t + Δ − λ) corr g ψ = corr g ((∂_t + Δ − λ) ψ)`. -/
theorem corr_heatR (lam : ℝ) (y : ℝ × (Fin d → ℝ)) :
    corr volume g (dT ψ) y + ∑ i, corr volume g (dXX ψ i i) y - (lam : ℂ) * corr volume g ψ y =
      corr volume g (heatR lam ψ) y := by
  have hi := fun h (hh : IsTestR h) => integrable_corr hg hh.continuous hh.2 y
  have hs := integrable_finsetSum Finset.univ fun i _ => hi _ (hψ.dXX i i)
  have hf : (fun w => g w * (heatR lam ψ (w + y) : ℂ)) = fun w =>
      (g w * (dT ψ (w + y) : ℂ) + ∑ i, g w * (dXX ψ i i (w + y) : ℂ)) -
        (lam : ℂ) * (g w * (ψ (w + y) : ℂ)) := by
    funext w
    simp only [heatR]
    push_cast
    rw [mul_sub, mul_add, Finset.mul_sum]
    ring
  unfold corr
  rw [hf, integral_sub (f := fun w => g w * (dT ψ (w + y) : ℂ) +
      ∑ i, g w * (dXX ψ i i (w + y) : ℂ)) (g := fun w => (lam : ℂ) * (g w * (ψ (w + y) : ℂ)))
      ((hi _ hψ.dT).add hs) ((hi _ hψ).const_mul _),
    integral_add (f := fun w => g w * (dT ψ (w + y) : ℂ)) (hi _ hψ.dT) hs,
    integral_finsetSum _ fun i _ => hi _ (hψ.dXX i i), integral_const_mul]

end Corr

end ReactionDiffusionLib.Krylov

end
