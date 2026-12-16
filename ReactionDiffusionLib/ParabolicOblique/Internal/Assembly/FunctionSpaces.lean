/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaCNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W01pZero
public import ReactionDiffusionLib.ParabolicOblique.IsW01pZero

/-!
# Function spaces of the bounded-domain assembly

Norm bridges between the four-term `W^{1,2}_p` norm and its components, and the space
`W̊^{0,1}_p(Q)` of boundary data: closedness, restriction in time, uniqueness of the
derivatives.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Norm bridges for the bounded-domain assembly
* `W̊^{0,1}_p(Q)` with prescribed derivatives, and its closedness
* Restricting `W̊^{0,1}_p` in time
* The derivatives in `W̊^{0,1}_p(Q)` are weak derivatives

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Norm bridges for the bounded-domain assembly

The estimate of `ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` uses
the pointwise norms `hessNorm` (`|D²u|`, Frobenius) and `gradNorm` (`|Du|`, Euclidean), while
the internal estimates use componentwise sums. This section compares them.

* `wNormH p Ω λ u u_t u_x u_xx := ‖u_t‖ + ‖|D²u|‖ + √λ‖|Du|‖ + λ‖u‖` (the left side of the estimate)
  and `gNormH p Ω λ g g_t g_x := ‖|Dg|‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖` (the `G`-norm of the estimate);
* `gNormLam`: the componentwise `G`-norm `Σ_i ‖D_i g‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖`;
* `wNormH_le_wNormLam` and `gNormH_le_gNormLam` (these two need `1 ≤ p`), and
  `wNormLam_le_wNormH` (constant `(d + 1)²`) and `gNormLam_le_gNormH` (constant `d + 1`), for
  every `p`; all four assume the spatial derivatives a.e. strongly measurable;
* for `λ ≥ 1`, between `BoundaryStraightening.wNormLam` and Krylov's norm
  `ReactionDiffusionLib.Krylov.w12pNorm`: `w12pNorm_le_wNormLam` (constant `1`) and
  `wNormLam_le_w12pNorm` (factor `λ`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, Preface (p. xiv: "any fixed norm of `D^n u`") and
  Definition 2.2.1.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The left side of the estimate of the target theorem: `‖u_t‖ + ‖|D²u|‖ + √λ‖|Du|‖ + λ‖u‖` in
`L_p(Ω)`. -/
noncomputable def wNormH (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm ut p (volume.restrict Ω) + eLpNorm (hessNorm uxx) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Ω) +
    ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω)

/-- The `G`-norm of the estimate of the target theorem: `‖|Dg|‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖` in
`L_p(Ω)`. -/
noncomputable def gNormH (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  eLpNorm (gradNorm gx) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Ω)

/-- The componentwise `G`-norm: `Σ_i ‖D_i g‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖` in `L_p(Ω)`. -/
noncomputable def gNormLam (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (g gt : ℝ × (Fin d → ℝ) → ℂ) (gx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ≥0∞ :=
  ∑ i, eLpNorm (gx i) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Ω)

/-! ### Pointwise comparisons -/

theorem hessNorm_nonneg {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) :
    0 ≤ hessNorm uxx z :=
  Real.sqrt_nonneg _

theorem gradNorm_nonneg {X : Type*} (ux : Fin d → X → ℂ) (z : X) : 0 ≤ gradNorm ux z :=
  Real.sqrt_nonneg _

theorem norm_entry_le_hessNorm' {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X)
    (i j : Fin d) : ‖uxx i j z‖ ≤ hessNorm uxx z := by
  refine Real.le_sqrt_of_sq_le ?_
  exact (Finset.single_le_sum (f := fun l => ‖uxx i l z‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, ‖uxx k l z‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem norm_le_gradNorm {X : Type*} (ux : Fin d → X → ℂ) (z : X) (i : Fin d) :
    ‖ux i z‖ ≤ gradNorm ux z :=
  Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun l => ‖ux l z‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem gradNorm_le_sum {X : Type*} (ux : Fin d → X → ℂ) (z : X) :
    gradNorm ux z ≤ ∑ i, ‖ux i z‖ :=
  Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩

theorem hessNorm_le_sum {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm uxx z ≤ ∑ i, ∑ j, ‖uxx i j z‖ := by
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    norm_nonneg _, ?_⟩
  calc ∑ i, ∑ j, ‖uxx i j z‖ ^ 2 ≤ ∑ i, (∑ j, ‖uxx i j z‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ (∑ i, ∑ j, ‖uxx i j z‖) ^ 2 := Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => norm_nonneg _

/-! ### Comparisons in `L_p` -/

section Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

theorem aestronglyMeasurable_hessNorm {uxx : Fin d → Fin d → α → ℂ}
    (hm : ∀ i j, AEStronglyMeasurable (uxx i j) μ) : AEStronglyMeasurable (hessNorm uxx) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hm i j).norm.pow 2))

theorem aestronglyMeasurable_gradNorm {ux : Fin d → α → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (ux i) μ) : AEStronglyMeasurable (gradNorm ux) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => ((hm i).norm.pow 2))

theorem eLpNorm_entry_le_hessNorm {uxx : Fin d → Fin d → α → ℂ}
    (hm : ∀ i j, AEStronglyMeasurable (uxx i j) μ) (i j : Fin d) :
    eLpNorm (uxx i j) p μ ≤ eLpNorm (hessNorm uxx) p μ :=
  eLpNorm_mono_real (hm i j) fun z => norm_entry_le_hessNorm' uxx z i j

theorem eLpNorm_le_gradNorm {ux : Fin d → α → ℂ} (hm : ∀ i, AEStronglyMeasurable (ux i) μ)
    (i : Fin d) : eLpNorm (ux i) p μ ≤ eLpNorm (gradNorm ux) p μ :=
  eLpNorm_mono_real (hm i) fun z => norm_le_gradNorm ux z i

/-- `‖Σ_i f_i‖ ≤ Σ_i ‖f_i‖` for real functions written pointwise. -/
theorem eLpNorm_sum_fun_le (hp1 : 1 ≤ p) {ι : Type*} (s : Finset ι) (f : ι → α → ℝ) :
    eLpNorm (fun z => ∑ i ∈ s, f i z) p μ ≤ ∑ i ∈ s, eLpNorm (f i) p μ := by
  have : (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by funext z; simp [Finset.sum_apply]
  rw [this]
  exact eLpNorm_sum_le hp1

theorem eLpNorm_hessNorm_le (hp1 : 1 ≤ p) {uxx : Fin d → Fin d → α → ℂ}
    (hm : ∀ i j, AEStronglyMeasurable (uxx i j) μ) :
    eLpNorm (hessNorm uxx) p μ ≤ ∑ i, ∑ j, eLpNorm (uxx i j) p μ := by
  refine (eLpNorm_mono_real (aestronglyMeasurable_hessNorm hm) fun z => ?_).trans
    ((eLpNorm_sum_fun_le hp1 _ _).trans (Finset.sum_le_sum fun i _ =>
      (eLpNorm_sum_fun_le hp1 _ _).trans
        (Finset.sum_le_sum fun j _ => (eLpNorm_norm _ (hm i j)).le)))
  rw [Real.norm_of_nonneg (hessNorm_nonneg _ _)]
  exact hessNorm_le_sum uxx z

theorem eLpNorm_gradNorm_le (hp1 : 1 ≤ p) {ux : Fin d → α → ℂ}
    (hm : ∀ i, AEStronglyMeasurable (ux i) μ) :
    eLpNorm (gradNorm ux) p μ ≤ ∑ i, eLpNorm (ux i) p μ := by
  refine (eLpNorm_mono_real (aestronglyMeasurable_gradNorm hm) fun z => ?_).trans
    ((eLpNorm_sum_fun_le hp1 _ _).trans
      (Finset.sum_le_sum fun i _ => (eLpNorm_norm _ (hm i)).le))
  rw [Real.norm_of_nonneg (gradNorm_nonneg _ _)]
  exact gradNorm_le_sum ux z

theorem sum_eLpNorm_le_hessNorm {uxx : Fin d → Fin d → α → ℂ}
    (hm : ∀ i j, AEStronglyMeasurable (uxx i j) μ) :
    ∑ i, ∑ j, eLpNorm (uxx i j) p μ ≤ (d : ℝ≥0∞) ^ 2 * eLpNorm (hessNorm uxx) p μ := by
  calc ∑ i, ∑ j, eLpNorm (uxx i j) p μ ≤ ∑ _i : Fin d, ∑ _j : Fin d,
        eLpNorm (hessNorm uxx) p μ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => eLpNorm_entry_le_hessNorm hm _ _
    _ = (d : ℝ≥0∞) ^ 2 * eLpNorm (hessNorm uxx) p μ := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

theorem sum_eLpNorm_le_gradNorm {ux : Fin d → α → ℂ} (hm : ∀ i, AEStronglyMeasurable (ux i) μ) :
    ∑ i, eLpNorm (ux i) p μ ≤ (d : ℝ≥0∞) * eLpNorm (gradNorm ux) p μ := by
  calc ∑ i, eLpNorm (ux i) p μ ≤ ∑ _i : Fin d, eLpNorm (gradNorm ux) p μ :=
        Finset.sum_le_sum fun i _ => eLpNorm_le_gradNorm hm _
    _ = (d : ℝ≥0∞) * eLpNorm (gradNorm ux) p μ := by simp [Finset.sum_const, nsmul_eq_mul]

end Lp

/-! ### The four-term norms -/

section Norms

variable {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {lam : ℝ}

theorem wNormH_le_wNormLam (hp1 : 1 ≤ p) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Ω)) :
    wNormH p Ω lam u ut ux uxx ≤ BoundaryStraightening.wNormLam p Ω lam u ut ux uxx := by
  unfold wNormH BoundaryStraightening.wNormLam
  gcongr
  · exact eLpNorm_hessNorm_le hp1 huxx
  · exact eLpNorm_gradNorm_le hp1 hux

theorem one_le_succ_sq : (1 : ℝ≥0∞) ≤ ((d : ℝ≥0∞) + 1) ^ 2 :=
  one_le_pow₀ le_add_self

theorem le_succ_sq : (d : ℝ≥0∞) ≤ ((d : ℝ≥0∞) + 1) ^ 2 :=
  le_self_add.trans (le_self_pow₀ le_add_self two_ne_zero)

theorem sq_le_succ_sq : (d : ℝ≥0∞) ^ 2 ≤ ((d : ℝ≥0∞) + 1) ^ 2 := by
  gcongr; exact le_self_add

theorem wNormLam_le_wNormH (u ut : ℝ × (Fin d → ℝ) → ℂ)
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict Ω)) :
    BoundaryStraightening.wNormLam p Ω lam u ut ux uxx ≤
      ((d : ℝ≥0∞) + 1) ^ 2 * wNormH p Ω lam u ut ux uxx := by
  unfold wNormH BoundaryStraightening.wNormLam
  set C := ((d : ℝ≥0∞) + 1) ^ 2
  rw [mul_add, mul_add, mul_add]
  gcongr ?_ + ?_ + ?_ + ?_
  · exact le_mul_of_one_le_left zero_le one_le_succ_sq
  · exact (sum_eLpNorm_le_hessNorm huxx).trans (mul_le_mul_left sq_le_succ_sq _)
  · rw [mul_left_comm]
    gcongr
    exact (sum_eLpNorm_le_gradNorm hux).trans (mul_le_mul_left le_succ_sq _)
  · rw [mul_left_comm]
    gcongr
    exact le_mul_of_one_le_left zero_le one_le_succ_sq

theorem gNormH_le_gNormLam (hp1 : 1 ≤ p) (g gt : ℝ × (Fin d → ℝ) → ℂ)
    {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgx : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Ω)) :
    gNormH p Ω lam g gt gx ≤ gNormLam p Ω lam g gt gx := by
  unfold gNormH gNormLam
  gcongr
  exact eLpNorm_gradNorm_le hp1 hgx

theorem gNormLam_le_gNormH (g gt : ℝ × (Fin d → ℝ) → ℂ) {gx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hgx : ∀ i, AEStronglyMeasurable (gx i) (volume.restrict Ω)) :
    gNormLam p Ω lam g gt gx ≤ ((d : ℝ≥0∞) + 1) * gNormH p Ω lam g gt gx := by
  unfold gNormH gNormLam
  rw [mul_add, mul_add]
  gcongr ?_ + ?_ + ?_
  · exact (sum_eLpNorm_le_gradNorm hgx).trans (mul_le_mul_left le_self_add _)
  · rw [mul_left_comm]; gcongr; exact le_mul_of_one_le_left zero_le le_add_self
  · rw [mul_left_comm]; gcongr; exact le_mul_of_one_le_left zero_le le_add_self

theorem w12pNorm_le_wNormLam (hlam : 1 ≤ lam) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    w12pNorm p Ω u ut ux uxx ≤ BoundaryStraightening.wNormLam p Ω lam u ut ux uxx := by
  unfold w12pNorm BoundaryStraightening.wNormLam
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal lam := by simpa using ENNReal.ofReal_le_ofReal hlam
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt lam) := by
    simpa using ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.2 hlam)
  have e1 := le_mul_of_one_le_left (zero_le (a := eLpNorm u p (volume.restrict Ω))) h1
  have e2 := le_mul_of_one_le_left
    (zero_le (a := ∑ i, eLpNorm (ux i) p (volume.restrict Ω))) h2
  calc _ ≤ ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) +
        eLpNorm ut p (volume.restrict Ω) +
        ENNReal.ofReal (Real.sqrt lam) * ∑ i, eLpNorm (ux i) p (volume.restrict Ω) +
        ∑ i, ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω) := by gcongr
    _ = _ := by ring

theorem wNormLam_le_w12pNorm (hlam : 1 ≤ lam) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    BoundaryStraightening.wNormLam p Ω lam u ut ux uxx ≤ ENNReal.ofReal lam * w12pNorm p Ω u ut ux
        uxx := by
  unfold w12pNorm BoundaryStraightening.wNormLam
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal lam := by simpa using ENNReal.ofReal_le_ofReal hlam
  have h2 : ENNReal.ofReal (Real.sqrt lam) ≤ ENNReal.ofReal lam :=
    ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩)
  rw [mul_add, mul_add, mul_add]
  calc _ ≤ ENNReal.ofReal lam * eLpNorm ut p (volume.restrict Ω) +
        ENNReal.ofReal lam * ∑ i, ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω) +
        ENNReal.ofReal lam * ∑ i, eLpNorm (ux i) p (volume.restrict Ω) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) := by
        gcongr
        · exact le_mul_of_one_le_left zero_le h1
        · exact le_mul_of_one_le_left zero_le h1
    _ = _ := by ring

end Norms

/-- `|Dg|` as a Euclidean norm. -/
theorem gradNorm_eq_norm_toLp {X : Type*} (v : Fin d → X → ℂ) (z : X) :
    gradNorm v z = ‖WithLp.toLp 2 (fun i => v i z)‖ := by
  rw [EuclideanSpace.norm_eq, gradNorm]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## `W̊^{0,1}_p(Q)` with prescribed derivatives, and its closedness

The definition `ReactionDiffusionLib.ParabolicOblique.IsW01pZero` quantifies the spatial
derivatives `hx` existentially. For passing to limits it is convenient to fix them:
`IsW01pZeroWith p Q h hx` says that `h ∈ W̊^{0,1}_p(Q)` with spatial derivatives `D_i h = hx i`.

Main results:
* `isW01pZero_iff_exists_with`: `IsW01pZero p Q h ↔ ∃ hx, IsW01pZeroWith p Q h hx`;
* `IsW01pZeroWith.of_tendsto` and `IsW01pZero.of_tendsto` (**closedness**, `1 ≤ p`): if
  `h_n ∈ W̊^{0,1}_p(Q)` with derivatives `hx_n`, `h_n → h` and `hx_n i → hx i` in `L_p(Q)`, then
  `h ∈ W̊^{0,1}_p(Q)` with derivatives `hx`;
* the linear structure: `IsW01pZeroWith.zero`, `.add`, `.smul`, `.neg`, `.sub`, and the
  corresponding statements for `IsW01pZero`;
* `IsW01pZeroWith.congr_ae`: invariance under a.e. changes on `Q`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`, closures of `C_c^∞` in a Sobolev norm).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- `h ∈ W̊^{0,1}_p(Q)` with the prescribed spatial derivatives `hx i = D_i h`: `h` and `hx i`
are in `L_p(Q)`, and some smooth functions with compact support in `Q` converge to `h`, with
spatial derivatives converging to `hx i`, in `L_p(Q)`. -/
def IsW01pZeroWith (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) (h : ℝ × (Fin d → ℝ) → ℂ)
    (hx : Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  MemLp h p (volume.restrict Q) ∧ (∀ i, MemLp (hx i) p (volume.restrict Q)) ∧
    ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Q) ∧
      Tendsto (fun n => eLpNorm (φ n - h) p (volume.restrict Q)) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q)) atTop (𝓝 0)

theorem isW01pZero_iff_exists_with {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} : IsW01pZero p Q h ↔ ∃ hx, IsW01pZeroWith p Q h hx := by
  constructor
  · rintro ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩
    exact ⟨hx, hh, hxL, φ, hφ, hc, hcx⟩
  · rintro ⟨hx, hh, hxL, φ, hφ, hc, hcx⟩
    exact ⟨hh, hx, φ, hxL, hφ, hc, hcx⟩

theorem IsW01pZeroWith.isW01pZero {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) : IsW01pZero p Q h :=
  isW01pZero_iff_exists_with.2 ⟨hx, H⟩

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.exists_with {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p Q h) : ∃ hx, IsW01pZeroWith p Q h hx :=
  isW01pZero_iff_exists_with.1 H

/-- The spatial derivative of a smooth function along `e_i` is continuous. -/
theorem continuous_fderiv_dirX {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (i : Fin d) : Continuous fun z => fderiv ℝ φ z (0, Pi.single i 1) :=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

/-- Approximation within every `ε > 0` gives `W̊^{0,1}_p(Q)` with the prescribed derivatives. -/
theorem isW01pZeroWith_of_approx {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    (happrox : ∀ ε : ℝ≥0∞, 0 < ε → ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧
      HasCompactSupport ψ ∧ tsupport ψ ⊆ Q ∧
      eLpNorm (ψ - h) p (volume.restrict Q) ≤ ε ∧
      ∀ i, eLpNorm (fun z => fderiv ℝ ψ z (0, Pi.single i 1) - hx i z) p
        (volume.restrict Q) ≤ ε) :
    IsW01pZeroWith p Q h hx := by
  have hpos : ∀ n : ℕ, 0 < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose ψ hψs hψc hψQ hψ0 hψ1 using fun n : ℕ => happrox _ (hpos n)
  refine ⟨hh, hhx, ψ, fun n => ⟨hψs n, hψc n, hψQ n⟩, ?_, fun i => ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le) hψ0
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun n => bot_le) (fun n => hψ1 n i)

/-- **Closedness of `W̊^{0,1}_p(Q)`** (`1 ≤ p`), with prescribed derivatives. -/
theorem IsW01pZeroWith.of_tendsto {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {hs : ℕ → ℝ × (Fin d → ℝ) → ℂ} {hxs : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW01pZeroWith p Q (hs n) (hxs n))
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    (hc : Tendsto (fun n => eLpNorm (hs n - h) p (volume.restrict Q)) atTop (𝓝 0))
    (hcx : ∀ i, Tendsto (fun n => eLpNorm (hxs n i - hx i) p (volume.restrict Q)) atTop
      (𝓝 0)) :
    IsW01pZeroWith p Q h hx := by
  set μ := volume.restrict Q
  refine isW01pZeroWith_of_approx hh hhx fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨n, hn0, hn1⟩ := ((ENNReal.tendsto_nhds_zero.1 hc _ hε2).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hcx i) _ hε2)).exists
  obtain ⟨hhn, hxn, φ, hφ, hφc, hφx⟩ := hn n
  obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 hφc _ hε2).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hφx i) _ hε2)).exists
  refine ⟨φ m, (hφ m).1, (hφ m).2.1, (hφ m).2.2, ?_, fun i => ?_⟩
  · have hsplit : φ m - h = (φ m - hs n) + (hs n - h) := by abel
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ ε / 2 + ε / 2 := add_le_add hm0 hn0
      _ = ε := ENNReal.add_halves ε
  · have hsplit : (fun z => fderiv ℝ (φ m) z (0, Pi.single i 1) - hx i z) =
        (fun z => fderiv ℝ (φ m) z (0, Pi.single i 1) - hxs n i z) + (hxs n i - hx i) := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply]; abel
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    calc _ ≤ ε / 2 + ε / 2 := add_le_add (hm1 i) (hn1 i)
      _ = ε := ENNReal.add_halves ε

/-- **Closedness of `W̊^{0,1}_p(Q)`** (`1 ≤ p`): if `h_n ∈ W̊^{0,1}_p(Q)` with derivatives
`hx_n`, `h_n → h` and `hx_n i → hx i` in `L_p(Q)`, then `h ∈ W̊^{0,1}_p(Q)`. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.of_tendsto {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    {hs : ℕ → ℝ × (Fin d → ℝ) → ℂ} {hxs : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW01pZeroWith p Q (hs n) (hxs n))
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hh : MemLp h p (volume.restrict Q)) (hhx : ∀ i, MemLp (hx i) p (volume.restrict Q))
    (hc : Tendsto (fun n => eLpNorm (hs n - h) p (volume.restrict Q)) atTop (𝓝 0))
    (hcx : ∀ i, Tendsto (fun n => eLpNorm (hxs n i - hx i) p (volume.restrict Q)) atTop
      (𝓝 0)) :
    IsW01pZero p Q h :=
  (IsW01pZeroWith.of_tendsto hp1 hn hh hhx hc hcx).isW01pZero

/-! ### Linear structure -/

theorem IsW01pZeroWith.zero (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) :
    IsW01pZeroWith p Q 0 0 := by
  refine ⟨MemLp.zero, fun _ => MemLp.zero, fun _ => 0, fun _ => ⟨contDiff_const,
    HasCompactSupport.zero, by simp⟩, by simp, fun i => by simp⟩

theorem fderiv_dirX_add {φ ψ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (φ + ψ) z (0, Pi.single i 1) =
      fderiv ℝ φ z (0, Pi.single i 1) + fderiv ℝ ψ z (0, Pi.single i 1) := by
  rw [fderiv_add (hφ.differentiable (by simp) z) (hψ.differentiable (by simp) z)]
  rfl

theorem fderiv_dirX_smul {φ : ℝ × (Fin d → ℝ) → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (c : ℂ)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (c • φ) z (0, Pi.single i 1) = c * fderiv ℝ φ z (0, Pi.single i 1) := by
  rw [fderiv_const_smul (hφ.differentiable (by simp) z)]
  rfl

theorem IsW01pZeroWith.add {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} {hx₁ hx₂ : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H₁ : IsW01pZeroWith p Q h₁ hx₁) (H₂ : IsW01pZeroWith p Q h₂ hx₂) :
    IsW01pZeroWith p Q (h₁ + h₂) (hx₁ + hx₂) := by
  obtain ⟨m₁, hx₁L, φ₁, hφ₁, c₁, d₁⟩ := H₁
  obtain ⟨m₂, hx₂L, φ₂, hφ₂, c₂, d₂⟩ := H₂
  refine ⟨m₁.add m₂, fun i => (hx₁L i).add (hx₂L i), fun n => φ₁ n + φ₂ n,
    fun n => ⟨(hφ₁ n).1.add (hφ₂ n).1, (hφ₁ n).2.1.add (hφ₂ n).2.1,
      (tsupport_add _ _).trans (union_subset (hφ₁ n).2.2 (hφ₂ n).2.2)⟩, ?_, fun i => ?_⟩
  · have hup := ENNReal.Tendsto.const_mul (c₁.add c₂) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
      fun n => ?_
    rw [add_sub_add_comm]
    exact eLpNorm_add_le' p
  · have hup := ENNReal.Tendsto.const_mul ((d₁ i).add (d₂ i))
      (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    rw [add_zero, mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
      fun n => ?_
    have he : (fun z => fderiv ℝ (φ₁ n + φ₂ n) z (0, Pi.single i 1) - (hx₁ + hx₂) i z) =
        (fun z => fderiv ℝ (φ₁ n) z (0, Pi.single i 1) - hx₁ i z) +
          (fun z => fderiv ℝ (φ₂ n) z (0, Pi.single i 1) - hx₂ i z) := by
      funext z
      simp only [fderiv_dirX_add (hφ₁ n).1 (hφ₂ n).1, Pi.add_apply]
      ring
    rw [he]
    exact eLpNorm_add_le' p

theorem IsW01pZeroWith.smul {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) (c : ℂ) : IsW01pZeroWith p Q (c • h) (c • hx) := by
  obtain ⟨m, hxL, φ, hφ, hc, hcx⟩ := H
  refine ⟨m.const_smul c, fun i => (hxL i).const_smul c, fun n => c • φ n,
    fun n => ⟨(hφ n).1.const_smul c, (hφ n).2.1.smul_left,
      (show tsupport (c • φ n) ⊆ tsupport (φ n) from
        tsupport_smul_subset_right (fun _ => c) (φ n)).trans (hφ n).2.2⟩, ?_, fun i => ?_⟩
  · have := ENNReal.Tendsto.const_mul hc (Or.inr (ENNReal.coe_ne_top (r := ‖c‖₊)))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [← smul_sub, eLpNorm_const_smul]
    rfl
  · have := ENNReal.Tendsto.const_mul (hcx i) (Or.inr (ENNReal.coe_ne_top (r := ‖c‖₊)))
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    have he : (fun z => fderiv ℝ (c • φ n) z (0, Pi.single i 1) - (c • hx) i z) =
        c • fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - hx i z := by
      funext z
      simp only [fderiv_dirX_smul (hφ n).1, Pi.smul_apply, smul_eq_mul]
      ring
    rw [he, eLpNorm_const_smul]
    rfl

theorem IsW01pZeroWith.neg {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) : IsW01pZeroWith p Q (-h) (-hx) := by
  simpa using H.smul (-1)

theorem IsW01pZeroWith.sub {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} {hx₁ hx₂ : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H₁ : IsW01pZeroWith p Q h₁ hx₁) (H₂ : IsW01pZeroWith p Q h₂ hx₂) :
    IsW01pZeroWith p Q (h₁ - h₂) (hx₁ - hx₂) := by
  simpa [sub_eq_add_neg] using H₁.add H₂.neg

theorem isW01pZero_zero (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) : IsW01pZero p Q 0 :=
  (IsW01pZeroWith.zero p Q).isW01pZero

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.smul {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZero p Q h) (c : ℂ) : IsW01pZero p Q (c • h) := by
  obtain ⟨hx, H⟩ := H.exists_with
  exact (H.smul c).isW01pZero

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.neg {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZero p Q h) : IsW01pZero p Q (-h) := by
  obtain ⟨hx, H⟩ := H.exists_with
  exact H.neg.isW01pZero

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.sub {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))}
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (H₁ : IsW01pZero p Q h₁) (H₂ : IsW01pZero p Q h₂) :
    IsW01pZero p Q (h₁ - h₂) := by
  obtain ⟨hx₁, H₁⟩ := H₁.exists_with
  obtain ⟨hx₂, H₂⟩ := H₂.exists_with
  exact (H₁.sub H₂).isW01pZero

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.add' {p : ℝ≥0∞}
    {Q : Set (ℝ × (Fin d → ℝ))}
    {h₁ h₂ : ℝ × (Fin d → ℝ) → ℂ} (H₁ : IsW01pZero p Q h₁) (H₂ : IsW01pZero p Q h₂) :
    IsW01pZero p Q (h₁ + h₂) := by
  obtain ⟨hx₁, H₁⟩ := H₁.exists_with
  obtain ⟨hx₂, H₂⟩ := H₂.exists_with
  exact (H₁.add H₂).isW01pZero

/-- `W̊^{0,1}_p(Q)` is invariant under a.e. changes on `Q`, with a.e. changes of the
derivatives. -/
theorem IsW01pZeroWith.congr_ae {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {h h' : ℝ × (Fin d → ℝ) → ℂ} {hx hx' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) (he : h =ᵐ[volume.restrict Q] h')
    (hex : ∀ i, hx i =ᵐ[volume.restrict Q] hx' i) : IsW01pZeroWith p Q h' hx' := by
  obtain ⟨m, hxL, φ, hφ, hc, hcx⟩ := H
  refine ⟨m.ae_eq he, fun i => (hxL i).ae_eq (hex i), φ, hφ, ?_, fun i => ?_⟩
  · refine hc.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [he] with z hz
    simp [hz]
  · refine (hcx i).congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [hex i] with z hz
    simp [hz]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Restricting `W̊^{0,1}_p` in time

If `h ∈ W̊^{0,1}_p(Q)` with spatial derivatives `hx`, then `h ∈ W̊^{0,1}_p(Q ∩ {t > T})` with the
same derivatives, for every `T ∈ ℝ` (`IsW01pZeroWith.restrict_time`, `1 ≤ p < ∞`). The
approximants are `ζ_j(t) φ_n`, with `ζ_j(t) = 0` for `t ≤ T + 1/(j+1)` and `ζ_j → 1` on
`{t > T}`. The definition of `W̊^{0,1}_p` involves spatial derivatives only, so `ζ_j′` never
enters, and `ζ_j φ_n → h` by dominated convergence.

Consequence: `W̊^{0,1}_p({x_k > 0} ∩ X) ⊆ W̊^{0,1}_p(Q_T ∩ X)` with
`Q_T = {t > T, x_k > 0}` (`IsW01pZero.restrict_neumannCyl`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- The time cut-off `ζ_j(t) = Ψ((t − T)(j + 1) − 1)`, `Ψ` the smooth transition: `0` for
`t ≤ T + 1/(j+1)`, `1` for `t ≥ T + 2/(j+1)`. -/
noncomputable def timeCutJ (T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition ((t - T) * (j + 1) - 1)

theorem contDiff_timeCutJ (T : ℝ) (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (timeCutJ T j) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.sub contDiff_const).mul contDiff_const).sub contDiff_const)

theorem timeCutJ_nonneg (T : ℝ) (j : ℕ) (t : ℝ) : 0 ≤ timeCutJ T j t :=
  Real.smoothTransition.nonneg _

theorem timeCutJ_le_one (T : ℝ) (j : ℕ) (t : ℝ) : timeCutJ T j t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem timeCutJ_eq_zero {T : ℝ} {j : ℕ} {t : ℝ} (ht : t ≤ T + 1 / (j + 1)) :
    timeCutJ T j t = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hj : (0 : ℝ) < j + 1 := by positivity
  have : (t - T) * (j + 1) ≤ 1 := by
    have h1 : t - T ≤ 1 / (j + 1) := by linarith
    calc (t - T) * (j + 1) ≤ 1 / (j + 1) * (j + 1) := mul_le_mul_of_nonneg_right h1 hj.le
      _ = 1 := by field_simp
  linarith

theorem tendsto_timeCutJ {T t : ℝ} (ht : T < t) :
    Tendsto (fun j : ℕ => timeCutJ T j t) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (t - T))
  filter_upwards [eventually_ge_atTop N] with j hj
  refine (Real.smoothTransition.one_of_one_le ?_).symm
  have hpos : 0 < t - T := by linarith
  have h2 : 2 / (t - T) < j + 1 := by
    have : (N : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  rw [div_lt_iff₀ hpos] at h2
  nlinarith

/-- The spatial derivatives of `ζ(t) φ`: `ζ(t) D_i φ`. -/
theorem fderiv_timeMul_dirX {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ) {φ : ℝ × (Fin d → ℝ) → ℂ}
    (hφ : Differentiable ℝ φ) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    fderiv ℝ (fun z : ℝ × (Fin d → ℝ) => (ζ z.1 : ℂ) * φ z) z (0, Pi.single i 1) =
      (ζ z.1 : ℂ) * fderiv ℝ φ z (0, Pi.single i 1) := by
  set L : ℝ × (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin d → ℝ)
  have hg := ((hζ z.1).hasDerivAt).comp_hasFDerivAt z L.hasFDerivAt
  have hgc := (Complex.ofRealCLM.hasFDerivAt (x := ζ z.1)).comp z hg
  have hprod := hgc.mul (hφ z).hasFDerivAt
  rw [show (fun z : ℝ × (Fin d → ℝ) => (ζ z.1 : ℂ) * φ z) =
    (Complex.ofRealCLM ∘ (ζ ∘ Prod.fst)) * φ from rfl, hprod.fderiv]
  simp [L, smul_eq_mul]

/-- Multiplication by a function with values in `[-1, 1]` does not increase `L_p` norms. -/
theorem eLpNorm_ofReal_mul_le_of_abs_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {c : α → ℝ} {f : α → ℂ} (hc : AEStronglyMeasurable c μ)
    (hf : AEStronglyMeasurable f μ) (hc1 : ∀ a, |c a| ≤ 1) :
    eLpNorm (fun a => (c a : ℂ) * f a) p μ ≤ eLpNorm f p μ := by
  refine eLpNorm_mono ((Complex.continuous_ofReal.comp_aestronglyMeasurable hc).mul hf)
    fun a => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hc1 a)

/-- **Restriction of `W̊^{0,1}_p` in time** (`1 ≤ p < ∞`). -/
theorem IsW01pZeroWith.restrict_time {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ} {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) (T : ℝ) :
    IsW01pZeroWith p (Q ∩ {z | T < z.1}) h hx := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨hh, hxL, φ, hφ, hc, hcx⟩ := H
  set μ := volume.restrict Q
  set μ' := volume.restrict (Q ∩ {z : ℝ × (Fin d → ℝ) | T < z.1})
  have hμ : μ' ≤ μ := Measure.restrict_mono inter_subset_left le_rfl
  have hh' : MemLp h p μ' := hh.mono_measure hμ
  have hxL' : ∀ i, MemLp (hx i) p μ' := fun i => (hxL i).mono_measure hμ
  -- `c_j = ζ_j − 1 → 0` on `{t > T}`
  set c : ℕ → ℝ × (Fin d → ℝ) → ℝ := fun j z => timeCutJ T j z.1 - 1
  have hcc : ∀ j, Continuous (c j) := fun j =>
    ((contDiff_timeCutJ T j).continuous.comp continuous_fst).sub continuous_const
  have hc1 : ∀ j z, |c j z| ≤ 1 := fun j z => by
    have h0 := timeCutJ_nonneg T j z.1
    have h1 := timeCutJ_le_one T j z.1
    rw [abs_le]; constructor <;> simp only [c] <;> linarith
  have hlim : ∀ᵐ z ∂μ', Tendsto (fun j => c j z) atTop (𝓝 0) := by
    have : ∀ᵐ z ∂volume.restrict {z : ℝ × (Fin d → ℝ) | T < z.1}, T < z.1 :=
      ae_restrict_mem (measurableSet_lt measurable_const measurable_fst)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right this] with z hz
    simpa [c] using (tendsto_timeCutJ hz).sub_const 1
  have hA := BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp hh'
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  have hB := fun i => BoundaryStraightening.tendsto_eLpNorm_mul_of_tendsto_zero hp0 hp (hxL' i)
    (fun j => (hcc j).aestronglyMeasurable) hc1 hlim
  refine isW01pZeroWith_of_approx hh' hxL' fun ε hε => ?_
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨j, hj0, hj1⟩ := ((ENNReal.tendsto_nhds_zero.1 hA _ hε2).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) _ hε2)).exists
  obtain ⟨m, hm0, hm1⟩ := ((ENNReal.tendsto_nhds_zero.1 hc _ hε2).and
    (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hcx i) _ hε2)).exists
  set ζ := timeCutJ T j
  have hζd : Differentiable ℝ ζ := (contDiff_timeCutJ T j).differentiable (by simp)
  have hφd : Differentiable ℝ (φ m) := (hφ m).1.differentiable (by simp)
  have hζ1 : ∀ z : ℝ × (Fin d → ℝ), |ζ z.1| ≤ 1 := fun z => by
    rw [abs_le]; exact ⟨by linarith [timeCutJ_nonneg T j z.1], timeCutJ_le_one T j z.1⟩
  have hζm : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => ζ z.1) μ' :=
    ((contDiff_timeCutJ T j).continuous.comp continuous_fst).aestronglyMeasurable
  refine ⟨fun z => (ζ z.1 : ℂ) * φ m z,
    (Complex.ofRealCLM.contDiff.comp ((contDiff_timeCutJ T j).comp contDiff_fst)).mul (hφ m).1,
    (hφ m).2.1.mul_left, ?_, ?_, fun i => ?_⟩
  · -- support
    refine subset_inter ((tsupport_mul_subset_right).trans (hφ m).2.2) ?_
    refine (tsupport_mul_subset_left).trans ?_
    have hcl : IsClosed {z : ℝ × (Fin d → ℝ) | T + 1 / (j + 1) ≤ z.1} :=
      isClosed_le continuous_const continuous_fst
    refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
    · by_contra hlt
      exact hz (by simp [ζ, timeCutJ_eq_zero (not_le.1 hlt).le])
    · have : (0 : ℝ) < 1 / (j + 1) := by positivity
      have hz' : T + 1 / (j + 1) ≤ z.1 := hz
      change T < z.1
      linarith
  · have hsplit : (fun z => (ζ z.1 : ℂ) * φ m z) - h =
        (fun z => (ζ z.1 : ℂ) * (φ m - h) z) + fun z => (c j z : ℂ) * h z := by
      funext z; simp only [Pi.sub_apply, Pi.add_apply, c, ζ]; push_cast; ring
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    have e1 : eLpNorm (fun z => (ζ z.1 : ℂ) * (φ m - h) z) p μ' ≤ ε / 2 :=
      (eLpNorm_ofReal_mul_le_of_abs_le_one hζm
        ((hφ m).1.continuous.aestronglyMeasurable.sub hh'.aestronglyMeasurable) hζ1).trans
        ((eLpNorm_mono_measure _ hμ).trans hm0)
    calc _ ≤ ε / 2 + ε / 2 := add_le_add e1 hj0
      _ = ε := ENNReal.add_halves ε
  · have hsplit : (fun z => fderiv ℝ (fun z => (ζ z.1 : ℂ) * φ m z) z (0, Pi.single i 1) -
        hx i z) = (fun z => (ζ z.1 : ℂ) * (fderiv ℝ (φ m) z (0, Pi.single i 1) - hx i z)) +
          fun z => (c j z : ℂ) * hx i z := by
      funext z
      simp only [fderiv_timeMul_dirX hζd hφd, Pi.add_apply, c, ζ]
      push_cast; ring
    rw [hsplit]
    refine (eLpNorm_add_le hp1).trans ?_
    have e1 : eLpNorm (fun z => (ζ z.1 : ℂ) * (fderiv ℝ (φ m) z (0, Pi.single i 1) - hx i z))
        p μ' ≤ ε / 2 :=
      (eLpNorm_ofReal_mul_le_of_abs_le_one hζm
        ((continuous_fderiv_dirX (hφ m).1 i).aestronglyMeasurable.sub
          (hxL' i).aestronglyMeasurable) hζ1).trans
        ((eLpNorm_mono_measure _ hμ).trans (hm1 i))
    calc _ ≤ ε / 2 + ε / 2 := add_le_add e1 (hj1 i)
      _ = ε := ENNReal.add_halves ε

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.restrict_time {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hp : p ≠ ∞) {Q : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZero p Q h) (T : ℝ) : IsW01pZero p (Q ∩ {z | T < z.1}) h := by
  obtain ⟨hx, H⟩ := H.exists_with
  exact (H.restrict_time hp1 hp T).isW01pZero

/-- `{t > T, x_k > 0} ∩ X = ({x_k > 0} ∩ X) ∩ {t > T}`. -/
theorem neumannCyl_inter_eq (k : Fin d) (T : ℝ) (X : Set (ℝ × (Fin d → ℝ))) :
    HalfSpaceNeumann.neumannCyl k (T : WithBot ℝ) ∩ X =
      ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ X) ∩ {z | T < z.1} := by
  ext z
  simp only [HalfSpaceNeumann.neumannCyl, Krylov.halfSpace, mem_inter_iff, WithBot.coe_lt_coe]
  tauto

theorem IsW01pZeroWith.restrict_neumannCyl {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {k : Fin d} {X : Set (ℝ × (Fin d → ℝ))} {h : ℝ × (Fin d → ℝ) → ℂ}
    {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ X) h hx) (T : WithBot ℝ) :
    IsW01pZeroWith p (HalfSpaceNeumann.neumannCyl k T ∩ X) h hx := by
  induction T using WithBot.recBotCoe with
  | bot =>
    have : HalfSpaceNeumann.neumannCyl k (⊥ : WithBot ℝ) ∩ X =
        {z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ X := by
      ext z
      simp [HalfSpaceNeumann.neumannCyl, Krylov.halfSpace]
    rwa [this]
  | coe T =>
    rw [neumannCyl_inter_eq]
    exact H.restrict_time hp1 hp T

theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.restrict_neumannCyl
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d} {X : Set (ℝ × (Fin d → ℝ))}
    {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p ({z : ℝ × (Fin d → ℝ) | 0 < z.2 k} ∩ X) h)
    (T : WithBot ℝ) : IsW01pZero p (HalfSpaceNeumann.neumannCyl k T ∩ X) h := by
  obtain ⟨hx, H⟩ := H.exists_with
  exact (H.restrict_neumannCyl hp1 hp T).isW01pZero

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The derivatives in `W̊^{0,1}_p(Q)` are weak derivatives

On an open set `Q` and for `1 ≤ p`, the derivative witnesses `hx` of `h ∈ W̊^{0,1}_p(Q)` are the
weak spatial derivatives of `h` in `Q` (`IsW01pZeroWith.integral_mul_eq_neg`). Hence they are
unique up to null sets, and any weak derivative of `h` in `L_p(Q)` is a witness
(`IsW01pZero.isW01pZeroWith_of_weak`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (the spaces `W̊`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- The spatial direction `e_i` in `ℝ × ℝ^d`. -/
abbrev eX (i : Fin d) : ℝ × (Fin d → ℝ) := ((0 : ℝ), (Pi.single i 1 : Fin d → ℝ))

/-- The derivative witnesses of `W̊^{0,1}_p(Q)` are weak derivatives. -/
theorem IsW01pZeroWith.integral_mul_eq_neg {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ}
    {hx : Fin d → ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZeroWith p Q h hx) (i : Fin d)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ)
    (hφQ : tsupport φ ⊆ Q) :
    ∫ z in Q, hx i z * φ z = -∫ z in Q, h z * (fderiv ℝ φ z (eX i) : ℂ) := by
  obtain ⟨hh, hxL, ψ, hψ, hc, hcx⟩ := H
  have hψd : ∀ n, Differentiable ℝ (ψ n) := fun n => (hψ n).1.differentiable (by simp)
  refine integral_mul_eq_neg_of_tendsto volume hQ hp1 (v := ψ)
    (w := fun n z => fderiv ℝ (ψ n) z (eX i)) (fun n z _ => ?_)
    (fun n => (hψ n).1.continuous.continuousOn)
    (fun n => (continuous_fderiv_dirX (hψ n).1 i).continuousOn)
    (fun n => ((hψ n).1.continuous.memLp_of_hasCompactSupport (hψ n).2.1).restrict Q)
    (fun n => ((continuous_fderiv_dirX (hψ n).1 i).memLp_of_hasCompactSupport
      ((hψ n).2.1.fderiv_apply (𝕜 := ℝ) (eX i))).restrict Q)
    hh (hxL i) hc (hcx i) hφ hφs hφQ
  have hl : HasDerivAt (fun s : ℝ => z + s • eX i) (eX i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eX i)).const_add z
  have := (hψd n (z + (0 : ℝ) • eX i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  simp only [zero_smul, add_zero] at this
  exact this

/-- Uniqueness of the derivative witnesses. -/
theorem IsW01pZeroWith.ae_eq {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    (hQ : IsOpen Q) {h : ℝ × (Fin d → ℝ) → ℂ} {hx hx' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (H : IsW01pZeroWith p Q h hx) (H' : IsW01pZeroWith p Q h hx') (i : Fin d) :
    hx i =ᵐ[volume.restrict Q] hx' i :=
  ae_eq_restrict_of_integral_mul_eq volume hQ hp1 (H.2.1 i) (H'.2.1 i)
    fun φ hφ hφs hφQ => by
      rw [H.integral_mul_eq_neg hp1 hQ i (hφ.of_le (by simp)) hφs hφQ,
        H'.integral_mul_eq_neg hp1 hQ i (hφ.of_le (by simp)) hφs hφQ]

/-- **A weak derivative in `L_p(Q)` is a witness.** If `h ∈ W̊^{0,1}_p(Q)`, `Q` open, `1 ≤ p`,
and `Fx i ∈ L_p(Q)` satisfy `∫_Q Fx_i φ = −∫_Q h D_i φ` for all smooth `φ` with compact support
in `Q`, then `h ∈ W̊^{0,1}_p(Q)` with derivatives `Fx`. -/
theorem _root_.ReactionDiffusionLib.ParabolicOblique.IsW01pZero.isW01pZeroWith_of_weak
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q)
    {h : ℝ × (Fin d → ℝ) → ℂ} (H : IsW01pZero p Q h) {Fx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hFx : ∀ i, MemLp (Fx i) p (volume.restrict Q))
    (hweak : ∀ i, ∀ φ : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Q → ∫ z in Q, Fx i z * φ z = -∫ z in Q, h z * (fderiv ℝ φ z (eX i) : ℂ)) :
    IsW01pZeroWith p Q h Fx := by
  obtain ⟨hx, Hw⟩ := H.exists_with
  refine Hw.congr_ae (Eventually.of_forall fun _ => rfl) fun i => ?_
  exact ae_eq_restrict_of_integral_mul_eq volume hQ hp1 (Hw.2.1 i) (hFx i)
    fun φ hφ hφs hφQ => by
      rw [Hw.integral_mul_eq_neg hp1 hQ i (hφ.of_le (by simp)) hφs hφQ, hweak i φ hφ hφs hφQ]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
