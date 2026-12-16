/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Data.Pi.Interval
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Order.Interval.Finset.Box
public import ReactionDiffusionLib.Krylov.Internal.Ch04d.Local
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Localisation

/-!
# The lattice partition of the regulariser

The approximate solver from local pieces, indicators and smooth cut-offs of lattice boxes, and
the error of one cut-off piece.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* The approximate solver from local pieces
* The partition of the regulariser: indicators of lattice boxes
* Smooth cut-offs of the lattice boxes
* The error of one cut-off piece of the regulariser

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## The approximate solver from local pieces

Let `Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu` (`obliqueOpL`) and `Bu = β^iD_iu + γu`
(`obliqueOpB`) on a set `Q`. Let `(φ_j)_{j ∈ ι}` (`ι` countable) be a partition of unity on `Q`
(`φ_j ≥ 0`, `Σ_j φ_j = 1`), let `χ_j` be weights with bounded overlap
(`Σ_j |χ_j|^p ≤ M_χ`) and let `S_j` be sets of which at most `M` contain any given point.
Suppose that for every `j` and every `h ∈ L_p(Q)` there is a *local piece*: `U ∈ W^{1,2}_p(Q)` with
`BU ∈ W̊^{0,1}_p(Q)` whose error `E = LU − φ_j h` vanishes outside `S_j` and satisfies
`‖E‖_p ≤ δ ‖χ_j h‖_p`. If `M^{p−1} δ^p M_χ ≤ 4^{−p}`, then for every `h ∈ L_p(Q)` there is
`u ∈ W^{1,2}_p(Q)` with `Bu ∈ W̊^{0,1}_p(Q)` and `‖Lu − h‖_p ≤ ½ ‖h‖_p`
(`approxSolver_of_pieces`); this is the hypothesis `hreg` of `exists_solution_of_regulariser`.

The sum is finite. Given `h`, choose a finite set `s` of indices with
`‖(1 − Σ_{j ∈ s} φ_j) h‖_p ≤ ¼ ‖h‖_p` (`exists_finset_eLpNorm_tail_le`, dominated convergence) and
put `u = Σ_{j ∈ s} U_j`. Then `Lu − h = Σ_{j ∈ s} E_j − (1 − Σ_{j ∈ s} φ_j) h`, and the bounded
overlap of the `S_j` gives `‖Σ_{j ∈ s} E_j‖_p^p ≤ M^{p−1} Σ_{j ∈ s} ‖E_j‖_p^p`
(`eLpNorm_finsetSum_rpow_le_of_overlap`). No convergence of an infinite sum in `W^{1,2}_p` and no
linearity of the local solvers is needed.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer) and §8.5 (existence from the a-priori
  estimate and an approximate solver; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Finite sums of solutions -/

theorem obliqueOpL_finsetSum {ι : Type*} (s : Finset ι)
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) (U Ut : ι → ℝ × (Fin d → ℝ) → ℂ)
    (Ux : ι → Fin d → ℝ × (Fin d → ℝ) → ℂ) (Uxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    obliqueOpL a b c lam (∑ i ∈ s, U i) (∑ i ∈ s, Ut i) (∑ i ∈ s, Ux i) (∑ i ∈ s, Uxx i) =
      ∑ i ∈ s, obliqueOpL a b c lam (U i) (Ut i) (Ux i) (Uxx i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using obliqueOpL_zero a b c lam
  | insert j s hj ih => simp only [Finset.sum_insert hj, obliqueOpL_add, ih]

theorem isW01pZero_obliqueOpB_finsetSum {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {ι : Type*}
    (s : Finset ι) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (U : ι → ℝ × (Fin d → ℝ) → ℂ) (Ux : ι → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hB : ∀ i ∈ s, IsW01pZero p Q (obliqueOpB β γ (U i) (Ux i))) :
    IsW01pZero p Q (obliqueOpB β γ (∑ i ∈ s, U i) (∑ i ∈ s, Ux i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : obliqueOpB β γ (∑ i ∈ (∅ : Finset ι), U i) (∑ i ∈ (∅ : Finset ι), Ux i) = 0 := by
      funext z; simp [obliqueOpB]
    rw [e]; exact isW01pZero_zero p Q
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, obliqueOpB_add]
    exact (hB j (Finset.mem_insert_self j s)).add'
      (ih fun i hi => hB i (Finset.mem_insert_of_mem hi))

theorem isW12pSobolev_finsetSum {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {ι : Type*}
    (s : Finset ι) {U Ut : ι → ℝ × (Fin d → ℝ) → ℂ} {Ux : ι → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : ∀ i ∈ s, IsW12pSobolev p Q (U i) (Ut i) (Ux i) (Uxx i)) :
    IsW12pSobolev p Q (∑ i ∈ s, U i) (∑ i ∈ s, Ut i) (∑ i ∈ s, Ux i) (∑ i ∈ s, Uxx i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsW12pSobolev.zero p Q
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hU j (Finset.mem_insert_self j s)).add
      (ih fun i hi => hU i (Finset.mem_insert_of_mem hi))

/-! ### Bounded overlap of finitely many pieces -/

open scoped Classical in
/-- **Sum of pieces with bounded overlap.** If each `F_j` (`j ∈ s`) vanishes a.e. outside `S_j`
and every point lies in at most `M` of the `S_j`, then
`‖Σ_{j ∈ s} F_j‖_p^p ≤ M^{p−1} Σ_{j ∈ s} ‖F_j‖_p^p`. -/
theorem eLpNorm_finsetSum_rpow_le_of_overlap {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {ι : Type*} (s : Finset ι)
    {F : ι → α → E} (hF : ∀ j ∈ s, AEStronglyMeasurable (F j) μ) {S : ι → Set α} {M : ℕ}
    (hcount : ∀ z, (s.filter fun j => z ∈ S j).card ≤ M)
    (hsupp : ∀ j ∈ s, ∀ᵐ z ∂μ, z ∉ S j → F j z = 0) :
    eLpNorm (∑ j ∈ s, F j) p μ ^ p.toReal ≤
      (M : ℝ≥0∞) ^ (p.toReal - 1) * ∑ j ∈ s, eLpNorm (F j) p μ ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hsm : AEStronglyMeasurable (∑ j ∈ s, F j) μ := Finset.aestronglyMeasurable_sum s hF
  have hMt : (M : ℝ≥0∞) ^ (p.toReal - 1) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top M)
  rw [eLpNorm_rpow_eq_lintegral hp0 hp hsm,
    Finset.sum_congr rfl fun j hj => eLpNorm_rpow_eq_lintegral hp0 hp (hF j hj),
    ← lintegral_finsetSum' s fun j hj => (hF j hj).eNorm.pow_const _,
    ← lintegral_const_mul' _ _ hMt]
  refine lintegral_mono_ae ?_
  have hall : ∀ᵐ z ∂μ, ∀ j ∈ s, z ∉ S j → F j z = 0 := (eventually_all_finset s).2 hsupp
  filter_upwards [hall] with z hz
  set s' := s.filter fun j => z ∈ S j
  have hsum : ∑ j ∈ s', F j z = ∑ j ∈ s, F j z :=
    Finset.sum_filter_of_ne fun j hj hne => by_contra fun h => hne (hz j hj h)
  calc ‖(∑ j ∈ s, F j) z‖ₑ ^ p.toReal = ‖∑ j ∈ s', F j z‖ₑ ^ p.toReal := by
        rw [Finset.sum_apply, hsum]
    _ ≤ (∑ j ∈ s', ‖F j z‖ₑ) ^ p.toReal :=
        ENNReal.rpow_le_rpow (eNorm_sum_le _ _) (by linarith)
    _ ≤ (s'.card : ℝ≥0∞) ^ (p.toReal - 1) * ∑ j ∈ s', ‖F j z‖ₑ ^ p.toReal :=
        ENNReal.rpow_sum_le_const_mul_sum_rpow (s := s') (f := fun j => ‖F j z‖ₑ) hq1
    _ ≤ (M : ℝ≥0∞) ^ (p.toReal - 1) * ∑ j ∈ s, ‖F j z‖ₑ ^ p.toReal := by
        refine mul_le_mul' (ENNReal.rpow_le_rpow (by exact_mod_cast hcount z) (by linarith)) ?_
        exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### The tail of the partition of unity -/

theorem abs_one_sub_sum_le_one {ι : Type*} {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx : HasSum x 1)
    (s : Finset ι) : |1 - ∑ j ∈ s, x j| ≤ 1 := by
  have h0 : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j _ => hx0 j
  have h1 : ∑ j ∈ s, x j ≤ 1 := sum_le_hasSum s (fun j _ => hx0 j) hx
  rw [abs_le]
  constructor <;> linarith

theorem norm_one_sub_sum_mul_le {ι : Type*} {x : ι → ℝ} (hx0 : ∀ j, 0 ≤ x j) (hx : HasSum x 1)
    (s : Finset ι) (w : ℂ) : ‖((1 - ∑ j ∈ s, x j : ℝ) : ℂ) * w‖ ≤ ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_one_sub_sum_le_one hx0 hx s)

/-- **The tail of a partition of unity.** For `h ∈ L_p` (`p < ∞`) and a countable partition of
unity `φ_j ≥ 0`, `Σ_j φ_j = 1` a.e., and every `ε > 0`, some finite set `s` of indices gives
`‖(1 − Σ_{j ∈ s} φ_j) h‖_p ≤ ε` (dominated convergence along the finite subsets). -/
theorem exists_finset_eLpNorm_tail_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {ι : Type*} [Countable ι] {φ : ι → α → ℝ}
    (hφm : ∀ j, AEStronglyMeasurable (φ j) μ) (hφ0 : ∀ j z, 0 ≤ φ j z)
    (hsum : ∀ᵐ z ∂μ, HasSum (fun j => φ j z) 1) {h : α → ℂ} (hh : MemLp h p μ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ s : Finset ι, eLpNorm (fun z => ((1 - ∑ j ∈ s, φ j z : ℝ) : ℂ) * h z) p μ ≤ ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases hεt : ε = ∞
  · exact ⟨∅, hεt ▸ le_top⟩
  have hmeas : ∀ s : Finset ι,
      AEStronglyMeasurable (fun z => ((1 - ∑ j ∈ s, φ j z : ℝ) : ℂ) * h z) μ := fun s =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub
        (Finset.aestronglyMeasurable_fun_sum s fun j _ => hφm j))).mul hh.aestronglyMeasurable
  have hlim : Tendsto (fun s : Finset ι =>
      ∫⁻ z, ‖((1 - ∑ j ∈ s, φ j z : ℝ) : ℂ) * h z‖ₑ ^ p.toReal ∂μ) atTop
      (𝓝 (∫⁻ _z, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun z => ‖h z‖ₑ ^ p.toReal)
      (Eventually.of_forall fun s => (hmeas s).eNorm.pow_const _)
      (Eventually.of_forall fun s => ?_) ?_ ?_
    · filter_upwards [hsum] with z hz
      refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_one_sub_sum_mul_le (fun j => hφ0 j z) hz s (h z))
    · rw [← eLpNorm_rpow_eq_lintegral hp0 hp hh.aestronglyMeasurable]
      exact ENNReal.rpow_ne_top_of_nonneg hq.le hh.eLpNorm_lt_top.ne
    · filter_upwards [hsum] with z hz
      have ht : Tendsto (fun s : Finset ι => ∑ j ∈ s, φ j z) atTop (𝓝 1) := hz
      have h1 : Tendsto (fun s : Finset ι => ((1 - ∑ j ∈ s, φ j z : ℝ) : ℂ) * h z) atTop
          (𝓝 0) := by
        have h2 := (Complex.continuous_ofReal.tendsto (1 - 1 : ℝ)).comp
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ht)
        simpa using h2.mul_const (h z)
      have h3 := ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp
        ((continuous_eNorm.tendsto (0 : ℂ)).comp h1)
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hq] using h3
  rw [lintegral_zero] at hlim
  have hεq : 0 < ε ^ p.toReal := ENNReal.rpow_pos hε hεt
  obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds hεq)).exists
  refine ⟨s, ?_⟩
  rw [← ENNReal.rpow_le_rpow_iff hq, eLpNorm_rpow_eq_lintegral hp0 hp (hmeas s)]
  exact hs.le

/-! ### The approximate solver -/

theorem four_inv_add_four_inv : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

open scoped Classical in
/-- **The approximate solver from local pieces.** See the section docstring. The conclusion is
exactly the hypothesis `hreg` of `exists_iterates` and `exists_solution_of_regulariser`. -/
theorem approxSolver_of_pieces {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) {ι : Type*} [Countable ι] {φ : ι → ℝ × (Fin d → ℝ) → ℝ}
    (hφm : ∀ j, AEStronglyMeasurable (φ j) (volume.restrict Q)) (hφ0 : ∀ j z, 0 ≤ φ j z)
    (hφsum : ∀ᵐ z ∂(volume.restrict Q), HasSum (fun j => φ j z) 1)
    {χ : ι → ℝ × (Fin d → ℝ) → ℝ} (hχm : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Q))
    {Mχ : ℝ≥0∞} (hover : ∀ᵐ z ∂(volume.restrict Q), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ Mχ)
    {S : ι → Set (ℝ × (Fin d → ℝ))} {M : ℕ}
    (hcount : ∀ z (s : Finset ι), (s.filter fun j => z ∈ S j).card ≤ M) {δ : ℝ≥0∞}
    (hsmall : (M : ℝ≥0∞) ^ (p.toReal - 1) * (δ ^ p.toReal * Mχ) ≤ 4⁻¹ ^ p.toReal)
    (hpiece : ∀ j h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z) p
        (volume.restrict Q) ∧
      (∀ᵐ z ∂(volume.restrict Q), z ∉ S j →
        obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z) p
          (volume.restrict Q) ≤ δ * eLpNorm (fun z => χ j z • h z) p (volume.restrict Q)) :
    ∀ h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ∧
      eLpNorm (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ≤
        2⁻¹ * eLpNorm h p (volume.restrict Q) := by
  intro h hh
  set μ := volume.restrict Q
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases h0 : eLpNorm h p μ = 0
  · refine ⟨0, 0, 0, 0, IsW12pSobolev.zero p Q, ?_, ?_, ?_⟩
    · have e : obliqueOpB β γ (0 : ℝ × (Fin d → ℝ) → ℂ) 0 = 0 := by
        funext z; simp [obliqueOpB]
      rw [e]; exact isW01pZero_zero p Q
    · rw [obliqueOpL_zero, zero_sub]; exact hh.neg
    · rw [obliqueOpL_zero, zero_sub, eLpNorm_neg, h0]; exact zero_le
  have hfin : eLpNorm h p μ ≠ ∞ := hh.eLpNorm_lt_top.ne
  obtain ⟨s, hs⟩ := exists_finset_eLpNorm_tail_le hp1 hp hφm hφ0 hφsum hh
    (ε := 4⁻¹ * eLpNorm h p μ) (ENNReal.mul_pos (by simp) h0)
  choose U Ut Ux Uxx hW hB hm hsupp hn using fun j => hpiece j h hh
  set E : ι → ℝ × (Fin d → ℝ) → ℂ := fun j z =>
    obliqueOpL a b c lam (U j) (Ut j) (Ux j) (Uxx j) z - (φ j z : ℂ) * h z with hE
  set Tl : ℝ × (Fin d → ℝ) → ℂ := fun z => ((1 - ∑ j ∈ s, φ j z : ℝ) : ℂ) * h z with hTl
  have hTlm : AEStronglyMeasurable Tl μ :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub
        (Finset.aestronglyMeasurable_fun_sum s fun j _ => hφm j))).mul hh.aestronglyMeasurable
  have hTlLp : MemLp Tl p μ := by
    refine hh.of_le hTlm ?_
    filter_upwards [hφsum] with z hz
    exact norm_one_sub_sum_mul_le (fun j => hφ0 j z) hz s (h z)
  have hid : obliqueOpL a b c lam (∑ j ∈ s, U j) (∑ j ∈ s, Ut j) (∑ j ∈ s, Ux j)
      (∑ j ∈ s, Uxx j) - h = ∑ j ∈ s, E j - Tl := by
    rw [obliqueOpL_finsetSum]
    funext z
    simp only [Pi.sub_apply, Finset.sum_apply, hE, hTl, Finset.sum_sub_distrib,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, sub_mul, one_mul,
      Finset.sum_mul]
    ring
  have hEm : ∀ j ∈ s, AEStronglyMeasurable (E j) μ := fun j _ => (hm j).aestronglyMeasurable
  have hsumLp : MemLp (∑ j ∈ s, E j) p μ := memLp_finsetSum' s fun j _ => hm j
  refine ⟨∑ j ∈ s, U j, ∑ j ∈ s, Ut j, ∑ j ∈ s, Ux j, ∑ j ∈ s, Uxx j,
    isW12pSobolev_finsetSum s fun j _ => hW j,
    isW01pZero_obliqueOpB_finsetSum s β γ U Ux fun j _ => hB j, ?_, ?_⟩
  · rw [hid]; exact hsumLp.sub hTlLp
  -- the sum of the local errors
  have hEsum : eLpNorm (∑ j ∈ s, E j) p μ ≤ 4⁻¹ * eLpNorm h p μ := by
    rw [← ENNReal.rpow_le_rpow_iff hq]
    calc eLpNorm (∑ j ∈ s, E j) p μ ^ p.toReal
        ≤ (M : ℝ≥0∞) ^ (p.toReal - 1) * ∑ j ∈ s, eLpNorm (E j) p μ ^ p.toReal :=
          eLpNorm_finsetSum_rpow_le_of_overlap hp1 hp s hEm (fun z => hcount z s)
            fun j _ => hsupp j
      _ ≤ (M : ℝ≥0∞) ^ (p.toReal - 1) *
            (δ ^ p.toReal * ∑' j, eLpNorm (fun z => χ j z • h z) p μ ^ p.toReal) := by
          gcongr
          calc ∑ j ∈ s, eLpNorm (E j) p μ ^ p.toReal
              ≤ ∑ j ∈ s, δ ^ p.toReal * eLpNorm (fun z => χ j z • h z) p μ ^ p.toReal := by
                gcongr with j hj
                rw [← ENNReal.mul_rpow_of_nonneg _ _ hq.le]
                exact ENNReal.rpow_le_rpow (hn j) hq.le
            _ = δ ^ p.toReal * ∑ j ∈ s, eLpNorm (fun z => χ j z • h z) p μ ^ p.toReal := by
                rw [Finset.mul_sum]
            _ ≤ _ := by gcongr; exact sum_le_tsum s
      _ ≤ (M : ℝ≥0∞) ^ (p.toReal - 1) * (δ ^ p.toReal * (Mχ * eLpNorm h p μ ^ p.toReal)) := by
          gcongr
          exact tsum_eLpNorm_rpow_le_of_le hp0 hp hh.aestronglyMeasurable hχm hover
      _ = (M : ℝ≥0∞) ^ (p.toReal - 1) * (δ ^ p.toReal * Mχ) * eLpNorm h p μ ^ p.toReal := by
          ring
      _ ≤ 4⁻¹ ^ p.toReal * eLpNorm h p μ ^ p.toReal := by gcongr
      _ = (4⁻¹ * eLpNorm h p μ) ^ p.toReal := (ENNReal.mul_rpow_of_nonneg _ _ hq.le).symm
  rw [hid]
  calc eLpNorm (∑ j ∈ s, E j - Tl) p μ
      ≤ eLpNorm (∑ j ∈ s, E j) p μ + eLpNorm Tl p μ :=
        eLpNorm_sub_le hp1
    _ ≤ 4⁻¹ * eLpNorm h p μ + 4⁻¹ * eLpNorm h p μ := add_le_add hEsum hs
    _ = 2⁻¹ * eLpNorm h p μ := by rw [← add_mul, four_inv_add_four_inv]

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The partition of the regulariser: indicators of lattice boxes

The weights `φ_j` of the approximate solver only multiply the data `h ∈ L_p`, so they need not
be smooth: we take the indicators of the half-open lattice boxes of side `r`,
`box_a = {z : ⌊t/r⌋ = a₀, ⌊x_i/r⌋ = a_i}`, `a ∈ ℤ × ℤ^d`. Then `Σ_a φ_a = 1` everywhere
(`hasSum_latInd`), `Σ_a |φ_a|^p ≤ 1` (`tsum_latInd_rpow_le`), and every point lies in at most
`4^{d+1}` of the enlarged closed boxes
`enl_a = {a_0 − 1 ≤ t/r ≤ a_0 + 2, a_i − 1 ≤ x_i/r ≤ a_i + 2}` (`card_le_of_mem_latEnl`).
Both constants are independent of the scale `r`. The smooth cut-off of a piece is any
`ζ_a ≡ 1` on `box_a` with support in `enl_a` (so that `ζ_a φ_a = φ_a`); the error
of the piece then vanishes off `enl_a`.

`approxSolver_of_pieces'` is `approxSolver_of_pieces` with the overlap stated without
decidability: every finite set of indices `s` whose enlarged boxes all contain `z` has at most
`M` elements.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal

variable {d : ℕ}

/-- `approxSolver_of_pieces` with the overlap condition in decidability-free form. -/
theorem approxSolver_of_pieces' {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) {ι : Type*} [Countable ι] {φ : ι → ℝ × (Fin d → ℝ) → ℝ}
    (hφm : ∀ j, AEStronglyMeasurable (φ j) (volume.restrict Q)) (hφ0 : ∀ j z, 0 ≤ φ j z)
    (hφsum : ∀ᵐ z ∂(volume.restrict Q), HasSum (fun j => φ j z) 1)
    {χ : ι → ℝ × (Fin d → ℝ) → ℝ} (hχm : ∀ j, AEStronglyMeasurable (χ j) (volume.restrict Q))
    {Mχ : ℝ≥0∞} (hover : ∀ᵐ z ∂(volume.restrict Q), ∑' j, ‖χ j z‖ₑ ^ p.toReal ≤ Mχ)
    {S : ι → Set (ℝ × (Fin d → ℝ))} {M : ℕ}
    (hcount : ∀ z (s : Finset ι), (∀ j ∈ s, z ∈ S j) → s.card ≤ M) {δ : ℝ≥0∞}
    (hsmall : (M : ℝ≥0∞) ^ (p.toReal - 1) * (δ ^ p.toReal * Mχ) ≤ 4⁻¹ ^ p.toReal)
    (hpiece : ∀ j h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z) p
        (volume.restrict Q) ∧
      (∀ᵐ z ∂(volume.restrict Q), z ∉ S j →
        obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z = 0) ∧
      eLpNorm (fun z => obliqueOpL a b c lam u ut ux uxx z - (φ j z : ℂ) * h z) p
          (volume.restrict Q) ≤ δ * eLpNorm (fun z => χ j z • h z) p (volume.restrict Q)) :
    ∀ h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ∧
      eLpNorm (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ≤
        2⁻¹ * eLpNorm h p (volume.restrict Q) := by
  classical
  refine approxSolver_of_pieces hp1 hp a b c β γ lam hφm hφ0 hφsum hχm hover
    (fun z s => hcount z _ fun j hj => (Finset.mem_filter.1 hj).2) hsmall hpiece

/-! ### Lattice boxes -/

/-- The lattice index of a point at scale `r`. -/
noncomputable def latIdx (r : ℝ) (z : ℝ × (Fin d → ℝ)) : ℤ × (Fin d → ℤ) :=
  (⌊z.1 / r⌋, fun i => ⌊z.2 i / r⌋)

/-- The half-open lattice box with index `a`. -/
def latBox (r : ℝ) (a : ℤ × (Fin d → ℤ)) : Set (ℝ × (Fin d → ℝ)) := {z | latIdx r z = a}

/-- The indicator of a lattice box (the weight `φ_a`). -/
noncomputable def latInd (r : ℝ) (a : ℤ × (Fin d → ℤ)) : ℝ × (Fin d → ℝ) → ℝ :=
  (latBox r a).indicator 1

/-- The enlarged closed box. -/
def latEnl (r : ℝ) (a : ℤ × (Fin d → ℤ)) : Set (ℝ × (Fin d → ℝ)) :=
  {z | (a.1 : ℝ) - 1 ≤ z.1 / r ∧ z.1 / r ≤ a.1 + 2 ∧
    ∀ i, (a.2 i : ℝ) - 1 ≤ z.2 i / r ∧ z.2 i / r ≤ a.2 i + 2}

theorem measurable_latIdx (r : ℝ) : Measurable (latIdx (d := d) r) :=
  (measurable_fst.div_const r).floor.prodMk (Measurable.of_eval fun i => by fun_prop)

theorem measurableSet_latBox (r : ℝ) (a : ℤ × (Fin d → ℤ)) : MeasurableSet (latBox r a) :=
  measurable_latIdx r (measurableSet_singleton a)

theorem measurable_latInd (r : ℝ) (a : ℤ × (Fin d → ℤ)) : Measurable (latInd (d := d) r a) :=
  measurable_const.indicator (measurableSet_latBox r a)

theorem latInd_apply (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    latInd r a z = if a = latIdx r z then 1 else 0 := by
  classical
  simp only [latInd, latBox, indicator, mem_ofPred_eq, Pi.one_apply, eq_comm]

theorem latInd_nonneg (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    0 ≤ latInd r a z := by
  rw [latInd_apply]; split_ifs <;> norm_num

theorem abs_latInd_le_one (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    |latInd r a z| ≤ 1 := by
  rw [latInd_apply]; split_ifs <;> norm_num

/-- **The lattice indicators sum to one.** -/
theorem hasSum_latInd (r : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasSum (fun a => latInd r a z) 1 := by
  classical
  simp only [latInd_apply]
  exact hasSum_ite_eq (latIdx r z) 1

theorem tsum_latInd_rpow_le {q : ℝ} (hq : 0 < q) (r : ℝ) (z : ℝ × (Fin d → ℝ)) :
    ∑' a, ‖latInd r a z‖ₑ ^ q ≤ 1 := by
  classical
  have e : (fun a => ‖latInd r a z‖ₑ ^ q) = fun a => if a = latIdx r z then 1 else 0 := by
    funext a
    rw [latInd_apply]
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos hq]
  rw [e, (hasSum_ite_eq (latIdx r z) (1 : ℝ≥0∞)).tsum_eq]

theorem latBox_subset_latEnl {r : ℝ} (a : ℤ × (Fin d → ℤ)) : latBox r a ⊆ latEnl r a := by
  intro z hz
  simp only [latBox, latIdx, mem_ofPred_eq, Prod.ext_iff, funext_iff] at hz
  obtain ⟨h1, h2⟩ := hz
  have f1 := Int.floor_le (z.1 / r)
  have f2 := Int.lt_floor_add_one (z.1 / r)
  rw [h1] at f1 f2
  refine ⟨by linarith, by linarith, fun i => ?_⟩
  have g1 := Int.floor_le (z.2 i / r)
  have g2 := Int.lt_floor_add_one (z.2 i / r)
  rw [h2 i] at g1 g2
  exact ⟨by linarith, by linarith⟩

theorem mem_Icc_floor_of_enl {s : ℝ} {j : ℤ} (h1 : (j : ℝ) - 1 ≤ s) (h2 : s ≤ j + 2) :
    ⌊s⌋ - 2 ≤ j ∧ j ≤ ⌊s⌋ + 1 := by
  have f1 := Int.floor_le s
  have f2 := Int.lt_floor_add_one s
  have a1 : ((⌊s⌋ - 2 : ℤ) : ℝ) ≤ j := by push_cast; linarith
  have a2 : (j : ℝ) < ((⌊s⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
  exact ⟨by exact_mod_cast a1, by have := (Int.cast_lt (R := ℝ)).1 a2; omega⟩

/-- **Bounded overlap of the enlarged boxes**: at most `4^{d+1}`, for every scale. -/
theorem card_le_of_mem_latEnl (r : ℝ) (z : ℝ × (Fin d → ℝ)) (s : Finset (ℤ × (Fin d → ℤ)))
    (hs : ∀ a ∈ s, z ∈ latEnl r a) : s.card ≤ 4 ^ (d + 1) := by
  classical
  set lo : ℤ × (Fin d → ℤ) := (⌊z.1 / r⌋ - 2, fun i => ⌊z.2 i / r⌋ - 2)
  set hi : ℤ × (Fin d → ℤ) := (⌊z.1 / r⌋ + 1, fun i => ⌊z.2 i / r⌋ + 1)
  have hsub : s ⊆ Finset.Icc lo hi := by
    intro a ha
    obtain ⟨h1, h2, h3⟩ := hs a ha
    obtain ⟨t1, t2⟩ := mem_Icc_floor_of_enl h1 h2
    rw [Finset.mem_Icc]
    refine ⟨⟨t1, fun i => (mem_Icc_floor_of_enl (h3 i).1 (h3 i).2).1⟩,
      ⟨t2, fun i => (mem_Icc_floor_of_enl (h3 i).1 (h3 i).2).2⟩⟩
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_Icc_prod, Pi.card_Icc]
  simp only [lo, hi, Int.card_Icc]
  have e : ∀ x : ℤ, (x + 1 + 1 - (x - 2)).toNat = 4 := fun x => by omega
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Smooth cut-offs of the lattice boxes

Fix a smooth `b : ℝ → [0, 1]` with `b = 1` on `[0, 1]` and `b = 0` outside `(−1, 2)` (a
`ContDiffBump` centred at `½`). For the lattice box `latBox r a` (`r > 0`,
`a ∈ ℤ × ℤ^d`) put
`ζ_a(t, x) = b(t/r − a₀) ∏_i b(x_i/r − a_i)` (`boxCut r a`).
Then `ζ_a ∈ C^∞`, `0 ≤ ζ_a ≤ 1`, `ζ_a = 1` on `latBox r a` (so `ζ_a φ_a = φ_a` for the indicator
`φ_a = latInd r a`), `ζ_a` and its derivatives `∂_tζ_a`, `D_iζ_a`, `D_{ij}ζ_a` vanish outside
the enlarged box `latEnl r a`, and
`|∂_tζ_a|, |D_iζ_a|, |D_{ij}ζ_a| ≤ Λ(r) = C (r⁻¹ + r⁻²)` with `C = latC d` independent of `r`
and `a` (`isC2Bdd_boxCut`, `abs_dT_boxCut_le`, `abs_dX_boxCut_le`, `abs_dXX_boxCut_le`,
`boxCut_derivs_eq_zero`, `boxCut_mul_latInd`). All are continuous, bounded and vanish outside a
ball (`isLoc_boxCut`), as required by `interior_piece`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal ContDiff

variable {d : ℕ}

/-! ### Derivatives of an affine rescaling -/

/-- `fderiv (z ↦ g(s z − c)) z e = s · fderiv g (s z − c) e`. -/
theorem fderiv_comp_affine_apply {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (s : ℝ)
    (c z e : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (fun w => g (s • w - c)) z e = s * fderiv ℝ g (s • z - c) e := by
  have h : HasFDerivAt (fun w => g (s • w - c))
      ((fderiv ℝ g (s • z - c)).comp (s • ContinuousLinearMap.id ℝ _)) z :=
    (hg (s • z - c)).hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul s).sub_const c)
  rw [h.fderiv]
  simp

theorem dT_comp_affine {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (s : ℝ)
    (c : ℝ × (Fin d → ℝ)) :
    dT (fun w => g (s • w - c)) = fun z => s * dT g (s • z - c) := by
  funext z
  exact fderiv_comp_affine_apply hg s c z dirT

theorem dX_comp_affine {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Differentiable ℝ g) (s : ℝ)
    (c : ℝ × (Fin d → ℝ)) (i : Fin d) :
    dX (fun w => g (s • w - c)) i = fun z => s * dX g i (s • z - c) := by
  funext z
  exact fderiv_comp_affine_apply hg s c z (dirX i)

theorem dXX_comp_affine {g : ℝ × (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (s : ℝ)
    (c : ℝ × (Fin d → ℝ)) (i j : Fin d) :
    dXX (fun w => g (s • w - c)) i j = fun z => s * (s * dXX g i j (s • z - c)) := by
  have hdx : Differentiable ℝ (dX g i) :=
    ((hg.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const).differentiable
      (by norm_num)
  funext z
  simp only [dXX, dX_comp_affine (hg.differentiable (by simp))]
  rw [fderiv_const_mul (a := fun w => dX g i (s • w - c))
    ((hdx.comp ((differentiable_id.const_smul s).sub_const c)) z) s]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_comp_affine_apply hdx]

/-! ### The fixed cut-off on `ℝ^{d+1}` -/

/-- The one-dimensional bump: `1` on `[0, 1]`, support `(−1, 2)`. -/
noncomputable def boxBump : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 3 / 2, by norm_num, by norm_num⟩

/-- The fixed cut-off `Z(t, x) = b(t) ∏_i b(x_i)`. -/
noncomputable def latZ (z : ℝ × (Fin d → ℝ)) : ℝ := boxBump z.1 * ∏ i, boxBump (z.2 i)

/-- The closed box `[−1, 2]^{d+1}`. -/
def latZBox : Set (ℝ × (Fin d → ℝ)) :=
  Icc ((-1 : ℝ), fun _ => (-1 : ℝ)) ((2 : ℝ), fun _ => (2 : ℝ))

theorem contDiff_latZ : ContDiff ℝ ∞ (latZ (d := d)) :=
  (boxBump.contDiff.comp contDiff_fst).mul
    (contDiff_prod fun i _ => boxBump.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) => z.2 i))

theorem boxBump_mem_Icc (s : ℝ) : 0 ≤ boxBump s ∧ boxBump s ≤ 1 :=
  ⟨boxBump.nonneg, boxBump.le_one⟩

theorem latZ_nonneg (z : ℝ × (Fin d → ℝ)) : 0 ≤ latZ z :=
  mul_nonneg (boxBump_mem_Icc _).1 (Finset.prod_nonneg fun _ _ => (boxBump_mem_Icc _).1)

theorem latZ_le_one (z : ℝ × (Fin d → ℝ)) : latZ z ≤ 1 := by
  have h1 : ∏ i, boxBump (z.2 i) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => (boxBump_mem_Icc _).1) fun _ _ => (boxBump_mem_Icc _).2
  have h0 : 0 ≤ ∏ i, boxBump (z.2 i) := Finset.prod_nonneg fun _ _ => (boxBump_mem_Icc _).1
  calc latZ z = boxBump z.1 * ∏ i, boxBump (z.2 i) := rfl
    _ ≤ 1 * 1 := mul_le_mul (boxBump_mem_Icc _).2 h1 h0 zero_le_one
    _ = 1 := one_mul 1

theorem boxBump_eq_one {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : boxBump s = 1 := by
  refine boxBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 2 : ℝ) ≤ s - 1 / 2 ∧ s - 1 / 2 ≤ 1 / 2
  constructor <;> linarith

theorem mem_Icc_of_boxBump_ne_zero {s : ℝ} (h : boxBump s ≠ 0) : s ∈ Icc (-1 : ℝ) 2 := by
  have hs : s ∈ Function.support boxBump := h
  rw [boxBump.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  change -(3 / 2 : ℝ) < s - 1 / 2 ∧ s - 1 / 2 < 3 / 2 at hs
  constructor <;> linarith [hs.1, hs.2]

theorem latZ_eq_one {z : ℝ × (Fin d → ℝ)} (h0 : 0 ≤ z.1 ∧ z.1 ≤ 1)
    (h : ∀ i, 0 ≤ z.2 i ∧ z.2 i ≤ 1) : latZ z = 1 := by
  rw [latZ, boxBump_eq_one h0.1 h0.2, one_mul]
  exact Finset.prod_eq_one fun i _ => boxBump_eq_one (h i).1 (h i).2

theorem support_latZ_subset : Function.support (latZ (d := d)) ⊆ latZBox := by
  intro z hz
  have hz' : latZ z ≠ 0 := hz
  rw [latZ, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hz'
  have h1 := mem_Icc_of_boxBump_ne_zero hz'.1
  have h2 := fun i => mem_Icc_of_boxBump_ne_zero (hz'.2 i (Finset.mem_univ i))
  exact ⟨Prod.mk_le_mk.2 ⟨h1.1, fun i => (h2 i).1⟩, Prod.mk_le_mk.2 ⟨h1.2, fun i => (h2 i).2⟩⟩

theorem tsupport_latZ_subset : tsupport (latZ (d := d)) ⊆ latZBox :=
  closure_minimal support_latZ_subset isClosed_Icc

theorem hasCompactSupport_latZ : HasCompactSupport (latZ (d := d)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure tsupport_latZ_subset

/-- Bounds of the fixed cut-off and its derivatives. -/
theorem exists_latZ_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × (Fin d → ℝ),
    |dT latZ z| ≤ C ∧ (∀ i, |dX latZ i z| ≤ C) ∧ ∀ i j, |dXX latZ i j z| ≤ C := by
  have hb : ContDiff ℝ ∞ (latZ (d := d)) := contDiff_latZ
  have hs : HasCompactSupport (latZ (d := d)) := hasCompactSupport_latZ
  have hdx : ∀ i, ContDiff ℝ 1 (dX (latZ (d := d)) i) := fun i =>
    (hb.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const
  have bnd : ∀ {f : ℝ × (Fin d → ℝ) → ℝ}, Continuous f → HasCompactSupport f →
      ∃ C, 0 ≤ C ∧ ∀ z, |f z| ≤ C := fun hf hfs => by
    obtain ⟨C, hC⟩ := hfs.exists_bound_of_continuous hf
    exact ⟨max C 0, le_max_right _ _,
      fun z => (by simpa [Real.norm_eq_abs] using hC z : |_| ≤ C).trans (le_max_left _ _)⟩
  obtain ⟨C1, hC1, h1⟩ : ∃ C, 0 ≤ C ∧ ∀ z, |dT latZ z| ≤ C :=
    bnd ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hs.fderiv_apply (𝕜 := ℝ) dirT)
  choose C2 hC2 h2 using fun i => bnd (hdx i).continuous (hs.fderiv_apply (𝕜 := ℝ) (dirX i))
  choose C3 hC3 h3 using fun i j => (bnd (((hdx i).continuous_fderiv (by norm_num)).clm_apply
    continuous_const) ((hs.fderiv_apply (𝕜 := ℝ) (dirX i)).fderiv_apply (𝕜 := ℝ) (dirX j)) :
      ∃ C, 0 ≤ C ∧ ∀ z, |dXX latZ i j z| ≤ C)
  have s2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC2 i
  have s3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC3 i j
  refine ⟨C1 + ∑ i, C2 i + ∑ i, ∑ j, C3 i j, by linarith, fun z => ⟨?_, fun i => ?_,
    fun i j => ?_⟩⟩
  · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC2 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC3 i j
    linarith [h1 z]
  · have := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => hC2 i) (Finset.mem_univ i)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC3 i j
    linarith [h2 i z]
  · have := (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hC3 i j)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, C3 i j)
        (fun i _ => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC3 i j)
        (Finset.mem_univ i))
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC2 i
    linarith [h3 i j z]

/-- The derivative bound of the lattice cut-offs (depends only on `d`). -/
noncomputable def latC (d : ℕ) : ℝ := Classical.choose (exists_latZ_bound (d := d))

theorem latC_nonneg : 0 ≤ latC d := (Classical.choose_spec (exists_latZ_bound (d := d))).1

theorem latC_spec (z : ℝ × (Fin d → ℝ)) :
    |dT latZ z| ≤ latC d ∧ (∀ i, |dX latZ i z| ≤ latC d) ∧ ∀ i j, |dXX latZ i j z| ≤ latC d :=
  (Classical.choose_spec (exists_latZ_bound (d := d))).2 z

/-- `latZ` and its derivatives vanish outside the closed box `[−1, 2]^{d+1}`. -/
theorem latZ_derivs_eq_zero {w : ℝ × (Fin d → ℝ)} (hw : w ∉ latZBox) :
    latZ w = 0 ∧ dT latZ w = 0 ∧ (∀ i, dX latZ i w = 0) ∧ ∀ i j, dXX latZ i j w = 0 := by
  have hw' : w ∉ tsupport (latZ (d := d)) := fun h => hw (tsupport_latZ_subset h)
  have hX : ∀ i, w ∉ tsupport (dX (latZ (d := d)) i) := fun i h =>
    hw' (tsupport_fderiv_apply_subset ℝ (dirX i) h)
  refine ⟨image_eq_zero_of_notMem_tsupport hw', ?_, fun i => ?_, fun i j => ?_⟩
  · simp [dT, fderiv_of_notMem_tsupport ℝ hw']
  · simp [dX, fderiv_of_notMem_tsupport ℝ hw']
  · simp [dXX, fderiv_of_notMem_tsupport ℝ (hX i)]

/-! ### The lattice cut-offs -/

/-- The real point of a lattice index. -/
def latPt (a : ℤ × (Fin d → ℤ)) : ℝ × (Fin d → ℝ) := ((a.1 : ℝ), fun i => (a.2 i : ℝ))

/-- The smooth cut-off of the lattice box `latBox r a`: `ζ_a(z) = Z(z/r − a)`. -/
noncomputable def boxCut (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  latZ (r⁻¹ • z - latPt a)

/-- The common bound `Λ(r) = C (r⁻¹ + r⁻²)` of the derivatives of the cut-offs. -/
noncomputable def latLam (d : ℕ) (r : ℝ) : ℝ := latC d * (r⁻¹ + r⁻¹ * r⁻¹)

/-- A radius of a ball containing `latEnl r a`. -/
noncomputable def latRad (r : ℝ) (a : ℤ × (Fin d → ℤ)) : ℝ := r * (‖latPt a‖ + 2)

theorem boxCut_apply (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    boxCut r a z = latZ (r⁻¹ • z - latPt a) := rfl

theorem contDiff_boxCut (r : ℝ) (a : ℤ × (Fin d → ℤ)) : ContDiff ℝ ∞ (boxCut r a) :=
  contDiff_latZ.comp ((contDiff_id.const_smul r⁻¹).sub contDiff_const)

theorem dT_boxCut (r : ℝ) (a : ℤ × (Fin d → ℤ)) :
    dT (boxCut r a) = fun z => r⁻¹ * dT latZ (r⁻¹ • z - latPt a) :=
  dT_comp_affine (contDiff_latZ.differentiable (by simp)) r⁻¹ (latPt a)

theorem dX_boxCut (r : ℝ) (a : ℤ × (Fin d → ℤ)) (i : Fin d) :
    dX (boxCut r a) i = fun z => r⁻¹ * dX latZ i (r⁻¹ • z - latPt a) :=
  dX_comp_affine (contDiff_latZ.differentiable (by simp)) r⁻¹ (latPt a) i

theorem dXX_boxCut (r : ℝ) (a : ℤ × (Fin d → ℤ)) (i j : Fin d) :
    dXX (boxCut r a) i j = fun z => r⁻¹ * (r⁻¹ * dXX latZ i j (r⁻¹ • z - latPt a)) :=
  dXX_comp_affine contDiff_latZ r⁻¹ (latPt a) i j

/-- `z ∈ latEnl r a` iff `z/r − a ∈ [−1, 2]^{d+1}`. -/
theorem mem_latEnl_iff (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    z ∈ latEnl r a ↔ r⁻¹ • z - latPt a ∈ latZBox := by
  simp only [latEnl, latZBox, latPt, mem_Icc, Prod.le_def, Pi.le_def,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, mem_ofPred_eq]
  have e : ∀ s : ℝ, s / r = r⁻¹ * s := fun s => by rw [div_eq_inv_mul]
  simp only [e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, fun i => by linarith [(h3 i).1]⟩,
      ⟨by linarith, fun i => by linarith [(h3 i).2]⟩⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    exact ⟨by linarith, by linarith, fun i => ⟨by linarith [h3 i], by linarith [h4 i]⟩⟩

/-- The cut-off and its derivatives vanish outside the enlarged box. -/
theorem boxCut_derivs_eq_zero (r : ℝ) (a : ℤ × (Fin d → ℤ))
    {z : ℝ × (Fin d → ℝ)} (hz : z ∉ latEnl r a) :
    boxCut r a z = 0 ∧ dT (boxCut r a) z = 0 ∧ (∀ i, dX (boxCut r a) i z = 0) ∧
      ∀ i j, dXX (boxCut r a) i j z = 0 := by
  have hw : r⁻¹ • z - latPt a ∉ latZBox := fun h => hz ((mem_latEnl_iff r a z).2 h)
  obtain ⟨h0, h1, h2, h3⟩ := latZ_derivs_eq_zero hw
  refine ⟨h0, ?_, fun i => ?_, fun i j => ?_⟩
  · rw [dT_boxCut]; simp [h1]
  · rw [dX_boxCut]; simp [h2 i]
  · rw [dXX_boxCut]; simp [h3 i j]

/-- `ζ_a = 1` on the lattice box. -/
theorem boxCut_eq_one {r : ℝ} {a : ℤ × (Fin d → ℤ)} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ latBox r a) : boxCut r a z = 1 := by
  have hz' : latIdx r z = a := hz
  rw [latIdx, Prod.ext_iff] at hz'
  obtain ⟨h1, h2⟩ := hz'
  have key : ∀ (s : ℝ) (k : ℤ), ⌊s / r⌋ = k → 0 ≤ r⁻¹ * s - k ∧ r⁻¹ * s - k ≤ 1 := by
    intro s k hk
    have := Int.floor_le (s / r)
    have := Int.lt_floor_add_one (s / r)
    rw [hk, div_eq_inv_mul] at *
    constructor <;> linarith
  refine latZ_eq_one ?_ fun i => ?_
  · simpa [latPt] using key z.1 a.1 h1
  · simpa [latPt] using key (z.2 i) (a.2 i) (congrFun h2 i)

theorem boxCut_mul_latInd (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    boxCut r a z * latInd r a z = latInd r a z := by
  by_cases hz : z ∈ latBox r a
  · rw [boxCut_eq_one hz, one_mul]
  · simp [latInd, indicator_of_notMem hz]

theorem abs_boxCut_le_one (r : ℝ) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    |boxCut r a z| ≤ 1 := by
  rw [boxCut_apply, abs_of_nonneg (latZ_nonneg _)]
  exact latZ_le_one _

theorem latLam_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ latLam d r := by
  unfold latLam
  have := latC_nonneg (d := d)
  positivity

theorem abs_dT_boxCut_le {r : ℝ} (hr : 0 < r) (a : ℤ × (Fin d → ℤ)) (z : ℝ × (Fin d → ℝ)) :
    |dT (boxCut r a) z| ≤ latLam d r := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  rw [dT_boxCut, abs_mul, abs_of_pos hr', latLam]
  have := (latC_spec (d := d) (r⁻¹ • z - latPt a)).1
  have := latC_nonneg (d := d)
  nlinarith [mul_le_mul_of_nonneg_left this hr'.le, mul_nonneg hr'.le hr'.le]

theorem abs_dX_boxCut_le {r : ℝ} (hr : 0 < r) (a : ℤ × (Fin d → ℤ)) (i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |dX (boxCut r a) i z| ≤ latLam d r := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  rw [dX_boxCut, abs_mul, abs_of_pos hr', latLam]
  have := (latC_spec (d := d) (r⁻¹ • z - latPt a)).2.1 i
  have := latC_nonneg (d := d)
  nlinarith [mul_le_mul_of_nonneg_left this hr'.le, mul_nonneg hr'.le hr'.le]

theorem abs_dXX_boxCut_le {r : ℝ} (hr : 0 < r) (a : ℤ × (Fin d → ℤ)) (i j : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |dXX (boxCut r a) i j z| ≤ latLam d r := by
  have hr' : 0 < r⁻¹ := inv_pos.2 hr
  rw [dXX_boxCut, abs_mul, abs_mul, abs_of_pos hr', latLam]
  have h := (latC_spec (d := d) (r⁻¹ • z - latPt a)).2.2 i j
  have := latC_nonneg (d := d)
  have h2 : r⁻¹ * (r⁻¹ * |dXX latZ i j (r⁻¹ • z - latPt a)|) ≤ r⁻¹ * (r⁻¹ * latC d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hr'.le) hr'.le
  nlinarith [mul_nonneg hr'.le this]

/-- `IsC2Bdd` for the lattice cut-offs. -/
theorem isC2Bdd_boxCut {r : ℝ} (hr : 0 < r) (a : ℤ × (Fin d → ℤ)) : IsC2Bdd (boxCut r a) :=
  ⟨(contDiff_boxCut r a).of_le (by simp), ⟨1, abs_boxCut_le_one r a⟩,
    ⟨latLam d r, abs_dT_boxCut_le hr a⟩, fun i => ⟨latLam d r, abs_dX_boxCut_le hr a i⟩,
    fun i j => ⟨latLam d r, abs_dXX_boxCut_le hr a i j⟩⟩

/-- The enlarged box lies in the ball of radius `latRad r a`. -/
theorem norm_le_latRad {r : ℝ} (hr : 0 < r) {a : ℤ × (Fin d → ℤ)} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ latEnl r a) : ‖z‖ ≤ latRad r a := by
  have hw := (mem_latEnl_iff r a z).1 hz
  have hn : ‖r⁻¹ • z - latPt a‖ ≤ 2 := by
    obtain ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩ := hw
    refine (norm_prod_le_iff).2 ⟨?_, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_⟩
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [h3 i, h4 i]
  have h1 : ‖r⁻¹ • z‖ ≤ ‖latPt a‖ + 2 := by
    have := norm_le_norm_add_norm_sub' (r⁻¹ • z) (latPt a)
    have := norm_sub_rev (r⁻¹ • z) (latPt a)
    linarith [norm_le_insert' (r⁻¹ • z) (latPt a)]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)] at h1
  rw [latRad]
  calc ‖z‖ = r * (r⁻¹ * ‖z‖) := by field_simp
    _ ≤ r * (‖latPt a‖ + 2) := mul_le_mul_of_nonneg_left h1 hr.le

/-- The cut-off and its derivatives are localised (`IsLoc`) in the ball of radius
`latRad r a`. -/
theorem isLoc_boxCut {r : ℝ} (hr : 0 < r) (a : ℤ × (Fin d → ℤ)) :
    Ch04d.IsLoc (latRad r a) (boxCut r a) ∧ Ch04d.IsLoc (latRad r a) (dT (boxCut r a)) ∧
      (∀ i, Ch04d.IsLoc (latRad r a) (dX (boxCut r a) i)) ∧
      ∀ i j, Ch04d.IsLoc (latRad r a) (dXX (boxCut r a) i j) := by
  have hC := isC2Bdd_boxCut hr a
  have hout : ∀ z : ℝ × (Fin d → ℝ), latRad r a < ‖z‖ → z ∉ latEnl r a := fun z hz h =>
    absurd (norm_le_latRad hr h) (not_le.2 hz)
  have Z := fun z hz => boxCut_derivs_eq_zero r a (hout z hz)
  refine ⟨⟨(contDiff_boxCut r a).continuous, ⟨1, abs_boxCut_le_one r a⟩,
    fun z hz => (Z z hz).1⟩,
    ⟨hC.continuous_dT, ⟨latLam d r, abs_dT_boxCut_le hr a⟩, fun z hz => (Z z hz).2.1⟩,
    fun i => ⟨(hC.differentiable_dX i).continuous, ⟨latLam d r, abs_dX_boxCut_le hr a i⟩,
      fun z hz => (Z z hz).2.2.1 i⟩,
    fun i j => ⟨hC.continuous_dXX i j, ⟨latLam d r, abs_dXX_boxCut_le hr a i j⟩,
      fun z hz => (Z z hz).2.2.2 i j⟩⟩

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## The error of one cut-off piece of the regulariser

Let `w` solve the frozen equation `w_t + A^{ij}D_{ij}w − λw = H` (constant matrix `A`) and let
`ζ` be a cut-off with `|ζ| ≤ 1`, `|ζ_t|, |D_iζ|, |D_{ij}ζ| ≤ Λ` and `ζH = H`. For the operator
`Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu` (`obliqueOpL`) and `U = ζw` (Leibniz derivatives),
`LU − H = ζ(a − A)^{ij}D_{ij}w + ζ(b^iD_iw + cw) + ζ_t w + a^{ij}(D_iw D_jζ + D_jw D_iζ + w D_{ij}ζ)
+ b^iD_iζ w` (`obliqueOpL_cut_sub_eq`). If `|ζ(a^{ij} − A^{ij})| ≤ ε`, `|a^{ij}| ≤ K_a` and
`|b^i|, |c| ≤ K`, then (`eLpNorm_obliqueOpL_cut_sub_le`)
`‖LU − H‖_p ≤ (d²ε + C₁λ^{-1/2} + C₀λ^{-1}) (‖w_t‖ + ‖D²w‖ + √λ‖Dw‖ + λ‖w‖)` with
`C₁ = dK + 2d²K_aΛ` and `C₀ = K + Λ + d²K_aΛ + dKΛ`. The error vanishes wherever `ζ` and its
derivatives vanish (`obliqueOpL_cut_sub_eq_zero`). This is the piece error of the regulariser:
`ε` is the oscillation of `a` on the support of `ζ` and the other terms are small for `λ` large.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.4 (partitions of unity and the regularizer; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The Leibniz derivatives of `U = ζ w` applied to the operator `L`. -/
theorem obliqueOpL_cut_apply (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (w wt : ℝ × (Fin d → ℝ) → ℂ) (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (ζ ζt : ℝ × (Fin d → ℝ) → ℝ)
    (ζx : Fin d → ℝ × (Fin d → ℝ) → ℝ) (ζxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    obliqueOpL a b c lam (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * ζt z)
        (fun i z => wx i z * ζ z + w z * ζx i z)
        (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
        z =
      (wt z * ζ z + w z * ζt z) +
        ∑ i, ∑ j, (a z i j : ℂ) *
          (wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z)) +
        ∑ i, (b i z : ℂ) * (wx i z * ζ z + w z * ζx i z) + (c z : ℂ) * (w z * ζ z) -
        (lam : ℂ) * (w z * ζ z) := rfl

/-- **The error identity of a cut-off piece.** -/
theorem obliqueOpL_cut_sub_eq (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (w wt H : ℝ × (Fin d → ℝ) → ℂ)
    (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (ζ ζt : ℝ × (Fin d → ℝ) → ℝ) (ζx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ζxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ))
    (heq : wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z)
    (hH : (ζ z : ℂ) * H z = H z) :
    obliqueOpL a b c lam (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * ζt z)
        (fun i z => wx i z * ζ z + w z * ζx i z)
        (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
        z - H z =
      ∑ i, ∑ j, ((ζ z * (a z i j - A i j) : ℝ) : ℂ) * wxx i j z +
        (∑ i, ((ζ z * b i z : ℝ) : ℂ) * wx i z + ((ζ z * c z : ℝ) : ℂ) * w z) +
        (ζt z : ℂ) * w z +
        ∑ i, ∑ j, (a z i j : ℂ) * (wx i z * ζx j z + wx j z * ζx i z + w z * ζxx i j z) +
        ∑ i, ((b i z * ζx i z : ℝ) : ℂ) * w z := by
  have k1 : ∑ i, ∑ j, (a z i j : ℂ) *
        (wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z)) =
      (ζ z : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * wxx i j z +
        ∑ i, ∑ j, ((ζ z * (a z i j - A i j) : ℝ) : ℂ) * wxx i j z +
        ∑ i, ∑ j, (a z i j : ℂ) * (wx i z * ζx j z + wx j z * ζx i z + w z * ζxx i j z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  have k2 : ∑ i, (b i z : ℂ) * (wx i z * ζ z + w z * ζx i z) =
      ∑ i, ((ζ z * b i z : ℝ) : ℂ) * wx i z + ∑ i, ((b i z * ζx i z : ℝ) : ℂ) * w z := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [obliqueOpL_cut_apply, k1, k2, ← hH, ← heq]
  push_cast; ring

/-- The error of a cut-off piece vanishes where `ζ` and its derivatives vanish. -/
theorem obliqueOpL_cut_sub_eq_zero (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (w wt H : ℝ × (Fin d → ℝ) → ℂ)
    (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (ζ ζt : ℝ × (Fin d → ℝ) → ℝ) (ζx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ζxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ))
    (hH : (ζ z : ℂ) * H z = H z) (h0 : ζ z = 0) (h1 : ζt z = 0) (h2 : ∀ i, ζx i z = 0)
    (h3 : ∀ i j, ζxx i j z = 0) :
    obliqueOpL a b c lam (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * ζt z)
        (fun i z => wx i z * ζ z + w z * ζx i z)
        (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
        z - H z = 0 := by
  rw [← hH, obliqueOpL_cut_apply]
  simp [h0, h1, h2, h3]

/-- Pointwise bound of the error of a cut-off piece. -/
theorem norm_obliqueOpL_cut_sub_le (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (w wt H : ℝ × (Fin d → ℝ) → ℂ)
    (wx : Fin d → ℝ × (Fin d → ℝ) → ℂ) (wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (ζ ζt : ℝ × (Fin d → ℝ) → ℝ) (ζx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ζxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) {ε Ka K Λ : ℝ}
    (hKa : 0 ≤ Ka) (hK : 0 ≤ K)
    (heq : wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z)
    (hH : (ζ z : ℂ) * H z = H z) (hosc : ∀ i j, |ζ z * (a z i j - A i j)| ≤ ε)
    (ha : ∀ i j, |a z i j| ≤ Ka) (hb : ∀ i, |b i z| ≤ K) (hc : |c z| ≤ K)
    (hζ : |ζ z| ≤ 1) (hζt : |ζt z| ≤ Λ) (hζx : ∀ i, |ζx i z| ≤ Λ)
    (hζxx : ∀ i j, |ζxx i j z| ≤ Λ) :
    ‖obliqueOpL a b c lam (fun z => w z * ζ z) (fun z => wt z * ζ z + w z * ζt z)
        (fun i z => wx i z * ζ z + w z * ζx i z)
        (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
        z - H z‖ ≤
      (d : ℝ) ^ 2 * ε * hessNorm wxx z +
        ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * gradNorm wx z +
        (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * ‖w z‖ := by
  rw [obliqueOpL_cut_sub_eq a b c lam A w wt H wx wxx ζ ζt ζx ζxx z heq hH]
  have hζb : ∀ i, |ζ z * b i z| ≤ K := fun i => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hζ).trans (hb i)
  have hζc : |ζ z * c z| ≤ K := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hζ).trans hc
  have hn : ∀ (m : ℝ) (v : ℂ), ‖(m : ℂ) * v‖ = |m| * ‖v‖ := fun m v => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have e1 := norm_sum_sum_mul_le (fun i j => ζ z * (a z i j - A i j)) hosc wxx z
  have e2 := norm_sum_mul_le (fun i => ζ z * b i z) hζb wx z
  have e3 : ‖((ζ z * c z : ℝ) : ℂ) * w z‖ ≤ K * ‖w z‖ := by
    rw [hn]; exact mul_le_mul_of_nonneg_right hζc (norm_nonneg _)
  have e4 : ‖(ζt z : ℂ) * w z‖ ≤ Λ * ‖w z‖ := by
    rw [hn]; exact mul_le_mul_of_nonneg_right hζt (norm_nonneg _)
  have hgx : ∀ i, ‖wx i z‖ ≤ gradNorm wx z := fun i => norm_le_gradNorm wx z i
  have e5 : ‖∑ i, ∑ j, (a z i j : ℂ) * (wx i z * ζx j z + wx j z * ζx i z + w z * ζxx i j z)‖ ≤
      (d : ℝ) ^ 2 * (Ka * (2 * Λ * gradNorm wx z + Λ * ‖w z‖)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖∑ j, (a z i j : ℂ) * (wx i z * ζx j z + wx j z * ζx i z + w z * ζxx i j z)‖
        ≤ ∑ _i : Fin d, ∑ _j : Fin d, Ka * (2 * Λ * gradNorm wx z + Λ * ‖w z‖) := by
          refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)
          rw [hn]
          refine mul_le_mul (ha i j) ?_ (norm_nonneg _) hKa
          have t1 : ‖wx i z * (ζx j z : ℂ)‖ ≤ gradNorm wx z * Λ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hgx i) (hζx j) (abs_nonneg _) (gradNorm_nonneg wx z)
          have t2 : ‖wx j z * (ζx i z : ℂ)‖ ≤ gradNorm wx z * Λ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul (hgx j) (hζx i) (abs_nonneg _) (gradNorm_nonneg wx z)
          have t3 : ‖w z * (ζxx i j z : ℂ)‖ ≤ ‖w z‖ * Λ := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hζxx i j) (norm_nonneg _)
          calc _ ≤ ‖wx i z * (ζx j z : ℂ) + wx j z * (ζx i z : ℂ)‖ +
                ‖w z * (ζxx i j z : ℂ)‖ := norm_add_le _ _
            _ ≤ ‖wx i z * (ζx j z : ℂ)‖ + ‖wx j z * (ζx i z : ℂ)‖ + ‖w z * (ζxx i j z : ℂ)‖ :=
                by gcongr; exact norm_add_le _ _
            _ ≤ gradNorm wx z * Λ + gradNorm wx z * Λ + ‖w z‖ * Λ := by gcongr
            _ = _ := by ring
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have e6 : ‖∑ i, ((b i z * ζx i z : ℝ) : ℂ) * w z‖ ≤ (d : ℝ) * (K * Λ) * ‖w z‖ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖((b i z * ζx i z : ℝ) : ℂ) * w z‖ ≤ ∑ _i : Fin d, K * Λ * ‖w z‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hn, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hb i) (hζx i) (abs_nonneg _) hK)
            (norm_nonneg _)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc _ ≤ ‖∑ i, ∑ j, ((ζ z * (a z i j - A i j) : ℝ) : ℂ) * wxx i j z‖ +
        (‖∑ i, ((ζ z * b i z : ℝ) : ℂ) * wx i z‖ + ‖((ζ z * c z : ℝ) : ℂ) * w z‖) +
        ‖(ζt z : ℂ) * w z‖ +
        ‖∑ i, ∑ j, (a z i j : ℂ) * (wx i z * ζx j z + wx j z * ζx i z + w z * ζxx i j z)‖ +
        ‖∑ i, ((b i z * ζx i z : ℝ) : ℂ) * w z‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ (d : ℝ) ^ 2 * ε * hessNorm wxx z + ((d : ℝ) * K * gradNorm wx z + K * ‖w z‖) +
        Λ * ‖w z‖ + (d : ℝ) ^ 2 * (Ka * (2 * Λ * gradNorm wx z + Λ * ‖w z‖)) +
        (d : ℝ) * (K * Λ) * ‖w z‖ := by gcongr
    _ = _ := by ring

/-- **The `L_p` error of a cut-off piece.** See the section docstring. -/
theorem eLpNorm_obliqueOpL_cut_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (A : Matrix (Fin d) (Fin d) ℝ) {w wt H : ℝ × (Fin d → ℝ) → ℂ}
    {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hwm : AEStronglyMeasurable w (volume.restrict Ω))
    {ζ ζt : ℝ × (Fin d → ℝ) → ℝ} {ζx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {ζxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ} {ε Ka K Λ : ℝ} (hε : 0 ≤ ε) (hKa : 0 ≤ Ka)
    (hK : 0 ≤ K) (hΛ : 0 ≤ Λ)
    (hEm : AEStronglyMeasurable (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * ζt z) (fun i z => wx i z * ζ z + w z * ζx i z)
      (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
      z - H z) (volume.restrict Ω))
    (heq : ∀ᵐ z ∂(volume.restrict Ω),
      wt z + ∑ i, ∑ j, (A i j : ℂ) * wxx i j z - (lam : ℂ) * w z = H z)
    (hH : ∀ z, (ζ z : ℂ) * H z = H z)
    (hosc : ∀ᵐ z ∂(volume.restrict Ω), ∀ i j, |ζ z * (a z i j - A i j)| ≤ ε)
    (ha : ∀ᵐ z ∂(volume.restrict Ω), ∀ i j, |a z i j| ≤ Ka)
    (hb : ∀ᵐ z ∂(volume.restrict Ω), ∀ i, |b i z| ≤ K)
    (hc : ∀ᵐ z ∂(volume.restrict Ω), |c z| ≤ K)
    (hζ : ∀ z, |ζ z| ≤ 1) (hζt : ∀ z, |ζt z| ≤ Λ) (hζx : ∀ i z, |ζx i z| ≤ Λ)
    (hζxx : ∀ i j z, |ζxx i j z| ≤ Λ) :
    eLpNorm (fun z => obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * ζt z) (fun i z => wx i z * ζ z + w z * ζx i z)
      (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
      z - H z) p (volume.restrict Ω) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2 * ε +
          ((d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ) * (Real.sqrt lam)⁻¹ +
          (K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ) * lam⁻¹) *
        wNormH p Ω lam w wt wx wxx := by
  set μ := volume.restrict Ω
  set C₁ := (d : ℝ) * K + 2 * (d : ℝ) ^ 2 * Ka * Λ
  set C₀ := K + Λ + (d : ℝ) ^ 2 * Ka * Λ + (d : ℝ) * K * Λ
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hε' : 0 ≤ (d : ℝ) ^ 2 * ε := by positivity
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hpt : ∀ᵐ z ∂μ, ‖obliqueOpL a b c lam (fun z => w z * ζ z)
      (fun z => wt z * ζ z + w z * ζt z) (fun i z => wx i z * ζ z + w z * ζx i z)
      (fun i j z => wxx i j z * ζ z + wx i z * ζx j z + (wx j z * ζx i z + w z * ζxx i j z))
      z - H z‖ ≤ (d : ℝ) ^ 2 * ε * hessNorm wxx z + C₁ * gradNorm wx z + C₀ * ‖w z‖ := by
    filter_upwards [heq, hosc, ha, hb, hc] with z h1 h2 h3 h4 h5
    exact norm_obliqueOpL_cut_sub_le a b c lam A w wt H wx wxx ζ ζt ζx ζxx z hKa hK h1 (hH z)
      h2 h3 h4 h5 (hζ z) (hζt z) (fun i => hζx i z) fun i j => hζxx i j z
  refine (eLpNorm_mono_ae_real hEm hpt).trans ?_
  have hsplit : eLpNorm (fun z => (d : ℝ) ^ 2 * ε * hessNorm wxx z + C₁ * gradNorm wx z +
      C₀ * ‖w z‖) p μ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * ε) * eLpNorm (hessNorm wxx) p μ +
      ENNReal.ofReal C₁ * eLpNorm (gradNorm wx) p μ + ENNReal.ofReal C₀ * eLpNorm w p μ := by
    refine (eLpNorm_add_le hp1).trans ?_
    refine add_le_add ((eLpNorm_add_le hp1).trans (le_of_eq ?_)) (le_of_eq ?_)
    · rw [eLpNorm_ofReal_mul _ hε', eLpNorm_ofReal_mul _ hC₁]
    · rw [eLpNorm_ofReal_mul _ hC₀, eLpNorm_norm _ hwm]
  refine hsplit.trans ?_
  set X := wNormH p Ω lam w wt wx wxx
  have hX1 : eLpNorm (hessNorm wxx) p μ ≤ X := by
    simp only [X, wNormH, μ]
    exact le_add_right (le_add_right le_add_self)
  have hX2 : ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm wx) p μ ≤ X := by
    simp only [X, wNormH, μ]
    exact le_add_right le_add_self
  have hX3 : ENNReal.ofReal lam * eLpNorm w p μ ≤ X := by
    simp only [X, wNormH, μ]
    exact le_add_self
  have e2 : ENNReal.ofReal C₁ * eLpNorm (gradNorm wx) p μ =
      ENNReal.ofReal (C₁ * (Real.sqrt lam)⁻¹) *
        (ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm wx) p μ) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      inv_mul_cancel₀ hs.ne', mul_one]
  have e3 : ENNReal.ofReal C₀ * eLpNorm w p μ =
      ENNReal.ofReal (C₀ * lam⁻¹) * (ENNReal.ofReal lam * eLpNorm w p μ) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_assoc,
      inv_mul_cancel₀ hlam.ne', mul_one]
  rw [e2, e3, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add hε' (by positivity)]
  calc _ ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * ε) * X + ENNReal.ofReal (C₁ * (Real.sqrt lam)⁻¹) * X +
        ENNReal.ofReal (C₀ * lam⁻¹) * X := by gcongr
    _ = _ := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
