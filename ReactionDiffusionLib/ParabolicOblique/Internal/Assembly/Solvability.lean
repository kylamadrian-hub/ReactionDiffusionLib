/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import ReactionDiffusionLib.Krylov.Internal.Ch04b.SpaceP
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.IsLiftClassG
public import ReactionDiffusionLib.ParabolicOblique.ParabolicCyl

/-!
# Existence by iteration, boundedness of the operator, and uniqueness

Existence of solutions by iteration of an approximate solver, boundedness of `L` and
closedness of the boundary condition under `W^{1,2}_p` convergence, and uniqueness from the
a-priori estimate.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Existence by iteration of an approximate solver (first part)
* Existence by iteration of an approximate solver (limit step)
* Boundedness of the operator `L` from `W^{1,2}_p(Q)` to `L_p(Q)`
* Closedness of the boundary condition `Bu ∈ W̊^{0,1}_p(Q)` under `W^{1,2}_p` convergence
* Uniqueness from the a-priori estimate

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## Existence by iteration of an approximate solver (first part)

Let `Q` be a set, `Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu` (`obliqueOpL`) and
`Bu = β^iD_iu + γu` (`obliqueOpB`). Suppose
* (estimate) every `u ∈ W^{1,2}_p(Q)` with `Bu ∈ W̊^{0,1}_p(Q)` satisfies
  `‖u_t‖ + ‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ N ‖Lu‖`;
* (approximate solver) for every `h ∈ L_p(Q)` there is `u ∈ W^{1,2}_p(Q)` with
  `Bu ∈ W̊^{0,1}_p(Q)` and `‖Lu − h‖ ≤ ½‖h‖`.
Starting from `f ∈ L_p(Q)`, put `f_0 = f`, let `u_n` be the approximate solution for `f_n` and
`f_{n+1} = f_n − Lu_n`. Then `Lu_n = f_n − f_{n+1}`, `‖f_n‖ ≤ 2^{-n}‖f‖` and
`‖u_n‖_{W,λ} ≤ N (½ + 1) 2^{-n} ‖f‖` (`exists_iterates`), so that `Σ_n u_n` converges and solves
`Lu = f`. The completeness step for one component is `exists_limit_of_bound_p`: a sequence in
`L_p` with `‖G_n − G_m‖ ≤ b_n + b_m`, `b_n → 0`, has a limit in `L_p`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (existence from the a-priori estimate and an approximate solver; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The operator `Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu`, in the order of the target theorem.
-/
noncomputable def obliqueOpL (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z + ∑ i, (b i z : ℂ) * ux i z +
    (c z : ℂ) * u z - (lam : ℂ) * u z

/-- The boundary operator `Bu = β^iD_iu + γu`. -/
noncomputable def obliqueOpB (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z

/-- **Completeness of `L_p` for one component.** If `‖G_n − G_m‖_p ≤ b_n + b_m` with
`b_n → 0`, then `G_n → g` in `L_p` for some `g ∈ L_p`. -/
theorem exists_limit_of_bound_p {p : ℝ≥0∞} (hp1 : 1 ≤ p) {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {G : ℕ → α → ℂ} (hG : ∀ n, MemLp (G n) p ν) {b : ℕ → ℝ≥0∞}
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n m, eLpNorm (G n - G m) p ν ≤ b n + b m) :
    ∃ g, MemLp g p ν ∧ Tendsto (fun n => eLpNorm (G n - g) p ν) atTop (𝓝 0) := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  set U : ℕ → Lp ℂ p ν := fun n => (hG n).toLp (G n)
  have hUG : ∀ n m, eLpNorm (⇑(U n) - ⇑(U m)) p ν = eLpNorm (G n - G m) p ν := fun n m =>
    eLpNorm_congr_ae ((hG n).coeFn_toLp.sub (hG m).coeFn_toLp)
  have hpair : Tendsto (fun q : ℕ × ℕ => eLpNorm (G q.1 - G q.2) p ν) atTop (𝓝 0) := by
    have hb2 : Tendsto (fun q : ℕ × ℕ => b q.1 + b q.2) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa using (hb.comp tendsto_fst).add (hb.comp tendsto_snd)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb2 (fun _ => zero_le)
      fun q => h q.1 q.2
  have hcau : CauchySeq U := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hpair
    refine this.congr fun q => ?_
    simp only [Function.comp_apply, Lp.dist_def, hUG]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨L, Lp.memLp L, ?_⟩
  have := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' U L).1 hL
  refine this.congr fun n => eLpNorm_congr_ae ?_
  exact (hG n).coeFn_toLp.sub (EventuallyEq.refl _ _)

/-- **The iterates.** See the section docstring. -/
theorem exists_iterates {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (lam : ℝ) {N : ℝ≥0}
    (hest : ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx → IsW01pZero p Q (obliqueOpB β γ u ux) →
      wNormH p Q lam u ut ux uxx ≤ (N : ℝ≥0∞) * eLpNorm (obliqueOpL a b c lam u ut ux uxx) p
        (volume.restrict Q))
    (hreg : ∀ h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ∧
      eLpNorm (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ≤
        2⁻¹ * eLpNorm h p (volume.restrict Q))
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) :
    ∃ (F U Ut : ℕ → ℝ × (Fin d → ℝ) → ℂ) (Ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (Uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      F 0 = f ∧ (∀ n, MemLp (F n) p (volume.restrict Q)) ∧
      (∀ n, IsW12pSobolev p Q (U n) (Ut n) (Ux n) (Uxx n)) ∧
      (∀ n, IsW01pZero p Q (obliqueOpB β γ (U n) (Ux n))) ∧
      (∀ n, obliqueOpL a b c lam (U n) (Ut n) (Ux n) (Uxx n) = F n - F (n + 1)) ∧
      (∀ n, eLpNorm (F n) p (volume.restrict Q) ≤ 2⁻¹ ^ n * eLpNorm f p (volume.restrict Q)) ∧
      ∀ n, wNormH p Q lam (U n) (Ut n) (Ux n) (Uxx n) ≤
        (N : ℝ≥0∞) * ((2⁻¹ + 1) * (2⁻¹ ^ n * eLpNorm f p (volume.restrict Q))) := by
  set μ := volume.restrict Q
  have hreg' : ∀ h : ℝ × (Fin d → ℝ) → ℂ, ∃ x : (ℝ × (Fin d → ℝ) → ℂ) ×
      (ℝ × (Fin d → ℝ) → ℂ) × (Fin d → ℝ × (Fin d → ℝ) → ℂ) ×
      (Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ), MemLp h p μ →
      IsW12pSobolev p Q x.1 x.2.1 x.2.2.1 x.2.2.2 ∧ IsW01pZero p Q (obliqueOpB β γ x.1 x.2.2.1) ∧
      MemLp (obliqueOpL a b c lam x.1 x.2.1 x.2.2.1 x.2.2.2 - h) p μ ∧
      eLpNorm (obliqueOpL a b c lam x.1 x.2.1 x.2.2.1 x.2.2.2 - h) p μ ≤ 2⁻¹ * eLpNorm h p μ := by
    intro h
    by_cases hm : MemLp h p μ
    · obtain ⟨u, ut, ux, uxx, H⟩ := hreg h hm
      exact ⟨(u, ut, ux, uxx), fun _ => H⟩
    · exact ⟨(0, 0, 0, 0), fun h' => absurd h' hm⟩
  choose R hR using hreg'
  set step : (ℝ × (Fin d → ℝ) → ℂ) → (ℝ × (Fin d → ℝ) → ℂ) := fun g =>
    g - obliqueOpL a b c lam (R g).1 (R g).2.1 (R g).2.2.1 (R g).2.2.2 with hstep
  set F : ℕ → ℝ × (Fin d → ℝ) → ℂ := fun n => step^[n] f with hF
  have hFs : ∀ n, F (n + 1) = step (F n) := fun n => Function.iterate_succ_apply' step n f
  have hFm : ∀ n, MemLp (F n) p μ ∧ eLpNorm (F n) p μ ≤ 2⁻¹ ^ n * eLpNorm f p μ := by
    intro n
    induction n with
    | zero => exact ⟨hf, by simp [F]⟩
    | succ n ih =>
      obtain ⟨-, -, hm, hn⟩ := hR (F n) ih.1
      have e : F (n + 1) =
          -(obliqueOpL a b c lam (R (F n)).1 (R (F n)).2.1 (R (F n)).2.2.1 (R (F n)).2.2.2 -
            F n) := by
        rw [hFs, neg_sub]
      refine ⟨e ▸ hm.neg, ?_⟩
      rw [e, eLpNorm_neg]
      calc _ ≤ 2⁻¹ * eLpNorm (F n) p μ := hn
        _ ≤ 2⁻¹ * (2⁻¹ ^ n * eLpNorm f p μ) := by gcongr; exact ih.2
        _ = 2⁻¹ ^ (n + 1) * eLpNorm f p μ := by rw [pow_succ]; ring
  refine ⟨F, fun n => (R (F n)).1, fun n => (R (F n)).2.1, fun n => (R (F n)).2.2.1,
    fun n => (R (F n)).2.2.2, rfl, fun n => (hFm n).1, fun n => (hR (F n) (hFm n).1).1,
    fun n => (hR (F n) (hFm n).1).2.1, fun n => ?_, fun n => (hFm n).2, fun n => ?_⟩
  · rw [hFs, hstep, sub_sub_cancel]
  · obtain ⟨hW, hB, hm, hn⟩ := hR (F n) (hFm n).1
    refine (hest _ _ _ _ hW hB).trans ?_
    gcongr
    set Lu := obliqueOpL a b c lam (R (F n)).1 (R (F n)).2.1 (R (F n)).2.2.1 (R (F n)).2.2.2
    calc eLpNorm Lu p μ = eLpNorm ((Lu - F n) + F n) p μ := by rw [sub_add_cancel]
      _ ≤ eLpNorm (Lu - F n) p μ + eLpNorm (F n) p μ :=
          eLpNorm_add_le hp1
      _ ≤ 2⁻¹ * eLpNorm (F n) p μ + eLpNorm (F n) p μ := by gcongr
      _ = (2⁻¹ + 1) * eLpNorm (F n) p μ := by ring
      _ ≤ (2⁻¹ + 1) * (2⁻¹ ^ n * eLpNorm f p μ) := by gcongr; exact (hFm n).2

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Existence by iteration of an approximate solver (limit step)

Continuation of the previous section. With the iterates `u_n` of `exists_iterates`
(`Lu_n = f_n − f_{n+1}`, `‖f_n‖ ≤ 2^{-n}‖f‖`, `‖u_n‖_{W,λ} ≤ N(½ + 1)2^{-n}‖f‖`), the partial
sums `S_n = Σ_{i<n} u_i` are in `W^{1,2}_p(Q)` with `B S_n ∈ W̊^{0,1}_p(Q)` and
`L S_n = f − f_n` (telescoping). For `λ ≥ 1` each component of `S_n` is Cauchy in `L_p(Q)`
with geometric rate (`exists_lim_partial_sums`), so `S_n → u` in the norm of `W^{1,2}_p(Q)`
and `u ∈ W^{1,2}_p(Q)` (closedness, `IsW12pSobolev.of_tendsto_p`). Two properties of the
operators enter as explicit hypotheses:
* continuity of `L`: `‖Lw‖ ≤ C_L ‖w‖_{W^{1,2}_p}` for
  `w ∈ W^{1,2}_p(Q)` (from bounded measurable coefficients);
* closedness of the boundary condition: if `w_n → w` in `W^{1,2}_p(Q)` and
  `B w_n ∈ W̊^{0,1}_p(Q)`, then `B w ∈ W̊^{0,1}_p(Q)`.
Then `Lu = f` a.e. in `Q` and `Bu ∈ W̊^{0,1}_p(Q)` (`exists_solution_of_regulariser`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (existence from the a-priori estimate and an approximate solver; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Linearity of the operators -/

theorem obliqueOpL_add (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (u ut w wt : ℝ × (Fin d → ℝ) → ℂ) (ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    obliqueOpL a b c lam (u + w) (ut + wt) (ux + wx) (uxx + wxx) =
      obliqueOpL a b c lam u ut ux uxx + obliqueOpL a b c lam w wt wx wxx := by
  funext z
  simp only [obliqueOpL, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem obliqueOpL_sub (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (u ut w wt : ℝ × (Fin d → ℝ) → ℂ) (ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx wxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    obliqueOpL a b c lam (u - w) (ut - wt) (ux - wx) (uxx - wxx) =
      obliqueOpL a b c lam u ut ux uxx - obliqueOpL a b c lam w wt wx wxx := by
  funext z
  simp only [obliqueOpL, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

theorem obliqueOpL_zero (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) :
    obliqueOpL a b c lam 0 0 0 0 = 0 := by
  funext z
  simp [obliqueOpL]

theorem obliqueOpL_sum_range (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin d → ℝ × (Fin d → ℝ) → ℝ) (c : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (U Ut : ℕ → ℝ × (Fin d → ℝ) → ℂ) (Ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (Uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (n : ℕ) :
    obliqueOpL a b c lam (∑ i ∈ Finset.range n, U i) (∑ i ∈ Finset.range n, Ut i)
        (∑ i ∈ Finset.range n, Ux i) (∑ i ∈ Finset.range n, Uxx i) =
      ∑ i ∈ Finset.range n, obliqueOpL a b c lam (U i) (Ut i) (Ux i) (Uxx i) := by
  induction n with
  | zero => simpa using obliqueOpL_zero a b c lam
  | succ n ih => simp only [Finset.sum_range_succ, obliqueOpL_add, ih]

theorem obliqueOpB_add (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (u w : ℝ × (Fin d → ℝ) → ℂ) (ux wx : Fin d → ℝ × (Fin d → ℝ) → ℂ) :
    obliqueOpB β γ (u + w) (ux + wx) = obliqueOpB β γ u ux + obliqueOpB β γ w wx := by
  funext z
  simp only [obliqueOpB, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem isW01pZero_obliqueOpB_sum_range {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (U : ℕ → ℝ × (Fin d → ℝ) → ℂ) (Ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hB : ∀ i, IsW01pZero p Q (obliqueOpB β γ (U i) (Ux i))) (n : ℕ) :
    IsW01pZero p Q (obliqueOpB β γ (∑ i ∈ Finset.range n, U i) (∑ i ∈ Finset.range n, Ux i)) := by
  induction n with
  | zero =>
    have e : obliqueOpB β γ (∑ i ∈ Finset.range 0, U i) (∑ i ∈ Finset.range 0, Ux i) = 0 := by
      funext z; simp [obliqueOpB]
    rw [e]; exact isW01pZero_zero p Q
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, obliqueOpB_add]
    exact ih.add' (hB n)

theorem isW12pSobolev_sum_range {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))}
    {U Ut : ℕ → ℝ × (Fin d → ℝ) → ℂ} {Ux : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {Uxx : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hU : ∀ i, IsW12pSobolev p Q (U i) (Ut i) (Ux i) (Uxx i)) (n : ℕ) :
    IsW12pSobolev p Q (∑ i ∈ Finset.range n, U i) (∑ i ∈ Finset.range n, Ut i)
      (∑ i ∈ Finset.range n, Ux i) (∑ i ∈ Finset.range n, Uxx i) := by
  induction n with
  | zero => simpa using IsW12pSobolev.zero p Q
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (hU n)

/-! ### Geometric Cauchy sequences in `L_p` -/

theorem sum_Ico_two_inv_pow_le (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 * 2⁻¹ ^ m := by
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ k ∈ Finset.range (n - m), (2⁻¹ : ℝ≥0∞) ^ (m + k)
      ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (m + k) := sum_le_tsum _
    _ = 2⁻¹ ^ m * ∑' k, (2⁻¹ : ℝ≥0∞) ^ k := by
        simp_rw [pow_add]; rw [ENNReal.tsum_mul_left]
    _ = 2 * 2⁻¹ ^ m := by
        rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]

/-- **Partial sums with geometric bounds converge in `L_p`.** -/
theorem exists_lim_partial_sums {p : ℝ≥0∞} (hp1 : 1 ≤ p) {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {V : ℕ → α → ℂ} (hV : ∀ i, MemLp (V i) p ν) {K : ℝ≥0∞} (hK : K ≠ ∞)
    (hb : ∀ i, eLpNorm (V i) p ν ≤ K * 2⁻¹ ^ i) :
    ∃ g, MemLp g p ν ∧
      Tendsto (fun n => eLpNorm (∑ i ∈ Finset.range n, V i - g) p ν) atTop (𝓝 0) := by
  have key : ∀ m n, m ≤ n →
      eLpNorm (∑ i ∈ Finset.range n, V i - ∑ i ∈ Finset.range m, V i) p ν ≤
        2 * K * 2⁻¹ ^ m := by
    intro m n hmn
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    calc _ ≤ ∑ i ∈ Finset.Ico m n, eLpNorm (V i) p ν := eLpNorm_sum_le hp1
      _ ≤ ∑ i ∈ Finset.Ico m n, K * 2⁻¹ ^ i := Finset.sum_le_sum fun i _ => hb i
      _ = K * ∑ i ∈ Finset.Ico m n, (2⁻¹ : ℝ≥0∞) ^ i := by rw [Finset.mul_sum]
      _ ≤ K * (2 * 2⁻¹ ^ m) := by gcongr; exact sum_Ico_two_inv_pow_le m n
      _ = 2 * K * 2⁻¹ ^ m := by ring
  refine exists_limit_of_bound_p hp1 (fun n => memLp_finsetSum' _ fun i _ => hV i)
    (b := fun n => 2 * K * 2⁻¹ ^ n) ?_ fun n m => ?_
  · have h := ENNReal.Tendsto.const_mul (a := 2 * K)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
      (Or.inr (ENNReal.mul_ne_top (by norm_num) hK))
    simpa using h
  · rcases le_total m n with h | h
    · exact (key m n h).trans le_add_self
    · rw [eLpNorm_sub_comm]; exact (key n m h).trans le_self_add

/-! ### Components of the `W^{1,2}_p` norm -/

section Components

variable {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} {u ut : ℝ × (Fin d → ℝ) → ℂ}
  {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}

theorem eLpNorm_le_w12pNorm : eLpNorm u p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx :=
  (le_self_add.trans le_self_add).trans le_self_add

theorem eLpNorm_t_le_w12pNorm : eLpNorm ut p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx :=
  (le_add_self.trans le_self_add).trans le_self_add

theorem eLpNorm_x_le_w12pNorm (k : Fin d) :
    eLpNorm (ux k) p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx := by
  unfold w12pNorm
  exact ((Finset.single_le_sum (f := fun i => eLpNorm (ux i) p (volume.restrict Ω))
    (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self).trans le_self_add

theorem eLpNorm_xx_le_w12pNorm (k l : Fin d) :
    eLpNorm (uxx k l) p (volume.restrict Ω) ≤ w12pNorm p Ω u ut ux uxx := by
  unfold w12pNorm
  exact ((Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, eLpNorm (uxx i j) p (volume.restrict Ω))
      (fun _ _ => zero_le) (Finset.mem_univ k))).trans le_add_self

end Components

/-! ### Existence -/

/-- **Existence from the estimate and an approximate solver.** See the section docstring. -/
theorem exists_solution_of_regulariser {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 1 ≤ lam) {N : ℝ≥0}
    (hest : ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx → IsW01pZero p Q (obliqueOpB β γ u ux) →
      wNormH p Q lam u ut ux uxx ≤ (N : ℝ≥0∞) * eLpNorm (obliqueOpL a b c lam u ut ux uxx) p
        (volume.restrict Q))
    (hreg : ∀ h, MemLp h p (volume.restrict Q) → ∃ u ut ux uxx,
      IsW12pSobolev p Q u ut ux uxx ∧ IsW01pZero p Q (obliqueOpB β γ u ux) ∧
      MemLp (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ∧
      eLpNorm (obliqueOpL a b c lam u ut ux uxx - h) p (volume.restrict Q) ≤
        2⁻¹ * eLpNorm h p (volume.restrict Q))
    {CL : ℝ≥0∞} (hCL : CL ≠ ∞)
    (hLcont : ∀ w wt wx wxx, IsW12pSobolev p Q w wt wx wxx →
      eLpNorm (obliqueOpL a b c lam w wt wx wxx) p (volume.restrict Q) ≤
        CL * w12pNorm p Q w wt wx wxx)
    (hBclosed : ∀ (un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ) (uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
      (uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
      (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ),
      (∀ n, IsW12pSobolev p Q (un n) (utn n) (uxn n) (uxxn n)) →
      IsW12pSobolev p Q u ut ux uxx →
      Tendsto (fun n => w12pNorm p Q (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
        atTop (𝓝 0) →
      (∀ n, IsW01pZero p Q (obliqueOpB β γ (un n) (uxn n))) → IsW01pZero p Q (obliqueOpB β γ u ux))
    {f : ℝ × (Fin d → ℝ) → ℂ} (hf : MemLp f p (volume.restrict Q)) :
    ∃ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict Q), obliqueOpL a b c lam u ut ux uxx z = f z) ∧
      IsW01pZero p Q (obliqueOpB β γ u ux) := by
  set μ := volume.restrict Q
  obtain ⟨F, U, Ut, Ux, Uxx, hF0, hFm, hW, hB, hLU, hFb, hUb⟩ :=
    exists_iterates hp1 a b c β γ lam hest hreg hf
  have hfin : eLpNorm f p μ ≠ ∞ := hf.eLpNorm_lt_top.ne
  set K := ((d : ℝ≥0∞) + 1) ^ 2 * ((N : ℝ≥0∞) * ((2⁻¹ + 1) * eLpNorm f p μ)) with hKdef
  have hK : K ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) hfin))
  have hw12 : ∀ n, w12pNorm p Q (U n) (Ut n) (Ux n) (Uxx n) ≤ K * 2⁻¹ ^ n := by
    intro n
    calc _ ≤ BoundaryStraightening.wNormLam p Q lam (U n) (Ut n) (Ux n) (Uxx n) :=
          w12pNorm_le_wNormLam hlam _ _ _ _
      _ ≤ ((d : ℝ≥0∞) + 1) ^ 2 * wNormH p Q lam (U n) (Ut n) (Ux n) (Uxx n) :=
          wNormLam_le_wNormH _ _ (fun i => ((hW n).2.2.1 i).aestronglyMeasurable)
            (fun i j => ((hW n).2.2.2.1 i j).aestronglyMeasurable)
      _ ≤ ((d : ℝ≥0∞) + 1) ^ 2 * ((N : ℝ≥0∞) * ((2⁻¹ + 1) * (2⁻¹ ^ n * eLpNorm f p μ))) := by
          gcongr; exact hUb n
      _ = K * 2⁻¹ ^ n := by rw [hKdef]; ring
  obtain ⟨u, hu, hul⟩ := exists_lim_partial_sums hp1 (V := U) (fun i => (hW i).1) hK
    fun i => eLpNorm_le_w12pNorm.trans (hw12 i)
  obtain ⟨ut, hut, hutl⟩ := exists_lim_partial_sums hp1 (V := Ut) (fun i => (hW i).2.1) hK
    fun i => eLpNorm_t_le_w12pNorm.trans (hw12 i)
  choose ux hux huxl using fun k => exists_lim_partial_sums hp1 (V := fun i => Ux i k)
    (fun i => (hW i).2.2.1 k) hK fun i => (eLpNorm_x_le_w12pNorm k).trans (hw12 i)
  choose uxx huxx huxxl using fun k l => exists_lim_partial_sums hp1
    (V := fun i => Uxx i k l) (fun i => (hW i).2.2.2.1 k l) hK
    fun i => (eLpNorm_xx_le_w12pNorm k l).trans (hw12 i)
  have hSn := isW12pSobolev_sum_range hW
  have hlim : Tendsto (fun n => w12pNorm p Q (∑ i ∈ Finset.range n, U i - u)
      (∑ i ∈ Finset.range n, Ut i - ut) (∑ i ∈ Finset.range n, Ux i - ux)
      (∑ i ∈ Finset.range n, Uxx i - uxx)) atTop (𝓝 0) := by
    have h := ((hul.add hutl).add (tendsto_finsetSum Finset.univ fun k _ => huxl k)).add
      (tendsto_finsetSum Finset.univ fun k _ =>
        tendsto_finsetSum Finset.univ fun l _ => huxxl k l)
    simp only [add_zero, Finset.sum_const_zero] at h
    refine h.congr fun n => ?_
    simp only [w12pNorm, Pi.sub_apply, Finset.sum_apply]
  have huW : IsW12pSobolev p Q u ut ux uxx :=
    IsW12pSobolev.of_tendsto_p hp1 hp hSn hu hut hux huxx hlim
  refine ⟨u, ut, ux, uxx, huW, ?_, hBclosed _ _ _ _ u ut ux uxx hSn huW hlim
    (isW01pZero_obliqueOpB_sum_range β γ U Ux hB)⟩
  -- `L S_n = f − F_n`
  have hLS : ∀ n, obliqueOpL a b c lam (∑ i ∈ Finset.range n, U i) (∑ i ∈ Finset.range n, Ut i)
      (∑ i ∈ Finset.range n, Ux i) (∑ i ∈ Finset.range n, Uxx i) = f - F n := by
    intro n
    rw [obliqueOpL_sum_range, ← hF0, ← Finset.sum_range_sub']
    exact Finset.sum_congr rfl fun i _ => hLU i
  have hbound : ∀ n, eLpNorm (obliqueOpL a b c lam u ut ux uxx - f) p μ ≤
      2⁻¹ ^ n * eLpNorm f p μ + CL * w12pNorm p Q (∑ i ∈ Finset.range n, U i - u)
        (∑ i ∈ Finset.range n, Ut i - ut) (∑ i ∈ Finset.range n, Ux i - ux)
        (∑ i ∈ Finset.range n, Uxx i - uxx) := by
    intro n
    have hd := hLcont _ _ _ _ ((hSn n).sub huW)
    have e : obliqueOpL a b c lam u ut ux uxx - f = -F n - obliqueOpL a b c lam
        (∑ i ∈ Finset.range n, U i - u) (∑ i ∈ Finset.range n, Ut i - ut)
        (∑ i ∈ Finset.range n, Ux i - ux) (∑ i ∈ Finset.range n, Uxx i - uxx) := by
      rw [obliqueOpL_sub, hLS]; abel
    rw [e]
    calc _ ≤ eLpNorm (-F n) p μ + eLpNorm (obliqueOpL a b c lam
          (∑ i ∈ Finset.range n, U i - u) (∑ i ∈ Finset.range n, Ut i - ut)
          (∑ i ∈ Finset.range n, Ux i - ux) (∑ i ∈ Finset.range n, Uxx i - uxx)) p μ :=
          eLpNorm_sub_le hp1
      _ ≤ _ := by rw [eLpNorm_neg]; exact add_le_add (hFb n) hd
  have hto : Tendsto (fun n => 2⁻¹ ^ n * eLpNorm f p μ + CL * w12pNorm p Q
      (∑ i ∈ Finset.range n, U i - u) (∑ i ∈ Finset.range n, Ut i - ut)
      (∑ i ∈ Finset.range n, Ux i - ux) (∑ i ∈ Finset.range n, Uxx i - uxx))
      atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
      (Or.inr hfin)
    have h2 := ENNReal.Tendsto.const_mul hlim (Or.inr hCL)
    simpa using h1.add h2
  have h0 : eLpNorm (obliqueOpL a b c lam u ut ux uxx - f) p μ = 0 :=
    le_antisymm (ge_of_tendsto' hto hbound) zero_le
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [eLpNorm_eq_zero_iff hp0] at h0
  filter_upwards [h0] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Boundedness of the operator `L` from `W^{1,2}_p(Q)` to `L_p(Q)`

For `Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu` (`obliqueOpL`) with measurable coefficients
and `|a^{ij}| ≤ A`, `|b^i|, |c| ≤ K` a.e. on `Q`, the triangle inequality gives
`‖Lu‖_p ≤ (1 + A + K + |λ|) ‖u‖_{W^{1,2}_p}` (`eLpNorm_obliqueOpL_le`), with the norm
`w12pNorm = ‖u‖ + ‖u_t‖ + Σ‖D_iu‖ + Σ‖D_{ij}u‖`.

Under the coefficient hypotheses of `parabolic_obliqueRobin_W12p` (symmetric `κ`-elliptic
uniformly continuous `a`, measurable `b`, `c` bounded by `K` on `ℝ × Ω`, `Ω` open), every entry
satisfies `|a^{ij}| ≤ κ⁻¹` (polarisation, `abs_entry_le_of_ell`), `a` is continuous hence
measurable on the open set `ℝ × Ω`, and on every `Q ⊆ ℝ × Ω`
`‖Lu‖_p ≤ (1 + κ⁻¹ + K + |λ|) ‖u‖_{W^{1,2}_p}` (`eLpNorm_obliqueOpL_le_of_frozen`).
This is the input `hLcont` of `exists_solution_of_regulariser`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §2.2 (the norm of `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- **Polarisation bound for elliptic symmetric matrices.** If `M` is symmetric and
`κ|ξ|² ≤ ξ·Mξ ≤ κ⁻¹|ξ|²` with `κ > 0`, then `|M_{ij}| ≤ κ⁻¹`. -/
theorem abs_entry_le_of_ell {M : Matrix (Fin d) (Fin d) ℝ} {κ : ℝ} (hκ : 0 < κ)
    (hsymm : ∀ i j, M i j = M j i)
    (hell : ∀ ξ : Fin d → ℝ, κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, M i j * ξ i * ξ j ∧
      ∑ i, ∑ j, M i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2) (i j : Fin d) :
    |M i j| ≤ κ⁻¹ := by
  -- `q(ξ) = ξ·Mξ` at `ξ = e_i + s e_j`
  have hq : ∀ s : ℝ, ∑ k, ∑ l, M k l * (Pi.single i 1 + s • Pi.single j 1 : Fin d → ℝ) k *
      (Pi.single i 1 + s • Pi.single j 1 : Fin d → ℝ) l =
        M i i + s * M i j + s * M j i + s ^ 2 * M j j := by
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib]
    simp [Pi.single_apply, mul_ite, ite_mul]
    ring
  have hn : ∀ s : ℝ, ∑ k, (Pi.single i 1 + s • Pi.single j 1 : Fin d → ℝ) k ^ 2 ≤
      2 + 2 * s ^ 2 := by
    intro s
    have h2 : ∀ k, (Pi.single i 1 + s • Pi.single j 1 : Fin d → ℝ) k ^ 2 ≤
        2 * (Pi.single i 1 : Fin d → ℝ) k + 2 * s ^ 2 * (Pi.single j 1 : Fin d → ℝ) k := by
      intro k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> nlinarith [sq_nonneg (1 - s), sq_nonneg s]
    calc _ ≤ ∑ k, (2 * (Pi.single i 1 : Fin d → ℝ) k +
          2 * s ^ 2 * (Pi.single j 1 : Fin d → ℝ) k) := Finset.sum_le_sum fun k _ => h2 k
      _ = 2 + 2 * s ^ 2 := by
          simp [Finset.sum_add_distrib, Pi.single_apply]
  have hqnn : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ k, ∑ l, M k l * ξ k * ξ l := fun ξ =>
    le_trans (mul_nonneg hκ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hell ξ).1
  have hinv : 0 ≤ κ⁻¹ := inv_nonneg.2 hκ.le
  have hp := (hell (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)).2
  have hm := (hell (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)).2
  have hp0 := hqnn (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have hm0 := hqnn (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [hq] at hp hm hp0 hm0
  have hnp := mul_le_mul_of_nonneg_left (hn 1) hinv
  have hnm := mul_le_mul_of_nonneg_left (hn (-1)) hinv
  rw [hsymm j i] at hp hm hp0 hm0
  rw [abs_le]
  constructor <;> nlinarith

section Bound

variable {μ : Measure (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}
  {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
  {c : ℝ × (Fin d → ℝ) → ℝ}

/-- One coefficient term: `‖m·v‖_p ≤ M‖v‖_p` if `|m| ≤ M` a.e. -/
theorem eLpNorm_coeff_mul_le {m : ℝ × (Fin d → ℝ) → ℝ} {v : ℝ × (Fin d → ℝ) → ℂ} {M : ℝ}
    (hm : AEStronglyMeasurable m μ) (hv : AEStronglyMeasurable v μ)
    (hmM : ∀ᵐ z ∂μ, |m z| ≤ M) :
    eLpNorm (fun z => (m z : ℂ) * v z) p μ ≤ ENNReal.ofReal M * eLpNorm v p μ := by
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul hv) ?_ p
  filter_upwards [hmM] with z hz
  rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- **`L` is bounded from `W^{1,2}_p` to `L_p`.** With measurable coefficients,
`|a^{ij}| ≤ A`, `|b^i|, |c| ≤ K` a.e. (`A, K ≥ 0`) and measurable `u`-components:
`‖Lu‖_p ≤ (1 + A + K + |λ|)(‖u‖ + ‖u_t‖ + Σ‖D_iu‖ + Σ‖D_{ij}u‖)`. -/
theorem eLpNorm_obliqueOpL_le_sum (hp1 : 1 ≤ p) {A K : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ha : ∀ i j, AEStronglyMeasurable (fun z => a z i j) μ)
    (hb : ∀ i, AEStronglyMeasurable (b i) μ) (hc : AEStronglyMeasurable c μ)
    (haA : ∀ i j, ∀ᵐ z ∂μ, |a z i j| ≤ A) (hbK : ∀ i, ∀ᵐ z ∂μ, |b i z| ≤ K)
    (hcK : ∀ᵐ z ∂μ, |c z| ≤ K) (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u μ) (hux : ∀ i, AEStronglyMeasurable (ux i) μ)
    (huxx : ∀ i j, AEStronglyMeasurable (uxx i j) μ) :
    eLpNorm (obliqueOpL a b c lam u ut ux uxx) p μ ≤ ENNReal.ofReal (1 + A + K + |lam|) *
      (eLpNorm u p μ + eLpNorm ut p μ + ∑ i, eLpNorm (ux i) p μ +
        ∑ i, ∑ j, eLpNorm (uxx i j) p μ) := by
  set C := ENNReal.ofReal (1 + A + K + |lam|)
  have h1 : (1 : ℝ≥0∞) ≤ C := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg lam])
  have hAC : ENNReal.ofReal A ≤ C := ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg lam])
  have hKC : ENNReal.ofReal K + ENNReal.ofReal |lam| ≤ C := by
    rw [← ENNReal.ofReal_add hK (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [abs_nonneg lam])
  have hK1 : ENNReal.ofReal K ≤ C := le_self_add.trans hKC
  -- the second-order part
  have h2 : eLpNorm (fun z => ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z) p μ ≤
      ∑ i, ∑ j, ENNReal.ofReal A * eLpNorm (uxx i j) p μ := by
    have e : (fun z => ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z) =
        ∑ i, ∑ j, fun z => (a z i j : ℂ) * uxx i j z := by
      ext z; simp [Finset.sum_apply]
    rw [e]
    refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun j _ => ?_)
    exact eLpNorm_coeff_mul_le (ha i j) (huxx i j) (haA i j)
  have h1' : eLpNorm (fun z => ∑ i, (b i z : ℂ) * ux i z) p μ ≤
      ∑ i, ENNReal.ofReal K * eLpNorm (ux i) p μ := by
    have e : (fun z => ∑ i, (b i z : ℂ) * ux i z) = ∑ i, fun z => (b i z : ℂ) * ux i z := by
      ext z; simp [Finset.sum_apply]
    rw [e]
    exact (eLpNorm_sum_le hp1).trans (Finset.sum_le_sum fun i _ =>
      eLpNorm_coeff_mul_le (hb i) (hux i) (hbK i))
  have h0 : eLpNorm (fun z => (c z : ℂ) * u z) p μ ≤ ENNReal.ofReal K * eLpNorm u p μ :=
    eLpNorm_coeff_mul_le hc hu hcK
  have hl : eLpNorm (fun z => (lam : ℂ) * u z) p μ ≤ ENNReal.ofReal |lam| * eLpNorm u p μ :=
    eLpNorm_coeff_mul_le (m := fun _ => lam) aestronglyMeasurable_const hu
      (Eventually.of_forall fun _ => le_rfl)
  have e : obliqueOpL a b c lam u ut ux uxx = ut + (fun z => ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z)
      + (fun z => ∑ i, (b i z : ℂ) * ux i z) + (fun z => (c z : ℂ) * u z) -
      (fun z => (lam : ℂ) * u z) := rfl
  rw [e]
  calc _ ≤ eLpNorm ut p μ + eLpNorm (fun z => ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z) p μ +
        eLpNorm (fun z => ∑ i, (b i z : ℂ) * ux i z) p μ +
        eLpNorm (fun z => (c z : ℂ) * u z) p μ + eLpNorm (fun z => (lam : ℂ) * u z) p μ := by
        refine (eLpNorm_sub_le hp1).trans (add_le_add_left ?_ _)
        refine (eLpNorm_add_le hp1).trans (add_le_add_left ?_ _)
        refine (eLpNorm_add_le hp1).trans (add_le_add_left ?_ _)
        exact eLpNorm_add_le hp1
    _ ≤ eLpNorm ut p μ + ∑ i, ∑ j, ENNReal.ofReal A * eLpNorm (uxx i j) p μ +
        ∑ i, ENNReal.ofReal K * eLpNorm (ux i) p μ + ENNReal.ofReal K * eLpNorm u p μ +
        ENNReal.ofReal |lam| * eLpNorm u p μ := by gcongr
    _ ≤ C * eLpNorm ut p μ + ∑ i, ∑ j, C * eLpNorm (uxx i j) p μ +
        ∑ i, C * eLpNorm (ux i) p μ + C * eLpNorm u p μ := by
        rw [add_assoc _ (ENNReal.ofReal K * _), ← add_mul]
        gcongr
        exact le_mul_of_one_le_left zero_le h1
    _ = C * (eLpNorm u p μ + eLpNorm ut p μ + ∑ i, eLpNorm (ux i) p μ +
        ∑ i, ∑ j, eLpNorm (uxx i j) p μ) := by
        simp only [mul_add, Finset.mul_sum]
        ring

/-- **`hLcont` in the form of `exists_solution_of_regulariser`.** For `u ∈ W^{1,2}_p(Q)`:
`‖Lu‖_p ≤ (1 + A + K + |λ|) ‖u‖_{W^{1,2}_p(Q)}`. -/
theorem eLpNorm_obliqueOpL_le {Q : Set (ℝ × (Fin d → ℝ))} (hp1 : 1 ≤ p) {A K : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (ha : ∀ i j, AEStronglyMeasurable (fun z => a z i j) (volume.restrict Q))
    (hb : ∀ i, AEStronglyMeasurable (b i) (volume.restrict Q))
    (hc : AEStronglyMeasurable c (volume.restrict Q))
    (haA : ∀ i j, ∀ᵐ z ∂(volume.restrict Q), |a z i j| ≤ A)
    (hbK : ∀ i, ∀ᵐ z ∂(volume.restrict Q), |b i z| ≤ K)
    (hcK : ∀ᵐ z ∂(volume.restrict Q), |c z| ≤ K) (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hW : IsW12pSobolev p Q u ut ux uxx) :
    eLpNorm (obliqueOpL a b c lam u ut ux uxx) p (volume.restrict Q) ≤
      ENNReal.ofReal (1 + A + K + |lam|) * w12pNorm p Q u ut ux uxx :=
  eLpNorm_obliqueOpL_le_sum hp1 hA hK ha hb hc haA hbK hcK lam hW.1.aestronglyMeasurable
    (fun i => (hW.2.2.1 i).aestronglyMeasurable) fun i j => (hW.2.2.2.1 i j).aestronglyMeasurable

end Bound

/-- `ℝ × Ω` (`= parabolicCyl Ω ⊥`) is measurable for open `Ω`. -/
theorem measurableSet_parabolicCyl_bot_of_isOpen {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) : MeasurableSet (parabolicCyl Ω ⊥) := by
  have h : parabolicCyl Ω ⊥ = {z : ℝ × (Fin d → ℝ) | WithLp.toLp 2 z.2 ∈ Ω} := by
    ext z; simp [parabolicCyl, halfSpace]
  rw [h]
  exact (hΩ.preimage ((PiLp.continuous_toLp 2 _).comp continuous_snd)).measurableSet

/-- **`hLcont` from the coefficient hypotheses of `parabolic_obliqueRobin_W12p`.** On every
`Q ⊆ ℝ × Ω` (`Ω` open), for `u ∈ W^{1,2}_p(Q)`:
`‖Lu‖_p ≤ (1 + κ⁻¹ + K + |λ|) ‖u‖_{W^{1,2}_p(Q)}`. The hypotheses are those of the target
theorem (`ha_symm`, `ha_ell`, `ha_uc`, `hb_meas`, `hb_bdd`, `hc_meas`, `hc_bdd`); measurability
of `a` comes from its continuity on the open set `ℝ × Ω`. -/
theorem eLpNorm_obliqueOpL_le_of_frozen {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω) {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {c : ℝ × (Fin d → ℝ) → ℝ}
    (ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i)
    (ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin d → ℝ,
      κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
        ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2)
    (ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥))
    (hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥)))
    (hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K)
    (hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥)))
    (hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : Q ⊆ parabolicCyl Ω ⊥) (lam : ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hW : IsW12pSobolev p Q u ut ux uxx) :
    eLpNorm (obliqueOpL a b c lam u ut ux uxx) p (volume.restrict Q) ≤
      ENNReal.ofReal (1 + κ⁻¹ + K + |lam|) * w12pNorm p Q u ut ux uxx := by
  set S := parabolicCyl Ω ⊥
  have hS : MeasurableSet S := measurableSet_parabolicCyl_bot_of_isOpen hΩ
  have hle : volume.restrict Q ≤ volume.restrict S := Measure.restrict_mono hQ le_rfl
  have hac : volume.restrict Q ≪ volume.restrict S := Measure.absolutelyContinuous_of_le hle
  have hae : ∀ {P : ℝ × (Fin d → ℝ) → Prop}, (∀ z ∈ S, P z) → ∀ᵐ z ∂(volume.restrict Q), P z :=
    fun h => hac (ae_restrict_of_forall_mem hS h)
  refine eLpNorm_obliqueOpL_le hp1 (inv_nonneg.2 hκ.le) hK
    (fun i j => ((ha_uc i j).continuousOn.aestronglyMeasurable hS).mono_ac hac)
    (fun i => (hb_meas i).aestronglyMeasurable.mono_ac hac)
    (hc_meas.aestronglyMeasurable.mono_ac hac)
    (fun i j => hae fun z hz => abs_entry_le_of_ell hκ (ha_symm z hz) (ha_ell z hz) i j)
    (fun i => hae (hb_bdd i)) (hae hc_bdd) lam hW

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Closedness of the boundary condition `Bu ∈ W̊^{0,1}_p(Q)` under `W^{1,2}_p` convergence

For `Bu = β^iD_iu + γu` (`obliqueOpB`) with bounded measurable `β`, `γ` on an open set `Q`,
let `D_kβ^i`, `D_kγ` be bounded measurable functions (`βx`, `γx`) and put
`D_B u_k = (D_kβ^i)D_iu + β^iD_{ik}u + (D_kγ)u + γD_ku` (`obliqueOpDB`). If `D_B u` is the weak
spatial derivative of `Bu` for every `u ∈ W^{1,2}_p(Q)` (the product rule, an explicit input
`hweak` here), then `Bu_n ∈ W̊^{0,1}_p(Q)` and `u_n → u` in `W^{1,2}_p(Q)` give
`Bu ∈ W̊^{0,1}_p(Q)` (`isW01pZero_obliqueOpB_of_tendsto`): the witnesses of `Bu_n` are `D_B u_n`
(uniqueness of weak derivatives), and `Bu_n → Bu`, `D_B u_n → D_B u` in `L_p(Q)` term by term.
This is the input `hBclosed` of `exists_solution_of_regulariser`, relative to `hweak`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §2.2 and §8.5.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {d : ℕ}

/-- The spatial derivative `D_B u_k = (D_kβ^i)D_iu + β^iD_{ik}u + (D_kγ)u + γD_ku` of `Bu`,
with `βx i k = D_kβ^i`, `γx k = D_kγ`. -/
noncomputable def obliqueOpDB (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    (βx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) (γx : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (k : Fin d) : ℝ × (Fin d → ℝ) → ℂ :=
  fun z => ∑ i, (βx i k z : ℂ) * ux i z + ∑ i, (β i z : ℂ) * uxx i k z +
    (γx k z : ℂ) * u z + (γ z : ℂ) * ux k z

section Lim

variable {μ : Measure (ℝ × (Fin d → ℝ))} {p : ℝ≥0∞}

/-- A bounded measurable coefficient times an `L_p`-convergent sequence converges. -/
theorem tendsto_coeff_mul {m : ℝ × (Fin d → ℝ) → ℝ} {M : ℝ} (hm : AEStronglyMeasurable m μ)
    (hmM : ∀ᵐ z ∂μ, |m z| ≤ M) {f : ℕ → ℝ × (Fin d → ℝ) → ℂ} {g : ℝ × (Fin d → ℝ) → ℂ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (hfg : Tendsto (fun n => eLpNorm (f n - g) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => (m z : ℂ) * f n z) - fun z => (m z : ℂ) * g z) p μ)
      atTop (𝓝 0) := by
  have hb : ∀ n, eLpNorm ((fun z => (m z : ℂ) * f n z) - fun z => (m z : ℂ) * g z) p μ ≤
      ENNReal.ofReal M * eLpNorm (f n - g) p μ := by
    intro n
    have e : ((fun z => (m z : ℂ) * f n z) - fun z => (m z : ℂ) * g z) =
        fun z => (m z : ℂ) * (f n - g) z := by
      ext z; simp [mul_sub]
    rw [e]
    exact eLpNorm_coeff_mul_le hm ((hf n).sub hg) hmM
  have h0 : Tendsto (fun n => ENNReal.ofReal M * eLpNorm (f n - g) p μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hfg (Or.inr ENNReal.ofReal_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb

/-- Finite sums of convergent sequences converge. -/
theorem tendsto_sum_sub {ι : Type*} (s : Finset ι) (hp1 : 1 ≤ p)
    {F : ι → ℕ → ℝ × (Fin d → ℝ) → ℂ} {G : ι → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ i ∈ s, Tendsto (fun n => eLpNorm (F i n - G i) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => ∑ i ∈ s, F i n z) - fun z => ∑ i ∈ s, G i z) p μ)
      atTop (𝓝 0) := by
  have hb : ∀ n, eLpNorm ((fun z => ∑ i ∈ s, F i n z) - fun z => ∑ i ∈ s, G i z) p μ ≤
      ∑ i ∈ s, eLpNorm (F i n - G i) p μ := by
    intro n
    have e : ((fun z => ∑ i ∈ s, F i n z) - fun z => ∑ i ∈ s, G i z) =
        ∑ i ∈ s, (F i n - G i) := by
      ext z; simp [Finset.sum_apply, Finset.sum_sub_distrib]
    rw [e]
    exact eLpNorm_sum_le hp1
  have h0 := tendsto_finsetSum s h
  simp only [Finset.sum_const_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) hb

/-- A sum of a bounded measurable coefficient times `L_p` functions is in `L_p`. -/
theorem memLp_coeff_mul {m : ℝ × (Fin d → ℝ) → ℝ} {M : ℝ} (hm : AEStronglyMeasurable m μ)
    (hmM : ∀ᵐ z ∂μ, |m z| ≤ M) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ) :
    MemLp (fun z => (m z : ℂ) * g z) p μ := by
  refine hg.of_le_mul (c := M) ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul
    hg.aestronglyMeasurable) ?_
  filter_upwards [hmM] with z hz
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end Lim

/-- **Closedness of `W̊(B·)` under `W^{1,2}_p` convergence** (the input `hBclosed` of
`exists_solution_of_regulariser`), relative to the product rule `hweak`: `D_B u` is the weak
spatial derivative of `Bu` for `u ∈ W^{1,2}_p(Q)`. The coefficients `β`, `γ`, `βx`, `γx` are
a.e.-strongly measurable and bounded by `K` a.e. on the open set `Q`. -/
theorem isW01pZero_obliqueOpB_of_tendsto {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : IsOpen Q) {K : ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ}
    {βx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ} {γx : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hβ : ∀ i, AEStronglyMeasurable (β i) (volume.restrict Q))
    (hγ : AEStronglyMeasurable γ (volume.restrict Q))
    (hβx : ∀ i k, AEStronglyMeasurable (βx i k) (volume.restrict Q))
    (hγx : ∀ k, AEStronglyMeasurable (γx k) (volume.restrict Q))
    (hβK : ∀ i, ∀ᵐ z ∂(volume.restrict Q), |β i z| ≤ K)
    (hγK : ∀ᵐ z ∂(volume.restrict Q), |γ z| ≤ K)
    (hβxK : ∀ i k, ∀ᵐ z ∂(volume.restrict Q), |βx i k z| ≤ K)
    (hγxK : ∀ k, ∀ᵐ z ∂(volume.restrict Q), |γx k z| ≤ K)
    (hweak : ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx → ∀ k,
      ∀ φ : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Q →
        ∫ z in Q, obliqueOpDB β γ βx γx u ux uxx k z * φ z =
          -∫ z in Q, obliqueOpB β γ u ux z * (fderiv ℝ φ z (eX k) : ℂ))
    (un utn : ℕ → ℝ × (Fin d → ℝ) → ℂ) (uxn : ℕ → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxxn : ℕ → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (u ut : ℝ × (Fin d → ℝ) → ℂ)
    (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (hn : ∀ n, IsW12pSobolev p Q (un n) (utn n) (uxn n) (uxxn n))
    (hu : IsW12pSobolev p Q u ut ux uxx)
    (hlim : Tendsto (fun n => w12pNorm p Q (un n - u) (utn n - ut) (uxn n - ux) (uxxn n - uxx))
      atTop (𝓝 0))
    (hB : ∀ n, IsW01pZero p Q (obliqueOpB β γ (un n) (uxn n))) :
    IsW01pZero p Q (obliqueOpB β γ u ux) := by
  set μ := volume.restrict Q
  -- membership in `L_p`
  have hBmem : ∀ v vt vx vxx, IsW12pSobolev p Q v vt vx vxx →
      MemLp (obliqueOpB β γ v vx) p μ := by
    intro v vt vx vxx hv
    exact (memLp_finsetSum Finset.univ fun i _ => memLp_coeff_mul (hβ i) (hβK i)
      (hv.2.2.1 i)).add (memLp_coeff_mul hγ hγK hv.1)
  have hDmem : ∀ v vt vx vxx, IsW12pSobolev p Q v vt vx vxx → ∀ k,
      MemLp (obliqueOpDB β γ βx γx v vx vxx k) p μ := by
    intro v vt vx vxx hv k
    have h1 : MemLp (fun z => ∑ i, (βx i k z : ℂ) * vx i z) p μ := by
      exact memLp_finsetSum Finset.univ fun i _ =>
        memLp_coeff_mul (hβx i k) (hβxK i k) (hv.2.2.1 i)
    have h2 : MemLp (fun z => ∑ i, (β i z : ℂ) * vxx i k z) p μ := by
      exact memLp_finsetSum Finset.univ fun i _ =>
        memLp_coeff_mul (hβ i) (hβK i) (hv.2.2.2.1 i k)
    exact ((h1.add h2).add (memLp_coeff_mul (hγx k) (hγxK k) hv.1)).add
      (memLp_coeff_mul hγ hγK (hv.2.2.1 k))
  -- component convergence
  have cu : Tendsto (fun n => eLpNorm (un n - u) p μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun _ => eLpNorm_le_w12pNorm
  have cx : ∀ i, Tendsto (fun n => eLpNorm (uxn n i - ux i) p μ) atTop (𝓝 0) := fun i =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun _ => eLpNorm_x_le_w12pNorm (u := un _ - u) (ut := utn _ - ut)
        (ux := uxn _ - ux) (uxx := uxxn _ - uxx) i
  have cxx : ∀ i j, Tendsto (fun n => eLpNorm (uxxn n i j - uxx i j) p μ) atTop (𝓝 0) :=
    fun i j => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun _ => eLpNorm_xx_le_w12pNorm (u := un _ - u) (ut := utn _ - ut)
        (ux := uxn _ - ux) (uxx := uxxn _ - uxx) i j
  have mu : ∀ n, AEStronglyMeasurable (un n) μ := fun n => (hn n).1.aestronglyMeasurable
  have mx : ∀ n i, AEStronglyMeasurable (uxn n i) μ := fun n i =>
    ((hn n).2.2.1 i).aestronglyMeasurable
  have mxx : ∀ n i j, AEStronglyMeasurable (uxxn n i j) μ := fun n i j =>
    ((hn n).2.2.2.1 i j).aestronglyMeasurable
  -- `a_n + b_n → a + b`
  have tadd : ∀ {A B : ℕ → ℝ × (Fin d → ℝ) → ℂ} {A₀ B₀ : ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (A n - A₀) p μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (B n - B₀) p μ) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((A n + B n) - (A₀ + B₀)) p μ) atTop (𝓝 0) := by
    intro A B A₀ B₀ hA hB'
    have h0 := hA.add hB'
    rw [add_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le)
      fun n => ?_
    rw [add_sub_add_comm]
    exact eLpNorm_add_le hp1
  have cB : Tendsto (fun n => eLpNorm (obliqueOpB β γ (un n) (uxn n) - obliqueOpB β γ u ux) p μ)
      atTop (𝓝 0) :=
    tadd (tendsto_sum_sub Finset.univ hp1 fun i _ => tendsto_coeff_mul (hβ i) (hβK i)
      (fun n => mx n i) (hu.2.2.1 i).aestronglyMeasurable (cx i))
      (tendsto_coeff_mul hγ hγK mu hu.1.aestronglyMeasurable cu)
  have cD : ∀ k, Tendsto (fun n => eLpNorm (obliqueOpDB β γ βx γx (un n) (uxn n) (uxxn n) k -
      obliqueOpDB β γ βx γx u ux uxx k) p μ) atTop (𝓝 0) := fun k =>
    tadd (tadd (tadd
      (tendsto_sum_sub Finset.univ hp1 fun i _ => tendsto_coeff_mul (hβx i k) (hβxK i k)
        (fun n => mx n i) (hu.2.2.1 i).aestronglyMeasurable (cx i))
      (tendsto_sum_sub Finset.univ hp1 fun i _ => tendsto_coeff_mul (hβ i) (hβK i)
        (fun n => mxx n i k) (hu.2.2.2.1 i k).aestronglyMeasurable (cxx i k)))
      (tendsto_coeff_mul (hγx k) (hγxK k) mu hu.1.aestronglyMeasurable cu))
      (tendsto_coeff_mul hγ hγK (fun n => mx n k) (hu.2.2.1 k).aestronglyMeasurable (cx k))
  have hW : ∀ n, IsW01pZeroWith p Q (obliqueOpB β γ (un n) (uxn n))
      (obliqueOpDB β γ βx γx (un n) (uxn n) (uxxn n)) := fun n =>
    (hB n).isW01pZeroWith_of_weak hp1 hQ (hDmem _ _ _ _ (hn n)) (hweak _ _ _ _ (hn n))
  exact IsW01pZero.of_tendsto hp1 hW (hBmem _ _ _ _ hu) (hDmem _ _ _ _ hu) cB cD

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Uniqueness from the a-priori estimate

Let `Q` be a set, `Lu = u_t + a^{ij}D_{ij}u + b^iD_iu + cu − λu` and `Bu = β^iD_iu + γu`
with `λ > 0`. If the a-priori estimate in the form of part (ii) of the target theorem holds
on `Q` (every `u ∈ W^{1,2}_p(Q)` with `Bu − g ∈ W̊^{0,1}_p(Q)` for some `g ∈ G(Q)` satisfies
`‖u_t‖ + ‖D²u‖ + √λ‖Du‖ + λ‖u‖ ≤ N(‖Lu‖ + ‖Dg‖ + √λ‖g‖ + λ^{-1/2}‖g_t‖)`), then the solution
in part (i) is unique (`ae_eq_of_estimate`): two solutions with the same data `f`, `g`
coincide a.e. on `Q`. The difference `w` has `Lw = 0` and `Bw ∈ W̊`, the zero function is in
`G(Q)` (`isLiftClassG_zero`), and the estimate gives `λ‖w‖ ≤ 0`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  Theorem 4.3.8 (uniqueness from the a-priori estimate).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The zero function is in the class `G(Q)`. -/
theorem isLiftClassG_zero (p : ℝ≥0∞) (Q : Set (ℝ × (Fin d → ℝ))) :
    IsLiftClassG p Q 0 0 0 := by
  refine ⟨MemLp.zero, MemLp.zero, fun _ => MemLp.zero, fun _ => 0, fun _ => contDiff_const,
    ?_, ?_, fun i => ?_⟩ <;> simp

theorem gradNorm_zero_fun {X : Type*} :
    gradNorm (fun (_ : Fin d) (_ : X) => (0 : ℂ)) = 0 := by
  funext z; simp [gradNorm]

/-- **Uniqueness from the a-priori estimate.** -/
theorem ae_eq_of_estimate {p : ℝ≥0∞} (hp1 : 1 ≤ p) {Q : Set (ℝ × (Fin d → ℝ))}
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c : ℝ × (Fin d → ℝ) → ℝ) (β : Fin d → ℝ × (Fin d → ℝ) → ℝ) (γ : ℝ × (Fin d → ℝ) → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {N : ℝ≥0}
    (hest : ∀ u ut ux uxx, IsW12pSobolev p Q u ut ux uxx →
        ∀ g gt gx, IsLiftClassG p Q g gt gx →
          IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
          eLpNorm ut p (volume.restrict Q) +
              eLpNorm (hessNorm uxx) p (volume.restrict Q) +
              ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p (volume.restrict Q) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict Q) ≤
            (N : ℝ≥0∞) *
              (eLpNorm (fun z => ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
                  ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z) p
                  (volume.restrict Q) +
                eLpNorm (gradNorm gx) p (volume.restrict Q) +
                ENNReal.ofReal (Real.sqrt lam) * eLpNorm g p (volume.restrict Q) +
                ENNReal.ofReal (Real.sqrt lam)⁻¹ * eLpNorm gt p (volume.restrict Q)))
    {f g : ℝ × (Fin d → ℝ) → ℂ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Q u ut ux uxx)
    (hLu : ∀ᵐ z ∂(volume.restrict Q), ut z + ∑ i, ∑ j, (a z i j : ℂ) * uxx i j z +
      ∑ i, (b i z : ℂ) * ux i z + (c z : ℂ) * u z - (lam : ℂ) * u z = f z)
    (hBu : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z))
    {u' ut' : ℝ × (Fin d → ℝ) → ℂ} {ux' : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx' : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu' : IsW12pSobolev p Q u' ut' ux' uxx')
    (hLu' : ∀ᵐ z ∂(volume.restrict Q), ut' z + ∑ i, ∑ j, (a z i j : ℂ) * uxx' i j z +
      ∑ i, (b i z : ℂ) * ux' i z + (c z : ℂ) * u' z - (lam : ℂ) * u' z = f z)
    (hBu' : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z)) :
    u' =ᵐ[volume.restrict Q] u := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hw := hu'.sub hu
  have hB : IsW01pZero p Q (fun z => ∑ i, (β i z : ℂ) * (ux' - ux) i z +
      (γ z : ℂ) * (u' - u) z - (0 : ℝ × (Fin d → ℝ) → ℂ) z) := by
    have h := hBu'.sub hBu
    have e : ((fun z => ∑ i, (β i z : ℂ) * ux' i z + (γ z : ℂ) * u' z - g z) -
        fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) =
        fun z => ∑ i, (β i z : ℂ) * (ux' - ux) i z + (γ z : ℂ) * (u' - u) z -
          (0 : ℝ × (Fin d → ℝ) → ℂ) z := by
      funext z
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.zero_apply]
      ring
    rwa [e] at h
  have H := hest _ _ _ _ hw 0 0 0 (isLiftClassG_zero p Q) hB
  have hL0 : eLpNorm (fun z => (ut' - ut) z + ∑ i, ∑ j, (a z i j : ℂ) * (uxx' - uxx) i j z +
      ∑ i, (b i z : ℂ) * (ux' - ux) i z + (c z : ℂ) * (u' - u) z -
        (lam : ℂ) * (u' - u) z) p (volume.restrict Q) = 0 := by
    refine (eLpNorm_congr_ae ?_).trans (eLpNorm_zero (p := p) (μ := volume.restrict Q))
    filter_upwards [hLu, hLu'] with z h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination h2 - h1
  have hR : (N : ℝ≥0∞) * (eLpNorm (fun z => (ut' - ut) z +
      ∑ i, ∑ j, (a z i j : ℂ) * (uxx' - uxx) i j z +
      ∑ i, (b i z : ℂ) * (ux' - ux) i z + (c z : ℂ) * (u' - u) z -
        (lam : ℂ) * (u' - u) z) p (volume.restrict Q) +
      eLpNorm (gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ)) p (volume.restrict Q) +
      ENNReal.ofReal (Real.sqrt lam) *
        eLpNorm (0 : ℝ × (Fin d → ℝ) → ℂ) p (volume.restrict Q) +
      ENNReal.ofReal (Real.sqrt lam)⁻¹ *
        eLpNorm (0 : ℝ × (Fin d → ℝ) → ℂ) p (volume.restrict Q)) = 0 := by
    have hg0 : gradNorm (0 : Fin d → ℝ × (Fin d → ℝ) → ℂ) = 0 := gradNorm_zero_fun
    rw [hL0, hg0]
    simp
  rw [hR] at H
  have hle : ENNReal.ofReal lam * eLpNorm (u' - u) p (volume.restrict Q) ≤ 0 :=
    le_add_self.trans H
  have h0 : eLpNorm (u' - u) p (volume.restrict Q) = 0 := by
    rcases mul_eq_zero.1 (le_antisymm hle zero_le) with h | h
    · exact absurd h (ENNReal.ofReal_pos.2 hlam).ne'
    · exact h
  rw [eLpNorm_eq_zero_iff hp0] at h0
  filter_upwards [h0] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
