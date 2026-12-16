/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_7
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Krylov, Lemma 2.1.7 with derivatives along coordinate lines

The internal maximum principle (`krylov_lemma_2_1_7_line`, `krylov_lemma_2_1_7_eq_zero`) assumes
`u` continuous, derivatives along the lines `s ↦ z + s e`, and the inequality at every point.
Here these hypotheses are derived from the coordinate-line form (`s ↦ u(s, x)`,
`s ↦ u(t, x + (s − xᵢ) eᵢ)`) with continuous `u_t`, `u_x`, `u_xx`:

* `continuous_of_hasDerivAt_coord`: a function with continuous partial derivatives `u_t`,
  `D_i u` (along the coordinate lines through every point) is continuous (mean value theorem
  along a staircase path);
* an inequality or equation that holds almost everywhere for a continuous function holds
  everywhere (Lebesgue measure charges nonempty open sets).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set

variable {d : ℕ}

/-- The line through `z` in the direction `e_i` is the coordinate line. -/
theorem add_smul_dirX_eq (z : ℝ × (Fin d → ℝ)) (i : Fin d) (s : ℝ) :
    z + s • dirX i = (z.1, Function.update z.2 i (z.2 i + s)) := by
  ext j
  · simp [dirX]
  · by_cases hj : j = i
    · subst hj; simp [dirX]
    · simp [dirX, hj]

theorem add_smul_dirT_eq (z : ℝ × (Fin d → ℝ)) (s : ℝ) : z + s • dirT = (z.1 + s, z.2) := by
  ext j
  · simp [dirT]
  · simp [dirT]

/-- The mean value theorem along a segment of a line, in the form used below. -/
theorem abs_sub_le_of_hasDerivAt {g g' : ℝ → ℝ} {a b C : ℝ}
    (hg : ∀ s ∈ uIcc a b, HasDerivAt g (g' s) s) (hC : ∀ s ∈ uIcc a b, |g' s| ≤ C) :
    |g b - g a| ≤ C * |b - a| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (f' := g')
    (s := uIcc a b) (fun s hs => (hg s hs).hasDerivWithinAt) (fun s hs => hC s hs)
    (convex_uIcc a b) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

theorem abs_sub_le_abs_of_mem_uIcc {a b s : ℝ} (hs : s ∈ uIcc a b) : |s - a| ≤ |b - a| :=
  abs_sub_left_of_mem_uIcc hs

/-- A function with continuous partial derivatives `u_t`, `D_i u` (along the coordinate lines
through every point) is continuous. -/
theorem continuous_of_hasDerivAt_coord {u ut : ℝ × (Fin d → ℝ) → ℝ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hut : ∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1)
    (hux : ∀ i (z : ℝ × (Fin d → ℝ)),
      HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i))
    (hct : Continuous ut) (hcx : ∀ i, Continuous (ux i)) : Continuous u := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  set K := Metric.closedBall z₀ 1
  have hK : IsCompact K := isCompact_closedBall z₀ 1
  have hMc : Continuous fun w => |ut w| + ∑ i, |ux i w| :=
    hct.abs.add (continuous_finsetSum _ fun i _ => (hcx i).abs)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hMc.continuousOn
  have hCt : ∀ w ∈ K, |ut w| ≤ C := fun w hw => by
    have h1 := hC w hw
    rw [Real.norm_of_nonneg (by positivity)] at h1
    have : 0 ≤ ∑ i, |ux i w| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith
  have hCx : ∀ i, ∀ w ∈ K, |ux i w| ≤ C := fun i w hw => by
    have h1 := hC w hw
    rw [Real.norm_of_nonneg (by positivity)] at h1
    have : |ux i w| ≤ ∑ j, |ux j w| :=
      Finset.single_le_sum (f := fun j => |ux j w|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    linarith [abs_nonneg (ut w)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hCt z₀ (Metric.mem_closedBall_self zero_le_one))
  -- membership in `K` coordinatewise
  have hmemK : ∀ w : ℝ × (Fin d → ℝ), |w.1 - z₀.1| ≤ 1 → (∀ j, |w.2 j - z₀.2 j| ≤ 1) → w ∈ K := by
    intro w ht hx
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
    refine ⟨by simpa [Real.norm_eq_abs] using ht, (pi_norm_le_iff_of_nonneg zero_le_one).2
      fun j => by simpa [Real.norm_eq_abs] using hx j⟩
  -- the key estimate `|u z − u z₀| ≤ C (d + 1) ‖z − z₀‖` on the unit ball
  have key : ∀ z : ℝ × (Fin d → ℝ), ‖z - z₀‖ < 1 →
      |u z - u z₀| ≤ C * (d + 1) * ‖z - z₀‖ := by
    intro z hz
    have ht : |z.1 - z₀.1| ≤ ‖z - z₀‖ := by
      simpa [Real.norm_eq_abs] using norm_fst_le (z - z₀)
    have hx : ∀ j, |z.2 j - z₀.2 j| ≤ ‖z - z₀‖ := fun j => by
      have := norm_le_pi_norm ((z - z₀).2) j
      simpa [Real.norm_eq_abs] using this.trans (norm_snd_le (z - z₀))
    set q : ℕ → ℝ × (Fin d → ℝ) := fun k =>
      (z.1, fun j => if (j : ℕ) < k then z.2 j else z₀.2 j) with hq
    have hqd : q d = z := by
      ext j
      · rfl
      · simp [hq]
    have hq0 : q 0 = (z.1, z₀.2) := by
      ext j <;> simp [hq]
    -- the first step, in time
    have hstep0 : |u (q 0) - u z₀| ≤ C * ‖z - z₀‖ := by
      rw [hq0]
      have := abs_sub_le_of_hasDerivAt (g := fun s => u (s, z₀.2)) (g' := fun s => ut (s, z₀.2))
        (a := z₀.1) (b := z.1) (C := C) (fun s _ => hut (s, z₀.2)) fun s hs => by
          refine hCt _ (hmemK _ ?_ fun j => by simp)
          exact (abs_sub_le_abs_of_mem_uIcc hs).trans (ht.trans hz.le)
      exact this.trans (mul_le_mul_of_nonneg_left ht hC0)
    -- the steps in the coordinates `k < d`
    have hstep : ∀ k (hk : k < d), |u (q (k + 1)) - u (q k)| ≤ C * ‖z - z₀‖ := by
      intro k hk
      set i : Fin d := ⟨k, hk⟩
      set w : ℝ → ℝ × (Fin d → ℝ) := fun s => (z.1, Function.update (q k).2 i s) with hw
      have hw1 : w (z.2 i) = q (k + 1) := by
        ext j
        · rfl
        · by_cases hj : j = i
          · subst hj; simp [hw, hq, i]
          · have hjk : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
            simp only [hw, hq, Function.update_of_ne hj]
            by_cases hlt : (j : ℕ) < k
            · simp [hlt, show (j : ℕ) < k + 1 by omega]
            · simp [hlt, show ¬ (j : ℕ) < k + 1 by omega]
      have hw0 : w (z₀.2 i) = q k := by
        ext j
        · rfl
        · by_cases hj : j = i
          · subst hj; simp [hw, hq, i]
          · simp [hw, Function.update_of_ne hj]
      have hderiv : ∀ s, HasDerivAt (fun s => u (w s)) (ux i (w s)) s := fun s => by
        have := hux i (w s)
        simp only [hw, Function.update_idem, Function.update_self] at this
        exact this
      have hb := abs_sub_le_of_hasDerivAt (g := fun s => u (w s)) (g' := fun s => ux i (w s))
        (a := z₀.2 i) (b := z.2 i) (C := C) (fun s _ => hderiv s) fun s hs => by
          refine hCx i _ (hmemK _ (ht.trans hz.le) fun j => ?_)
          by_cases hj : j = i
          · subst hj
            simpa [hw] using (abs_sub_le_abs_of_mem_uIcc hs).trans ((hx _).trans hz.le)
          · simp only [hw, hq, Function.update_of_ne hj]
            split_ifs
            · exact (hx j).trans hz.le
            · simp
      rw [hw1, hw0] at hb
      exact hb.trans (mul_le_mul_of_nonneg_left (hx i) hC0)
    have htel : u z - u z₀ = (u (q 0) - u z₀) +
        ∑ k ∈ Finset.range d, (u (q (k + 1)) - u (q k)) := by
      rw [Finset.sum_range_sub (fun k => u (q k)), hqd]
      ring
    rw [htel]
    calc |(u (q 0) - u z₀) + ∑ k ∈ Finset.range d, (u (q (k + 1)) - u (q k))|
        ≤ |u (q 0) - u z₀| + ∑ k ∈ Finset.range d, |u (q (k + 1)) - u (q k)| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ C * ‖z - z₀‖ + ∑ k ∈ Finset.range d, C * ‖z - z₀‖ :=
          add_le_add hstep0 (Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk))
      _ = C * (d + 1) * ‖z - z₀‖ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  -- continuity at `z₀`
  rw [Metric.continuousAt_iff]
  intro ε hε
  set A : ℝ := C * (d + 1) + 1
  have hA : 0 < A := by positivity
  refine ⟨min 1 (ε / A), lt_min one_pos (div_pos hε hA), fun z hz => ?_⟩
  rw [dist_eq_norm] at hz
  have hz1 : ‖z - z₀‖ < 1 := hz.trans_le (min_le_left _ _)
  have hz2 : ‖z - z₀‖ < ε / A := hz.trans_le (min_le_right _ _)
  rw [Real.dist_eq]
  calc |u z - u z₀| ≤ C * (d + 1) * ‖z - z₀‖ := key z hz1
    _ ≤ A * ‖z - z₀‖ := by gcongr; linarith
    _ < A * (ε / A) := by gcongr
    _ = ε := by field_simp

/-- A continuous function that is `≥ 0` almost everywhere is `≥ 0` everywhere. -/
theorem nonneg_of_ae_nonneg_of_continuous {F : ℝ × (Fin d → ℝ) → ℝ} (hF : Continuous F)
    (h : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), 0 ≤ F z) (z : ℝ × (Fin d → ℝ)) :
    0 ≤ F z := by
  by_contra hz
  have hopen : IsOpen {w | F w < 0} := isOpen_lt hF continuous_const
  have hne : ({w | F w < 0} : Set _).Nonempty := ⟨z, lt_of_not_ge hz⟩
  have h0 : volume {w | F w < 0} = 0 := by
    rw [ae_iff] at h
    simpa only [not_le] using h
  exact hopen.measure_ne_zero volume hne h0

/-- **Krylov, Lemma 2.1.7 (p. 50)** in the coordinate-line form of the statement
`krylov_lemma_2_1_7`. -/
theorem krylov_lemma_2_1_7_coord (d : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
        BddAbove (Set.range u) →
        (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
        (∀ i (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
        (∀ i j (z : ℝ × (Fin d → ℝ)),
          HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z)
            (z.2 j)) →
        Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
        (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
          0 ≤ ut z + ∑ i, uxx i i z - lam * u z) →
        ∀ z, u z ≤ 0) ∧
    ∀ (u ut : ℝ × (Fin d → ℝ) → ℝ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℝ)
      (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ),
      (∃ C : ℝ, ∀ z, |u z| ≤ C) →
      (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
      (∀ i (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => u (z.1, Function.update z.2 i s)) (ux i z) (z.2 i)) →
      (∀ i j (z : ℝ × (Fin d → ℝ)),
        HasDerivAt (fun s : ℝ => ux i (z.1, Function.update z.2 j s)) (uxx i j z) (z.2 j)) →
      Continuous ut → (∀ i, Continuous (ux i)) → (∀ i j, Continuous (uxx i j)) →
      (∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
        ut z + ∑ i, uxx i i z - lam * u z = 0) →
      ∀ z, u z = 0 := by
  -- the line forms of the derivative hypotheses
  have hT : ∀ {u ut : ℝ × (Fin d → ℝ) → ℝ},
      (∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) →
      ∀ z, HasDerivAt (fun s : ℝ => u (z + s • dirT)) (ut z) 0 := by
    intro u ut h z
    have h1 : HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) (z.1 + 0) := by
      rw [add_zero]; exact h z
    simpa only [add_smul_dirT_eq] using h1.comp_const_add z.1 0
  have hX : ∀ {v w : ℝ × (Fin d → ℝ) → ℝ} (i : Fin d),
      (∀ z : ℝ × (Fin d → ℝ),
        HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (w z) (z.2 i)) →
      ∀ z, HasDerivAt (fun s : ℝ => v (z + s • dirX i)) (w z) 0 := by
    intro v w i h z
    have h1 : HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (w z)
        (z.2 i + 0) := by
      rw [add_zero]; exact h z
    simpa only [add_smul_dirX_eq] using h1.comp_const_add (z.2 i) 0
  have hcont : ∀ {u ut : ℝ × (Fin d → ℝ) → ℝ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℝ}
      {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ},
      Continuous u → Continuous ut → (∀ i j, Continuous (uxx i j)) →
      Continuous fun z => ut z + ∑ i, uxx i i z - lam * u z := by
    intro u ut ux uxx hu hct hcxx
    exact (hct.add (continuous_finsetSum _ fun i _ => hcxx i i)).sub
      (continuous_const.mul hu)
  refine ⟨fun u ut ux uxx hbdd hut hux huxx hct hcx hcxx hae z => ?_,
    fun u ut ux uxx hbdd hut hux huxx hct hcx hcxx hae z => ?_⟩
  · have hu := continuous_of_hasDerivAt_coord hut hux hct hcx
    exact krylov_lemma_2_1_7_line (ux := ux) (uxx := fun i => uxx i i) hlam hu hbdd (hT hut)
      (fun z i => hX i (hux i) z) (fun z i => hX i (huxx i i) z)
      (nonneg_of_ae_nonneg_of_continuous (hcont (ux := ux) hu hct hcxx) hae) z
  · have hu := continuous_of_hasDerivAt_coord hut hux hct hcx
    have hF := hcont (ux := ux) hu hct hcxx
    have heq : ∀ z, ut z + ∑ i, uxx i i z - lam * u z = 0 := by
      have := (Continuous.ae_eq_iff_eq volume hF continuous_const).1 hae
      exact fun z => congrFun this z
    exact krylov_lemma_2_1_7_eq_zero (ux := ux) (uxx := fun i => uxx i i) hlam hu hbdd (hT hut)
      (fun z i => hX i (hux i) z) (fun z i => hX i (huxx i i) z) heq z

end ReactionDiffusionLib.Krylov

end
