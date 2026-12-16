/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.DissipAlg

/-!
# The `L_p` dissipativity of `∂_t + L`: the slice inequalities

Infrastructure for Krylov, GSM 96, proof of Theorem 4.3.8 (p. 110, estimate (9)). For a function
`v ∈ C^{1,2}(Ω̄)`, `Ω = ℝ^{d+1}_T`, vanishing for large `|t| + |x|`, `ε > 0`, `1 < p` and the
weight `w = (|v|² + ε)^{(p−2)/2}`:

* `space_slice_nonpos`: for `t > T` and every nonnegative matrix `A`,
  `∫_{ℝ^d} w ⟨v, A^{ij} v_{x^ix^j}⟩ dx ≤ 0` (integration by parts in `x^j`, and the sign of
  `A^{ij}⟨v_{x^i}, D_j(w v)⟩`, `quad_inner_nonneg`);
* `time_slice_nonpos`: for every `x`, `∫_{t > T} w ⟨v, v_t⟩ dt ≤ 0`, since
  `w⟨v, v_t⟩ = ∂_t (|v|² + ε)^{p/2}/p` and `(|v|² + ε)^{p/2}/p ≥ ε^{p/2}/p`, its value for
  large `t`.

`⟨·,·⟩` is the real inner product of `ℂ`, `⟨a, b⟩ = Re(ā b)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- A bounded a.e.-strongly measurable function on `s` vanishing on `s \ K`, `K` compact, is
integrable on `s`. -/
theorem integrableOn_of_bound_of_compact {X E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup E] {s K : Set X} (hs : MeasurableSet s) (hK : IsCompact K) {F : X → E}
    (hF : AEStronglyMeasurable F (μ.restrict s)) {C : ℝ} (hC : ∀ x ∈ s, ‖F x‖ ≤ C)
    (hK' : ∀ x ∈ s, x ∉ K → F x = 0) : IntegrableOn F s μ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hg : Integrable (K.indicator fun _ => C) (μ.restrict s) :=
    ((integrableOn_const hK.measure_lt_top.ne).integrable_indicator hKm).mono_measure
      Measure.restrict_le_self
  refine hg.mono' hF (ae_restrict_of_forall_mem hs fun x hx => ?_)
  by_cases hxK : x ∈ K
  · rw [indicator_of_mem hxK]; exact hC x hx
  · rw [indicator_of_notMem hxK, hK' x hx hxK, norm_zero]

/-- `W^q ≤ ε^q + M^q` for `0 < ε ≤ W ≤ M`. -/
theorem rpow_le_add_of_mem {ε W M q : ℝ} (hε : 0 < ε) (h1 : ε ≤ W) (h2 : W ≤ M) :
    W ^ q ≤ ε ^ q + M ^ q := by
  have hW : 0 < W := hε.trans_le h1
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.rpow_le_rpow hW.le h2 hq).trans (le_add_of_nonneg_left (by positivity))
  · exact (Real.rpow_le_rpow_of_nonpos hε h1 hq.le).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg (hW.le.trans h2) q))

/-- `ℝ^{d+1}_T` is the union of an increasing sequence of half-spaces `(s_n, ∞)`, `s_n > T`. -/
theorem exists_halfLine_exhaust (T : WithBot ℝ) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ halfLine T) ∧ Monotone (fun n => Ioi (s n)) ∧
      ⋃ n, Ioi (s n) = halfLine T := by
  induction T with
  | bot =>
    refine ⟨fun n => -(n : ℝ), fun n => WithBot.bot_lt_coe _, fun m n hmn => ?_, ?_⟩
    · exact Ioi_subset_Ioi (by simpa using hmn)
    · ext t
      simp only [mem_iUnion, mem_Ioi, halfLine, WithBot.bot_lt_coe, mem_ofPred_eq, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (-t)
      exact ⟨n, by linarith⟩
  | coe T0 =>
    refine ⟨fun n => T0 + 1 / ((n : ℝ) + 1), fun n => ?_, fun m n hmn => ?_, ?_⟩
    · simp only [halfLine, mem_ofPred_eq, WithBot.coe_lt_coe]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · refine Ioi_subset_Ioi ?_
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmn)
      linarith
    · ext t
      simp only [mem_iUnion, mem_Ioi, halfLine, mem_ofPred_eq, WithBot.coe_lt_coe]
      constructor
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
        exact ⟨n, by linarith⟩

section Witness

variable {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}

theorem _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.exists_bound
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ halfSpace d T, ‖v z‖ ≤ C ∧ ‖vt z‖ ≤ C ∧ (∀ i, ‖vx i z‖ ≤ C) ∧
      ∀ i j, ‖vxx i j z‖ ≤ C := by
  obtain ⟨⟨C1, h1⟩, -, -⟩ := hv.2.2.2.1
  obtain ⟨⟨C2, h2⟩, -, -⟩ := hv.2.2.2.2.1
  choose C3 h3 using fun i => (hv.2.2.2.2.2.1 i).1
  choose C4 h4 using fun i j => (hv.2.2.2.2.2.2 i j).1
  have s3 : ∀ i, |C3 i| ≤ ∑ i, |C3 i| := fun i =>
    Finset.single_le_sum (f := fun i => |C3 i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have s4 : ∀ i j, |C4 i j| ≤ ∑ i, ∑ j, |C4 i j| := fun i j =>
    (Finset.single_le_sum (f := fun j => |C4 i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |C4 i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have n3 : 0 ≤ ∑ i, |C3 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have n4 : 0 ≤ ∑ i, ∑ j, |C4 i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|C1| + |C2| + ∑ i, |C3 i| + ∑ i, ∑ j, |C4 i j|, by positivity,
    fun z hz => ⟨?_, ?_, fun i => ?_, fun i j => ?_⟩⟩
  · linarith [h1 z hz, le_abs_self C1, abs_nonneg C2]
  · linarith [h2 z hz, le_abs_self C2, abs_nonneg C1]
  · linarith [h3 i z hz, le_abs_self (C3 i), s3 i, abs_nonneg C1, abs_nonneg C2]
  · linarith [h4 i j z hz, le_abs_self (C4 i j), s4 i j, abs_nonneg C1, abs_nonneg C2]

theorem continuous_slice {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContinuousOn g (halfSpace d T))
    {t : ℝ} (ht : t ∈ halfLine T) : Continuous fun x : Fin d → ℝ => g (t, x) :=
  hg.comp_continuous (by fun_prop) fun _ => ht

/-- The identity behind the sign of `A^{ij}⟨ξ_i, D_j(w v)⟩`. -/
theorem sum_inner_wgt_eq (A : Matrix (Fin d) (Fin d) ℝ) (η : ℂ) (ξ : Fin d → ℂ) {W p : ℝ}
    (hW : 0 < W) :
    ∑ i, ∑ j, inner ℝ ((A i j : ℂ) * ξ i) (W ^ ((p - 2) / 2) • ξ j +
        ((p - 2) / 2 * W ^ ((p - 2) / 2 - 1) * (2 * inner ℝ η (ξ j))) • η) =
      W ^ ((p - 2) / 2 - 1) * (W * (∑ i, ∑ j, A i j * inner ℝ (ξ i) (ξ j)) +
        (p - 2) * ∑ i, ∑ j, A i j * inner ℝ η (ξ i) * inner ℝ η (ξ j)) := by
  have hq : W ^ ((p - 2) / 2) = W ^ ((p - 2) / 2 - 1) * W := by
    rw [Real.rpow_sub_one hW.ne']; field_simp
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.real_smul, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_left, real_inner_comm (ξ i) η, hq]
  ring

variable {R : ℝ}

/-- **The space slice.** For `t > T` and a nonnegative matrix `A`,
`∫_{ℝ^d} (|v|² + ε)^{(p−2)/2} ⟨v, A^{ij} v_{x^ix^j}⟩ dx ≤ 0`. -/
theorem space_slice_nonpos (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx)
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 1 < p)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
    {t : ℝ} (ht : t ∈ halfLine T) :
    ∫ x, (‖v (t, x)‖ ^ 2 + ε) ^ ((p - 2) / 2) *
      inner ℝ (v (t, x)) (∑ i, ∑ j, (A i j : ℂ) * vxx i j (t, x)) ≤ 0 := by
  set q := (p - 2) / 2
  set W : (Fin d → ℝ) → ℝ := fun x => ‖v (t, x)‖ ^ 2 + ε
  have hW : ∀ x, 0 < W x := fun x => by positivity
  have hmem : ∀ x : Fin d → ℝ, (t, x) ∈ halfSpace d T := fun _ => ht
  have cv : Continuous fun x => v (t, x) := continuous_slice hv.2.2.2.1.2.1 ht
  have cvx : ∀ i, Continuous fun x => vx i (t, x) := fun i =>
    continuous_slice (hv.2.2.2.2.2.1 i).2.1 ht
  have cvxx : ∀ i j, Continuous fun x => vxx i j (t, x) := fun i j =>
    continuous_slice (hv.2.2.2.2.2.2 i j).2.1 ht
  have cW : Continuous W := (cv.norm.pow 2).add continuous_const
  have cWq : ∀ r : ℝ, Continuous fun x => W x ^ r := fun r =>
    cW.rpow_const fun x => Or.inl (hW x).ne'
  -- vanishing outside the ball of radius `R`
  set K : Set (Fin d → ℝ) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hout : ∀ x, x ∉ K → R < |(t, x).1| + ‖(t, x).2‖ := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx.trans_le (le_add_of_nonneg_left (abs_nonneg t))
  have v0 : ∀ x, x ∉ K → v (t, x) = 0 := fun x hx => hR _ (hout x hx)
  have vx0 : ∀ i x, x ∉ K → vx i (t, x) = 0 := fun i x hx =>
    hv.vx_eq_zero hR i (hmem x) (hout x hx)
  have vxx0 : ∀ i j x, x ∉ K → vxx i j (t, x) = 0 := fun i j x hx =>
    hv.vxx_eq_zero hR i j (hmem x) (hout x hx)
  have hcs : ∀ F : (Fin d → ℝ) → ℝ, Continuous F → (∀ x, x ∉ K → F x = 0) →
      Integrable F volume := fun F hF h0 =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.intro hK h0)
  -- the functions and their derivatives along `e_j`
  set f : Fin d → Fin d → (Fin d → ℝ) → ℂ := fun i j x => (A i j : ℂ) * vx i (t, x)
  set f' : Fin d → Fin d → (Fin d → ℝ) → ℂ := fun i j x => (A i j : ℂ) * vxx i j (t, x)
  set g : (Fin d → ℝ) → ℂ := fun x => W x ^ q • v (t, x)
  set g' : Fin d → (Fin d → ℝ) → ℂ := fun j x => W x ^ q • vx j (t, x) +
    (q * W x ^ (q - 1) * (2 * inner ℝ (v (t, x)) (vx j (t, x)))) • v (t, x)
  have hf : ∀ i j x, HasLineDerivAt ℝ (f i j) (f' i j x) x (Pi.single j 1) := fun i j x =>
    (hasDerivAt_dir_coord (f := fun y => vx i (t, y)) j (hv.2.2.1 i j (t, x) (hmem x))).const_mul
      (A i j : ℂ)
  have hg : ∀ j x, HasLineDerivAt ℝ g (g' j x) x (Pi.single j 1) := fun j x => by
    have hφ := hasDerivAt_dir_coord (f := fun y => v (t, y)) j (hv.2.1 j (t, x) (hmem x))
    have h := hasDerivAt_wgt_smul hφ hε q
    simp only [zero_smul, add_zero] at h
    exact h
  have cf : ∀ i j, Continuous (f i j) := fun i j => continuous_const.mul (cvx i)
  have cf' : ∀ i j, Continuous (f' i j) := fun i j => continuous_const.mul (cvxx i j)
  have cg : Continuous g := (cWq q).smul cv
  have cg' : ∀ j, Continuous (g' j) := fun j => ((cWq q).smul (cvx j)).add
    (((continuous_const.mul (cWq (q - 1))).mul (continuous_const.mul (cv.inner (cvx j)))).smul cv)
  have hIBP : ∀ i j, ∫ x, inner ℝ (f i j x) (g' j x) = -∫ x, inner ℝ (f' i j x) (g x) := by
    intro i j
    have i1 : Integrable (fun x => innerSL ℝ (f' i j x) (g x)) volume := by
      simp only [innerSL_apply_apply]
      refine hcs _ ((cf' i j).inner cg) fun x hx => ?_
      simp [f', g, vxx0 i j x hx]
    have i2 : Integrable (fun x => innerSL ℝ (f i j x) (g' j x)) volume := by
      simp only [innerSL_apply_apply]
      refine hcs _ ((cf i j).inner (cg' j)) fun x hx => ?_
      simp [f, vx0 i x hx]
    have i3 : Integrable (fun x => innerSL ℝ (f i j x) (g x)) volume := by
      simp only [innerSL_apply_apply]
      refine hcs _ ((cf i j).inner cg) fun x hx => ?_
      simp [f, vx0 i x hx]
    have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := innerSL ℝ)
      i1 i2 i3 (fun x _ => hf i j x) (fun x _ => hg j x)
    exact this
  -- rewrite the integrand as a sum
  have hsum : ∀ x, W x ^ q * inner ℝ (v (t, x)) (∑ i, ∑ j, (A i j : ℂ) * vxx i j (t, x)) =
      ∑ i, ∑ j, inner ℝ (f' i j x) (g x) := fun x => by
    simp only [inner_sum, Finset.mul_sum, f', g, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm]
  have hint : ∀ i j, Integrable (fun x => inner ℝ (f' i j x) (g x)) volume := fun i j =>
    hcs _ ((cf' i j).inner cg) fun x hx => by simp [f', g, vxx0 i j x hx]
  have hint' : ∀ i j, Integrable (fun x => inner ℝ (f i j x) (g' j x)) volume := fun i j =>
    hcs _ ((cf i j).inner (cg' j)) fun x hx => by simp [f, vx0 i x hx]
  change ∫ x, W x ^ q * inner ℝ (v (t, x)) (∑ i, ∑ j, (A i j : ℂ) * vxx i j (t, x)) ≤ 0
  simp_rw [hsum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_finsetSum _ fun j _ => hint _ j]
  have e : ∑ i, ∑ j, ∫ x, inner ℝ (f' i j x) (g x) =
      -∫ x, ∑ i, ∑ j, inner ℝ (f i j x) (g' j x) := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint' i j]
    simp_rw [integral_finsetSum _ fun j _ => hint' _ j]
    simp only [hIBP, Finset.sum_neg_distrib, neg_neg]
  rw [e, neg_nonpos]
  refine integral_nonneg fun x => ?_
  have h := sum_inner_wgt_eq A (v (t, x)) (fun j => vx j (t, x)) (p := p) (hW x)
  simp only [f, g']
  rw [h]
  exact mul_nonneg (Real.rpow_nonneg (hW x).le _)
    (quad_inner_nonneg A hA _ _ (le_add_of_nonneg_right hε.le) hp)

/-- **The time slice.** For every `x`, `∫_{t > T} (|v|² + ε)^{(p−2)/2} ⟨v, v_t⟩ dt ≤ 0`. -/
theorem time_slice_nonpos (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx)
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 0 < p)
    (x : Fin d → ℝ) :
    ∫ t in halfLine T, (‖v (t, x)‖ ^ 2 + ε) ^ ((p - 2) / 2) * inner ℝ (v (t, x)) (vt (t, x)) ≤
      0 := by
  obtain ⟨C, hC0, hC⟩ := hv.exists_bound
  set F : ℝ → ℝ := fun t => (‖v (t, x)‖ ^ 2 + ε) ^ ((p - 2) / 2) * inner ℝ (v (t, x)) (vt (t, x))
  set Ψ : ℝ → ℝ := fun t => (‖v (t, x)‖ ^ 2 + ε) ^ (p / 2) / p
  have hmem : ∀ t ∈ halfLine T, (t, x) ∈ halfSpace d T := fun _ ht => ht
  have hderiv : ∀ t ∈ halfLine T, HasDerivAt Ψ (F t) t := fun t ht =>
    hasDerivAt_psi (hv.1 (t, x) (hmem t ht)) hε hp
  have hup : ∀ t0 ∈ halfLine T, ∀ t, t0 < t → t ∈ halfLine T := fun t0 ht0 t ht =>
    lt_trans ht0 (WithBot.coe_lt_coe.2 ht)
  have hcont : ContinuousOn F (halfLine T) := by
    have c1 : ContinuousOn (fun t : ℝ => v (t, x)) (halfLine T) :=
      hv.2.2.2.1.2.1.comp (by fun_prop) fun t ht => hmem t ht
    have c2 : ContinuousOn (fun t : ℝ => vt (t, x)) (halfLine T) :=
      hv.2.2.2.2.1.2.1.comp (by fun_prop) fun t ht => hmem t ht
    refine ((c1.norm.pow 2).add continuousOn_const |>.rpow_const fun t _ => Or.inl ?_).mul
      (c1.inner c2)
    exact (add_pos_of_nonneg_of_pos (sq_nonneg _) hε).ne'
  have hzero : ∀ t, R < |t| → F t = 0 := fun t ht => by
    have : v (t, x) = 0 := hR _ (ht.trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    simp [F, this]
  have hint : IntegrableOn F (halfLine T) := by
    refine integrableOn_of_bound_of_compact (isOpen_halfLine T).measurableSet
      (isCompact_Icc (a := -R) (b := R))
      (hcont.aestronglyMeasurable (isOpen_halfLine T).measurableSet)
      (C := (ε ^ ((p - 2) / 2) + (C ^ 2 + ε) ^ ((p - 2) / 2)) * (C * C)) (fun t ht => ?_)
      fun t _ ht => hzero t ?_
    · obtain ⟨h1, h2, -, -⟩ := hC _ (hmem t ht)
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      refine mul_le_mul (rpow_le_add_of_mem hε (le_add_of_nonneg_left (by positivity))
        (by gcongr)) ((norm_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hC0))
        (norm_nonneg _) (by positivity)
    · rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact (by linarith : R < -t).trans_le (neg_le_abs t)
      · exact h.trans_le (le_abs_self t)
  have hstep : ∀ t0 ∈ halfLine T, ∫ t in Ioi t0, F t ≤ 0 := by
    intro t0 ht0
    have htend : Tendsto Ψ atTop (𝓝 (ε ^ (p / 2) / p)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (max R 0)] with t ht
      have : v (t, x) = 0 := hR _ ((le_max_left R 0).trans_lt (ht.trans_le (le_abs_self t))
        |>.trans_le (le_add_of_nonneg_right (norm_nonneg _)))
      simp [Ψ, this]
    have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := Ψ) (f' := F) (a := t0)
      (hderiv t0 ht0).continuousAt.continuousWithinAt
      (fun t ht => hderiv t (hup t0 ht0 t ht)) (hint.mono_set fun t ht => hup t0 ht0 t ht) htend
    rw [h, sub_nonpos]
    exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hε.le
      (le_add_of_nonneg_left (by positivity)) (by positivity)) hp.le
  obtain ⟨s, hs, hmono, hU⟩ := exists_halfLine_exhaust T
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := F)
    (fun n => measurableSet_Ioi) hmono (by rw [hU]; exact hint)
  rw [hU] at hlim
  exact le_of_tendsto' hlim fun n => hstep (s n) (hs n)

end Witness

end ReactionDiffusionLib.Krylov.Ch04b

end
