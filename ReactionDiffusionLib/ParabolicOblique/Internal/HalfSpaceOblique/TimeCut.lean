/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.BoundaryCutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.DistUniqT

/-!
# Cutting off in time: from `ℝ^{n+1}_T` to `ℝ^{n+1}`

Our own lemma. Let `ζ(t) = η((t − T)/ε)` (`η = cutη`), so `ζ = 0` for `t ≤ T + ε` and `ζ = 1`
for `t ≥ T + 2ε`. For `u ∈ W^{1,2}_p(ℝ^{n+1}_T)`, `p ≥ 1`, the function `ζ u` extended by zero
for `t ≤ T` is in `W^{1,2}_p(ℝ^{n+1})`, with derivatives `ζ u_t + ζ′ u`, `ζ D_i u`, `ζ D_iD_j u`
(extended by zero) (`isW12pSobolev_tcut`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal ContDiff

variable {n : ℕ}

/-- The time cut-off `ζ(t) = η((t − T)/ε)`. -/
noncomputable def timeCut (T ε : ℝ) (t : ℝ) : ℝ := cutη ((t - T) / ε)

/-- Its derivative. -/
noncomputable def timeCut' (T ε : ℝ) (t : ℝ) : ℝ := deriv cutη ((t - T) / ε) * ε⁻¹

theorem hasDerivAt_timeCut (T ε t : ℝ) : HasDerivAt (timeCut T ε) (timeCut' T ε t) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s - T) / ε) ε⁻¹ t := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id t).sub_const T).div_const ε
  exact ((contDiff_cutη.differentiable (by simp)) _).hasDerivAt.comp t h1

theorem continuous_timeCut (T ε : ℝ) : Continuous (timeCut T ε) :=
  contDiff_cutη.continuous.comp ((continuous_id.sub continuous_const).div_const ε)

theorem continuous_timeCut' (T ε : ℝ) : Continuous (timeCut' T ε) :=
  ((contDiff_cutη.continuous_deriv (by simp)).comp
    ((continuous_id.sub continuous_const).div_const ε)).mul continuous_const

theorem timeCut_of_le {T ε t : ℝ} (hε : 0 < ε) (ht : t ≤ T + ε) : timeCut T ε t = 0 :=
  cutη_of_le (by rw [div_le_one hε]; linarith)

theorem timeCut_of_ge {T ε t : ℝ} (hε : 0 < ε) (ht : T + 2 * ε ≤ t) : timeCut T ε t = 1 :=
  cutη_of_ge (by rw [le_div_iff₀ hε]; linarith)

theorem timeCut'_of_lt {T ε t : ℝ} (hε : 0 < ε) (ht : t < T + ε) : timeCut' T ε t = 0 := by
  unfold timeCut'
  rw [deriv_cutη_eq_zero (Or.inl (by rw [div_lt_one hε]; linarith)), zero_mul]

theorem abs_timeCut_le (T ε t : ℝ) : |timeCut T ε t| ≤ 1 := by
  have h0 := Real.smoothTransition.nonneg ((t - T) / ε - 1)
  have h1 := Real.smoothTransition.le_one ((t - T) / ε - 1)
  rw [abs_le]; constructor <;> simp only [timeCut, cutη] <;> linarith

theorem exists_bound_timeCut' (T ε : ℝ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |timeCut' T ε t| ≤ B := by
  obtain ⟨M, hM⟩ := exists_bound_deriv_cutη
  refine ⟨M * |ε⁻¹|, mul_nonneg ((abs_nonneg _).trans (hM 0)) (abs_nonneg _), fun t => ?_⟩
  unfold timeCut'
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

/-- `(c g)` on `ℝ^{n+1}_T`, extended by zero. -/
noncomputable def tcut (T : ℝ) (c : ℝ → ℝ) (g : ℝ × (Fin n → ℝ) → ℂ) : ℝ × (Fin n → ℝ) → ℂ :=
  (halfSpace n (T : WithBot ℝ)).indicator fun z => (c z.1 : ℂ) * g z

theorem tcut_of_mem {T : ℝ} {c : ℝ → ℝ} {g : ℝ × (Fin n → ℝ) → ℂ} {z : ℝ × (Fin n → ℝ)}
    (hz : T < z.1) : tcut T c g z = (c z.1 : ℂ) * g z :=
  indicator_of_mem (mem_halfSpace_coe.2 hz) _

theorem tcut_of_not {T : ℝ} {c : ℝ → ℝ} {g : ℝ × (Fin n → ℝ) → ℂ} {z : ℝ × (Fin n → ℝ)}
    (hz : z.1 ≤ T) : tcut T c g z = 0 :=
  indicator_of_notMem (fun h => absurd (mem_halfSpace_coe.1 h) (not_lt.2 hz)) _

theorem tcut_eq_zero {T ε : ℝ} {c : ℝ → ℝ} (hc : ∀ t, t < T + ε → c t = 0)
    {g : ℝ × (Fin n → ℝ) → ℂ} {z : ℝ × (Fin n → ℝ)} (hz : z.1 < T + ε) : tcut T c g z = 0 := by
  by_cases h : T < z.1
  · rw [tcut_of_mem h, hc _ hz]; simp
  · exact tcut_of_not (not_lt.1 h)

theorem tcut_eventually_zero {T ε : ℝ} {c : ℝ → ℝ}
    (hc : ∀ t, t < T + ε → c t = 0) {g : ℝ × (Fin n → ℝ) → ℂ} {z : ℝ × (Fin n → ℝ)}
    (hz : z.1 < T + ε) : tcut T c g =ᶠ[𝓝 z] 0 :=
  Filter.eventually_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hz)
    fun _ hw => tcut_eq_zero hc hw

theorem tcut_eventually_mul {T : ℝ} {c : ℝ → ℝ} {g : ℝ × (Fin n → ℝ) → ℂ}
    {z : ℝ × (Fin n → ℝ)} (hz : T < z.1) :
    tcut T c g =ᶠ[𝓝 z] fun w => (c w.1 : ℂ) * g w :=
  Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
    fun _ hw => tcut_of_mem hw

/-- Bounded continuous functions on `ℝ^{n+1}_T` times a cut-off. -/
theorem isBddCont_tcut {T ε : ℝ} (hε : 0 < ε) {c : ℝ → ℝ} (hc : Continuous c)
    (hc0 : ∀ t, t < T + ε → c t = 0) {B : ℝ} (hcB : ∀ t, |c t| ≤ B)
    {g : ℝ × (Fin n → ℝ) → ℂ} (hg : IsBddContExtendsToClosure (halfSpace n (T : WithBot ℝ)) g) :
    IsBddContExtendsToClosure univ (tcut T c g) := by
  obtain ⟨⟨C, hC⟩, hgc, -⟩ := hg
  have hB : 0 ≤ B := (abs_nonneg _).trans (hcB 0)
  have hcont : Continuous (tcut T c g) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.1 < T + ε
    · exact (continuousAt_const.congr (tcut_eventually_zero hc0 hz).symm)
    · have hz' : T < z.1 := by linarith [not_lt.1 hz]
      refine ContinuousAt.congr ?_ (tcut_eventually_mul hz').symm
      have hgz : ContinuousAt g z := hgc.continuousAt
        ((isOpen_halfSpace n _).mem_nhds (mem_halfSpace_coe.2 hz'))
      exact ((Complex.continuous_ofReal.comp (hc.comp continuous_fst)).continuousAt).mul hgz
  refine ⟨⟨B * max C 0, fun z _ => ?_⟩, hcont.continuousOn, tcut T c g,
    hcont.continuousOn, fun _ _ => rfl⟩
  by_cases hz : T < z.1
  · rw [tcut_of_mem hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hcB _) ((hC z (mem_halfSpace_coe.2 hz)).trans (le_max_left _ _))
      (norm_nonneg _) hB
  · rw [tcut_of_not (not_lt.1 hz), norm_zero]
    exact mul_nonneg hB (le_max_right _ _)

/-- `L_p` bound for `tcut`. -/
theorem eLpNorm_tcut_le {p : ℝ≥0∞} (T : ℝ) {c : ℝ → ℝ} {B : ℝ} (hcB : ∀ t, |c t| ≤ B)
    {c' : Continuous c} {g : ℝ × (Fin n → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace n (T : WithBot ℝ)))) :
    eLpNorm (tcut T c g) p volume ≤
      ENNReal.ofReal B * eLpNorm g p (volume.restrict (halfSpace n (T : WithBot ℝ))) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hcB 0)
  rw [tcut, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_halfSpace_coe T).nullMeasurableSet]
  have h : ∀ z, ‖(c z.1 : ℂ) * g z‖ ≤ ‖((B : ℂ) • g) z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hcB _) (norm_nonneg _)
  have hm := (Complex.continuous_ofReal.comp (c'.comp continuous_fst)).aestronglyMeasurable.mul hg
  refine (eLpNorm_mono hm h).trans (le_of_eq ?_)
  rw [eLpNorm_const_smul]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]

theorem memLp_tcut {p : ℝ≥0∞} (T : ℝ) {c : ℝ → ℝ} (hc : Continuous c) {B : ℝ}
    (hcB : ∀ t, |c t| ≤ B) {g : ℝ × (Fin n → ℝ) → ℂ}
    (hg : MemLp g p (volume.restrict (halfSpace n (T : WithBot ℝ)))) :
    MemLp (tcut T c g) p volume := by
  have hl : eLpNorm (tcut T c g) p volume < ⊤ :=
    (eLpNorm_tcut_le T hcB (c' := hc) hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)
  exact hl

theorem tcut_sub (T : ℝ) (c : ℝ → ℝ) (f g : ℝ × (Fin n → ℝ) → ℂ) :
    tcut T c f - tcut T c g = tcut T c (f - g) := by
  funext z
  by_cases hz : T < z.1
  · simp [tcut_of_mem hz, mul_sub]
  · simp [tcut_of_not (not_lt.1 hz)]

theorem tcut_add (T : ℝ) (c : ℝ → ℝ) (f g : ℝ × (Fin n → ℝ) → ℂ) :
    tcut T c f + tcut T c g = tcut T c (f + g) := by
  funext z
  by_cases hz : T < z.1
  · simp [tcut_of_mem hz, mul_add]
  · simp [tcut_of_not (not_lt.1 hz)]

/-- **The cut-off witness.** -/
theorem isC12BarWitness_tcut {T ε : ℝ} (hε : 0 < ε) {v vt : ℝ × (Fin n → ℝ) → ℂ}
    {vx : Fin n → ℝ × (Fin n → ℝ) → ℂ} {vxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hv : IsC12BarWitness (halfSpace n (T : WithBot ℝ)) v vt vx vxx) :
    IsC12BarWitness univ (tcut T (timeCut T ε) v)
      (tcut T (timeCut T ε) vt + tcut T (timeCut' T ε) v)
      (fun i => tcut T (timeCut T ε) (vx i)) (fun i j => tcut T (timeCut T ε) (vxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  have hc0 : ∀ t, t < T + ε → timeCut T ε t = 0 := fun t ht => timeCut_of_le hε ht.le
  have hc0' : ∀ t, t < T + ε → timeCut' T ε t = 0 := fun t ht => timeCut'_of_lt hε ht
  obtain ⟨B, -, hB⟩ := exists_bound_timeCut' T ε
  -- derivative along a space line at fixed time
  have hspace : ∀ {g gx : ℝ × (Fin n → ℝ) → ℂ} (i : Fin n),
      (∀ z ∈ halfSpace n (T : WithBot ℝ),
        HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx z) (z.2 i)) →
      ∀ z, HasDerivAt (fun s : ℝ => tcut T (timeCut T ε) g (z.1, Function.update z.2 i s))
        (tcut T (timeCut T ε) gx z) (z.2 i) := fun {g gx} i hg z => by
    by_cases hz : T < z.1
    · have e : (fun s : ℝ => tcut T (timeCut T ε) g (z.1, Function.update z.2 i s)) =
          fun s => (timeCut T ε z.1 : ℂ) * g (z.1, Function.update z.2 i s) := by
        funext s; exact tcut_of_mem (show T < (z.1, Function.update z.2 i s).1 from hz)
      rw [e, tcut_of_mem hz]
      exact (hg z (mem_halfSpace_coe.2 hz)).const_mul _
    · have e : (fun s : ℝ => tcut T (timeCut T ε) g (z.1, Function.update z.2 i s)) =
          fun _ => 0 := by
        funext s; exact tcut_of_not (show (z.1, Function.update z.2 i s).1 ≤ T from not_lt.1 hz)
      rw [e, tcut_of_not (not_lt.1 hz)]
      exact hasDerivAt_const _ _
  refine ⟨fun z _ => ?_, fun i z _ => hspace i (h2 i) z,
    fun i j z _ => hspace j (h3 i j) z, isBddCont_tcut hε (continuous_timeCut T ε) hc0
      (abs_timeCut_le T ε) h4,
    (isBddCont_tcut hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) h5).add
      (isBddCont_tcut hε (continuous_timeCut' T ε) hc0' hB h4),
    fun i => isBddCont_tcut hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) (h6 i),
    fun i j => isBddCont_tcut hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) (h7 i j)⟩
  -- the time derivative
  by_cases hz : z.1 < T + ε
  · have e : (fun s : ℝ => tcut T (timeCut T ε) v (s, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hz) fun s hs =>
        tcut_eq_zero hc0 (show (s, z.2).1 < T + ε from hs)
    have hr : (tcut T (timeCut T ε) vt + tcut T (timeCut' T ε) v) z = 0 := by
      rw [Pi.add_apply, tcut_eq_zero hc0 hz, tcut_eq_zero hc0' hz, add_zero]
    rw [hr]
    exact (hasDerivAt_const _ _).congr_of_eventuallyEq e
  · have hz' : T < z.1 := by linarith [not_lt.1 hz]
    have e : (fun s : ℝ => tcut T (timeCut T ε) v (s, z.2)) =ᶠ[𝓝 z.1]
        fun s => (timeCut T ε s : ℂ) * v (s, z.2) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hz') fun s hs =>
        tcut_of_mem (show T < (s, z.2).1 from hs)
    have hr : (tcut T (timeCut T ε) vt + tcut T (timeCut' T ε) v) z =
        (timeCut' T ε z.1 : ℂ) * v z + (timeCut T ε z.1 : ℂ) * vt z := by
      rw [Pi.add_apply, tcut_of_mem hz', tcut_of_mem hz']; ring
    rw [hr]
    have hd := ((hasDerivAt_timeCut T ε z.1).ofReal_comp).mul
      (h1 z (mem_halfSpace_coe.2 hz'))
    exact hd.congr_of_eventuallyEq e

/-- **`ζ u ∈ W^{1,2}_p(ℝ^{n+1})`.** -/
theorem isW12pSobolev_tcut {p : ℝ≥0∞} {T ε : ℝ} (hε : 0 < ε) {u ut : ℝ × (Fin n → ℝ) → ℂ}
    {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ} {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace n (T : WithBot ℝ)) u ut ux uxx) :
    IsW12pSobolev p univ (tcut T (timeCut T ε) u)
      (tcut T (timeCut T ε) ut + tcut T (timeCut' T ε) u)
      (fun i => tcut T (timeCut T ε) (ux i)) (fun i j => tcut T (timeCut T ε) (uxx i j)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  obtain ⟨B, -, hB⟩ := exists_bound_timeCut' T ε
  have hcz := continuous_timeCut T ε
  have hcz' := continuous_timeCut' T ε
  have hb1 := abs_timeCut_le T ε
  have M : ∀ {c : ℝ → ℝ} {C : ℝ}, Continuous c → (∀ t, |c t| ≤ C) →
      ∀ {g : ℝ × (Fin n → ℝ) → ℂ}, MemLp g p (volume.restrict (halfSpace n (T : WithBot ℝ))) →
      MemLp (tcut T c g) p (volume.restrict univ) := fun hc hC _ hg => by
    rw [Measure.restrict_univ]; exact memLp_tcut T hc hC hg
  have L : ∀ {c : ℝ → ℝ} {C : ℝ}, Continuous c → (∀ t, |c t| ≤ C) →
      ∀ {g : ℕ → ℝ × (Fin n → ℝ) → ℂ} {G : ℝ × (Fin n → ℝ) → ℂ},
      (∀ m, MemLp (g m) p (volume.restrict (halfSpace n (T : WithBot ℝ)))) →
      MemLp G p (volume.restrict (halfSpace n (T : WithBot ℝ))) →
      Tendsto (fun m => eLpNorm (g m - G) p (volume.restrict (halfSpace n (T : WithBot ℝ))))
        atTop (𝓝 0) →
      Tendsto (fun m => eLpNorm (tcut T c (g m) - tcut T c G) p (volume.restrict univ))
        atTop (𝓝 0) := fun {c C} hc hC {g G} hg hG h => by
    rw [Measure.restrict_univ]
    have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun m => ?_
    rw [tcut_sub]
    exact eLpNorm_tcut_le T hC (c' := hc)
      ((hg m).aestronglyMeasurable.sub hG.aestronglyMeasurable)
  refine ⟨M hcz hb1 hu1, (M hcz hb1 hu2).add (M hcz' hB hu1), fun i => M hcz hb1 (hu3 i),
    fun i j => M hcz hb1 (hu4 i j), fun m => tcut T (timeCut T ε) (v m),
    fun m => tcut T (timeCut T ε) (vt m) + tcut T (timeCut' T ε) (v m),
    fun m i => tcut T (timeCut T ε) (vx m i), fun m i j => tcut T (timeCut T ε) (vxx m i j),
    fun m => isC12BarWitness_tcut hε (hv m), fun m => ⟨M hcz hb1 (hvL m).1,
      (M hcz hb1 (hvL m).2.1).add (M hcz' hB (hvL m).1), fun i => M hcz hb1 ((hvL m).2.2.1 i),
      fun i j => M hcz hb1 ((hvL m).2.2.2 i j)⟩,
    L hcz hb1 (fun m => (hvL m).1) hu1 c1, ?_,
    fun i => L hcz hb1 (fun m => (hvL m).2.2.1 i) (hu3 i) (c3 i),
    fun i j => L hcz hb1 (fun m => (hvL m).2.2.2 i j) (hu4 i j) (c4 i j)⟩
  exact tendsto_eLpNorm_add_sub_add (L hcz hb1 (fun m => (hvL m).2.1) hu2 c2)
    (L hcz' hB (fun m => (hvL m).1) hu1 c1)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
