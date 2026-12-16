/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LemmaRW
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.TimeCut

/-!
# Cutting off in time on the half-cylinder: from `{t > T, x_k > 0}` to `{x_k > 0}`

Boundary-straightening argument (finite `T`). The analogue of `HalfSpaceOblique.isW12pSobolev_tcut`
with the lateral boundary `{x_k = 0}` kept: for `u ∈ W^{1,2}_p(Q_T)`, `Q_T = {t > T, x_k > 0}`
(`neumannCyl k T`), the function `ζ(t) u` (`ζ = timeCut T ε`, `0` for `t ≤ T + ε`), extended by zero
for `t ≤ T`, is in `W^{1,2}_p(Q)`, `Q = {x_k > 0}` (`halfCyl k`), with derivatives `ζ u_t + ζ′ u`,
`ζ D_i u`, `ζ D_i D_j u` (`isW12pSobolev_tcut_halfCyl`). So the half-cylinder results of the
boundary-straightening argument (density, Lemmas C, R) apply to `ζ u` for every finite `T`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {n : ℕ}

theorem mem_neumannCyl_of {k : Fin n} {T : ℝ} {z : ℝ × (Fin n → ℝ)} (hz : z ∈ halfCyl k)
    (hT : T < z.1) : z ∈ neumannCyl k (T : WithBot ℝ) :=
  ⟨mem_halfSpace_coe.2 hT, hz⟩

/-- A closure point of `Q` with `t > T` is a closure point of `Q_T`. -/
theorem mem_closure_neumannCyl {k : Fin n} {T : ℝ} {z : ℝ × (Fin n → ℝ)}
    (hz : z ∈ closure (halfCyl k)) (hT : T < z.1) :
    z ∈ closure (neumannCyl k (T : WithBot ℝ)) := by
  have hU : {w : ℝ × (Fin n → ℝ) | T < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hT
  rw [mem_closure_iff_nhds] at hz ⊢
  intro s hs
  obtain ⟨w, hw1, hw2⟩ := hz (s ∩ {w | T < w.1}) (Filter.inter_mem hs hU)
  exact ⟨w, hw1.1, mem_neumannCyl_of hw2 hw1.2⟩

theorem isBddCont_tcut_halfCyl {k : Fin n} {T ε : ℝ} (hε : 0 < ε) {c : ℝ → ℝ}
    (hc : Continuous c) (hc0 : ∀ t, t < T + ε → c t = 0) {B : ℝ} (hcB : ∀ t, |c t| ≤ B)
    {g : ℝ × (Fin n → ℝ) → ℂ}
    (hg : IsBddContExtendsToClosure (neumannCyl k (T : WithBot ℝ)) g) :
    IsBddContExtendsToClosure (halfCyl k) (tcut T c g) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGg⟩ := hg
  have hB : 0 ≤ B := (abs_nonneg _).trans (hcB 0)
  set E : ℝ × (Fin n → ℝ) → ℂ := tcut T c G with hE
  have hEc : ContinuousOn E (closure (halfCyl k)) := by
    intro z hz
    by_cases hz1 : z.1 < T + ε
    · exact (continuousAt_const.congr (tcut_eventually_zero hc0 hz1).symm).continuousWithinAt
    · have hz' : T < z.1 := by linarith [not_lt.1 hz1]
      have hU : {w : ℝ × (Fin n → ℝ) | T < w.1} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hz'
      have hGz : ContinuousWithinAt G (closure (halfCyl k)) z := by
        have h1 := hGc z (mem_closure_neumannCyl hz hz')
        refine (h1.mono_of_mem_nhdsWithin ?_)
        filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hw1 hw2
        exact mem_closure_neumannCyl hw2 hw1
      have hprod : ContinuousWithinAt (fun w => (c w.1 : ℂ) * G w) (closure (halfCyl k)) z :=
        ((Complex.continuous_ofReal.comp (hc.comp continuous_fst)).continuousAt
          |>.continuousWithinAt).mul hGz
      refine hprod.congr_of_eventuallyEq ?_ (tcut_of_mem hz')
      filter_upwards [nhdsWithin_le_nhds hU] with w hw using tcut_of_mem hw
  have hEq : EqOn E (tcut T c g) (halfCyl k) := by
    intro z hz
    by_cases hz' : T < z.1
    · simp only [hE, tcut_of_mem hz', hGg (mem_neumannCyl_of hz hz')]
    · simp only [hE, tcut_of_not (not_lt.1 hz')]
  refine ⟨⟨B * max C 0, fun z hz => ?_⟩, (hEc.mono subset_closure).congr hEq.symm, E, hEc,
    hEq⟩
  by_cases hz' : T < z.1
  · rw [tcut_of_mem hz', norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hcB _) ((hC z (mem_neumannCyl_of hz hz')).trans (le_max_left _ _))
      (norm_nonneg _) hB
  · rw [tcut_of_not (not_lt.1 hz'), norm_zero]
    exact mul_nonneg hB (le_max_right _ _)

theorem eLpNorm_tcut_halfCyl_le {p : ℝ≥0∞} {k : Fin n} (T : ℝ) {c : ℝ → ℝ} {B : ℝ}
    (hcB : ∀ t, |c t| ≤ B) (hc : Continuous c) {g : ℝ × (Fin n → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    eLpNorm (tcut T c g) p (volume.restrict (halfCyl k)) ≤
      ENNReal.ofReal B * eLpNorm g p (volume.restrict (neumannCyl k (T : WithBot ℝ))) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hcB 0)
  rw [tcut, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_halfSpace_coe T).nullMeasurableSet, Measure.restrict_restrict
      (measurableSet_halfSpace_coe T)]
  have hset : halfSpace n (T : WithBot ℝ) ∩ halfCyl k = neumannCyl k (T : WithBot ℝ) := rfl
  rw [hset]
  have h : ∀ z, ‖(c z.1 : ℂ) * g z‖ ≤ ‖((B : ℂ) • g) z‖ := fun z => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right (hcB _) (norm_nonneg _)
  have hm := (Complex.continuous_ofReal.comp (hc.comp continuous_fst)).aestronglyMeasurable.mul hg
  refine (eLpNorm_mono hm h).trans (le_of_eq ?_)
  rw [eLpNorm_const_smul]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB]

theorem memLp_tcut_halfCyl {p : ℝ≥0∞} {k : Fin n} (T : ℝ) {c : ℝ → ℝ} (hc : Continuous c)
    {B : ℝ} (hcB : ∀ t, |c t| ≤ B) {g : ℝ × (Fin n → ℝ) → ℂ}
    (hg : MemLp g p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) :
    MemLp (tcut T c g) p (volume.restrict (halfCyl k)) :=
  (eLpNorm_tcut_halfCyl_le T hcB hc hg.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top)

theorem isC12BarWitness_tcut_halfCyl {k : Fin n} {T ε : ℝ} (hε : 0 < ε)
    {v vt : ℝ × (Fin n → ℝ) → ℂ}
    {vx : Fin n → ℝ × (Fin n → ℝ) → ℂ} {vxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hv : IsC12BarWitness (neumannCyl k (T : WithBot ℝ)) v vt vx vxx) :
    IsC12BarWitness (halfCyl k) (tcut T (timeCut T ε) v)
      (tcut T (timeCut T ε) vt + tcut T (timeCut' T ε) v)
      (fun i => tcut T (timeCut T ε) (vx i)) (fun i j => tcut T (timeCut T ε) (vxx i j)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  have hc0 : ∀ t, t < T + ε → timeCut T ε t = 0 := fun t ht => timeCut_of_le hε ht.le
  have hc0' : ∀ t, t < T + ε → timeCut' T ε t = 0 := fun t ht => timeCut'_of_lt hε ht
  obtain ⟨B, -, hB⟩ := exists_bound_timeCut' T ε
  have hspace : ∀ {g gx : ℝ × (Fin n → ℝ) → ℂ} (i : Fin n),
      (∀ z ∈ neumannCyl k (T : WithBot ℝ),
        HasDerivAt (fun s : ℝ => g (z.1, Function.update z.2 i s)) (gx z) (z.2 i)) →
      ∀ z ∈ halfCyl k, HasDerivAt (fun s : ℝ => tcut T (timeCut T ε) g
        (z.1, Function.update z.2 i s)) (tcut T (timeCut T ε) gx z) (z.2 i) :=
    fun {g gx} i hg z hzQ => by
    by_cases hz : T < z.1
    · have e : (fun s : ℝ => tcut T (timeCut T ε) g (z.1, Function.update z.2 i s)) =
          fun s => (timeCut T ε z.1 : ℂ) * g (z.1, Function.update z.2 i s) := by
        funext s; exact tcut_of_mem (show T < (z.1, Function.update z.2 i s).1 from hz)
      rw [e, tcut_of_mem hz]
      exact (hg z (mem_neumannCyl_of hzQ hz)).const_mul _
    · have e : (fun s : ℝ => tcut T (timeCut T ε) g (z.1, Function.update z.2 i s)) =
          fun _ => 0 := by
        funext s; exact tcut_of_not (show (z.1, Function.update z.2 i s).1 ≤ T from not_lt.1 hz)
      rw [e, tcut_of_not (not_lt.1 hz)]
      exact hasDerivAt_const _ _
  refine ⟨fun z hzQ => ?_, fun i z hz => hspace i (h2 i) z hz,
    fun i j z hz => hspace j (h3 i j) z hz,
    isBddCont_tcut_halfCyl hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) h4,
    (isBddCont_tcut_halfCyl hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) h5).add
      (isBddCont_tcut_halfCyl hε (continuous_timeCut' T ε) hc0' hB h4),
    fun i => isBddCont_tcut_halfCyl hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε) (h6 i),
    fun i j => isBddCont_tcut_halfCyl hε (continuous_timeCut T ε) hc0 (abs_timeCut_le T ε)
      (h7 i j)⟩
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
      (h1 z (mem_neumannCyl_of hzQ hz'))
    exact hd.congr_of_eventuallyEq e

/-- **`ζ u ∈ W^{1,2}_p({x_k > 0})`** for `u ∈ W^{1,2}_p({t > T, x_k > 0})`. -/
theorem isW12pSobolev_tcut_halfCyl {p : ℝ≥0∞} {k : Fin n} {T ε : ℝ} (hε : 0 < ε)
    {u ut : ℝ × (Fin n → ℝ) → ℂ} {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) u ut ux uxx) :
    IsW12pSobolev p (halfCyl k) (tcut T (timeCut T ε) u)
      (tcut T (timeCut T ε) ut + tcut T (timeCut' T ε) u)
      (fun i => tcut T (timeCut T ε) (ux i)) (fun i j => tcut T (timeCut T ε) (uxx i j)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  obtain ⟨B, -, hB⟩ := exists_bound_timeCut' T ε
  have hcz := continuous_timeCut T ε
  have hcz' := continuous_timeCut' T ε
  have hb1 := abs_timeCut_le T ε
  have M : ∀ {c : ℝ → ℝ} {C : ℝ}, Continuous c → (∀ t, |c t| ≤ C) →
      ∀ {g : ℝ × (Fin n → ℝ) → ℂ}, MemLp g p (volume.restrict (neumannCyl k (T : WithBot ℝ))) →
      MemLp (tcut T c g) p (volume.restrict (halfCyl k)) := fun hc hC _ hg =>
    memLp_tcut_halfCyl T hc hC hg
  have L : ∀ {c : ℝ → ℝ} {C : ℝ}, Continuous c → (∀ t, |c t| ≤ C) →
      ∀ {g : ℕ → ℝ × (Fin n → ℝ) → ℂ} {G : ℝ × (Fin n → ℝ) → ℂ},
      (∀ m, MemLp (g m) p (volume.restrict (neumannCyl k (T : WithBot ℝ)))) →
      MemLp G p (volume.restrict (neumannCyl k (T : WithBot ℝ))) →
      Tendsto (fun m => eLpNorm (g m - G) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
        atTop (𝓝 0) →
      Tendsto (fun m => eLpNorm (tcut T c (g m) - tcut T c G) p (volume.restrict (halfCyl k)))
        atTop (𝓝 0) := fun {c C} hc hC {g G} hg hG h => by
    have h' := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := C)))
    rw [mul_zero] at h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h' (fun _ => zero_le)
      fun m => ?_
    rw [tcut_sub]
    exact eLpNorm_tcut_halfCyl_le T hC hc
      ((hg m).aestronglyMeasurable.sub hG.aestronglyMeasurable)
  refine ⟨M hcz hb1 hu1, (M hcz hb1 hu2).add (M hcz' hB hu1), fun i => M hcz hb1 (hu3 i),
    fun i j => M hcz hb1 (hu4 i j), fun m => tcut T (timeCut T ε) (v m),
    fun m => tcut T (timeCut T ε) (vt m) + tcut T (timeCut' T ε) (v m),
    fun m i => tcut T (timeCut T ε) (vx m i), fun m i j => tcut T (timeCut T ε) (vxx m i j),
    fun m => isC12BarWitness_tcut_halfCyl hε (hv m), fun m => ⟨M hcz hb1 (hvL m).1,
      (M hcz hb1 (hvL m).2.1).add (M hcz' hB (hvL m).1), fun i => M hcz hb1 ((hvL m).2.2.1 i),
      fun i j => M hcz hb1 ((hvL m).2.2.2 i j)⟩,
    L hcz hb1 (fun m => (hvL m).1) hu1 c1, ?_,
    fun i => L hcz hb1 (fun m => (hvL m).2.2.1 i) (hu3 i) (c3 i),
    fun i j => L hcz hb1 (fun m => (hvL m).2.2.2 i j) (hu4 i j) (c4 i j)⟩
  exact tendsto_eLpNorm_add_sub_add (L hcz hb1 (fun m => (hvL m).2.1) hu2 c2)
    (L hcz' hB (fun m => (hvL m).1) hu1 c1)

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
