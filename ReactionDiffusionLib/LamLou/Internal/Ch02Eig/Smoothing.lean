/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothBound
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.GradBound
import ReactionDiffusionLib.Krylov.Internal.Ch04b.Half
import ReactionDiffusionLib.Krylov.Internal.Ch02.Translation

/-!
# The period map takes values in the liftable initial values (internal)

`periodOp_mem_liftSet`: for every `y ∈ X = closure (liftSet …)`, `Φ_T y ∈ liftSet …` (`q` fixed,
`β, γ` `T`-periodic, settings on `(0, T)` and `(0, 2T)`). Take `y_n ∈ liftSet` with
`‖y_n − y‖ < 2^{−n}` and the solutions `u_n` on `(0, 2T)` (`lift_solution`). By the maximum
principle `|u_n − u_m| ≤ e^{2kT} ‖y_n − y_m‖`, so by `shift_bound` the time-`T` translates of
`u_n` and of their Sobolev derivatives are geometric Cauchy sequences in `L_q((0, T) × Ω)`; their
limit `v` is in `W^{1,2}_q` (`IsW12pSobolev.of_tendsto`), with continuous representative the
uniform limit of `u_n(·, · + T)` and boundary expression the uniform limit of the continuous
boundary expressions of `u_n` (`bc_sup_bound`). The initial value is
`lim u_n(·, T) = lim Φ_T y_n = Φ_T y`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **The period map takes values in `liftSet`** (see the module docstring). -/
theorem periodOp_mem_liftSet
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p c p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    (y : absSpace (liftSet Ω β γ q T)) : periodOp S y ∈ liftSet Ω β γ q T := by
  have hT := S.hT
  have hq0 : 0 < q := by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hp1 : 1 ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 (by linarith [S.hq,
    (Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  set w : ℝ × (Fin N → ℝ) := ((T : ℝ), (0 : Fin N → ℝ)) with hw
  set h : EuclideanSpace ℝ (Fin N) × ℝ := ((0 : EuclideanSpace ℝ (Fin N)), T) with hh
  set Qc := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQc
  have hQcm : MeasurableSet Qc := measurableSet_cyl S.hΩ T
  have hQ₂m : MeasurableSet (parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < 2 * T}) :=
    measurableSet_cyl S.hΩ (2 * T)
  have hmaps : ∀ X ∈ closure Ω ×ˢ Icc 0 T, X + h ∈ closure Ω ×ˢ Icc 0 (2 * T) :=
    fun X hX => ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  -- approximants
  have hyc : (y : C(closure Ω, ℝ)) ∈ closure (liftSet Ω β γ q T : Set C(closure Ω, ℝ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact y.2
  choose yn hyn hdist using fun n : ℕ => Metric.mem_closure_iff.1 hyc _
    (by positivity : (0 : ℝ) < (1 / 2) ^ n)
  have hdy : ∀ n m, ‖yn n - yn m‖ ≤ (1 / 2 : ℝ) ^ n + (1 / 2) ^ m := fun n m => by
    rw [← dist_eq_norm]
    refine (dist_triangle_left _ _ (y : C(closure Ω, ℝ))).trans ?_
    exact add_le_add (hdist n).le (hdist m).le
  have hyn2 : ∀ n, yn n ∈ liftSet Ω β γ q (2 * T) := fun n =>
    liftSet_mono S.hΩ hT (by linarith) (hyn n)
  -- the solutions on `(0, 2T)`
  choose u ut ux uxx g U hL using fun n => S₂.lift_solution (hyn2 n)
  have hu := fun n => (hL n).1
  have hpde := fun n => (hL n).2.1
  have hbc := fun n => (hL n).2.2.1
  have hg := fun n => (hL n).2.2.2.1
  have hUc := fun n => (hL n).2.2.2.2.1
  have hUae := fun n => (hL n).2.2.2.2.2.1
  have hsol := fun n => (hL n).2.2.2.2.2.2.1
  have h0 := fun n => (hL n).2.2.2.2.2.2.2.1
  have hIm := fun n => (hL n).2.2.2.2.2.2.2.2.1
  choose Gc hGcc hGc0 hGcae using fun n => (hL n).2.2.2.2.2.2.2.2.2
  -- maximum principle for differences
  set E := Real.exp (k * (2 * T - 0)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have hsupd : ∀ n m, ∀ X ∈ closure Ω ×ˢ Icc 0 (2 * T),
      ‖U n X - U m X‖ ≤ E * ‖yn n - yn m‖ := by
    intro n m X hX
    rw [norm_sub_of_im_eq_zero (hIm n X hX) (hIm m X hX)]
    have h1 := ((hsol n).sub (hsol m)).abs_le S₂.evol (norm_nonneg _) (fun x hx => by
      rw [h0 n ⟨x, hx⟩, h0 m ⟨x, hx⟩, ← Real.norm_eq_abs]
      exact (yn n - yn m).norm_coe_le_norm ⟨x, hx⟩) X.1 hX.1 X.2 hX.2
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hE, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by linarith [hX.2.2]) S₂.evol.hk
  -- translated Sobolev tuples
  have hsh : ∀ n, IsW12pSobolev (ENNReal.ofReal q) Qc (fun z => u n (z + w))
      (fun z => ut n (z + w)) (fun i z => ux n i (z + w)) (fun i j z => uxx n i j (z + w)) :=
    fun n => IsW12pSobolev.mono (IsW12pSobolev.comp_add (hu n) w) (Ω' := Qc) (fun z hz => by
      refine ⟨⟨?_, by simpa [hw] using hz.1.2⟩, ?_⟩
      · change ((0 : ℝ) : WithBot ℝ) < ((z.1 + T : ℝ) : WithBot ℝ)
        exact WithBot.coe_lt_coe.2 (by
          have := WithBot.coe_lt_coe.1 hz.1.1; linarith)
      · change z.1 + T < 2 * T
        have := hz.2; simp only [mem_ofPred_eq] at this; linarith)
  -- the `L_q` bounds
  obtain ⟨A₀, hA₀, hSB⟩ := shift_bound S₂
  set A := A₀ * ENNReal.ofReal E with hA
  have hAfin : A ≠ ∞ := ENNReal.mul_ne_top hA₀ ENNReal.ofReal_ne_top
  have hmul : ∀ n m, A₀ * ENNReal.ofReal (E * ‖yn n - yn m‖) ≤
      A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := fun n m => by
    rw [ENNReal.ofReal_mul hE0, hA, mul_assoc]
    gcongr
    exact hdy n m
  have hB : ∀ n m,
      eLpNorm ((fun z => u n (z + w)) - fun z => u m (z + w)) (ENNReal.ofReal q)
          (volume.restrict Qc) ≤ A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) ∧
      eLpNorm ((fun z => ut n (z + w)) - fun z => ut m (z + w)) (ENNReal.ofReal q)
          (volume.restrict Qc) ≤ A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) ∧
      (∀ i, eLpNorm ((fun z => ux n i (z + w)) - fun z => ux m i (z + w)) (ENNReal.ofReal q)
          (volume.restrict Qc) ≤ A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m)) ∧
      ∀ i j, eLpNorm ((fun z => uxx n i j (z + w)) - fun z => uxx m i j (z + w))
          (ENNReal.ofReal q) (volume.restrict Qc) ≤
        A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := by
    intro n m
    have hUd : (fun X => U n X - U m X) =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 (2 * T))]
        (u n - u m) ∘ toTimeFirst := by
      filter_upwards [hUae n, hUae m] with X h1 h2
      simp [h1, h2]
    obtain ⟨b1, b2, b3, b4⟩ := hSB (u n - u m) (ut n - ut m) (ux n - ux m) (uxx n - uxx m)
      (g n - g m) (E * ‖yn n - yn m‖) (by positivity) (IsW12pSobolev.sub (hu n) (hu m))
      (diff_pde (hpde n) (hpde m)) (diff_bc hQ₂m (hbc n) (hbc m))
      (fun z hz => by simp [hg n z hz, hg m z hz])
      (ae_bound_of_sup S.hΩ hUd (hsupd n m))
    exact ⟨b1.trans (hmul n m), b2.trans (hmul n m), fun i => (b3 i).trans (hmul n m),
      fun i j => (b4 i j).trans (hmul n m)⟩
  -- the limits
  obtain ⟨v, hvL, hv1, hvae⟩ :=
    exists_lim_of_geom hp1 (fun n => (hsh n).1) hAfin (fun n m => (hB n m).1)
  obtain ⟨vt, hvtL, hvt1, -⟩ :=
    exists_lim_of_geom hp1 (fun n => (hsh n).2.1) hAfin (fun n m => (hB n m).2.1)
  choose vx hvxL hvx1 hvxae using fun i =>
    exists_lim_of_geom hp1 (fun n => (hsh n).2.2.1 i) hAfin (fun n m => (hB n m).2.2.1 i)
  choose vxx hvxxL hvxx1 _ using fun i j =>
    exists_lim_of_geom hp1 (fun n => (hsh n).2.2.2.1 i j) hAfin (fun n m => (hB n m).2.2.2 i j)
  have hsob : IsW12pSobolev (ENNReal.ofReal q) Qc v vt vx vxx :=
    IsW12pSobolev.of_tendsto hp1 hsh hvL hvtL hvxL hvxxL hv1 hvt1 hvx1 hvxx1
  -- the continuous representative
  have hFc : ∀ n, ContinuousOn (fun X => (U n (X + h)).re) (closure Ω ×ˢ Icc 0 T) := fun n =>
    Complex.continuous_re.comp_continuousOn
      ((hUc n).comp (continuous_id.add continuous_const).continuousOn hmaps)
  have hFB : ∀ n m, ∀ X ∈ closure Ω ×ˢ Icc 0 T,
      ‖(U n (X + h)).re - (U m (X + h)).re‖ ≤ E * ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := by
    intro n m X hX
    rw [Real.norm_eq_abs, ← norm_sub_of_im_eq_zero (hIm n _ (hmaps X hX))
      (hIm m _ (hmaps X hX))]
    exact (hsupd n m _ (hmaps X hX)).trans (mul_le_mul_of_nonneg_left (hdy n m) hE0)
  obtain ⟨Vr, hVrc, hVrt⟩ := exists_unif_lim hFc hFB
  -- its initial value
  have hV0 : ∀ x : closure Ω, Vr ((x : EuclideanSpace ℝ (Fin N)), 0) = periodOp S y x := by
    intro x
    have hX : ((x : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) ∈ closure Ω ×ˢ Icc 0 T :=
      ⟨x.2, le_rfl, hT.le⟩
    have hc : Tendsto (fun n => (absIncl (liftSet Ω β γ q T) ⟨yn n, hyn n⟩ :
        absSpace (liftSet Ω β γ q T))) atTop (𝓝 y) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      change dist (yn n) (y : C(closure Ω, ℝ)) ≤ (1 / 2 : ℝ) ^ n
      rw [dist_comm]; exact (hdist n).le
    have h2 := ((continuous_eval_const x).tendsto _).comp
      (((periodOp S).continuous.tendsto y).comp hc)
    have e : ∀ n, (U n (((x : EuclideanSpace ℝ (Fin N)), (0 : ℝ)) + h)).re =
        periodOp S (absIncl _ ⟨yn n, hyn n⟩) x := by
      intro n
      rw [periodOp_coe, liftOp_apply S ⟨yn n, hyn n⟩ ((hsol n).mono_right (by linarith))
        (fun x => h0 n x) x]
      congr 2
      ext <;> simp [hh]
    have h1 := hVrt _ hX
    simp only [e] at h1
    exact tendsto_nhds_unique h1 h2
  -- the a.e. identification
  have hpre : toTimeFirst ⁻¹' Qc = Ω ×ˢ Ioo 0 T := preimage_toTimeFirst_cyl Ω T
  have pull : ∀ {P : ℝ × (Fin N → ℝ) → Prop}, (∀ᵐ z ∂(volume.restrict Qc), P z) →
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 T)), P (toTimeFirst X) := fun hP => by
    have := (measurePreserving_toTimeFirst_restrict hQcm).quasiMeasurePreserving.ae hP
    rwa [hpre] at this
  have hUsh : ∀ n, (fun X => U n (X + h)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
      fun X => u n (toTimeFirst X + w) := by
    intro n
    have := ae_shift S.hΩ (I := Ioc 0 (2 * T)) (fun t ht => ⟨by linarith [ht.1], ht.2.le⟩)
      (hUae n)
    filter_upwards [this] with X hX
    rw [hX]
    change u n (toTimeFirst (X + h)) = _
    rw [toTimeFirst_add_time]
  have hOm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) T) := (S.hΩ.prod isOpen_Ioo).measurableSet
  have hXc : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X ∈ closure Ω ×ˢ Icc 0 T := fun X hX =>
    ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  have hae : (fun X => ((Vr X : ℝ) : ℂ)) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] v ∘ toTimeFirst := by
    filter_upwards [pull hvae, ae_all_iff.2 hUsh, ae_restrict_mem hOm] with X h1 h2 hXm
    have h3 : Tendsto (fun n => u n (toTimeFirst X + w)) atTop (𝓝 ((Vr X : ℂ))) := by
      refine ((Complex.continuous_ofReal.tendsto _).comp (hVrt X (hXc X hXm))).congr
        fun n => ?_
      simp only [Function.comp_apply]
      rw [← h2 n]
      exact Complex.ext rfl (by simp [hIm n _ (hmaps X (hXc X hXm))])
    exact tendsto_nhds_unique h3 h1
  -- the boundary expressions
  set Gs : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℂ := fun n X => Gc n (X + h) with hGs
  have hGsc : ∀ n, ContinuousOn (Gs n) (closure Ω ×ˢ Icc 0 T) := fun n =>
    (hGcc n).comp (continuous_id.add continuous_const).continuousOn hmaps
  have hGs0 : ∀ n, ∀ X ∈ frontier Ω ×ˢ Ioo 0 T, Gs n X = 0 := fun n X hX =>
    hGc0 n _ ⟨by simpa [hh] using hX.1, by simp only [hh, Prod.snd_add]; linarith [hX.2.1],
      by simp only [hh, Prod.snd_add]; linarith [hX.2.2]⟩
  have hper : ∀ z : ℝ × (Fin N → ℝ), (∀ i, β i (z + w) = β i z) ∧ γ (z + w) = γ z := by
    intro z
    have e : z + w = (z.1 + T, z.2) := by ext <;> simp [hw]
    exact ⟨fun i => by rw [e, hβper], by rw [e, hγper]⟩
  have hGsae : ∀ n, (fun z => ∑ i, (β i z : ℂ) * ux n i (z + w) + (γ z : ℂ) * u n (z + w)) ∘
      toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gs n := by
    intro n
    have := ae_shift S.hΩ (I := Ioo 0 (2 * T)) (fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (hGcae n)
    filter_upwards [this] with X hX
    simp only [Function.comp_apply, hGs] at hX ⊢
    rw [← hX, toTimeFirst_add_time]
    rw [← hw]
    simp only [(hper (toTimeFirst X)).1, (hper (toTimeFirst X)).2]
  obtain ⟨Cb, hCb, hbound⟩ := bc_sup_bound hN S.hΩ2 S.hΩ S.hΩb S.hq hT S.hβ S.hγ S.hpc S.hp0c
  set Kq : ℝ≥0∞ := ((2 + N + N * N : ℕ) : ℝ≥0∞) ^ (1 / q) with hKq
  have hKqfin : Kq ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top _)
  have hCfin : Cb * Kq * A ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hCb hKqfin) hAfin
  have hGB : ∀ n m, ∀ X ∈ closure Ω ×ˢ Ioo 0 T,
      ‖Gs n X - Gs m X‖ ≤ (Cb * Kq * A).toReal * ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := by
    intro n m X hX
    have hd := IsW12pSobolev.sub (hsh n) (hsh m)
    have hdae : (fun z => ∑ i, (β i z : ℂ) * (((fun i z => ux n i (z + w)) -
        fun i z => ux m i (z + w)) i z) + (γ z : ℂ) * (((fun z => u n (z + w)) -
          fun z => u m (z + w)) z)) ∘ toTimeFirst =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)]
        fun X => Gs n X - Gs m X := by
      filter_upwards [hGsae n, hGsae m] with X h1 h2
      simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 ⊢
      rw [← h1, ← h2]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 := hbound _ _ _ _ (fun X => Gs n X - Gs m X) hd
      (((hGsc n).sub (hGsc m)).mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hdae X hX
    have hcomp : ∀ {f : ℝ × (Fin N → ℝ) → ℂ}, MemLp f (ENNReal.ofReal q) (volume.restrict Qc) →
        eLpNorm f (ENNReal.ofReal q) (volume.restrict Qc) ≤
          A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) →
        eLpNorm (f ∘ toTimeFirst) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
          A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := fun hf hb => by
      rw [eLpNorm_comp_toTimeFirst_Ioc S.hΩ hf.aestronglyMeasurable]; exact hb
    have hw21 := w21Norm_le_of_le hq0 (hcomp hd.1 (hB n m).1) (hcomp hd.2.1 (hB n m).2.1)
      (fun i => hcomp (hd.2.2.1 i) ((hB n m).2.2.1 i))
      (fun i j => hcomp (hd.2.2.2.1 i j) ((hB n m).2.2.2 i j))
    have h2 : ‖Gs n X - Gs m X‖ₑ ≤
        Cb * Kq * A * ENNReal.ofReal ((1 / 2 : ℝ) ^ n + (1 / 2) ^ m) := by
      exact (h1.trans (mul_le_mul_of_nonneg_left hw21 bot_le)).trans_eq (by ring)
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top hCfin ENNReal.ofReal_ne_top) h2
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h3
  obtain ⟨Gt, hGtc, hGtt⟩ := exists_unif_lim
    (fun n => (hGsc n).mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hGB
  have hGt0 : ∀ X ∈ frontier Ω ×ˢ Ioo 0 T, Gt X = 0 := fun X hX =>
    tendsto_nhds_unique (hGtt X ⟨frontier_subset_closure hX.1, hX.2⟩)
      (tendsto_const_nhds.congr fun n => (hGs0 n X hX).symm)
  have hGtae : (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gt := by
    filter_upwards [pull hvae, pull (ae_all_iff.2 hvxae), ae_all_iff.2 hGsae,
      ae_restrict_mem hOm] with X h1 h2 h3 hXm
    have hlim : Tendsto (fun n => ∑ i, (β i (toTimeFirst X) : ℂ) * ux n i (toTimeFirst X + w) +
        (γ (toTimeFirst X) : ℂ) * u n (toTimeFirst X + w)) atTop
        (𝓝 (∑ i, (β i (toTimeFirst X) : ℂ) * vx i (toTimeFirst X) +
          (γ (toTimeFirst X) : ℂ) * v (toTimeFirst X))) :=
      (tendsto_finsetSum _ fun i _ => (h2 i).const_mul _).add (h1.const_mul _)
    exact tendsto_nhds_unique hlim ((hGtt X ⟨subset_closure hXm.1, hXm.2⟩).congr
      fun n => (h3 n).symm)
  refine mem_liftSet.2 ⟨v, vt, vx, vxx, fun X => ((Vr X : ℝ) : ℂ),
    ⟨hsob, Complex.continuous_ofReal.comp_continuousOn hVrc, hae, Gt, hGtc, hGt0, hGtae⟩,
    fun x => ?_⟩
  simp only [hV0 x]

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
