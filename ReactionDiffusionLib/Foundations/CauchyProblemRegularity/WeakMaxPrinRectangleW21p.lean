/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakMaxPrinRectangle
public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.CauchySolutionStrongClass

/-!
# Weak maximum principle on a rectangle in `W^{2,1}_{p,loc}`

The solution `n` of the Cauchy problem is only assumed in `W^{2,1}_{p,loc}`, `p < ∞`
(`HasW21pDerivs`): `n_t`, `n_yy` are locally `L^p`, not locally bounded. The energy argument of
`WeakMaxPrinRectangle` (`rect_weak_max_of_bdd`) uses the local boundedness of
`P_t` (field `HasAEDerivs.bddOnCompact`) only once: to integrate `2 (P − m)₊ P_t` over a compact
rectangle (Fubini). Local `L¹` integrability of `P_t` suffices, since `(P − m)₊` is continuous,
hence bounded, on the rectangle. Everything else (`slice_energy_le`, `sq_posPart_eq_integral`,
`eq_zero_of_le_const_mul_integral`, …) is reused from that file.

* `memLp_of_bdd_quadrant`: a function a.e.-measurable on the quadrant and bounded on a compact
  subset `K` of it lies in `L^p(K)` for every `p`.
* `HasAEDerivs.hasW21pDerivs`: `HasAEDerivs → HasW21pDerivs`.
* `HasW21pDerivs.sub`: weak derivatives of a difference.
* `rect_weak_max_of_bdd_w21p`: the weak maximum principle `rect_weak_max_of_bdd` for `P` in the
  class `HasW21pDerivs`.
-/

public section

namespace ReactionDiffusionLib.Cauchy
open Set Filter Topology MeasureTheory ReactionDiffusionLib.Comparison

/-- A function that is a.e.-measurable on the quadrant and bounded on a compact subset `K` of
the quadrant lies in `L^p(K)` for every `p`. -/
theorem memLp_of_bdd_quadrant {f : ℝ × ℝ → ℝ} {t₀ M : ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKq : K ⊆ quadrant t₀) (hf : AEMeasurable f (volume.restrict (quadrant t₀)))
    (hM : ∀ q ∈ K, |f q| ≤ M) (p : ENNReal) : MemLp f p (volume.restrict K) := by
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  refine MemLp.of_bound (hf.mono_set hKq).aestronglyMeasurable M ?_
  exact ae_restrict_of_forall_mem hK.measurableSet fun q hq => by
    rw [Real.norm_eq_abs]; exact hM q hq

/-- **`W^{2,1}_{∞,loc} ⊆ W^{2,1}_{p,loc}`.** Weak derivatives in the class `HasAEDerivs`
(bounded on compact subsets of the quadrant) are in the class `HasW21pDerivs` (in `L^p` of every
compact subset, `p < ∞`). -/
theorem HasAEDerivs.hasW21pDerivs {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : HasAEDerivs v vt vy vyy t₀) : HasW21pDerivs v vt vy vyy t₀ where
  continuousOn := hv.continuousOn
  hasDerivAt_y := hv.hasDerivAt_y
  intervalIntegrable_t := hv.intervalIntegrable_t
  eq_integral_t := hv.eq_integral_t
  intervalIntegrable_yy := hv.intervalIntegrable_yy
  eq_integral_yy := hv.eq_integral_yy
  aemeasurable_t := hv.aemeasurable_t
  aemeasurable_yy := hv.aemeasurable_yy
  memLp K hK hKq p _ := by
    obtain ⟨M, hM⟩ := hv.bddOnCompact K hK hKq
    exact ⟨memLp_of_bdd_quadrant hK hKq hv.aemeasurable_t (fun q hq => (hM q hq).1) p,
      memLp_of_bdd_quadrant hK hKq hv.aemeasurable_yy (fun q hq => (hM q hq).2) p⟩

/-- Weak derivatives in `W^{2,1}_{p,loc}` of a difference are the differences of the weak
derivatives. -/
theorem HasW21pDerivs.sub {v vt vy vyy w wt wy wyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hv : HasW21pDerivs v vt vy vyy t₀) (hw : HasW21pDerivs w wt wy wyy t₀) :
    HasW21pDerivs (fun q => v q - w q) (fun q => vt q - wt q) (fun q => vy q - wy q)
      (fun q => vyy q - wyy q) t₀ where
  continuousOn := hv.continuousOn.sub hw.continuousOn
  hasDerivAt_y t y ht hy := (hv.hasDerivAt_y t y ht hy).sub (hw.hasDerivAt_y t y ht hy)
  intervalIntegrable_t y t₁ t₂ h0 h1 h2 :=
    (hv.intervalIntegrable_t y t₁ t₂ h0 h1 h2).sub (hw.intervalIntegrable_t y t₁ t₂ h0 h1 h2)
  eq_integral_t y t₁ t₂ h0 h1 h2 := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable_t y t₁ t₂ h0 h1 h2)
      (hw.intervalIntegrable_t y t₁ t₂ h0 h1 h2), ← hv.eq_integral_t y t₁ t₂ h0 h1 h2,
      ← hw.eq_integral_t y t₁ t₂ h0 h1 h2]
    ring
  intervalIntegrable_yy t y₁ y₂ h0 h1 h2 :=
    (hv.intervalIntegrable_yy t y₁ y₂ h0 h1 h2).sub (hw.intervalIntegrable_yy t y₁ y₂ h0 h1 h2)
  eq_integral_yy t y₁ y₂ h0 h1 h2 := by
    rw [intervalIntegral.integral_sub (hv.intervalIntegrable_yy t y₁ y₂ h0 h1 h2)
      (hw.intervalIntegrable_yy t y₁ y₂ h0 h1 h2), ← hv.eq_integral_yy t y₁ y₂ h0 h1 h2,
      ← hw.eq_integral_yy t y₁ y₂ h0 h1 h2]
    ring
  aemeasurable_t := hv.aemeasurable_t.sub hw.aemeasurable_t
  aemeasurable_yy := hv.aemeasurable_yy.sub hw.aemeasurable_yy
  memLp K hK hKq p hp :=
    ⟨((hv.memLp K hK hKq p hp).1.sub (hw.memLp K hK hKq p hp).1 : _),
      ((hv.memLp K hK hKq p hp).2.sub (hw.memLp K hK hKq p hp).2 : _)⟩

/-- **Weak maximum principle on a compact rectangle in `W^{2,1}_{p,loc}`.** As
`rect_weak_max_of_bdd`, for `P` in the class `HasW21pDerivs` instead of `HasAEDerivs`: if a.e.
on `Rect = [t₁, t₂] × [a, R]` (inside the quadrant) `P > m` implies
`P_t − P_yy − b P_y ≤ K (P − m)`, with `|b| ≤ B` on `Rect` (no continuity or measurability of
`b`), and `P ≤ m` on the parabolic boundary of `Rect`, then `P ≤ m` on `Rect`. -/
theorem rect_weak_max_of_bdd_w21p {P Pt Py Pyy b : ℝ × ℝ → ℝ} {t₀ t₁ t₂ a R m K B : ℝ}
    (hP : HasW21pDerivs P Pt Py Pyy t₀) (ht₁ : t₀ < t₁) (ha : 0 < a) (haR : a ≤ R)
    (hB : ∀ q ∈ Icc t₁ t₂ ×ˢ Icc a R, |b q| ≤ B)
    (hineq : ∀ᵐ q ∂(volume.restrict (Icc t₁ t₂ ×ˢ Icc a R)),
      m < P q → Pt q - Pyy q - b q * Py q ≤ K * (P q - m))
    (hinit : ∀ y ∈ Icc a R, P (t₁, y) ≤ m)
    (hleft : ∀ t ∈ Icc t₁ t₂, P (t, a) ≤ m)
    (hright : ∀ t ∈ Icc t₁ t₂, P (t, R) ≤ m) :
    ∀ q ∈ Icc t₁ t₂ ×ˢ Icc a R, P q ≤ m := by
  rintro ⟨t, y⟩ ⟨⟨hqt1, hqt2⟩, ⟨hqa, hqR⟩⟩
  rcases le_or_gt t₂ t₁ with h12 | h12
  · rw [show t = t₁ from le_antisymm (hqt2.trans h12) hqt1]; exact hinit y ⟨hqa, hqR⟩
  rcases haR.eq_or_lt with haR' | haR'
  · rw [show y = a from le_antisymm (hqR.trans haR'.ge) hqa]; exact hleft t ⟨hqt1, hqt2⟩
  have hsub : Icc t₁ t₂ ×ˢ Icc a R ⊆ quadrant t₀ := fun q hq =>
    ⟨lt_of_lt_of_le ht₁ hq.1.1, lt_of_lt_of_le ha hq.2.1⟩
  have hsubC : Icc t₁ t₂ ×ˢ Icc a R ⊆ Ici t₀ ×ˢ Ici 0 := fun q hq =>
    ⟨(ht₁.trans_le hq.1.1).le, (ha.trans_le hq.2.1).le⟩
  have hcpt : IsCompact (Icc t₁ t₂ ×ˢ Icc a R) := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet (Icc t₁ t₂ ×ˢ Icc a R) :=
    measurableSet_Icc.prod measurableSet_Icc
  -- the only change: `P_t ∈ L¹(Rect)` replaces the bound on `P_t`
  have hPtL1 : Integrable Pt (volume.restrict (Icc t₁ t₂ ×ˢ Icc a R)) :=
    memLp_one_iff_integrable.1 (hP.memLp _ hcpt hsub 1 ENNReal.one_ne_top).1
  have hPc := hP.continuousOn
  have hZcont : ContinuousOn (fun q => max (P q - m) 0) (Ici t₀ ×ˢ Ici 0) := by fun_prop
  obtain ⟨A, hA⟩ := exists_abs_le_of_continuousOn hcpt hsubC hZcont
  -- the clamped positive part and its energy
  let Zc : ℝ × ℝ → ℝ := fun q =>
    max (P ((projIcc t₁ t₂ h12.le q.1 : ℝ), (projIcc a R haR'.le q.2 : ℝ)) - m) 0
  have hZcc : Continuous Zc := by
    refine hZcont.comp_continuous (f := fun q : ℝ × ℝ =>
      ((projIcc t₁ t₂ h12.le q.1 : ℝ), (projIcc a R haR'.le q.2 : ℝ))) ?_ fun q => hsubC
        ⟨(projIcc t₁ t₂ h12.le q.1).2, (projIcc a R haR'.le q.2).2⟩
    exact ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
      ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hZcEq : ∀ s ∈ Icc t₁ t₂, ∀ z ∈ Icc a R, Zc (s, z) = max (P (s, z) - m) 0 := by
    intro s hs z hz
    simp only [Zc, projIcc_of_mem _ hs, projIcc_of_mem _ hz]
  let Fc : ℝ → ℝ := fun τ => ∫ z in a..R, Zc (τ, z) ^ 2
  have hFcc : Continuous Fc :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun τ z => Zc (τ, z) ^ 2)
      (show Continuous fun p : ℝ × ℝ => Zc p ^ 2 from hZcc.pow 2) a R
  have hFc0 : ∀ s, 0 ≤ Fc s := fun s =>
    intervalIntegral.integral_nonneg haR'.le fun z _ => sq_nonneg _
  have hFcZ : ∀ s ∈ Icc t₁ t₂, Fc s = ∫ z in a..R, max (P (s, z) - m) 0 ^ 2 := by
    intro s hs
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le haR'.le] at hz
    simp only [hZcEq s hs z hz]
  have key : ∀ τ ∈ Icc t₁ t₂,
      Fc τ ≤ (2 * (B ^ 2 / 4 + max K 0)) * ∫ s in t₁..τ, Fc s := by
    intro τ hτ
    have hτ0 : t₀ < τ := ht₁.trans_le hτ.1
    -- time step on each vertical line
    have step1 : ∀ z ∈ Icc a R, max (P (τ, z) - m) 0 ^ 2 =
        ∫ s in t₁..τ, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) := by
      intro z hz
      have hz0 : 0 < z := ha.trans_le hz.1
      have hint := hP.intervalIntegrable_t z t₁ τ hz0 ht₁ hτ0
      have heq : ∀ x ∈ Ioi t₀, P (x, z) = P (t₁, z) + ∫ s in t₁..x, Pt (s, z) :=
        fun x hx => by
          have := hP.eq_integral_t z t₁ x hz0 ht₁ hx
          linarith
      have hsubI := uIcc_subset_Ioi_of_pos ht₁ hτ0
      have hac := ac_of_eq_intervalIntegral (G := fun x => P (x, z)) hint
        (fun x hx => heq x (hsubI hx))
      have hd := ae_hasDerivAt_of_eq_integral (G := fun x => P (x, z)) isOpen_Ioi hsubI hint heq
      exact sq_posPart_eq_integral hac hd (hinit z hz)
    -- integrability on the product
    have hsubτ : Ioc t₁ τ ×ˢ Ioc a R ⊆ Icc t₁ t₂ ×ˢ Icc a R :=
      prod_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) Ioc_subset_Icc_self
    have hWint : Integrable (fun q : ℝ × ℝ => 2 * (max (P q - m) 0 * Pt q))
        ((volume.restrict (Ioc t₁ τ)).prod (volume.restrict (Ioc a R))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hZm : AEMeasurable (fun q => max (P q - m) 0)
          (volume.restrict (Ioc t₁ τ ×ˢ Ioc a R)) :=
        ((hZcont.mono hsubC).aemeasurable hmeas).mono_set hsubτ
      refine ((IntegrableOn.mono_set hPtL1 hsubτ).bdd_mul (c := A)
        hZm.aestronglyMeasurable ?_).const_mul 2
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun q hq => ?_
      rw [Real.norm_eq_abs]
      exact hA q (hsubτ hq)
    -- Fubini
    have hswap : ∫ z in a..R, max (P (τ, z) - m) 0 ^ 2 =
        ∫ s in Ioc t₁ τ, ∫ z in Ioc a R, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) := by
      rw [intervalIntegral.integral_of_le haR'.le,
        setIntegral_congr_fun measurableSet_Ioc (fun z hz => step1 z (Ioc_subset_Icc_self hz))]
      simp_rw [intervalIntegral.integral_of_le hτ.1]
      exact (integral_integral_swap
        (f := fun s z => 2 * (max (P (s, z) - m) 0 * Pt (s, z))) hWint).symm
    -- the slice inequality for a.e. time
    have hprod : ∀ᵐ s ∂(volume.restrict (Icc t₁ t₂)), ∀ᵐ z ∂(volume.restrict (Icc a R)),
        m < P (s, z) → Pt (s, z) - Pyy (s, z) - b (s, z) * Py (s, z) ≤ K * (P (s, z) - m) := by
      have h := hineq
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at h
      exact Measure.ae_ae_of_ae_prod h
    have hprod' := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hτ.2)) hprod
    have hslice : ∀ᵐ s ∂(volume.restrict (Ioc t₁ τ)),
        ∫ z in Ioc a R, 2 * (max (P (s, z) - m) 0 * Pt (s, z)) ≤
          (2 * (B ^ 2 / 4 + max K 0)) * Fc s := by
      filter_upwards [hprod', hWint.prod_right_ae, ae_restrict_mem measurableSet_Ioc]
        with s hs hsi hsm
      have hsI : s ∈ Icc t₁ t₂ := ⟨hsm.1.le, hsm.2.trans hτ.2⟩
      have hs0 : t₀ < s := ht₁.trans hsm.1
      have hyint := hP.intervalIntegrable_yy s a R hs0 ha (ha.trans haR')
      have heqy : ∀ z ∈ Ioi (0 : ℝ), Py (s, z) = Py (s, a) + ∫ w in a..z, Pyy (s, w) :=
        fun z hz => by
          have := hP.eq_integral_yy s a z hs0 ha hz
          linarith
      have hsubI := uIcc_subset_Ioi_of_pos ha (ha.trans haR')
      have hpyac := ac_of_eq_intervalIntegral (G := fun z => Py (s, z)) hyint
        (fun z hz => heqy z (hsubI hz))
      have hpyd := ae_hasDerivAt_of_eq_integral (G := fun z => Py (s, z)) isOpen_Ioi hsubI
        hyint heqy
      rw [hFcZ s hsI]
      exact slice_energy_le (p := fun z => P (s, z)) (py := fun z => Py (s, z))
        (pyy := fun z => Pyy (s, z)) (pt := fun z => Pt (s, z)) (β := fun z => b (s, z))
        haR'.le (fun z hz => hP.hasDerivAt_y s z hs0 (ha.trans_le hz.1)) hpyac hpyd
        (fun z hz => hB (s, z) ⟨hsI, hz⟩) (hleft s hsI) (hright s hsI) hsi
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hs)
    rw [hFcZ τ hτ, hswap, intervalIntegral.integral_of_le hτ.1, ← integral_const_mul]
    exact integral_mono_ae hWint.integral_prod_left
      ((hFcc.intervalIntegrable t₁ τ).1.const_mul _) hslice
  have hF0 := eq_zero_of_le_const_mul_integral hFcc hFc0 key t ⟨hqt1, hqt2⟩
  by_contra hcon
  replace hcon := not_le.1 hcon
  have hpos : 0 < Fc t := by
    refine intervalIntegral.integral_pos haR' ?_ (fun _ _ => sq_nonneg _) ⟨y, ⟨hqa, hqR⟩, ?_⟩
    · exact ((hZcc.pow 2).comp (continuous_const.prodMk continuous_id)).continuousOn
    · rw [hZcEq t ⟨hqt1, hqt2⟩ y ⟨hqa, hqR⟩, max_eq_left (by linarith)]
      exact pow_pos (by linarith) 2
  linarith

end ReactionDiffusionLib.Cauchy
