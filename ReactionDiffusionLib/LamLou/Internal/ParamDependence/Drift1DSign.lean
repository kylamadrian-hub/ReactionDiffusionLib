/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.Drift1D
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-!
# The drift problem on an interval: classical derivatives and monotonicity in the drift

Towards Lam–Lou, Lemma 1.3.20 (p. 27), whose proof refers to Lemmas 8.3.6–8.3.7 (pp. 190–191).
* A strong eigenfunction of `−dψ'' − αψ' − cψ = μψ` on `Ω ⊆ ℝ¹` is `C¹` with a classical
  second derivative in `Ω`: `ψ'' = −(αψ' + (c + μ)ψ)/d` pointwise
  (`hasFDerivAt_drift_eigen`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.hasFDerivAt_drift_eigen`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TopologicalSpace TauCeti TauCeti.PDE
  ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

/-- **Classical derivatives of a strong eigenfunction of the drift problem** on `Ω ⊆ ℝ¹`: at
every `x ∈ Ω`, `ψ` has derivative `ψ'(x) = Dψ(x)` and `Dψ` has derivative
`−(α Dψ(x) + (c(x) + μ) ψ(x))/d`. -/
theorem hasFDerivAt_drift_eigen {Ω : Set (EuclideanSpace ℝ (Fin 1))} (hΩ : IsOpen Ω)
    {d α μ : ℝ} (hd : d ≠ 0) {c : EuclideanSpace ℝ (Fin 1) → ℝ} (hcc : ContinuousOn c Ω)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {Dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D2ψ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ} (hψc : ContinuousOn ψ (closure Ω))
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q ψ Dψ D2ψ)
    (hDψc : ∀ i, ContinuousOn (Dψ i) (closure Ω))
    (hψL : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c x * ψ x) = μ * ψ x) :
    ∀ x ∈ Ω, HasFDerivAt ψ (Dψ 0 x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x ∧
      HasFDerivAt (Dψ 0) ((-(α * Dψ 0 x + (c x + μ) * ψ x) / d) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x := by
  have hW2 := hψW 2 (by norm_num) (by norm_num)
  have h1 := hasFDerivAt_of_hasW2pWeakDerivs hΩ hW2 (hψc.mono subset_closure)
    fun i => (hDψc i).mono subset_closure
  set O : Opens (EuclideanSpace ℝ (Fin 1)) := ⟨Ω, hΩ⟩ with hO
  have hW' : HasW2pWeakDerivs (O : Set (EuclideanSpace ℝ (Fin 1))) 2 ψ Dψ D2ψ := hW2
  set h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => -(α * Dψ 0 x + (c x + μ) * ψ x) / d
  have hae : D2ψ 0 0 =ᵐ[volume.restrict Ω] h := by
    filter_upwards [hψL] with x hx
    simp only [Fin.sum_univ_one] at hx
    simp only [h]
    field_simp
    linarith
  have hline := (hasWeakLineDerivOn_D2u hW' 0 0).congr_ae_deriv hae
  set U : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    fun x => h x • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hweak : HasWeakFDerivOn volume O (Dψ 0) U := by
    refine hasWeakFDerivOn_iff.2 fun v => ?_
    have hv : v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext k
      fin_cases k
      simp
    have h2 := hline.smul_direction (v 0)
    rw [← hv] at h2
    convert h2 using 1
    funext x
    simp [U, smul_eq_mul, mul_comm]
  have hhc : ContinuousOn h Ω :=
    (((continuousOn_const.mul ((hDψc 0).mono subset_closure)).add
      ((hcc.add continuousOn_const).mul (hψc.mono subset_closure))).neg).div_const d
  have hUc : ContinuousOn U O := hhc.smul continuousOn_const
  obtain ⟨g, hg, hug, hfd⟩ := hweak.exists_contDiffOn_one_ae_eq hUc
  have heq : EqOn (Dψ 0) g Ω :=
    Measure.eqOn_open_of_ae_eq hug hΩ ((hDψc 0).mono subset_closure) hg.continuousOn
  intro x hx
  refine ⟨?_, (hfd x hx).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hΩ.mem_nhds hx) heq)⟩
  simpa [Fin.sum_univ_one] using h1 x hx

/-- **Lam–Lou, Lemma 8.3.6** (p. 190), in the form needed for Lemma 1.3.20 (`c` nonincreasing and
nonconstant): if `Ψ > 0` on `[0, L]`, `Ψ₁` is continuous on `[0, L]` with
`Ψ₁' = −(αΨ₁ + (c + μ)Ψ)/d` in `(0, L)` and `Ψ₁(0) = Ψ₁(L) = 0`, then `Ψ₁ < 0` in `(0, L)`.
(`Ψ₁ = ψ'`; the proof uses `G = e^{αt/d} Ψ₁`, `G' = −e^{αt/d}(c + μ)Ψ/d`.) -/
theorem neg_of_drift_ode {L d α μ : ℝ} (hd : 0 < d) {c Ψ Ψ₁ : ℝ → ℝ}
    (hΨpos : ∀ t ∈ Icc 0 L, 0 < Ψ t) (hΨ₁c : ContinuousOn Ψ₁ (Icc 0 L))
    (hder : ∀ t ∈ Ioo 0 L, HasDerivAt Ψ₁ (-(α * Ψ₁ t + (c t + μ) * Ψ t) / d) t)
    (h0 : Ψ₁ 0 = 0) (hL0 : Ψ₁ L = 0) (hc_anti : AntitoneOn c (Ioo 0 L))
    (hc_ne : ∃ x ∈ Ioo 0 L, ∃ y ∈ Ioo 0 L, c x ≠ c y) : ∀ t ∈ Ioo 0 L, Ψ₁ t < 0 := by
  have hL : 0 < L := by
    obtain ⟨x0, hx0, -⟩ := hc_ne
    exact hx0.1.trans hx0.2
  set G : ℝ → ℝ := fun t => Real.exp (α / d * t) * Ψ₁ t with hGdef
  have hG' : ∀ t ∈ Ioo 0 L,
      HasDerivAt G (-(Real.exp (α / d * t) * (c t + μ) * Ψ t) / d) t := by
    intro t ht
    have he : HasDerivAt (fun t => Real.exp (α / d * t)) (Real.exp (α / d * t) * (α / d)) t := by
      have := ((hasDerivAt_id t).const_mul (α / d)).exp
      simpa using this
    convert he.mul (hder t ht) using 1
    field_simp
    ring
  have hGc : ContinuousOn G (Icc 0 L) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hΨ₁c
  have hG0 : G 0 = 0 := by simp [hGdef, h0]
  have hGL : G L = 0 := by simp [hGdef, hL0]
  have hsign : ∀ t ∈ Ioo 0 L, G t < 0 := by
    intro t1 ht1
    by_contra hcon
    have hge : 0 ≤ G t1 := not_lt.1 hcon
    obtain ⟨t2, ht2, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.2 hL.le) hGc
    have hmax' : ∀ t ∈ Icc 0 L, G t ≤ G t2 := fun t ht => hmax ht
    -- an interior maximum point with a nonnegative value
    obtain ⟨t3, ht3, hmax3, hge3⟩ : ∃ t3 ∈ Ioo 0 L, (∀ t ∈ Icc 0 L, G t ≤ G t3) ∧ 0 ≤ G t3 := by
      by_cases hpos : 0 < G t2
      · refine ⟨t2, ⟨?_, ?_⟩, hmax', hpos.le⟩
        · rcases eq_or_lt_of_le ht2.1 with h | h
          · rw [← h, hG0] at hpos
            exact absurd hpos (lt_irrefl 0)
          · exact h
        · rcases eq_or_lt_of_le ht2.2 with h | h
          · rw [h, hGL] at hpos
            exact absurd hpos (lt_irrefl 0)
          · exact h
      · have h1 : G t1 ≤ G t2 := hmax' t1 (Ioo_subset_Icc_self ht1)
        refine ⟨t1, ht1, fun t ht => (hmax' t ht).trans ?_, hge⟩
        linarith [not_lt.1 hpos]
    -- Fermat: `G'(t3) = 0`, hence `c(t3) + μ = 0`
    have hloc : IsLocalMax G t3 :=
      Filter.eventually_of_mem (Icc_mem_nhds ht3.1 ht3.2) hmax3
    have hz := hloc.hasDerivAt_eq_zero (hG' t3 ht3)
    have hk3 : c t3 + μ = 0 := by
      have hΨ3 := hΨpos t3 (Ioo_subset_Icc_self ht3)
      have := Real.exp_pos (α / d * t3)
      have h' : Real.exp (α / d * t3) * (c t3 + μ) * Ψ t3 = 0 := by
        rcases div_eq_zero_iff.1 hz with h | h
        · exact neg_eq_zero.1 h
        · exact absurd h hd.ne'
      rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h3 | h3
        · linarith
        · exact h3
      · linarith
    have hderiv : ∀ t ∈ Ioo 0 L, deriv G t = -(Real.exp (α / d * t) * (c t + μ) * Ψ t) / d :=
      fun t ht => (hG' t ht).deriv
    -- `G` is antitone on `[0, t3]` and monotone on `[t3, L]`
    have hanti : AntitoneOn G (Icc 0 t3) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t3)
        (hGc.mono (Icc_subset_Icc le_rfl ht3.2.le)) ?_ ?_
      · rw [interior_Icc]
        exact fun t ht => (hG' t ⟨ht.1, ht.2.trans ht3.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htL : t ∈ Ioo 0 L := ⟨ht.1, ht.2.trans ht3.2⟩
        rw [hderiv t htL]
        have hk : 0 ≤ c t + μ := by
          have := hc_anti htL ht3 ht.2.le
          linarith
        have := hΨpos t (Ioo_subset_Icc_self htL)
        have := Real.exp_pos (α / d * t)
        exact div_nonpos_of_nonpos_of_nonneg (by rw [neg_nonpos]; positivity) hd.le
    have hmono : MonotoneOn G (Icc t3 L) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc t3 L)
        (hGc.mono (Icc_subset_Icc ht3.1.le le_rfl)) ?_ ?_
      · rw [interior_Icc]
        exact fun t ht => (hG' t ⟨ht3.1.trans ht.1, ht.2⟩).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htL : t ∈ Ioo 0 L := ⟨ht3.1.trans ht.1, ht.2⟩
        rw [hderiv t htL]
        have hk : c t + μ ≤ 0 := by
          have := hc_anti ht3 htL ht.1.le
          linarith
        have := hΨpos t (Ioo_subset_Icc_self htL)
        have := Real.exp_pos (α / d * t)
        refine div_nonneg ?_ hd.le
        rw [neg_nonneg]
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hk)
          (hΨpos t (Ioo_subset_Icc_self htL)).le
    -- hence `G ≡ 0` on `[0, L]`
    have hzero : ∀ t ∈ Icc 0 L, G t = 0 := by
      have hG3 : G t3 = 0 := by
        have := hanti ⟨le_rfl, ht3.1.le⟩ ⟨ht3.1.le, le_rfl⟩ ht3.1.le
        rw [hG0] at this
        linarith
      intro t ht
      rcases le_total t t3 with h | h
      · have := hanti ⟨ht.1, h⟩ ⟨ht3.1.le, le_rfl⟩ h
        have := hmax3 t ht
        linarith
      · have := hmono ⟨le_rfl, ht3.2.le⟩ ⟨h, ht.2⟩ h
        have := hmax3 t ht
        linarith
    -- so `c + μ ≡ 0` in `(0, L)`, contradicting `c` nonconstant
    have hkz : ∀ t ∈ Ioo 0 L, c t = -μ := by
      intro t ht
      have hloc0 : G =ᶠ[𝓝 t] fun _ => 0 :=
        Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hzero
      have h0' : HasDerivAt G 0 t := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc0
      have := (hG' t ht).unique h0'
      have hΨt := hΨpos t (Ioo_subset_Icc_self ht)
      have he := Real.exp_pos (α / d * t)
      have h' : Real.exp (α / d * t) * (c t + μ) * Ψ t = 0 := by
        rcases div_eq_zero_iff.1 this with h | h
        · exact neg_eq_zero.1 h
        · exact absurd h hd.ne'
      rcases mul_eq_zero.1 h' with h'' | h''
      · rcases mul_eq_zero.1 h'' with h3 | h3
        · linarith
        · linarith
      · linarith
    obtain ⟨x, hx, y, hy, hxy⟩ := hc_ne
    exact hxy (by rw [hkz x hx, hkz y hy])
  intro t ht
  have := hsign t ht
  have he := Real.exp_pos (α / d * t)
  by_contra h
  have : 0 ≤ G t := mul_nonneg he.le (not_lt.1 h)
  linarith

/-- **`ψ' < 0`** (Lam–Lou, Lemma 8.3.6, for `c` nonincreasing and nonconstant): a strong positive
eigenfunction of the drift problem on `(0, L)` with `ψ'(0) = ψ'(L) = 0` is strictly decreasing:
`Dψ < 0` in `Ω`. -/
theorem drift_eigen_deriv_neg {L d α μ : ℝ} (hL : 0 < L) (hd : 0 < d)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc 0 L)) (hc_anti : AntitoneOn c (Ioo 0 L))
    (hc_ne : ∃ x ∈ Ioo 0 L, ∃ y ∈ Ioo 0 L, c x ≠ c y)
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {Dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D2ψ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψc : ContinuousOn ψ (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψpos : ∀ x ∈ closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, 0 < ψ x)
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ →
      HasW2pWeakDerivs {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} q ψ Dψ D2ψ)
    (hDψc : ∀ i, ContinuousOn (Dψ i)
      (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψL : ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}),
      -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c (x 0) * ψ x) = μ * ψ x)
    (hψB : ∀ x ∈ frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      ∑ i, inwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} x i *
        Dψ i x = 0) :
    ∀ x ∈ {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, Dψ 0 x < 0 := by
  set Ω := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} with hΩdef
  obtain ⟨hΩo, -, -⟩ := interval1_props hL
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  set emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => t • e with hemb
  have hemb0 : ∀ t, emb t 0 = t := fun t => by simp [hemb, e]
  have hembx : ∀ x : EuclideanSpace ℝ (Fin 1), emb (x 0) = x := fun x => by
    ext i
    fin_cases i
    simp [hemb, e]
  have hembc : Continuous emb := continuous_id.smul continuous_const
  have hembd : ∀ t, HasDerivAt emb e t := fun t => by
    simpa using (hasDerivAt_id t).smul_const e
  have hIoo : MapsTo emb (Ioo 0 L) Ω := fun t ht => by
    change 0 < emb t 0 ∧ emb t 0 < L
    rw [hemb0]
    exact ht
  have hIcc : MapsTo emb (Icc 0 L) (closure Ω) := by
    intro t ht
    rw [← closure_Ioo hL.ne] at ht
    exact (closure_mono (image_subset_iff.2 hIoo)) (image_closure_subset_closure_image hembc
      (mem_image_of_mem emb ht))
  have hfr : ∀ t, (t = 0 ∨ t = L) → emb t ∈ frontier Ω := by
    intro t ht
    refine ⟨hIcc ⟨?_, ?_⟩, ?_⟩
    · rcases ht with h | h
      · exact h.symm.le
      · rw [h]
        exact hL.le
    · rcases ht with h | h
      · rw [h]
        exact hL.le
      · exact h.le
    · rw [hΩo.interior_eq]
      intro hm
      have hm' : 0 < emb t 0 ∧ emb t 0 < L := hm
      rw [hemb0] at hm'
      rcases ht with h | h
      · linarith [hm'.1]
      · linarith [hm'.2]
  have hccΩ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) Ω := by
    refine hc_cont.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.continuousOn
      fun x hx => ?_
    exact ⟨hx.1.le, hx.2.le⟩
  have hcl := hasFDerivAt_drift_eigen hΩo hd.ne' hccΩ hψc hψW hDψc hψL
  have key := neg_of_drift_ode (L := L) (α := α) (μ := μ) hd (c := c) (Ψ := ψ ∘ emb)
    (Ψ₁ := Dψ 0 ∘ emb) (fun t ht => hψpos _ (hIcc ht)) ((hDψc 0).comp hembc.continuousOn hIcc)
    (fun t ht => ?_) ?_ ?_ hc_anti hc_ne
  · intro x hx
    have := key (x 0) hx
    simpa [hembx] using this
  · have hx := (hcl (emb t) (hIoo ht)).2
    have := hx.comp_hasDerivAt t (hembd t)
    simpa [Function.comp_def, hemb0, e] using this
  · have h0 := hψB (emb 0) (hfr 0 (Or.inl rfl))
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_left 0 hL (hemb0 0)] at h0
    simpa using h0
  · have h0 := hψB (emb L) (hfr L (Or.inr rfl))
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_right 0 hL (hemb0 L)] at h0
    simpa using h0

/-- The coordinate line `t ↦ t e₀` of `ℝ¹`. -/
noncomputable def emb1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

theorem emb1_apply (t : ℝ) : emb1 t 0 = t := by simp [emb1]

theorem emb1_coord (x : EuclideanSpace ℝ (Fin 1)) : emb1 (x 0) = x := by
  ext i
  fin_cases i
  simp [emb1]

theorem continuous_emb1 : Continuous emb1 := continuous_id.smul continuous_const

theorem hasDerivAt_emb1 (t : ℝ) :
    HasDerivAt emb1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
  have h := (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  rw [one_smul] at h
  exact h

/-- **The eigenfunction on the line**: for a strong eigenpair of the drift problem on `(0, L)`,
`Ψ = ψ ∘ emb1` and `Ψ₁ = ψ' ∘ emb1` are continuous on `[0, L]`, `Ψ > 0`, `Ψ' = Ψ₁` and
`Ψ₁' = −(αΨ₁ + (c + μ)Ψ)/d` in `(0, L)`, and `Ψ₁(0) = Ψ₁(L) = 0`. -/
theorem drift_real_data {L d α μ : ℝ} (hL : 0 < L) (hd : 0 < d)
    {c : ℝ → ℝ} (hc_cont : ContinuousOn c (Icc 0 L))
    {ψ : EuclideanSpace ℝ (Fin 1) → ℝ} {Dψ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    {D2ψ : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hψc : ContinuousOn ψ (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψpos : ∀ x ∈ closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}, 0 < ψ x)
    (hψW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ →
      HasW2pWeakDerivs {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} q ψ Dψ D2ψ)
    (hDψc : ∀ i, ContinuousOn (Dψ i)
      (closure {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}))
    (hψL : ∀ᵐ x ∂(volume.restrict {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L}),
      -(d * ∑ i, D2ψ i i x + α * Dψ 0 x + c (x 0) * ψ x) = μ * ψ x)
    (hψB : ∀ x ∈ frontier {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L},
      ∑ i, inwardUnitNormal {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} x i *
        Dψ i x = 0) :
    ContinuousOn (ψ ∘ emb1) (Icc 0 L) ∧ ContinuousOn (Dψ 0 ∘ emb1) (Icc 0 L) ∧
      (∀ t ∈ Icc 0 L, 0 < ψ (emb1 t)) ∧
      (∀ t ∈ Ioo 0 L, HasDerivAt (ψ ∘ emb1) (Dψ 0 (emb1 t)) t ∧
        HasDerivAt (Dψ 0 ∘ emb1) (-(α * Dψ 0 (emb1 t) + (c t + μ) * ψ (emb1 t)) / d) t) ∧
      Dψ 0 (emb1 0) = 0 ∧ Dψ 0 (emb1 L) = 0 := by
  set Ω := {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < L} with hΩdef
  obtain ⟨hΩo, -, -⟩ := interval1_props hL
  have hIoo : MapsTo emb1 (Ioo 0 L) Ω := fun t ht => by
    change 0 < emb1 t 0 ∧ emb1 t 0 < L
    rw [emb1_apply]
    exact ht
  have hIcc : MapsTo emb1 (Icc 0 L) (closure Ω) := by
    intro t ht
    rw [← closure_Ioo hL.ne] at ht
    exact (closure_mono (image_subset_iff.2 hIoo))
      (image_closure_subset_closure_image continuous_emb1 (mem_image_of_mem emb1 ht))
  have hfr : ∀ t, (t = 0 ∨ t = L) → emb1 t ∈ frontier Ω := by
    intro t ht
    refine ⟨hIcc ⟨?_, ?_⟩, ?_⟩
    · rcases ht with h | h
      · exact h.symm.le
      · rw [h]
        exact hL.le
    · rcases ht with h | h
      · rw [h]
        exact hL.le
      · exact h.le
    · rw [hΩo.interior_eq]
      intro hm
      have hm' : 0 < emb1 t 0 ∧ emb1 t 0 < L := hm
      rw [emb1_apply] at hm'
      rcases ht with h | h
      · linarith [hm'.1]
      · linarith [hm'.2]
  have hccΩ : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 1) => c (x 0)) Ω := by
    refine hc_cont.comp
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous.continuousOn
      fun x hx => ?_
    exact ⟨hx.1.le, hx.2.le⟩
  have hcl := hasFDerivAt_drift_eigen hΩo hd.ne' hccΩ hψc hψW hDψc hψL
  refine ⟨hψc.comp continuous_emb1.continuousOn hIcc,
    (hDψc 0).comp continuous_emb1.continuousOn hIcc, fun t ht => hψpos _ (hIcc ht),
    fun t ht => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (hcl (emb1 t) (hIoo ht)).1.comp_hasDerivAt t (hasDerivAt_emb1 t)
    simpa [Function.comp_def] using this
  · have := (hcl (emb1 t) (hIoo ht)).2.comp_hasDerivAt t (hasDerivAt_emb1 t)
    simpa [Function.comp_def, emb1_apply] using this
  · have h0 := hψB (emb1 0) (hfr 0 (Or.inl rfl))
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_left 0 hL (emb1_apply 0)] at h0
    simpa using h0
  · have h0 := hψB (emb1 L) (hfr L (Or.inr rfl))
    rw [Fin.sum_univ_one, inwardUnitNormal_slab_of_eq_right 0 hL (emb1_apply L)] at h0
    simpa using h0

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
