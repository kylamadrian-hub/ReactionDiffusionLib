/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Group.LIntegral
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique

/-!
# The ray lemma: `D_k z = 0` on the half-space cylinder forces `z = 0`

Let `Q = {t > T, x_k > 0}` (`neumannCyl k T`), `1 ≤ p < ∞`, and let `u ∈ L_p(Q)` be the
`L_p(Q)`-limit of functions `v_n` whose derivatives along `e_k` exist at the points of `Q`, are
continuous in `Q`, and tend to `0` in `L_p(Q)`. Then `u = 0` a.e. in `Q` (`ae_eq_zero_of_ray`).

Proof. For `h ≥ 0`, `τ_h f(z) = f(z + h e_k)` maps `L_p(Q)` to itself without increasing norms
(`Q + h e_k ⊆ Q`). By the fundamental theorem of calculus along `e_k`, Hölder's inequality on
`(0, h)` and Tonelli's theorem, `‖τ_h v − v‖_{L_p(Q)} ≤ h ‖D_k v‖_{L_p(Q)}`. In the limit
`τ_1 u = u` a.e. in `Q`. The slabs `S_m = Q ∩ {m < x_k ≤ m + 1}`, `m ∈ ℕ`, partition `Q` and
`τ_1⁻¹ S_{m+1} = S_m`, so `∫_{S_m} |u|^p` does not depend on `m`; its sum over `m` is
`∫_Q |u|^p < ∞`, hence every term vanishes.

Corollary `IsW12pSobolev.ae_eq_zero_of_dK`: `u ∈ W^{1,2}_p(Q)` with `D_k u = 0` a.e. in `Q`
vanishes a.e. in `Q`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Definition 2.2.1 of `W^{1,2}_p`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- The unit vector `e_k` of the space variables, in `ℝ × ℝ^d`. -/
def eK (k : Fin d) : ℝ × (Fin d → ℝ) := (0, Pi.single k 1)

theorem add_smul_eK (k : Fin d) (z : ℝ × (Fin d → ℝ)) (r : ℝ) :
    z + r • eK k = (z.1, Function.update z.2 k (z.2 k + r)) := by
  ext j
  · simp [eK]
  · by_cases hj : j = k
    · subst hj; simp [eK]
    · simp [eK, hj]

theorem add_smul_eK_fst (k : Fin d) (z : ℝ × (Fin d → ℝ)) (r : ℝ) :
    (z + r • eK k).1 = z.1 := by simp [eK]

theorem add_smul_eK_snd_self (k : Fin d) (z : ℝ × (Fin d → ℝ)) (r : ℝ) :
    (z + r • eK k).2 k = z.2 k + r := by simp [eK]

theorem mem_neumannCyl_add {k : Fin d} {T : WithBot ℝ} {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ neumannCyl k T) {r : ℝ} (hr : 0 ≤ r) : z + r • eK k ∈ neumannCyl k T := by
  have h1 : T < (z.1 : WithBot ℝ) := hz.1
  have h2 : 0 < z.2 k := hz.2
  refine ⟨?_, ?_⟩
  · change T < ((z + r • eK k).1 : WithBot ℝ)
    rwa [add_smul_eK_fst]
  · change 0 < (z + r • eK k).2 k
    rw [add_smul_eK_snd_self]; linarith

/-! ### Translation along `e_k` on `L_p(Q)` -/

theorem measurePreserving_add_eK (k : Fin d) (h : ℝ) :
    MeasurePreserving (fun z : ℝ × (Fin d → ℝ) => z + h • eK k) volume volume :=
  measurePreserving_add_right volume (h • eK k)

/-- The translation `z ↦ z + h e_k`, `h ≥ 0`, is quasi-measure-preserving on `Q`. -/
theorem quasiMeasurePreserving_add_eK (k : Fin d) (T : WithBot ℝ) {h : ℝ} (hh : 0 ≤ h) :
    QuasiMeasurePreserving (fun z : ℝ × (Fin d → ℝ) => z + h • eK k)
      (volume.restrict (neumannCyl k T)) (volume.restrict (neumannCyl k T)) := by
  have hm : Measurable fun z : ℝ × (Fin d → ℝ) => z + h • eK k := measurable_add_const _
  refine ⟨hm.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  rw [Measure.restrict_apply hs] at hs0
  refine measure_mono_null (fun z hz => ?_) ((measurePreserving_add_eK k h).preimage_null hs0)
  exact ⟨hz.1, mem_neumannCyl_add hz.2 hh⟩

theorem lintegral_comp_add_eK_le (k : Fin d) (T : WithBot ℝ) {h : ℝ} (hh : 0 ≤ h)
    (F : ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ z in neumannCyl k T, F (z + h • eK k) ≤ ∫⁻ z in neumannCyl k T, F z := by
  have hQ := measurableSet_neumannCyl k T
  rw [← lintegral_indicator hQ, ← lintegral_indicator hQ]
  calc ∫⁻ z, (neumannCyl k T).indicator (fun z => F (z + h • eK k)) z
      ≤ ∫⁻ z, (neumannCyl k T).indicator F (z + h • eK k) := by
        refine lintegral_mono fun z => ?_
        by_cases hz : z ∈ neumannCyl k T
        · rw [indicator_of_mem hz, indicator_of_mem (mem_neumannCyl_add hz hh)]
        · rw [indicator_of_notMem hz]; exact zero_le
    _ = ∫⁻ z, (neumannCyl k T).indicator F z :=
        lintegral_add_right_eq_self (fun z => (neumannCyl k T).indicator F z) (h • eK k)

theorem eLpNorm_comp_add_eK_le {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {h : ℝ} (hh : 0 ≤ h) {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (neumannCyl k T))) :
    eLpNorm (fun z => f (z + h • eK k)) p (volume.restrict (neumannCyl k T)) ≤
      eLpNorm f p (volume.restrict (neumannCyl k T)) := by
  have hτ : AEStronglyMeasurable (fun z => f (z + h • eK k))
      (volume.restrict (neumannCyl k T)) :=
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_eK k T hh)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hτ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf]
  exact ENNReal.rpow_le_rpow (lintegral_comp_add_eK_le k T hh (fun z => ‖f z‖ₑ ^ p.toReal))
    (by positivity)

/-! ### The translation estimate for differentiable functions -/

/-- Hölder on an interval: `(∫_0^h f)^p ≤ h^{p−1} ∫_0^h f^p`. -/
theorem lintegral_Ioc_rpow_le {p : ℝ} (hp : 1 ≤ p) {h : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioc 0 h))) :
    (∫⁻ r in Ioc 0 h, f r) ^ p ≤
      ENNReal.ofReal h ^ (p - 1) * ∫⁻ r in Ioc 0 h, f r ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have H := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ zero_lt_one hp hf.aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, div_one, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero] at H
  calc (∫⁻ r in Ioc 0 h, f r) ^ p
      ≤ ((∫⁻ r in Ioc 0 h, f r ^ p) ^ (1 / p) * ENNReal.ofReal h ^ (1 - 1 / p)) ^ p :=
        ENNReal.rpow_le_rpow H hp0.le
    _ = ENNReal.ofReal h ^ (p - 1) * ∫⁻ r in Ioc 0 h, f r ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
        congr 2
        field_simp

section Translate

variable {k : Fin d} {T : WithBot ℝ} {v g : ℝ × (Fin d → ℝ) → ℂ}

/-- The extension by zero of a function continuous in `Q` is measurable. -/
theorem measurable_indicator_of_continuousOn (hg : ContinuousOn g (neumannCyl k T)) :
    Measurable ((neumannCyl k T).indicator g) := by
  classical
  rw [← piecewise_eq_indicator]
  exact hg.measurable_piecewise continuousOn_const (measurableSet_neumannCyl k T)

/-- **Pointwise bound** (fundamental theorem of calculus along `e_k`). -/
theorem enorm_translate_sub_le
    (hv : ∀ z ∈ neumannCyl k T,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 k s)) (g z) (z.2 k))
    (hg : ContinuousOn g (neumannCyl k T)) {z : ℝ × (Fin d → ℝ)} (hz : z ∈ neumannCyl k T)
    {h : ℝ} (hh : 0 ≤ h) :
    ‖v (z + h • eK k) - v z‖ₑ ≤
      ∫⁻ r in Ioc 0 h, ‖(neumannCyl k T).indicator g (z + r • eK k)‖ₑ := by
  have hderiv : ∀ r : ℝ, 0 ≤ r →
      HasDerivAt (fun r' => v (z + r' • eK k)) (g (z + r • eK k)) r := by
    intro r hr
    set y := z + r • eK k
    have hy := hv y (mem_neumannCyl_add hz hr)
    rw [add_smul_eK_snd_self] at hy
    have hy' := hy.comp_const_add (z.2 k) r
    refine hy'.congr_of_eventuallyEq (Eventually.of_forall fun r' => ?_)
    simp only [y, add_smul_eK, Function.update_idem]
  have hcont : ContinuousOn (fun r => g (z + r • eK k)) (Icc 0 h) :=
    hg.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun r hr => mem_neumannCyl_add hz hr.1
  have hftc : ∫ r in (0 : ℝ)..h, g (z + r • eK k) = v (z + h • eK k) - v (z + (0 : ℝ) • eK k) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hderiv r (by rw [uIcc_of_le hh] at hr; exact hr.1))
      (hcont.intervalIntegrable_of_Icc hh)
  rw [zero_smul, add_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le hh]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  rw [indicator_of_mem (mem_neumannCyl_add hz hr.1.le)]

/-- **The translation estimate** `∫_Q |v(z + h e_k) − v(z)|^p ≤ h^p ∫_Q |D_k v|^p`. -/
theorem lintegral_translate_sub_le
    (hv : ∀ z ∈ neumannCyl k T,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 k s)) (g z) (z.2 k))
    (hg : ContinuousOn g (neumannCyl k T)) {p : ℝ} (hp : 1 ≤ p) {h : ℝ} (hh : 0 ≤ h) :
    ∫⁻ z in neumannCyl k T, ‖v (z + h • eK k) - v z‖ₑ ^ p ≤
      ENNReal.ofReal h ^ p * ∫⁻ z in neumannCyl k T, ‖g z‖ₑ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set G := (neumannCyl k T).indicator g
  have hGm : Measurable G := measurable_indicator_of_continuousOn hg
  have hFm : Measurable (Function.uncurry fun (z : ℝ × (Fin d → ℝ)) (r : ℝ) =>
      ‖G (z + r • eK k)‖ₑ ^ p) :=
    ((hGm.comp (measurable_fst.add (measurable_snd.smul_const _))).eNorm).pow_const _
  calc ∫⁻ z in neumannCyl k T, ‖v (z + h • eK k) - v z‖ₑ ^ p
      ≤ ∫⁻ z in neumannCyl k T, ENNReal.ofReal h ^ (p - 1) *
          ∫⁻ r in Ioc 0 h, ‖G (z + r • eK k)‖ₑ ^ p := by
        refine setLIntegral_mono' (measurableSet_neumannCyl k T) fun z hz => ?_
        refine (ENNReal.rpow_le_rpow (enorm_translate_sub_le hv hg hz hh) hp0.le).trans ?_
        exact lintegral_Ioc_rpow_le hp
          ((hGm.comp (measurable_const.add (measurable_id.smul_const _))).eNorm.aemeasurable)
    _ ≤ ENNReal.ofReal h ^ (p - 1) * ∫⁻ z, ∫⁻ r in Ioc 0 h, ‖G (z + r • eK k)‖ₑ ^ p := by
        rw [lintegral_const_mul' _ _ (by
          exact ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)]
        gcongr
        exact Measure.restrict_le_self
    _ = ENNReal.ofReal h ^ (p - 1) * ∫⁻ r in Ioc 0 h, ∫⁻ z, ‖G (z + r • eK k)‖ₑ ^ p := by
        rw [lintegral_lintegral_swap hFm.aemeasurable]
    _ = ENNReal.ofReal h ^ (p - 1) * (ENNReal.ofReal h * ∫⁻ z in neumannCyl k T, ‖g z‖ₑ ^ p) := by
        congr 1
        have hc : ∀ r : ℝ, ∫⁻ z, ‖G (z + r • eK k)‖ₑ ^ p = ∫⁻ z in neumannCyl k T, ‖g z‖ₑ ^ p :=
          fun r => by
            rw [lintegral_add_right_eq_self (fun z => ‖G z‖ₑ ^ p) (r • eK k),
              ← lintegral_indicator (measurableSet_neumannCyl k T)]
            refine lintegral_congr fun z => ?_
            by_cases hz : z ∈ neumannCyl k T
            · simp [G, hz]
            · simp [G, hz, ENNReal.zero_rpow_of_pos hp0]
        simp_rw [hc]
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    _ = ENNReal.ofReal h ^ p * ∫⁻ z in neumannCyl k T, ‖g z‖ₑ ^ p := by
        rw [← mul_assoc]
        congr 1
        rcases hh.eq_or_lt with h0 | hpos
        · subst h0
          simp [ENNReal.zero_rpow_of_pos hp0]
        · conv_rhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top,
            ENNReal.rpow_one]

/-- The translation estimate in `L_p` form. -/
theorem eLpNorm_translate_sub_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    (hv : ∀ z ∈ neumannCyl k T,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 k s)) (g z) (z.2 k))
    (hg : ContinuousOn g (neumannCyl k T))
    (hvm : AEStronglyMeasurable v (volume.restrict (neumannCyl k T))) {h : ℝ} (hh : 0 ≤ h) :
    eLpNorm (fun z => v (z + h • eK k) - v z) p (volume.restrict (neumannCyl k T)) ≤
      ENNReal.ofReal h * eLpNorm g p (volume.restrict (neumannCyl k T)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hpr : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hp hp1
  have hpr0 : 0 < p.toReal := zero_lt_one.trans_le hpr
  have hτ : AEStronglyMeasurable (fun z => v (z + h • eK k) - v z)
      (volume.restrict (neumannCyl k T)) :=
    (hvm.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_eK k T hh)).sub hvm
  have hgm : AEStronglyMeasurable g (volume.restrict (neumannCyl k T)) :=
    hg.aestronglyMeasurable (measurableSet_neumannCyl k T)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hτ,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hgm]
  calc (∫⁻ z in neumannCyl k T, ‖v (z + h • eK k) - v z‖ₑ ^ p.toReal) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal h ^ p.toReal * ∫⁻ z in neumannCyl k T, ‖g z‖ₑ ^ p.toReal) ^
          (1 / p.toReal) := by
        gcongr
        exact lintegral_translate_sub_le hv hg hpr hh
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hpr0.ne', ENNReal.rpow_one]

end Translate

/-! ### Translation invariance forces `0` -/

/-- The slab `S_m = Q ∩ {m < x_k ≤ m + 1}`. -/
def slab (k : Fin d) (T : WithBot ℝ) (m : ℕ) : Set (ℝ × (Fin d → ℝ)) :=
  neumannCyl k T ∩ {z | (m : ℝ) < z.2 k ∧ z.2 k ≤ m + 1}

theorem measurableSet_slab (k : Fin d) (T : WithBot ℝ) (m : ℕ) : MeasurableSet (slab k T m) :=
  (measurableSet_neumannCyl k T).inter
    ((measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)).inter
      (measurableSet_le ((measurable_pi_apply k).comp measurable_snd) measurable_const))

theorem preimage_slab_succ (k : Fin d) (T : WithBot ℝ) (m : ℕ) :
    (fun z : ℝ × (Fin d → ℝ) => z + (1 : ℝ) • eK k) ⁻¹' slab k T (m + 1) = slab k T m := by
  ext z
  simp only [slab, neumannCyl, halfSpace, mem_preimage, mem_inter_iff, mem_ofPred_eq,
    add_smul_eK_fst, add_smul_eK_snd_self, Nat.cast_add, Nat.cast_one]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  constructor
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, -⟩, h2, h3⟩
    exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩

theorem iUnion_slab (k : Fin d) (T : WithBot ℝ) : ⋃ m, slab k T m = neumannCyl k T := by
  ext z
  simp only [slab, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨m, hz, -⟩; exact hz
  · intro hz
    have hx : 0 < z.2 k := hz.2
    have hc : 1 ≤ ⌈z.2 k⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hx).ne'
    refine ⟨⌈z.2 k⌉₊ - 1, hz, ?_, ?_⟩
    · rw [Nat.cast_sub hc, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hx.le]
    · rw [Nat.cast_sub hc, Nat.cast_one, sub_add_cancel]
      exact Nat.le_ceil _

theorem pairwise_disjoint_slab (k : Fin d) (T : WithBot ℝ) :
    Pairwise (Function.onFun Disjoint (slab k T)) := by
  intro m m' hne
  refine Set.disjoint_left.2 fun z hz hz' => hne ?_
  obtain ⟨-, h1, h2⟩ := hz
  obtain ⟨-, h1', h2'⟩ := hz'
  rcases lt_trichotomy m m' with h | h | h
  · have : (m : ℝ) + 1 ≤ m' := by exact_mod_cast h
    linarith
  · exact h
  · have : (m' : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith

/-- **Translation invariance on `Q` forces `0`.** If `u ∈ L_p(Q)` (`0 < p < ∞`) and
`u(z + e_k) = u(z)` for a.e. `z ∈ Q`, then `u = 0` a.e. in `Q`. -/
theorem ae_eq_zero_of_translate_eq {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {u : ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemLp u p (volume.restrict (neumannCyl k T)))
    (hinv : ∀ᵐ z ∂volume.restrict (neumannCyl k T), u (z + (1 : ℝ) • eK k) = u z) :
    u =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set F : ℝ × (Fin d → ℝ) → ℝ≥0∞ := fun z => ‖u z‖ₑ ^ p.toReal
  set I : ℕ → ℝ≥0∞ := fun m => ∫⁻ z in slab k T m, F z
  have hstep : ∀ m, I (m + 1) = I m := by
    intro m
    simp only [I]
    rw [← preimage_slab_succ k T m] at *
    rw [← (measurePreserving_add_eK k 1).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight _) F (slab k T (m + 1))]
    rw [preimage_slab_succ]
    refine setLIntegral_congr_fun_ae (measurableSet_slab k T m) ?_
    have hsub : slab k T m ⊆ neumannCyl k T := inter_subset_left
    have := ae_restrict_of_ae_restrict_of_subset hsub hinv
    rw [ae_restrict_iff' (measurableSet_slab k T m)] at this
    filter_upwards [this] with z hz hzS
    simp only [F, hz hzS]
  have hconst : ∀ m, I m = I 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [hstep, ih]
  have hsum : ∫⁻ z in neumannCyl k T, F z = ∑' m, I m := by
    rw [← iUnion_slab k T]
    exact lintegral_iUnion (measurableSet_slab k T) (pairwise_disjoint_slab k T) F
  have hfin : ∫⁻ z in neumannCyl k T, F z < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp hu.eLpNorm_lt_top
  have hI0 : I 0 = 0 := by
    by_contra hne
    have : ∑' m, I m = ∞ := by
      simp_rw [hconst]; exact ENNReal.tsum_const_eq_top_of_ne_zero hne
    rw [← hsum] at this
    exact hfin.ne this
  have hzero : ∫⁻ z in neumannCyl k T, F z = 0 := by
    rw [hsum]; simp [hconst, hI0]
  have hFm : AEMeasurable F (volume.restrict (neumannCyl k T)) :=
    hu.aestronglyMeasurable.eNorm.pow_const _
  filter_upwards [(lintegral_eq_zero_iff' hFm).1 hzero] with z hz
  simp only [F, Pi.zero_apply] at hz ⊢
  rcases ENNReal.rpow_eq_zero_iff.1 hz with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact eNorm_eq_zero.1 h1
  · exact absurd h2 (not_lt.2 hpr.le)

/-- **The ray lemma.** On `Q = {t > T, x_k > 0}`, `1 ≤ p < ∞`: if `u ∈ L_p(Q)` is the
`L_p(Q)`-limit of functions `v_n` with derivatives `g_n = D_k v_n` along `e_k` at the points of
`Q`, continuous in `Q`, and `g_n → 0` in `L_p(Q)`, then `u = 0` a.e. in `Q`. -/
theorem ae_eq_zero_of_ray {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {u : ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemLp u p (volume.restrict (neumannCyl k T)))
    {v g : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ n, ∀ z ∈ neumannCyl k T,
      HasDerivAt (fun s : ℝ => v n (z.1, Function.update z.2 k s)) (g n z) (z.2 k))
    (hg : ∀ n, ContinuousOn (g n) (neumannCyl k T))
    (hvm : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (neumannCyl k T)))
    (hvu : Tendsto (fun n => eLpNorm (v n - u) p (volume.restrict (neumannCyl k T))) atTop
      (𝓝 0))
    (hg0 : Tendsto (fun n => eLpNorm (g n) p (volume.restrict (neumannCyl k T))) atTop
      (𝓝 0)) :
    u =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set μ := volume.restrict (neumannCyl k T)
  have hum := hu.aestronglyMeasurable
  have hτ : ∀ {f : ℝ × (Fin d → ℝ) → ℂ}, AEStronglyMeasurable f μ →
      AEStronglyMeasurable (fun z => f (z + (1 : ℝ) • eK k)) μ := fun hf =>
    hf.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_eK k T zero_le_one)
  -- `‖τ u − u‖ ≤ 2 ‖v_n − u‖ + ‖g_n‖`
  have hbound : ∀ n, eLpNorm (fun z => u (z + (1 : ℝ) • eK k) - u z) p μ ≤
      eLpNorm (v n - u) p μ + eLpNorm (v n - u) p μ + eLpNorm (g n) p μ := by
    intro n
    have hsplit : (fun z => u (z + (1 : ℝ) • eK k) - u z) =
        (fun z => (u - v n) (z + (1 : ℝ) • eK k)) +
          (fun z => v n (z + (1 : ℝ) • eK k) - v n z) + (v n - u) := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply]; ring
    rw [hsplit]
    have e1 : eLpNorm (fun z => (u - v n) (z + (1 : ℝ) • eK k)) p μ ≤ eLpNorm (v n - u) p μ := by
      rw [← eLpNorm_neg (v n - u), neg_sub]
      exact eLpNorm_comp_add_eK_le hp0 hp k T zero_le_one (hum.sub (hvm n))
    have e2 : eLpNorm (fun z => v n (z + (1 : ℝ) • eK k) - v n z) p μ ≤ eLpNorm (g n) p μ := by
      have := eLpNorm_translate_sub_le hp1 hp (hv n) (hg n) (hvm n) zero_le_one
      rwa [ENNReal.ofReal_one, one_mul] at this
    calc _ ≤ eLpNorm (fun z => (u - v n) (z + (1 : ℝ) • eK k)) p μ +
          eLpNorm (fun z => v n (z + (1 : ℝ) • eK k) - v n z) p μ + eLpNorm (v n - u) p μ :=
          (eLpNorm_add_le hp1).trans (add_le_add (eLpNorm_add_le hp1) le_rfl)
      _ ≤ eLpNorm (v n - u) p μ + eLpNorm (g n) p μ + eLpNorm (v n - u) p μ := by gcongr
      _ = _ := by ring
  have hlim : Tendsto (fun n => eLpNorm (v n - u) p μ + eLpNorm (v n - u) p μ +
      eLpNorm (g n) p μ) atTop (𝓝 0) := by
    simpa using (hvu.add hvu).add hg0
  have hzero : eLpNorm (fun z => u (z + (1 : ℝ) • eK k) - u z) p μ = 0 :=
    le_antisymm (ge_of_tendsto' hlim hbound) zero_le
  rw [eLpNorm_eq_zero_iff hp0] at hzero
  refine ae_eq_zero_of_translate_eq hp0 hp hu ?_
  filter_upwards [hzero] with z hz
  exact sub_eq_zero.1 hz

/-- **Corollary.** `u ∈ W^{1,2}_p(Q)`, `Q = {t > T, x_k > 0}`, `1 ≤ p < ∞`, with `D_k u = 0` a.e. in
`Q` vanishes a.e. in `Q`. -/
theorem IsW12pSobolev.ae_eq_zero_of_dK {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (neumannCyl k T) u ut ux uxx)
    (hk : ux k =ᵐ[volume.restrict (neumannCyl k T)] 0) :
    u =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  obtain ⟨hu0, -, -, -, v, vt, vx, vxx, hw, hL, hc1, -, hc3, -⟩ := hu
  refine ae_eq_zero_of_ray hp1 hp hu0 (v := v) (g := fun n => vx n k)
    (fun n => (hw n).2.1 k) (fun n => ((hw n).2.2.2.2.2.1 k).2.1)
    (fun n => (hL n).1.aestronglyMeasurable) hc1 ((hc3 k).congr fun n => ?_)
  refine eLpNorm_congr_ae ?_
  filter_upwards [hk] with z hz
  simp [hz]

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
