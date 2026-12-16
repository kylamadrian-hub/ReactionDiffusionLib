/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.DensityW2
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.Witness

/-!
# Smooth approximation of `C^{1,1}`-type functions on the half-cylinder

Flattening layer of the bounded-domain assembly. The density theorem
`BoundaryStraightening.exists_smooth_approx_W2` starts from a `C^{1,2}(Q̄)` witness on
`Q = {x_k > 0}`. A
function transported through a `C^{1,1}` chart is not of this class: its second spatial
derivatives exist only almost everywhere. This file proves the same approximation for the
weaker class used after a `C^{1,1}` change of variables:
- `v` and `D_i v` are continuous on `Q̄`; `∂_t v` and `D_j D_i v` are only measurable;
- all four are bounded on `Q̄` and vanish for large `|z|`;
- `v` is Lipschitz along the time and space axes, `D_i v` along the space axes (on `Q̄`);
- the line derivatives exist almost everywhere in `Q`.

The Hestenes–Lions reflection `hext k (−3) 4` (BoundaryStraightening `HestenesExt`) and the complex
mollification `cconv` (BoundaryStraightening `ConvComplex`) only need such data. The everywhere line
derivatives of `BoundaryStraightening.hasDerivAt_hext_flat`/`_normal` are replaced by pointwise
versions,
and the null sets are transported through the reflections `reflA k c`, which are linear with
determinant `−c` (`quasiMeasurePreserving_reflA`).

Main results:
- `exists_smooth_approx_C11`: `C_c^∞` approximants in the four `L_p(Q)` norms;
- `isW12pSobolev_of_C11`: such a `v` is in `W^{1,2}_p(Q)` (Krylov, Definition 2.2.1).

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 7.6 (approximation by smooth functions) and Lemma 6.37
  (extension across a flat boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### The reflections are quasi-measure-preserving -/

/-- `reflA k c` is linear with determinant `−c`, hence quasi-measure-preserving for `c ≠ 0`. -/
theorem quasiMeasurePreserving_reflA (k : Fin d) {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (reflA k c) volume volume := by
  have := isAddHaarMeasure_volume_prod (d := d)
  set L : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)) := LinearMap.prodMap LinearMap.id
    (Matrix.toLin' (Matrix.diagonal (Function.update (1 : Fin d → ℝ) k (-c)))) with hLdef
  have hL : ⇑L = reflA k c := by
    funext z
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases hj : j = k
    · subst hj
      simp [L, reflA, Matrix.mulVec_diagonal]
    · simp [L, reflA, Matrix.mulVec_diagonal, hj]
  have hdet : LinearMap.det L ≠ 0 := by
    simp [L, LinearMap.det_prodMap, Matrix.det_diagonal, Finset.prod_update_of_mem, hc]
  rw [← hL]
  exact Measure.LinearMap.quasiMeasurePreserving volume L hdet

/-- An a.e. property pulls back through `reflA k c`, `c ≠ 0`. -/
theorem ae_reflA (k : Fin d) {c : ℝ} (hc : c ≠ 0) {P : ℝ × (Fin d → ℝ) → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), P z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), P (reflA k c z) :=
  QuasiMeasurePreserving.ae (quasiMeasurePreserving_reflA k hc) h

/-- `hext` of a measurable function is measurable. -/
theorem measurable_hext_of_measurable {k : Fin d} (a b : ℂ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : Measurable F) : Measurable (hext k a b F) := by
  unfold hext
  refine Measurable.ite (measurableSet_le measurable_const
    ((measurable_pi_apply k).comp measurable_snd)) hF ?_
  exact (measurable_const.mul (hF.comp (continuous_reflA k 1).measurable)).add
    (measurable_const.mul (hF.comp (continuous_reflA k (1 / 2)).measurable))

/-! ### Pointwise line derivatives of the reflection -/

/-- Pointwise form of `BoundaryStraightening.hasDerivAt_hext_flat`: the line derivative of
`hext k a b F`
along a flat direction at `z` (off `{x_k = 0}`) needs the derivative of `F` only at the points
used by the reflection. -/
theorem hasDerivAt_hext_flat_of {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0) {z : ℝ × (Fin d → ℝ)} (hz : z.2 k ≠ 0)
    (hpos : 0 < z.2 k → HasDerivAt (fun h : ℝ => F (z + h • w)) (G z) 0)
    (hneg : z.2 k < 0 →
      HasDerivAt (fun h : ℝ => F (reflA k 1 z + h • w)) (G (reflA k 1 z)) 0 ∧
      HasDerivAt (fun h : ℝ => F (reflA k (1 / 2) z + h • w)) (G (reflA k (1 / 2) z)) 0) :
    HasDerivAt (fun h : ℝ => hext k a b F (z + h • w)) (hext k a b G z) 0 := by
  have hk : ∀ s : ℝ, (z + s • w).2 k = z.2 k := fun s => by simp [hw]
  rcases lt_or_gt_of_ne hz with hn | hp
  · have e : (fun h : ℝ => hext k a b F (z + h • w)) =
        fun h => a * F (reflA k 1 z + h • w) + b * F (reflA k (1 / 2) z + h • w) := by
      funext h
      simp only [hext, hk, not_le.2 hn, ↓reduceIte, reflA_add_smul_of_flat _ hw]
    rw [e]
    have hv : hext k a b G z = a * G (reflA k 1 z) + b * G (reflA k (1 / 2) z) := by
      simp [hext, not_le.2 hn]
    rw [hv]
    exact ((hneg hn).1.const_mul a).add ((hneg hn).2.const_mul b)
  · have e : (fun h : ℝ => hext k a b F (z + h • w)) = fun h => F (z + h • w) := by
      funext h
      simp [hext, hk, hp.le]
    rw [e, show hext k a b G z = G z by simp [hext, hp.le]]
    exact hpos hp

/-- Pointwise form of `BoundaryStraightening.hasDerivAt_hext_normal`. -/
theorem hasDerivAt_hext_normal_of {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    {z : ℝ × (Fin d → ℝ)} (hz : z.2 k ≠ 0)
    (hpos : 0 < z.2 k → HasDerivAt (fun h : ℝ => F (z + h • dirX k)) (G z) 0)
    (hneg : z.2 k < 0 →
      HasDerivAt (fun h : ℝ => F (reflA k 1 z + h • dirX k)) (G (reflA k 1 z)) 0 ∧
      HasDerivAt (fun h : ℝ => F (reflA k (1 / 2) z + h • dirX k))
        (G (reflA k (1 / 2) z)) 0) :
    HasDerivAt (fun h : ℝ => hext k a b F (z + h • dirX k)) (hext k (-a) (-b / 2) G z) 0 := by
  have hk : ∀ s : ℝ, (z + s • dirX k).2 k = z.2 k + s := fun s => by
    rw [add_smul_dirX_snd]; simp
  have hc : Continuous fun h : ℝ => (z + h • dirX k).2 k := by
    simp_rw [hk]; fun_prop
  rcases lt_or_gt_of_ne hz with hn | hp
  · have hev : ∀ᶠ h in 𝓝 (0 : ℝ), (z + h • dirX k).2 k < 0 :=
      (hc.tendsto 0).eventually ((isOpen_lt continuous_id continuous_const).mem_nhds
        (by simpa using hn))
    have e : (fun h : ℝ => hext k a b F (z + h • dirX k)) =ᶠ[𝓝 0]
        fun h => a * F (reflA k 1 z + (-1 * h) • dirX k) +
          b * F (reflA k (1 / 2) z + (-(1 / 2) * h) • dirX k) := by
      filter_upwards [hev] with h hh
      simp only [hext, not_le.2 hh, ↓reduceIte, reflA_add_smul_self']
    have hv : hext k (-a) (-b / 2) G z =
        -a * G (reflA k 1 z) + -b / 2 * G (reflA k (1 / 2) z) := by
      simp [hext, not_le.2 hn]
    rw [hv]
    have d1 : ∀ c : ℝ,
        HasDerivAt (fun r : ℝ => F (reflA k c z + r • dirX k)) (G (reflA k c z)) 0 →
        HasDerivAt (fun h : ℝ => F (reflA k c z + (-c * h) • dirX k))
          ((-c : ℝ) • G (reflA k c z)) 0 := by
      intro c h1
      have h0 : HasDerivAt (fun r : ℝ => F (reflA k c z + r • dirX k)) (G (reflA k c z))
          (-c * 0) := by simpa using h1
      exact h0.scomp 0 ((hasDerivAt_id (0 : ℝ)).const_mul (-c) |>.congr_deriv (by simp))
    have d := ((d1 1 (hneg hn).1).const_mul a).add ((d1 (1 / 2) (hneg hn).2).const_mul b)
    refine (d.congr_of_eventuallyEq e).congr_deriv ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  · have hev : ∀ᶠ h in 𝓝 (0 : ℝ), 0 < (z + h • dirX k).2 k :=
      (hc.tendsto 0).eventually ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by simpa using hp))
    have e : (fun h : ℝ => hext k a b F (z + h • dirX k)) =ᶠ[𝓝 0]
        fun h => F (z + h • dirX k) := by
      filter_upwards [hev] with h hh
      simp only [hext, hh.le, ↓reduceIte]
    rw [show hext k (-a) (-b / 2) G z = G z by simp [hext, hp.le]]
    exact (hpos hp).congr_of_eventuallyEq e

/-- A.e. line derivative of the reflection along a direction `w` with `w_k = 0` or `w = e_k`,
from a.e. line derivatives of `F` in `Q` (packaged for both cases). -/
theorem ae_hasDerivAt_hext_flat {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    {w : ℝ × (Fin d → ℝ)} (hw : w.2 k = 0)
    (hd : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => F (z + h • w)) (G z) 0) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => hext k a b F (z + h • w)) (hext k a b G z) 0 := by
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z.2 k ≠ 0 := by
    have := HalfSpaceNeumann.volume_coord_eq_zero k
    rw [ae_iff]
    simpa using this
  filter_upwards [hae, hd, ae_reflA k one_ne_zero hd,
    ae_reflA k (by norm_num : (1 / 2 : ℝ) ≠ 0) hd] with z hz h0 h1 h2
  refine hasDerivAt_hext_flat_of hw hz h0 fun hn => ⟨h1 ?_, h2 ?_⟩
  · rw [reflA_snd_self]; linarith
  · rw [reflA_snd_self]; linarith

/-- A.e. line derivative of the reflection along `e_k`. -/
theorem ae_hasDerivAt_hext_normal {k : Fin d} {a b : ℂ} {F G : ℝ × (Fin d → ℝ) → ℂ}
    (hd : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => F (z + h • dirX k)) (G z) 0) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => hext k a b F (z + h • dirX k)) (hext k (-a) (-b / 2) G z) 0 := by
  have hae : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))), z.2 k ≠ 0 := by
    have := HalfSpaceNeumann.volume_coord_eq_zero k
    rw [ae_iff]
    simpa using this
  filter_upwards [hae, hd, ae_reflA k one_ne_zero hd,
    ae_reflA k (by norm_num : (1 / 2 : ℝ) ≠ 0) hd] with z hz h0 h1 h2
  refine hasDerivAt_hext_normal_of hz h0 fun hn => ⟨h1 ?_, h2 ?_⟩
  · rw [reflA_snd_self]; linarith
  · rw [reflA_snd_self]; linarith

/-! ### Bounds and support of the reflection on the closed half-space -/

theorem norm_hext_le_of {k : Fin d} {a b : ℂ} {F : ℝ × (Fin d → ℝ) → ℂ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, 0 ≤ z.2 k → ‖F z‖ ≤ M) (z : ℝ × (Fin d → ℝ)) :
    ‖hext k a b F z‖ ≤ (1 + ‖a‖ + ‖b‖) * M :=
  norm_hext_le hM0 (fun z hz => hM z (closure_lt_subset_le continuous_const
    ((continuous_apply k).comp continuous_snd) hz)) z

theorem hext_eq_zero_of_far_of {k : Fin d} {a b : ℂ} {F : ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}
    (hR : ∀ z, 0 ≤ z.2 k → R < ‖z‖ → F z = 0) {z : ℝ × (Fin d → ℝ)} (hz : 2 * |R| < ‖z‖) :
    hext k a b F z = 0 :=
  hext_eq_zero_of_far (fun z hz => hR z (closure_lt_subset_le continuous_const
    ((continuous_apply k).comp continuous_snd) hz)) hz

/-! ### The approximation theorem -/

/-- **Smooth approximation of `C^{1,1}`-type functions on `Q = {x_k > 0}`.** Let `v` and
`D_i v = vx i` be continuous on `Q̄`, let `vt` and `vxx i j` be measurable, all bounded by `B`
and vanishing for `|z| > R` on `Q̄`; let `v` be `B`-Lipschitz along the time axis and the space
axes, and `vx i` along the space axes (on `Q̄`); and let the line derivatives
`∂_t v = vt`, `D_i v = vx i`, `D_j (vx i) = vxx i j` hold a.e. in `Q`. Then for every `δ > 0`
there is `ψ ∈ C_c^∞(ℝ^{d+1})` with `ψ, ∂_t ψ, D_i ψ, D_j D_i ψ` within `δ` of
`v, vt, vx i, vxx i j` in `L_p(Q)`. -/
theorem exists_smooth_approx_C11 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {B R : ℝ} (hB0 : 0 ≤ B)
    (hvc : ContinuousOn v (closure (halfCyl k)))
    (hvxc : ∀ i, ContinuousOn (vx i) (closure (halfCyl k)))
    (hvtm : Measurable vt) (hvxxm : ∀ i j, Measurable (vxx i j))
    (hvB : ∀ z, 0 ≤ z.2 k → ‖v z‖ ≤ B) (hvtB : ∀ z, 0 ≤ z.2 k → ‖vt z‖ ≤ B)
    (hvxB : ∀ i z, 0 ≤ z.2 k → ‖vx i z‖ ≤ B)
    (hvxxB : ∀ i j z, 0 ≤ z.2 k → ‖vxx i j z‖ ≤ B)
    (hvR : ∀ z, 0 ≤ z.2 k → R < ‖z‖ → v z = 0) (hvtR : ∀ z, 0 ≤ z.2 k → R < ‖z‖ → vt z = 0)
    (hvxR : ∀ i z, 0 ≤ z.2 k → R < ‖z‖ → vx i z = 0)
    (hvxxR : ∀ i j z, 0 ≤ z.2 k → R < ‖z‖ → vxx i j z = 0)
    (hLt : ∀ z₀ (a b : ℝ), 0 ≤ z₀.2 k →
      ‖v (z₀ + a • dirT) - v (z₀ + b • dirT)‖ ≤ B * |a - b|)
    (hLx : ∀ i z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX i).2 k → 0 ≤ (z₀ + b • dirX i).2 k →
      ‖v (z₀ + a • dirX i) - v (z₀ + b • dirX i)‖ ≤ B * |a - b|)
    (hLxx : ∀ i l z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX l).2 k → 0 ≤ (z₀ + b • dirX l).2 k →
      ‖vx i (z₀ + a • dirX l) - vx i (z₀ + b • dirX l)‖ ≤ B * |a - b|)
    (hdt : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => v (z + h • dirT)) (vt z) 0)
    (hdx : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => v (z + h • dirX i)) (vx i z) 0)
    (hdxx : ∀ i l, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => vx i (z + h • dirX l)) (vxx i l z) 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ψ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      eLpNorm (ψ - v) p (volume.restrict (halfCyl k)) ≤ δ ∧
      eLpNorm ((fun z => fderiv ℝ ψ z dirT) - vt) p (volume.restrict (halfCyl k)) ≤ δ ∧
      (∀ i, eLpNorm ((fun z => fderiv ℝ ψ z (dirX i)) - vx i) p
        (volume.restrict (halfCyl k)) ≤ δ) ∧
      ∀ i j, eLpNorm ((fun z => fderiv ℝ (fun z => fderiv ℝ ψ z (dirX i)) z (dirX j)) -
        vxx i j) p (volume.restrict (halfCyl k)) ≤ δ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set Q := halfCyl k with hQdef
  have hQo : IsOpen Q := isOpen_halfCyl k
  have flat : ∀ {i : Fin d}, i ≠ k → ∀ (z₀ : ℝ × (Fin d → ℝ)) (s : ℝ),
      (z₀ + s • dirX i).2 k = z₀.2 k := fun {i} hik z₀ s => by
    rw [add_smul_dirX_snd]; simp [Ne.symm hik]
  -- the reflected functions
  set e0 := hext k (-3) 4 v
  set et := hext k (-3) 4 vt
  set ex : Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i => hext k (cfA k i) (cfB k i) (vx i)
  set exx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
    fun i l => hext k (cffA k i l) (cffB k i l) (vxx i l)
  have he0c : Continuous e0 := continuous_hext (by norm_num) hvc
  have hexc : ∀ i, Continuous (ex i) := fun i => continuous_hext (cfA_add_cfB k i) (hvxc i)
  have hm0 : Measurable e0 := measurable_hext _ _ hvc
  have hmt : Measurable et := measurable_hext_of_measurable _ _ hvtm
  have hmx : ∀ i, Measurable (ex i) := fun i => measurable_hext _ _ (hvxc i)
  have hmxx : ∀ i l, Measurable (exx i l) := fun i l =>
    measurable_hext_of_measurable _ _ (hvxxm i l)
  have De0t : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => e0 (z + h • dirT)) (et z) 0 :=
    ae_hasDerivAt_hext_flat (dirT_snd k) hdt
  have De0x : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => e0 (z + h • dirX i)) (ex i z) 0 := by
    intro i
    by_cases hik : i = k
    · subst hik
      have := ae_hasDerivAt_hext_normal (a := -3) (b := 4) (hdx i)
      simpa only [ex, cfA, cfB, ↓reduceIte] using this
    · have := ae_hasDerivAt_hext_flat (a := -3) (b := 4) (dirX_snd_of_ne hik) (hdx i)
      simpa only [ex, cfA, cfB, hik, ↓reduceIte] using this
  have Dexx : ∀ i l, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      HasDerivAt (fun h : ℝ => ex i (z + h • dirX l)) (exx i l z) 0 := by
    intro i l
    by_cases hlk : l = k
    · subst hlk
      have := ae_hasDerivAt_hext_normal (a := cfA l i) (b := cfB l i) (hdxx i l)
      simpa only [exx, cffA, cffB, ↓reduceIte] using this
    · have := ae_hasDerivAt_hext_flat (a := cfA k i) (b := cfB k i) (dirX_snd_of_ne hlk)
        (hdxx i l)
      simpa only [exx, cffA, cffB, hlk, ↓reduceIte] using this
  -- Lipschitz bounds of the reflections
  have Le0t : ∀ z (h h' : ℝ), ‖e0 (z + h • dirT) - e0 (z + h' • dirT)‖ ≤
      (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * B * |h - h'| := lip_hext_flat hB0 (dirT_snd k) hLt
  have Le0x : ∀ i z (h h' : ℝ), ‖e0 (z + h • dirX i) - e0 (z + h' • dirX i)‖ ≤
      (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * B * |h - h'| := by
    intro i
    by_cases hik : i = k
    · subst hik
      exact lip_hext_normal (by norm_num) hB0 (hLx i)
    · exact lip_hext_flat hB0 (dirX_snd_of_ne hik) fun z₀ s s' hz₀ =>
        hLx i z₀ s s' (by rw [flat hik]; exact hz₀) (by rw [flat hik]; exact hz₀)
  have Lexx : ∀ i l z (h h' : ℝ), ‖ex i (z + h • dirX l) - ex i (z + h' • dirX l)‖ ≤
      (1 + ‖cfA k i‖ + ‖cfB k i‖) * B * |h - h'| := by
    intro i l
    by_cases hlk : l = k
    · subst hlk
      exact lip_hext_normal (cfA_add_cfB l i) hB0 (hLxx i l)
    · exact lip_hext_flat hB0 (dirX_snd_of_ne hlk) fun z₀ s s' hz₀ =>
        hLxx i l z₀ s s' (by rw [flat hlk]; exact hz₀) (by rw [flat hlk]; exact hz₀)
  -- convergence
  have T : ∀ {F : ℝ × (Fin d → ℝ) → ℂ} {a b : ℂ}, Measurable (hext k a b F) →
      (∀ z, 0 ≤ z.2 k → ‖F z‖ ≤ B) → (∀ z, 0 ≤ z.2 k → R < ‖z‖ → F z = 0) →
      Tendsto (fun j => eLpNorm (cconv (hext k a b F) j - hext k a b F) p volume) atTop
        (𝓝 0) :=
    fun {F a b} hF hFB hF0 =>
      tendsto_cconv hp0 hp hF (B := (1 + ‖a‖ + ‖b‖) * B) (R := 2 * |R|)
        (norm_hext_le_of hB0 hFB) (fun z hz => hext_eq_zero_of_far_of hF0 hz)
  have T0 := T hm0 hvB hvR
  have Tt := T hmt hvtB hvtR
  have Tx := fun i => T (hmx i) (hvxB i) (hvxR i)
  have Txx := fun i l => T (hmxx i l) (hvxxB i l) (hvxxR i l)
  obtain ⟨j, hj0, hjt, hjx, hjxx⟩ := ((ENNReal.tendsto_nhds_zero.1 T0 δ hδ).and
    ((ENNReal.tendsto_nhds_zero.1 Tt δ hδ).and
      ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (Tx i) δ hδ).and
        (eventually_all.2 fun i => eventually_all.2 fun l =>
          ENNReal.tendsto_nhds_zero.1 (Txx i l) δ hδ)))).exists
  -- the approximant
  have hB1 : 0 ≤ (1 + ‖(-3 : ℂ)‖ + ‖(4 : ℂ)‖) * B := by positivity
  have hB3 : ∀ i, 0 ≤ (1 + ‖cfA k i‖ + ‖cfB k i‖) * B := fun i => by positivity
  have hDt : (fun z => fderiv ℝ (cconv e0 j) z dirT) = cconv et j :=
    funext (fderiv_cconv he0c hmt dirT hB1 Le0t De0t j)
  have hDx : ∀ i, (fun z => fderiv ℝ (cconv e0 j) z (dirX i)) = cconv (ex i) j := fun i =>
    funext (fderiv_cconv he0c (hmx i) (dirX i) hB1 (Le0x i) (De0x i) j)
  have hDxx : ∀ i l,
      (fun z => fderiv ℝ (fun z => fderiv ℝ (cconv e0 j) z (dirX i)) z (dirX l)) =
        cconv (exx i l) j := fun i l => by
    rw [hDx i]
    exact funext (fderiv_cconv (hexc i) (hmxx i l) (dirX l) (hB3 i) (Lexx i l) (Dexx i l) j)
  have onQ : ∀ {f : ℝ × (Fin d → ℝ) → ℂ} {a b : ℂ} (G : ℝ × (Fin d → ℝ) → ℂ),
      eLpNorm (G - f) p (volume.restrict Q) ≤ eLpNorm (G - hext k a b f) p volume := by
    intro f a b G
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      (eLpNorm_mono_measure _ (Measure.restrict_le_self (s := Q)))
    filter_upwards [ae_restrict_mem hQo.measurableSet] with z hz
    have hz' : 0 ≤ z.2 k := le_of_lt hz
    simp only [Pi.sub_apply, hext, hz', ↓reduceIte]
  refine ⟨cconv e0 j, contDiff_cconv he0c j,
    HasCompactSupport.intro (isCompact_closedBall 0 (2 * |R| + 2)) fun z hz =>
      cconv_eq_zero_of_far (fun z hz => hext_eq_zero_of_far_of hvR hz) j
        (by rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz),
    (onQ _).trans hj0, ?_, fun i => ?_, fun i l => ?_⟩
  · rw [hDt]; exact (onQ _).trans hjt
  · rw [hDx i]; exact (onQ _).trans (hjx i)
  · rw [hDxx i l]; exact (onQ _).trans (hjxx i l)

/-- A function continuous on `Q̄` is a.e. strongly measurable on `Q` (it agrees there with the
measurable reflection). -/
theorem aestronglyMeasurable_of_continuousOn_closure {k : Fin d} {f : ℝ × (Fin d → ℝ) → ℂ}
    (hf : ContinuousOn f (closure (halfCyl k))) :
    AEStronglyMeasurable f (volume.restrict (halfCyl k)) := by
  refine (measurable_hext (-3) 4 hf).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (isOpen_halfCyl k).measurableSet] with z hz
  have hz' : 0 ≤ z.2 k := le_of_lt hz
  simp [hext, hz']

/-- `f ∈ L_p(μ)` if it is within finite `L_p(μ)` distance of some `g ∈ L_p(μ)`. -/
theorem memLp_of_eLpNorm_sub_lt {p : ℝ≥0∞} {μ : Measure (ℝ × (Fin d → ℝ))}
    {f g : ℝ × (Fin d → ℝ) → ℂ} (hg : MemLp g p μ)
    (hfg : eLpNorm (g - f) p μ < ∞) : MemLp f p μ := by
  have h : MemLp (g - f) p μ := memLp_iff.2 hfg
  have := hg.sub h
  simpa using this

/-- **`C^{1,1}`-type functions on `Q = {x_k > 0}` are in `W^{1,2}_p(Q)`.** Under the
hypotheses of `exists_smooth_approx_C11`, `v ∈ W^{1,2}_p(Q)` with `∂_t v = vt`,
`D_i v = vx i`, `D_j D_i v = vxx i j` (Krylov, Definition 2.2.1). -/
theorem isW12pSobolev_of_C11 {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {k : Fin d}
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {B R : ℝ} (hB0 : 0 ≤ B)
    (hvc : ContinuousOn v (closure (halfCyl k)))
    (hvxc : ∀ i, ContinuousOn (vx i) (closure (halfCyl k)))
    (hvtm : Measurable vt) (hvxxm : ∀ i j, Measurable (vxx i j))
    (hvB : ∀ z, 0 ≤ z.2 k → ‖v z‖ ≤ B) (hvtB : ∀ z, 0 ≤ z.2 k → ‖vt z‖ ≤ B)
    (hvxB : ∀ i z, 0 ≤ z.2 k → ‖vx i z‖ ≤ B)
    (hvxxB : ∀ i j z, 0 ≤ z.2 k → ‖vxx i j z‖ ≤ B)
    (hvR : ∀ z, 0 ≤ z.2 k → R < ‖z‖ → v z = 0) (hvtR : ∀ z, 0 ≤ z.2 k → R < ‖z‖ → vt z = 0)
    (hvxR : ∀ i z, 0 ≤ z.2 k → R < ‖z‖ → vx i z = 0)
    (hvxxR : ∀ i j z, 0 ≤ z.2 k → R < ‖z‖ → vxx i j z = 0)
    (hLt : ∀ z₀ (a b : ℝ), 0 ≤ z₀.2 k →
      ‖v (z₀ + a • dirT) - v (z₀ + b • dirT)‖ ≤ B * |a - b|)
    (hLx : ∀ i z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX i).2 k → 0 ≤ (z₀ + b • dirX i).2 k →
      ‖v (z₀ + a • dirX i) - v (z₀ + b • dirX i)‖ ≤ B * |a - b|)
    (hLxx : ∀ i l z₀ (a b : ℝ), 0 ≤ (z₀ + a • dirX l).2 k → 0 ≤ (z₀ + b • dirX l).2 k →
      ‖vx i (z₀ + a • dirX l) - vx i (z₀ + b • dirX l)‖ ≤ B * |a - b|)
    (hdt : ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => v (z + h • dirT)) (vt z) 0)
    (hdx : ∀ i, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => v (z + h • dirX i)) (vx i z) 0)
    (hdxx : ∀ i l, ∀ᵐ z ∂(volume : Measure (ℝ × (Fin d → ℝ))),
      0 < z.2 k → HasDerivAt (fun h : ℝ => vx i (z + h • dirX l)) (vxx i l z) 0) :
    IsW12pSobolev p (halfCyl k) v vt vx vxx := by
  have hpos : ∀ n : ℕ, 0 < ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    ENNReal.inv_pos.2 (by simp)
  choose ψ hψs hψc e0 e1 e2 e3 using fun n => exists_smooth_approx_C11 hp1 hp hB0 hvc hvxc
    hvtm hvxxm hvB hvtB hvxB hvxxB hvR hvtR hvxR hvxxR hLt hLx hLxx hdt hdx hdxx (hpos n)
  have hR : ∀ n, ∃ R' : ℝ, ∀ y, R' < ‖y‖ → ψ n y = 0 := by
    intro n
    obtain ⟨R', hR'⟩ := (hψc n).isCompact.isBounded.subset_closedBall 0
    refine ⟨R', fun y hy => ?_⟩
    by_contra hne
    have := hR' (subset_tsupport _ hne)
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hW : ∀ n, IsW12pSobolev p (halfCyl k) (ψ n) (cDT (ψ n)) (cDX (ψ n)) (cDXX (ψ n)) :=
    fun n => isW12pSobolev_of_contDiff_complex hp1 hp _ ((hψs n).of_le (by simp))
      (hR n).choose_spec
  have hlt : ∀ n : ℕ, ((n : ℝ≥0∞) + 1)⁻¹ < ∞ := fun n =>
    ENNReal.inv_lt_top.2 (by simp)
  have hε : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp
  refine IsW12pSobolev.of_tendsto_p hp1 hp hW
    (memLp_of_eLpNorm_sub_lt (hW 0).1 ((e0 0).trans_lt (hlt 0)))
    (memLp_of_eLpNorm_sub_lt (hW 0).2.1 ((e1 0).trans_lt (hlt 0)))
    (fun i => memLp_of_eLpNorm_sub_lt ((hW 0).2.2.1 i) ((e2 0 i).trans_lt (hlt 0)))
    (fun i j => memLp_of_eLpNorm_sub_lt ((hW 0).2.2.2.1 i j) ((e3 0 i j).trans_lt (hlt 0))) ?_
  have hsum : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹ + ((n : ℝ≥0∞) + 1)⁻¹ +
      ∑ _i : Fin d, ((n : ℝ≥0∞) + 1)⁻¹ + ∑ _i : Fin d, ∑ _j : Fin d, ((n : ℝ≥0∞) + 1)⁻¹)
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => ∑ _i : Fin d, ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (_i : Fin d) _ => hε
    have h4 : Tendsto (fun n : ℕ => ∑ _i : Fin d, ∑ _j : Fin d, ((n : ℝ≥0∞) + 1)⁻¹) atTop
        (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun (_i : Fin d) _ =>
        tendsto_finsetSum Finset.univ fun (_j : Fin d) _ => hε
    simpa using ((hε.add hε).add h3).add h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le)
    fun n => ?_
  refine add_le_add (add_le_add (add_le_add (e0 n) (e1 n)) ?_) ?_
  · exact Finset.sum_le_sum fun i _ => e2 n i
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => e3 n i j

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
