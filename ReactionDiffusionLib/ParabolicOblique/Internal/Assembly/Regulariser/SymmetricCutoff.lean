/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Regulariser.LatticePartition
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.EvenTrace
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.LipschitzApprox
import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtMul
import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.W2InftyMul

/-!
# Symmetric smooth cut-offs

Smooth cut-offs of arbitrary sets with a Neumann-compatible reflection symmetry.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Smooth cut-offs of arbitrary sets with a Neumann-compatible symmetry

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Smooth cut-offs of arbitrary sets with a Neumann-compatible symmetry

Boundary pieces of the lattice regulariser, the flat cut-off `ζ̃`. In flattened and straightened
coordinates the image of a lattice box is not a box, and the straightening is only Hölder in
time, so the cut-off is built directly in the flat coordinates as a mollified indicator.

Fix the even kernel `K(t, y) = c⁻¹ b(t) ∏_i b(y_i)` (`cutKer`; `b` a smooth bump on `ℝ`, `1` on
`[−½, ½]`, support `(−1, 1)`, `c` the mass), supported in the unit ball of the sup norm. For a
set `E ⊆ ℝ × ℝ^d`, a direction `k` and `δ > 0` let `E′ = E ∪ ρ_k E` (`ρ_k` the reflection
`y_k ↦ −y_k`, `HalfSpaceNeumann.reflZ`) and

  `ζ̃(z) = ∫ 1_G(s) K(z/δ − s) ds`,   `G = {s : δs ∈ N_δ(E′)}`   (`flatCut k E δ`).

Then (`N_r` the open `r`-neighbourhood in the sup distance):

* `ζ̃ ∈ C^∞`, `|ζ̃| ≤ 1`, `ζ̃ = 1` on `E` (`flatCut_eq_one`), and `ζ̃`, `∂_tζ̃`, `D_iζ̃`, `D_{ij}ζ̃`
  vanish off `N_{2δ}(E′)` (`flatCut_derivs_eq_zero`);
* `|∂_tζ̃|, |D_iζ̃|, |D_{ij}ζ̃| ≤ Λ(δ) = C_d (δ⁻¹ + δ⁻²)` with `C_d` depending only on `d`
  (`abs_dT_flatCut_le`, …; `flatLam`);
* `ζ̃ ∘ ρ_k = ζ̃`, hence `D_kζ̃ = 0` on `{y_k = 0}` (`dX_flatCut_eq_zero`);
* `IsC2Bdd ζ̃` and, if `E ⊆ B_{ρ₀}`, `IsLoc (ρ₀ + 2δ)` for `ζ̃` and its derivatives
  (`isC2Bdd_flatCut`, `isLoc_flatCut`);
* on the closed half-space: if `E ⊆ {y_k ≥ 0}` then `N_r(E′) ∩ {y_k ≥ 0} ⊆ N_r(E)`
  (`mem_thickening_of_symThick`), so the support set `S̃ = N_{2δ}(E′)` seen from `{y_k > 0}` is
  the `2δ`-neighbourhood of `E`.

So for a flat weight `φ̃` supported in `E` one has `ζ̃φ̃ = φ̃`, and if the back-transport maps
`N_{2δ}(E) ∩ {y_k ≥ 0}` into `latEnl r q` the error of the piece is localised there.

### References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §7.2 (mollifiers).
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann (reflZ reflZ_reflZ
  measurePreserving_reflZ measurableEmbedding_reflZ)
open scoped ENNReal ContDiff Convolution

variable {d : ℕ}

/-! ### The reflection `y_k ↦ −y_k` -/

theorem reflZ_apply_snd (k : Fin d) (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    (reflZ k z).2 i = if i = k then -z.2 i else z.2 i := by
  change HalfSpaceNeumann.reflK k z.2 i = _
  simp only [HalfSpaceNeumann.reflK, update_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem reflZ_sub (k : Fin d) (a b : ℝ × (Fin d → ℝ)) :
    reflZ k (a - b) = reflZ k a - reflZ k b := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Prod.snd_sub, Pi.sub_apply, reflZ_apply_snd]
  split_ifs <;> ring

theorem reflZ_smul (k : Fin d) (c : ℝ) (a : ℝ × (Fin d → ℝ)) :
    reflZ k (c • a) = c • reflZ k a := by
  refine Prod.ext rfl (funext fun i => ?_)
  simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, reflZ_apply_snd]
  split_ifs <;> ring

theorem dist_reflZ (k : Fin d) (a b : ℝ × (Fin d → ℝ)) :
    dist (reflZ k a) (reflZ k b) = dist a b := by
  rw [dist_eq_norm, dist_eq_norm, ← reflZ_sub, HalfSpaceTrace.norm_reflZ]

/-- `D_kζ = 0` on `{y_k = 0}` for a differentiable `ζ` with `ζ ∘ ρ_k = ζ`. -/
theorem dX_eq_zero_of_reflZ {ζ : ℝ × (Fin d → ℝ) → ℝ} (hζ : Differentiable ℝ ζ) (k : Fin d)
    (heven : ∀ z, ζ (reflZ k z) = ζ z) (t : ℝ) {x : Fin d → ℝ} (hx : x k = 0) :
    dX ζ k (t, x) = 0 := by
  set z : ℝ × (Fin d → ℝ) := (t, x)
  set g : ℝ → ℝ := fun s => ζ (z.1, update z.2 k s)
  have hg : HasDerivAt g (dX ζ k z) 0 := by
    have h := (hζ z).hasFDerivAt.comp_hasDerivAt_of_eq (z.2 k) (hasDerivAt_spaceLine z k)
      (by simp)
    rw [show z.2 k = 0 from hx] at h
    exact h
  have hgneg : (fun s => g (-s)) = g := by
    funext s
    simp only [g]
    rw [← heven]
    congr 1
    refine Prod.ext rfl (funext fun i => ?_)
    rw [reflZ_apply_snd]
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi]
  have h2 : HasDerivAt (fun s => g (-s)) (-dX ζ k z) 0 := by
    have := hg.comp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
    simpa [Function.comp_def] using this
  rw [hgneg] at h2
  have := hg.unique h2
  linarith

/-! ### The even kernel -/

/-- The even one-dimensional bump: `1` on `[−½, ½]`, support `(−1, 1)`. -/
noncomputable def symBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

theorem symBump_ne_zero_iff (s : ℝ) : symBump s ≠ 0 ↔ |s| < 1 := by
  rw [← mem_support, symBump.support_eq, mem_ball, Real.dist_eq, sub_zero]
  rfl

theorem symBump_eq_one {s : ℝ} (hs : |s| ≤ 1 / 2) : symBump s = 1 :=
  symBump.one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact hs)

/-- The unnormalised kernel `b(t) ∏_i b(y_i)`. -/
noncomputable def kerZ (z : ℝ × (Fin d → ℝ)) : ℝ := symBump z.1 * ∏ i, symBump (z.2 i)

theorem contDiff_kerZ : ContDiff ℝ ∞ (kerZ (d := d)) :=
  (symBump.contDiff.comp contDiff_fst).mul
    (contDiff_prod fun i _ => symBump.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun z : ℝ × (Fin d → ℝ) => z.2 i))

theorem kerZ_nonneg (z : ℝ × (Fin d → ℝ)) : 0 ≤ kerZ z :=
  mul_nonneg symBump.nonneg (Finset.prod_nonneg fun _ _ => symBump.nonneg)

theorem norm_lt_one_of_kerZ_ne_zero {z : ℝ × (Fin d → ℝ)} (h : kerZ z ≠ 0) : ‖z‖ < 1 := by
  have h1 : symBump z.1 ≠ 0 := left_ne_zero_of_mul h
  have h2 : ∀ i, symBump (z.2 i) ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)
  rw [Prod.norm_def]
  refine max_lt ?_ ((pi_norm_lt_iff one_pos).2 fun i => ?_)
  · rw [Real.norm_eq_abs]; exact (symBump_ne_zero_iff _).1 h1
  · rw [Real.norm_eq_abs]; exact (symBump_ne_zero_iff _).1 (h2 i)

theorem kerZ_eq_zero {z : ℝ × (Fin d → ℝ)} (hz : 1 ≤ ‖z‖) : kerZ z = 0 := by
  by_contra h
  exact absurd (norm_lt_one_of_kerZ_ne_zero h) (not_lt.2 hz)

theorem kerZ_eq_one {z : ℝ × (Fin d → ℝ)} (hz : ‖z‖ ≤ 1 / 2) : kerZ z = 1 := by
  rw [kerZ, symBump_eq_one, one_mul]
  · refine Finset.prod_eq_one fun i _ => symBump_eq_one ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm z.2 i).trans ((norm_snd_le z).trans hz)
  · rw [← Real.norm_eq_abs]; exact (norm_fst_le z).trans hz

theorem hasCompactSupport_kerZ : HasCompactSupport (kerZ (d := d)) :=
  HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => kerZ_eq_zero (by
    rw [mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le)

theorem kerZ_reflZ (k : Fin d) (z : ℝ × (Fin d → ℝ)) : kerZ (reflZ k z) = kerZ z := by
  simp only [kerZ]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [reflZ_apply_snd]
  split_ifs
  · exact symBump.neg _
  · rfl

/-- The mass of the kernel. -/
noncomputable def kerMass (d : ℕ) : ℝ := ∫ z, kerZ (d := d) z

theorem kerMass_pos : 0 < kerMass d := by
  have := BoundaryStraightening.isAddHaarMeasure_volume_prod (d := d)
  have hi : Integrable (kerZ (d := d)) :=
    contDiff_kerZ.continuous.integrable_of_hasCompactSupport hasCompactSupport_kerZ
  refine (integral_pos_iff_support_of_nonneg kerZ_nonneg hi).2 ?_
  refine lt_of_lt_of_le (measure_ball_pos volume (0 : ℝ × (Fin d → ℝ)) (by norm_num : (0 : ℝ) <
    1 / 2)) (measure_mono fun z hz => ?_)
  rw [mem_ball, dist_zero_right] at hz
  rw [mem_support, kerZ_eq_one hz.le]
  exact one_ne_zero

/-- The normalised even kernel `K = c⁻¹ kerZ` (mass `1`, support in the unit ball). -/
noncomputable def cutKer (z : ℝ × (Fin d → ℝ)) : ℝ := (kerMass d)⁻¹ * kerZ z

theorem contDiff_cutKer : ContDiff ℝ ∞ (cutKer (d := d)) :=
  contDiff_const.mul contDiff_kerZ

theorem hasCompactSupport_cutKer : HasCompactSupport (cutKer (d := d)) :=
  hasCompactSupport_kerZ.mul_left

theorem cutKer_nonneg (z : ℝ × (Fin d → ℝ)) : 0 ≤ cutKer z :=
  mul_nonneg (inv_nonneg.2 kerMass_pos.le) (kerZ_nonneg z)

theorem integral_cutKer : ∫ z, cutKer (d := d) z = 1 := by
  rw [show (cutKer (d := d)) = fun z => (kerMass d)⁻¹ * kerZ z from rfl, integral_const_mul]
  exact inv_mul_cancel₀ kerMass_pos.ne'

theorem norm_lt_one_of_cutKer_ne_zero {z : ℝ × (Fin d → ℝ)} (h : cutKer z ≠ 0) : ‖z‖ < 1 :=
  norm_lt_one_of_kerZ_ne_zero (right_ne_zero_of_mul h)

theorem cutKer_reflZ (k : Fin d) (z : ℝ × (Fin d → ℝ)) : cutKer (reflZ k z) = cutKer z := by
  rw [cutKer, kerZ_reflZ, cutKer]

theorem cutKer_far {z : ℝ × (Fin d → ℝ)} (hz : 1 < ‖z‖) : cutKer z = 0 := by
  by_contra h
  exact absurd (norm_lt_one_of_cutKer_ne_zero h) (not_lt.2 hz.le)

theorem dT_cutKer_far {z : ℝ × (Fin d → ℝ)} (hz : 1 < ‖z‖) : dT cutKer z = 0 := by
  simp [dT, BoundaryStraightening.fderiv_eq_zero_of_far (R := 1) (fun w hw => cutKer_far hw) hz]

theorem dX_cutKer_far (i : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : 1 < ‖z‖) :
    dX cutKer i z = 0 := by
  simp [dX, BoundaryStraightening.fderiv_eq_zero_of_far (R := 1) (fun w hw => cutKer_far hw) hz]

theorem dXX_cutKer_far (i j : Fin d) {z : ℝ × (Fin d → ℝ)} (hz : 1 < ‖z‖) :
    dXX cutKer i j z = 0 := by
  simp [dXX, BoundaryStraightening.fderiv_eq_zero_of_far (R := 1) (fun w hw => dX_cutKer_far i hw)
      hz]

theorem contDiff_dir {g : ℝ × (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℝ × (Fin d → ℝ)) :
    ContDiff ℝ ∞ fun z => fderiv ℝ g z v :=
  (hg.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-! ### Convolution of an indicator with a smooth compactly supported kernel -/

/-- `1_G ⋆ h`. -/
noncomputable def indConv (G : Set (ℝ × (Fin d → ℝ))) (h : ℝ × (Fin d → ℝ) → ℝ) :
    ℝ × (Fin d → ℝ) → ℝ :=
  G.indicator (fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

theorem indConv_apply (G : Set (ℝ × (Fin d → ℝ))) (h : ℝ × (Fin d → ℝ) → ℝ)
    (w : ℝ × (Fin d → ℝ)) :
    indConv G h w = ∫ t, G.indicator (fun _ => (1 : ℝ)) t * h (w - t) := by
  simp [indConv, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem locallyIntegrable_ind {G : Set (ℝ × (Fin d → ℝ))} (hG : MeasurableSet G) :
    LocallyIntegrable (G.indicator fun _ => (1 : ℝ)) volume :=
  (locallyIntegrable_const (1 : ℝ)).indicator hG

theorem abs_indConv_le (G : Set (ℝ × (Fin d → ℝ))) {h : ℝ × (Fin d → ℝ) → ℝ}
    (hc : Continuous h) (hs : HasCompactSupport h) (w : ℝ × (Fin d → ℝ)) :
    |indConv G h w| ≤ ∫ t, |h t| := by
  have := BoundaryStraightening.isAddHaarMeasure_volume_prod (d := d)
  have hi : Integrable (fun t => |h t|) :=
    (hc.integrable_of_hasCompactSupport hs).abs
  rw [indConv_apply, ← Real.norm_eq_abs, ← integral_sub_left_eq_self (fun t => |h t|) volume w]
  refine norm_integral_le_of_norm_le (hi.comp_sub_left w) (Eventually.of_forall fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  by_cases ht : t ∈ G <;> simp [ht]

theorem indConv_eq_zero (G : Set (ℝ × (Fin d → ℝ))) {h : ℝ × (Fin d → ℝ) → ℝ}
    {w : ℝ × (Fin d → ℝ)} (hw : ∀ t ∈ G, h (w - t) = 0) : indConv G h w = 0 := by
  rw [indConv_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ G
  · simp [hw t ht]
  · simp [ht]

theorem indConv_eq_integral (G : Set (ℝ × (Fin d → ℝ))) {h : ℝ × (Fin d → ℝ) → ℝ}
    {w : ℝ × (Fin d → ℝ)} (hw : ∀ t, h (w - t) ≠ 0 → t ∈ G) :
    indConv G h w = ∫ t, h t := by
  have := BoundaryStraightening.isAddHaarMeasure_volume_prod (d := d)
  rw [indConv_apply, ← integral_sub_left_eq_self h volume w]
  congr 1
  funext t
  by_cases ht : t ∈ G
  · simp [ht]
  · have : h (w - t) = 0 := by
      by_contra hne; exact ht (hw t hne)
    simp [ht, this]

theorem fderiv_indConv_apply {G : Set (ℝ × (Fin d → ℝ))} (hG : MeasurableSet G)
    {h : ℝ × (Fin d → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h)
    (w v : ℝ × (Fin d → ℝ)) :
    fderiv ℝ (indConv G h) w v = indConv G (fun a => fderiv ℝ h a v) w := by
  have := BoundaryStraightening.isAddHaarMeasure_volume_prod (d := d)
  have hd := hs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (locallyIntegrable_ind hG) (hh.of_le (by simp)) w
  rw [indConv, hd.fderiv]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_ind hG)
    (hs.fderiv (𝕜 := ℝ)) (hh.continuous_fderiv (by simp)) w v

theorem contDiff_indConv {G : Set (ℝ × (Fin d → ℝ))} (hG : MeasurableSet G)
    {h : ℝ × (Fin d → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    ContDiff ℝ ∞ (indConv G h) := by
  have := BoundaryStraightening.isAddHaarMeasure_volume_prod (d := d)
  exact hs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (locallyIntegrable_ind hG)
    hh

theorem indConv_reflZ {G : Set (ℝ × (Fin d → ℝ))} (k : Fin d)
    (hG : ∀ t, reflZ k t ∈ G ↔ t ∈ G) {h : ℝ × (Fin d → ℝ) → ℝ}
    (hh : ∀ t, h (reflZ k t) = h t) (w : ℝ × (Fin d → ℝ)) :
    indConv G h (reflZ k w) = indConv G h w := by
  rw [indConv_apply, indConv_apply]
  rw [← (measurePreserving_reflZ k).integral_comp (measurableEmbedding_reflZ k)
    (fun t => G.indicator (fun _ => (1 : ℝ)) t * h (reflZ k w - t))]
  congr 1
  funext s
  change G.indicator (fun _ => (1 : ℝ)) (reflZ k s) * h (reflZ k w - reflZ k s) = _
  rw [← reflZ_sub, hh]
  by_cases hs : s ∈ G
  · rw [indicator_of_mem ((hG s).2 hs), indicator_of_mem hs]
  · rw [indicator_of_notMem (fun h' => hs ((hG s).1 h')), indicator_of_notMem hs]

/-! ### The flat cut-off -/

/-- `E′ = E ∪ ρ_k E` and its open `r`-neighbourhood. -/
def symThick (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (r : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  thickening r {e | e ∈ E ∨ reflZ k e ∈ E}

/-- The rescaled set `G = {s : δs ∈ N_δ(E′)}`. -/
def molSet (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) : Set (ℝ × (Fin d → ℝ)) :=
  (fun w => δ • w) ⁻¹' symThick k E δ

/-- **The flat cut-off** `ζ̃(z) = (1_G ⋆ K)(z/δ)`. -/
noncomputable def flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  indConv (molSet k E δ) cutKer (δ⁻¹ • z - 0)

theorem mem_symThick_iff {k : Fin d} {E : Set (ℝ × (Fin d → ℝ))} {r : ℝ}
    {z : ℝ × (Fin d → ℝ)} :
    z ∈ symThick k E r ↔ ∃ e, (e ∈ E ∨ reflZ k e ∈ E) ∧ dist z e < r :=
  mem_thickening_iff

theorem reflZ_mem_symThick (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (r : ℝ)
    (z : ℝ × (Fin d → ℝ)) : reflZ k z ∈ symThick k E r ↔ z ∈ symThick k E r := by
  have key : ∀ z, z ∈ symThick k E r → reflZ k z ∈ symThick k E r := fun z hz => by
    obtain ⟨e, he, hd⟩ := mem_symThick_iff.1 hz
    refine mem_symThick_iff.2 ⟨reflZ k e, ?_, by rwa [dist_reflZ]⟩
    rcases he with he | he
    · right; rwa [reflZ_reflZ]
    · left; exact he
  refine ⟨fun h => ?_, key z⟩
  have := key _ h
  rwa [reflZ_reflZ] at this

theorem measurableSet_molSet (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) :
    MeasurableSet (molSet k E δ) :=
  (isOpen_thickening.preimage (continuous_const_smul δ)).measurableSet

theorem reflZ_mem_molSet (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ)
    (t : ℝ × (Fin d → ℝ)) : reflZ k t ∈ molSet k E δ ↔ t ∈ molSet k E δ := by
  simp only [molSet, mem_preimage]
  rw [← reflZ_smul, reflZ_mem_symThick]

theorem contDiff_flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) :
    ContDiff ℝ ∞ (flatCut k E δ) :=
  (contDiff_indConv (measurableSet_molSet k E δ) contDiff_cutKer hasCompactSupport_cutKer).comp
    ((contDiff_id.const_smul δ⁻¹).sub contDiff_const)

theorem flatCut_reflZ (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ)
    (z : ℝ × (Fin d → ℝ)) : flatCut k E δ (reflZ k z) = flatCut k E δ z := by
  simp only [flatCut, sub_zero]
  rw [← reflZ_smul]
  exact indConv_reflZ k (reflZ_mem_molSet k E δ) (cutKer_reflZ k) _

/-- **`D_kζ̃ = 0` on `{y_k = 0}`.** -/
theorem dX_flatCut_eq_zero (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) (t : ℝ)
    {x : Fin d → ℝ} (hx : x k = 0) : dX (flatCut k E δ) k (t, x) = 0 :=
  dX_eq_zero_of_reflZ ((contDiff_flatCut k E δ).differentiable (by simp)) k
    (flatCut_reflZ k E δ) t hx

/-- **`ζ̃ = 1` on `E`.** -/
theorem flatCut_eq_one (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} {δ : ℝ} (hδ : 0 < δ)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ E) : flatCut k E δ z = 1 := by
  rw [flatCut, indConv_eq_integral _ fun t ht => ?_, integral_cutKer]
  have h1 := norm_lt_one_of_cutKer_ne_zero ht
  simp only [molSet, mem_preimage]
  refine mem_symThick_iff.2 ⟨z, Or.inl hz, ?_⟩
  have e : δ • t - z = -(δ • (δ⁻¹ • z - 0 - t)) := by
    rw [sub_zero, smul_sub, smul_inv_smul₀ hδ.ne']; abel
  rw [dist_eq_norm, e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
  calc δ * ‖δ⁻¹ • z - 0 - t‖ < δ * 1 := mul_lt_mul_of_pos_left h1 hδ
    _ = δ := mul_one δ

/-- A kernel vanishing on `{‖z‖ > 1}`, convolved with `1_G`, vanishes at `z/δ` when `z` is
`2δ`-far from `E′`. -/
theorem indConv_molSet_eq_zero (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} {δ : ℝ} (hδ : 0 < δ)
    {h : ℝ × (Fin d → ℝ) → ℝ} (hh : ∀ z, 1 < ‖z‖ → h z = 0) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∉ symThick k E (2 * δ)) : indConv (molSet k E δ) h (δ⁻¹ • z - 0) = 0 := by
  refine indConv_eq_zero _ fun t ht => hh _ ?_
  by_contra hle
  rw [not_lt] at hle
  simp only [molSet, mem_preimage] at ht
  obtain ⟨e, he, hde⟩ := mem_symThick_iff.1 ht
  refine hz (mem_symThick_iff.2 ⟨e, he, ?_⟩)
  have e1 : z - δ • t = δ • (δ⁻¹ • z - 0 - t) := by
    rw [sub_zero, smul_sub, smul_inv_smul₀ hδ.ne']
  have h1 : dist z (δ • t) ≤ δ := by
    rw [dist_eq_norm, e1, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    calc δ * ‖δ⁻¹ • z - 0 - t‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hle hδ.le
      _ = δ := mul_one δ
  linarith [dist_triangle z (δ • t) e]

theorem dT_flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) :
    dT (flatCut k E δ) = fun z =>
      δ⁻¹ * indConv (molSet k E δ) (dT cutKer) (δ⁻¹ • z - 0) := by
  have hd := (contDiff_indConv (measurableSet_molSet k E δ) contDiff_cutKer
    hasCompactSupport_cutKer).differentiable (by simp)
  rw [show flatCut k E δ = fun w => indConv (molSet k E δ) cutKer (δ⁻¹ • w - 0) from rfl,
    dT_comp_affine hd]
  funext z
  rw [dT, fderiv_indConv_apply (measurableSet_molSet k E δ) contDiff_cutKer
    hasCompactSupport_cutKer]
  rfl

theorem dX_indConv (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) (i : Fin d) :
    dX (indConv (molSet k E δ) cutKer) i = indConv (molSet k E δ) (dX cutKer i) := by
  funext w
  rw [dX, fderiv_indConv_apply (measurableSet_molSet k E δ) contDiff_cutKer
    hasCompactSupport_cutKer]
  rfl

theorem dX_flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) (i : Fin d) :
    dX (flatCut k E δ) i = fun z =>
      δ⁻¹ * indConv (molSet k E δ) (dX cutKer i) (δ⁻¹ • z - 0) := by
  have hd := (contDiff_indConv (measurableSet_molSet k E δ) contDiff_cutKer
    hasCompactSupport_cutKer).differentiable (by simp)
  rw [show flatCut k E δ = fun w => indConv (molSet k E δ) cutKer (δ⁻¹ • w - 0) from rfl,
    dX_comp_affine hd, dX_indConv]

theorem dXX_flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ) (i j : Fin d) :
    dXX (flatCut k E δ) i j = fun z =>
      δ⁻¹ * (δ⁻¹ * indConv (molSet k E δ) (dXX cutKer i j) (δ⁻¹ • z - 0)) := by
  rw [show flatCut k E δ = fun w => indConv (molSet k E δ) cutKer (δ⁻¹ • w - 0) from rfl,
    dXX_comp_affine (contDiff_indConv (measurableSet_molSet k E δ) contDiff_cutKer
      hasCompactSupport_cutKer)]
  funext z
  congr 2
  rw [dXX, dX_indConv, fderiv_indConv_apply (h := dX cutKer i) (measurableSet_molSet k E δ)
    (contDiff_dir contDiff_cutKer _)
    (BoundaryStraightening.hasCompactSupport_of_far (R := 1) fun w hw => dX_cutKer_far i hw)]
  rfl

/-- **`ζ̃` and its derivatives vanish off `N_{2δ}(E′)`.** -/
theorem flatCut_derivs_eq_zero (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} {δ : ℝ} (hδ : 0 < δ)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∉ symThick k E (2 * δ)) :
    flatCut k E δ z = 0 ∧ dT (flatCut k E δ) z = 0 ∧ (∀ i, dX (flatCut k E δ) i z = 0) ∧
      ∀ i j, dXX (flatCut k E δ) i j z = 0 := by
  refine ⟨indConv_molSet_eq_zero k hδ (fun w hw => cutKer_far hw) hz, ?_, fun i => ?_,
    fun i j => ?_⟩
  · rw [dT_flatCut]
    change δ⁻¹ * indConv (molSet k E δ) (dT cutKer) (δ⁻¹ • z - 0) = 0
    rw [indConv_molSet_eq_zero k hδ (h := dT cutKer) (fun w hw => dT_cutKer_far hw) hz,
      mul_zero]
  · rw [dX_flatCut]
    change δ⁻¹ * indConv (molSet k E δ) (dX cutKer i) (δ⁻¹ • z - 0) = 0
    rw [indConv_molSet_eq_zero k hδ (h := dX cutKer i) (fun w hw => dX_cutKer_far i hw) hz,
      mul_zero]
  · rw [dXX_flatCut]
    change δ⁻¹ * (δ⁻¹ * indConv (molSet k E δ) (dXX cutKer i j) (δ⁻¹ • z - 0)) = 0
    rw [indConv_molSet_eq_zero k hδ (h := dXX cutKer i j)
      (fun w hw => dXX_cutKer_far i j hw) hz, mul_zero, mul_zero]

/-! ### Bounds -/

/-- The kernel constant `C_d = ∫|∂_tK| + Σ_i ∫|D_iK| + Σ_{ij} ∫|D_{ij}K|`. -/
noncomputable def kerC (d : ℕ) : ℝ :=
  (∫ z, |dT (cutKer (d := d)) z|) + ∑ i, (∫ z, |dX (cutKer (d := d)) i z|) +
    ∑ i, ∑ j, (∫ z, |dXX (cutKer (d := d)) i j z|)

theorem kerC_nonneg : 0 ≤ kerC d := by
  unfold kerC
  have h1 := integral_nonneg (μ := volume) fun z => abs_nonneg (dT (cutKer (d := d)) z)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    integral_nonneg (μ := volume) fun z => abs_nonneg (dX (cutKer (d := d)) i z)
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
    fun j (_ : j ∈ Finset.univ) =>
      integral_nonneg (μ := volume) fun z => abs_nonneg (dXX (cutKer (d := d)) i j z)
  linarith

theorem integral_abs_dT_le : ∫ z, |dT (cutKer (d := d)) z| ≤ kerC d := by
  unfold kerC
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    integral_nonneg (μ := volume) fun z => abs_nonneg (dX (cutKer (d := d)) i z)
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
    fun j (_ : j ∈ Finset.univ) =>
      integral_nonneg (μ := volume) fun z => abs_nonneg (dXX (cutKer (d := d)) i j z)
  linarith

theorem integral_abs_dX_le (i : Fin d) : ∫ z, |dX (cutKer (d := d)) i z| ≤ kerC d := by
  unfold kerC
  have h1 := integral_nonneg (μ := volume) fun z => abs_nonneg (dT (cutKer (d := d)) z)
  have h2 := Finset.single_le_sum (f := fun i => ∫ z, |dX (cutKer (d := d)) i z|)
    (fun i _ => integral_nonneg (μ := volume) fun z => abs_nonneg _) (Finset.mem_univ i)
  have h3 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg
    fun j (_ : j ∈ Finset.univ) =>
      integral_nonneg (μ := volume) fun z => abs_nonneg (dXX (cutKer (d := d)) i j z)
  linarith

theorem integral_abs_dXX_le (i j : Fin d) : ∫ z, |dXX (cutKer (d := d)) i j z| ≤ kerC d := by
  unfold kerC
  have h1 := integral_nonneg (μ := volume) fun z => abs_nonneg (dT (cutKer (d := d)) z)
  have h2 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    integral_nonneg (μ := volume) fun z => abs_nonneg (dX (cutKer (d := d)) i z)
  have h3 := Finset.single_le_sum (f := fun i => ∑ j, ∫ z, |dXX (cutKer (d := d)) i j z|)
    (fun i _ => Finset.sum_nonneg fun j _ => integral_nonneg (μ := volume) fun z => abs_nonneg _)
    (Finset.mem_univ i)
  have h4 := Finset.single_le_sum (f := fun j => ∫ z, |dXX (cutKer (d := d)) i j z|)
    (fun j _ => integral_nonneg (μ := volume) fun z => abs_nonneg _) (Finset.mem_univ j)
  linarith

/-- The derivative bound `Λ(δ) = C_d (δ⁻¹ + δ⁻²)` of the flat cut-off. -/
noncomputable def flatLam (d : ℕ) (δ : ℝ) : ℝ := kerC d * (δ⁻¹ + δ⁻¹ * δ⁻¹)

theorem flatLam_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ flatLam d δ := by
  unfold flatLam
  have := kerC_nonneg (d := d)
  positivity

theorem abs_flatCut_le_one (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) (δ : ℝ)
    (z : ℝ × (Fin d → ℝ)) : |flatCut k E δ z| ≤ 1 := by
  refine (abs_indConv_le _ contDiff_cutKer.continuous hasCompactSupport_cutKer _).trans
    (le_of_eq ?_)
  simp_rw [abs_of_nonneg (cutKer_nonneg _)]
  exact integral_cutKer

theorem abs_dT_flatCut_le (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) {δ : ℝ} (hδ : 0 < δ)
    (z : ℝ × (Fin d → ℝ)) : |dT (flatCut k E δ) z| ≤ flatLam d δ := by
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  rw [dT_flatCut, abs_mul, abs_of_pos hδ']
  have h : |indConv (molSet k E δ) (dT cutKer) (δ⁻¹ • z - 0)| ≤ kerC d :=
    (abs_indConv_le (molSet k E δ) (contDiff_dir contDiff_cutKer _).continuous
    (BoundaryStraightening.hasCompactSupport_of_far (R := 1) fun w hw => dT_cutKer_far hw) (δ⁻¹ • z
        - 0)).trans
    integral_abs_dT_le
  have := kerC_nonneg (d := d)
  unfold flatLam
  nlinarith [mul_le_mul_of_nonneg_left h hδ'.le, mul_nonneg this (mul_nonneg hδ'.le hδ'.le)]

theorem abs_dX_flatCut_le (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) {δ : ℝ} (hδ : 0 < δ)
    (i : Fin d) (z : ℝ × (Fin d → ℝ)) : |dX (flatCut k E δ) i z| ≤ flatLam d δ := by
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  rw [dX_flatCut, abs_mul, abs_of_pos hδ']
  have h : |indConv (molSet k E δ) (dX cutKer i) (δ⁻¹ • z - 0)| ≤ kerC d :=
    (abs_indConv_le (molSet k E δ) (contDiff_dir contDiff_cutKer _).continuous
    (BoundaryStraightening.hasCompactSupport_of_far (R := 1) fun w hw => dX_cutKer_far i hw) (δ⁻¹ •
        z - 0)).trans
    (integral_abs_dX_le i)
  have := kerC_nonneg (d := d)
  unfold flatLam
  nlinarith [mul_le_mul_of_nonneg_left h hδ'.le, mul_nonneg this (mul_nonneg hδ'.le hδ'.le)]

theorem abs_dXX_flatCut_le (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) {δ : ℝ} (hδ : 0 < δ)
    (i j : Fin d) (z : ℝ × (Fin d → ℝ)) : |dXX (flatCut k E δ) i j z| ≤ flatLam d δ := by
  have hδ' : 0 < δ⁻¹ := inv_pos.2 hδ
  rw [dXX_flatCut, abs_mul, abs_mul, abs_of_pos hδ']
  have h := (abs_indConv_le (molSet k E δ)
    (contDiff_dir (contDiff_dir contDiff_cutKer _) _).continuous
    (BoundaryStraightening.hasCompactSupport_of_far (R := 1) fun w hw => dXX_cutKer_far i j hw)
    (δ⁻¹ • z - 0)).trans
    (integral_abs_dXX_le i j)
  have := kerC_nonneg (d := d)
  have h2 : δ⁻¹ * (δ⁻¹ * |indConv (molSet k E δ) (dXX cutKer i j) (δ⁻¹ • z - 0)|) ≤
      δ⁻¹ * (δ⁻¹ * kerC d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hδ'.le) hδ'.le
  unfold flatLam
  nlinarith [mul_nonneg hδ'.le this]

/-- **`IsC2Bdd` for the flat cut-off.** -/
theorem isC2Bdd_flatCut (k : Fin d) (E : Set (ℝ × (Fin d → ℝ))) {δ : ℝ} (hδ : 0 < δ) :
    IsC2Bdd (flatCut k E δ) :=
  ⟨(contDiff_flatCut k E δ).of_le (by simp), ⟨1, abs_flatCut_le_one k E δ⟩,
    ⟨flatLam d δ, abs_dT_flatCut_le k E hδ⟩, fun i => ⟨flatLam d δ, abs_dX_flatCut_le k E hδ i⟩,
    fun i j => ⟨flatLam d δ, abs_dXX_flatCut_le k E hδ i j⟩⟩

/-- Points far from a bounded `E` are far from `E′`. -/
theorem notMem_symThick_of_norm {k : Fin d} {E : Set (ℝ × (Fin d → ℝ))} {ρ₀ r : ℝ}
    (hE : ∀ e ∈ E, ‖e‖ ≤ ρ₀) {z : ℝ × (Fin d → ℝ)} (hz : ρ₀ + r < ‖z‖) :
    z ∉ symThick k E r := by
  intro h
  obtain ⟨e, he, hd⟩ := mem_symThick_iff.1 h
  have hn : ‖e‖ ≤ ρ₀ := by
    rcases he with he | he
    · exact hE e he
    · rw [← HalfSpaceTrace.norm_reflZ k e]; exact hE _ he
  have := norm_sub_norm_le z e
  rw [← dist_eq_norm] at this
  linarith

/-- **Localisation (`IsLoc`) of the flat cut-off of a bounded set.** -/
theorem isLoc_flatCut (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} {ρ₀ δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ e ∈ E, ‖e‖ ≤ ρ₀) :
    Ch04d.IsLoc (ρ₀ + 2 * δ) (flatCut k E δ) ∧
      Ch04d.IsLoc (ρ₀ + 2 * δ) (dT (flatCut k E δ)) ∧
      (∀ i, Ch04d.IsLoc (ρ₀ + 2 * δ) (dX (flatCut k E δ) i)) ∧
      ∀ i j, Ch04d.IsLoc (ρ₀ + 2 * δ) (dXX (flatCut k E δ) i j) := by
  have hC := isC2Bdd_flatCut k E hδ
  have Z := fun z (hz : ρ₀ + 2 * δ < ‖z‖) =>
    flatCut_derivs_eq_zero k hδ (notMem_symThick_of_norm hE hz)
  refine ⟨⟨(contDiff_flatCut k E δ).continuous, ⟨1, abs_flatCut_le_one k E δ⟩,
    fun z hz => (Z z hz).1⟩,
    ⟨hC.continuous_dT, ⟨flatLam d δ, abs_dT_flatCut_le k E hδ⟩, fun z hz => (Z z hz).2.1⟩,
    fun i => ⟨(hC.differentiable_dX i).continuous, ⟨flatLam d δ, abs_dX_flatCut_le k E hδ i⟩,
      fun z hz => (Z z hz).2.2.1 i⟩,
    fun i j => ⟨hC.continuous_dXX i j, ⟨flatLam d δ, abs_dXX_flatCut_le k E hδ i j⟩,
      fun z hz => (Z z hz).2.2.2 i j⟩⟩

/-- **The support set seen from the closed half-space.** If `E ⊆ {y_k ≥ 0}`, a point of
`N_r(E′)` with `y_k ≥ 0` lies in `N_r(E)`. -/
theorem mem_thickening_of_symThick {k : Fin d} {E : Set (ℝ × (Fin d → ℝ))} {r : ℝ}
    (hE : ∀ e ∈ E, 0 ≤ e.2 k) {z : ℝ × (Fin d → ℝ)} (hz0 : 0 ≤ z.2 k)
    (hz : z ∈ symThick k E r) : z ∈ thickening r E := by
  obtain ⟨e, he, hd⟩ := mem_symThick_iff.1 hz
  rw [mem_thickening_iff]
  rcases he with he | he
  · exact ⟨e, he, hd⟩
  refine ⟨reflZ k e, he, lt_of_le_of_lt ?_ hd⟩
  have hek : 0 ≤ -e.2 k := by
    have := hE _ he
    rw [reflZ_apply_snd] at this
    simpa using this
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max (by simp [reflZ]) ((dist_pi_le_iff dist_nonneg).2 fun i => ?_)
  rw [reflZ_apply_snd]
  split_ifs with hi
  · subst hi
    refine le_trans ?_ (dist_le_pi_dist z.2 e.2 i)
    rw [Real.dist_eq, Real.dist_eq, abs_le]
    have h1 : 0 ≤ z.2 i - e.2 i := by linarith
    rw [abs_of_nonneg h1]
    constructor <;> linarith
  · exact dist_le_pi_dist z.2 e.2 i

/-- The flat cut-off fixes weights supported in `E`. -/
theorem flatCut_mul_eq (k : Fin d) {E : Set (ℝ × (Fin d → ℝ))} {δ : ℝ} (hδ : 0 < δ)
    {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : ∀ z, φ z ≠ 0 → z ∈ E) (z : ℝ × (Fin d → ℝ)) :
    flatCut k E δ z * φ z = φ z := by
  by_cases h : φ z = 0
  · rw [h, mul_zero]
  · rw [flatCut_eq_one k hδ (hφ z h), one_mul]

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
