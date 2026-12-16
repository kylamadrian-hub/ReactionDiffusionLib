/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The variable-scale mollifier of the half-space lift: `L_p` bound

For `k : Fin d`, a kernel `φ : ℝ × ℝ^d → ℝ` and `h : ℝ × ℝ^d → ℂ` put
`P_φ h(t, x) = ∫ h(t − x_k² s, x − x_k z) φ(s, z) d(s, z)` (`liftMollify k φ h`): a mollification
at the parabolic scale `x_k²` in time and `x_k` in space. This is the operator of the boundary
data lift `w = x_k χ(√λ x_k) P_ψ g` (parabolic analogue of the lift in the proof of the
oblique-derivative problem in a half-space).

For fixed `q = (s, z)` the map `Φ_q(t, x) = (t − x_k² s, x − x_k z)` (`liftPt k q`) is the
composition of a translation in `t` depending on `x` with the linear shear `x ↦ x − x_k z` of
determinant `1 − z_k`. So it multiplies Lebesgue measure by `(1 − z_k)⁻¹`
(`lintegral_comp_liftPt`), with no Jacobian formula for nonlinear maps.

Main result (`eLpNorm_liftMollify_le`): if every `q` in the support of `φ` has `z_k ≤ 1/2` and
`Φ_q` maps `Q` into itself, then for `1 ≤ p < ∞` and measurable `h`,
`‖P_φ h‖_{L_p(Q)} ≤ 2 (∫ |φ|) ‖h‖_{L_p(Q)}`.
More generally (`eLpNorm_integral_le_of_dominated`),
`‖∫ G(·, q) dq‖_{L_p(Q)} ≤ 2 (∫ |φ|) ‖h‖_{L_p(Q)}` whenever `‖G(z, q)‖ ≤ |h(Φ_q z)| |φ(q)|`;
this covers integrands such as `Dh(Φ_q z)(v(q))`. The proof is Minkowski's integral inequality
(Tau Ceti `lintegral_Lp_lintegral_le`) plus the change
of variables above. For the half-space cylinder `Q = {t > T, x_k > 0}` the mapping condition holds
when `s ≤ 0` and `z_k < 1` (`mapsTo_liftPt_neumannCyl`): only values of `h` in `Q` are read.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
* See also E. M. Stein, *Singular Integrals and Differentiability Properties of
  Functions*, Princeton University Press, 1970.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal

variable {d : ℕ}

/-- The point read by the variable-scale mollifier: `Φ_q(t, x) = (t − x_k² s, x − x_k z)` for
`q = (s, z)`. -/
def liftPt (k : Fin d) (q z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1 - z.2 k ^ 2 * q.1, z.2 - z.2 k • q.2)

theorem continuous_liftPt (k : Fin d) :
    Continuous fun p : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) => liftPt k p.1 p.2 := by
  unfold liftPt; fun_prop

theorem continuous_liftPt_right (k : Fin d) (q : ℝ × (Fin d → ℝ)) :
    Continuous (liftPt k q) := by
  unfold liftPt; fun_prop

/-- The variable-scale mollifier `P_φ h(t, x) = ∫ h(t − x_k² s, x − x_k z) φ(s, z) d(s, z)`. -/
noncomputable def liftMollify (k : Fin d) (φ : ℝ × (Fin d → ℝ) → ℝ) (h : ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ)) : ℂ :=
  ∫ q, h (liftPt k q z) * (φ q : ℂ)

/-- The linear shear `x ↦ x − x_k w` of `ℝ^d`. -/
def shearMap (k : Fin d) (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.id - (LinearMap.proj k).smulRight w

theorem shearMap_apply (k : Fin d) (w x : Fin d → ℝ) : shearMap k w x = x - x k • w := rfl

theorem det_shearMap (k : Fin d) (w : Fin d → ℝ) : LinearMap.det (shearMap k w) = 1 - w k := by
  have h : shearMap k w = Matrix.toLin' (1 + Matrix.replicateCol (Fin 1) (-w) *
      Matrix.replicateRow (Fin 1) (Pi.single k (1 : ℝ))) := by
    refine LinearMap.ext fun x => funext fun i => ?_
    simp [shearMap_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Pi.single_apply, mul_comm]
    ring
  rw [h, LinearMap.det_toLin']
  refine (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (-w)
    (Pi.single k (1 : ℝ))).trans ?_
  simp [dotProduct, Pi.single_apply, sub_eq_add_neg]

/-- Change of variables under `Φ_q`: `∫ G ∘ Φ_q = (1 − z_k)⁻¹ ∫ G` for `z_k < 1`. -/
theorem lintegral_comp_liftPt {G : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G) (k : Fin d)
    {q : ℝ × (Fin d → ℝ)} (hq : q.2 k < 1) :
    ∫⁻ z, G (liftPt k q z) = ENNReal.ofReal (1 - q.2 k)⁻¹ * ∫⁻ z, G z := by
  have hdet : LinearMap.det (shearMap k q.2) ≠ 0 := by rw [det_shearMap]; linarith
  have hL : Measurable (shearMap k q.2) :=
    (LinearMap.continuous_of_finiteDimensional _).measurable
  set F : (Fin d → ℝ) → ℝ≥0∞ := fun y => ∫⁻ t, G (t, y) with hFdef
  have hF : Measurable F := hG.lintegral_prod_left'
  have h1 : ∀ x : Fin d → ℝ, ∫⁻ t, G (liftPt k q (t, x)) = F (shearMap k q.2 x) := fun x =>
    lintegral_sub_right_eq_self (fun t => G (t, shearMap k q.2 x)) (x k ^ 2 * q.1)
  rw [Measure.volume_eq_prod, lintegral_prod_symm' (fun z => G (liftPt k q z))
      (hG.comp (continuous_liftPt_right k q).measurable), lintegral_prod_symm' _ hG]
  simp_rw [h1]
  rw [← lintegral_map hF hL, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
    lintegral_smul_measure, det_shearMap, abs_of_pos (inv_pos.2 (by linarith))]
  rfl

/-- Set version: if `Φ_q` maps `Q` into itself, `∫_Q G ∘ Φ_q ≤ (1 − z_k)⁻¹ ∫_Q G`. -/
theorem setLIntegral_comp_liftPt_le {G : ℝ × (Fin d → ℝ) → ℝ≥0∞} (hG : Measurable G)
    (k : Fin d) {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) {q : ℝ × (Fin d → ℝ)}
    (hq : q.2 k < 1) (hmaps : MapsTo (liftPt k q) Q Q) :
    ∫⁻ z in Q, G (liftPt k q z) ≤ ENNReal.ofReal (1 - q.2 k)⁻¹ * ∫⁻ z in Q, G z := by
  rw [← lintegral_indicator hQ, ← lintegral_indicator hQ]
  calc ∫⁻ z, Q.indicator (fun z => G (liftPt k q z)) z
      ≤ ∫⁻ z, Q.indicator G (liftPt k q z) := lintegral_mono fun z => by
        by_cases hz : z ∈ Q
        · simp [indicator_of_mem hz, indicator_of_mem (hmaps hz)]
        · simp [indicator_of_notMem hz]
    _ = _ := lintegral_comp_liftPt (hG.indicator hQ) k hq

/-- For the half-space cylinder `{t > T, x_k > 0}`, `Φ_q` maps it into itself when `s ≤ 0` and
`z_k < 1`. -/
theorem mapsTo_liftPt_neumannCyl (k : Fin d) (T : WithBot ℝ) {q : ℝ × (Fin d → ℝ)}
    (hs : q.1 ≤ 0) (hz : q.2 k < 1) :
    MapsTo (liftPt k q) (neumannCyl k T) (neumannCyl k T) := by
  rintro ⟨t, x⟩ ⟨hT, hx⟩
  simp only [halfSpace, mem_ofPred_eq] at hT hx
  refine ⟨?_, ?_⟩
  · change T < ((t - x k ^ 2 * q.1 : ℝ) : WithBot ℝ)
    exact hT.trans_le (WithBot.coe_le_coe.2 (by nlinarith [sq_nonneg (x k)]))
  · change 0 < (x - x k • q.2) k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith

theorem measurable_liftMollify_integrand (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Measurable h) :
    Measurable fun p : (ℝ × (Fin d → ℝ)) × (ℝ × (Fin d → ℝ)) =>
      h (liftPt k p.2 p.1) * (φ p.2 : ℂ) :=
  (hh.comp ((continuous_liftPt k).comp continuous_swap).measurable).mul
    (Complex.measurable_ofReal.comp (hφ.comp measurable_snd))

theorem stronglyMeasurable_liftMollify (k : Fin d) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Measurable h) :
    StronglyMeasurable (liftMollify k φ h) :=
  (measurable_liftMollify_integrand k hφ hh).stronglyMeasurable.integral_prod_right'

/-- **`L_p` bound for integrals dominated by the variable-scale mollifier.** Let
`‖G(z, q)‖ ≤ |h(Φ_q z)| |φ(q)|`. If every `q = (s, z)` with `φ q ≠ 0` has `z_k ≤ 1/2` and
`Φ_q(Q) ⊆ Q`, then `‖∫ G(·, q) dq‖_{L_p(Q)} ≤ 2 (∫ |φ|) ‖h‖_{L_p(Q)}` for `1 ≤ p < ∞`. -/
theorem eLpNorm_integral_le_of_dominated {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) (hsupp : ∀ q, φ q ≠ 0 → q.2 k ≤ 1 / 2 ∧ MapsTo (liftPt k q) Q Q)
    {h : ℝ × (Fin d → ℝ) → ℝ} (hh : Measurable h)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) → ℂ} (hG : Measurable (Function.uncurry G))
    (hdom : ∀ z q, ‖G z q‖ ≤ |h (liftPt k q z)| * |φ q|) :
    eLpNorm (fun z => ∫ q, G z q) p (volume.restrict Q) ≤
      2 * (∫⁻ q, ‖φ q‖ₑ) * eLpNorm h p (volume.restrict Q) := by
  set μ := volume.restrict Q with hμ
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set r := p.toReal with hr
  have hr1 : 1 ≤ r := by simpa using ENNReal.toReal_mono hpt hp1
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  set F : (ℝ × (Fin d → ℝ)) → (ℝ × (Fin d → ℝ)) → ℝ≥0∞ :=
    fun z q => ‖h (liftPt k q z)‖ₑ * ‖φ q‖ₑ with hFdef
  have hFm : Measurable (Function.uncurry F) :=
    (hh.comp ((continuous_liftPt k).comp continuous_swap).measurable).eNorm.mul
      (hφ.comp measurable_snd).eNorm
  have hGm : StronglyMeasurable fun z => ∫ q, G z q :=
    hG.stronglyMeasurable.integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt
      hGm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hh.aestronglyMeasurable]
  calc (∫⁻ z, ‖∫ q, G z q‖ₑ ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ z, (∫⁻ q, F z q) ^ r ∂μ) ^ (1 / r) := by
        gcongr with z
        refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun q => ?_)
        simp only [hFdef]
        rw [← eNorm_mul, eNorm_le_iff_norm_le, Real.norm_eq_abs, abs_mul]
        exact hdom z q
    _ ≤ ∫⁻ q, (∫⁻ z, F z q ^ r ∂μ) ^ (1 / r) :=
        TauCeti.lintegral_Lp_lintegral_le hFm.aemeasurable hr1
    _ ≤ ∫⁻ q, ‖φ q‖ₑ * (2 * (∫⁻ z, ‖h z‖ₑ ^ r ∂μ) ^ (1 / r)) := by
        refine lintegral_mono fun q => ?_
        by_cases hq : φ q = 0
        · have : ∀ z, F z q ^ r = 0 := fun z => by
            simp [hFdef, hq, ENNReal.zero_rpow_of_pos hr0]
          simp [this, hq, hr0]
        obtain ⟨hzk, hmaps⟩ := hsupp q hq
        have hmeas : Measurable fun z => ‖h (liftPt k q z)‖ₑ ^ r :=
          (hh.comp (continuous_liftPt_right k q).measurable).eNorm.pow_const r
        have hsplit : ∫⁻ z, F z q ^ r ∂μ = (∫⁻ z, ‖h (liftPt k q z)‖ₑ ^ r ∂μ) * ‖φ q‖ₑ ^ r := by
          rw [← lintegral_mul_const _ hmeas]
          refine lintegral_congr fun z => ?_
          rw [hFdef, ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
        have hc : ENNReal.ofReal (1 - q.2 k)⁻¹ ≤ 2 := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [inv_le_comm₀ (by linarith) two_pos]
          linarith
        have hchange : ∫⁻ z, ‖h (liftPt k q z)‖ₑ ^ r ∂μ ≤ 2 * ∫⁻ z, ‖h z‖ₑ ^ r ∂μ :=
          (setLIntegral_comp_liftPt_le (hh.eNorm.pow_const r) k hQ (by linarith) hmaps).trans
            (by gcongr)
        rw [hsplit, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one, mul_comm]
        gcongr
        calc (∫⁻ z, ‖h (liftPt k q z)‖ₑ ^ r ∂μ) ^ (1 / r)
            ≤ (2 * ∫⁻ z, ‖h z‖ₑ ^ r ∂μ) ^ (1 / r) := by gcongr
          _ = 2 ^ (1 / r) * (∫⁻ z, ‖h z‖ₑ ^ r ∂μ) ^ (1 / r) :=
            ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hr0).le
          _ ≤ 2 * (∫⁻ z, ‖h z‖ₑ ^ r ∂μ) ^ (1 / r) := by
            gcongr
            calc (2 : ℝ≥0∞) ^ (1 / r) ≤ 2 ^ (1 : ℝ) :=
                  ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by rw [div_le_one hr0]; exact hr1)
              _ = 2 := ENNReal.rpow_one 2
    _ = 2 * (∫⁻ q, ‖φ q‖ₑ) * (∫⁻ z, ‖h z‖ₑ ^ r ∂μ) ^ (1 / r) := by
        rw [lintegral_mul_const _ hφ.eNorm]
        ring

/-- **`L_p` bound of the variable-scale mollifier.** If every `q = (s, z)` with `φ q ≠ 0` has
`z_k ≤ 1/2` and `Φ_q(Q) ⊆ Q`, then `‖P_φ h‖_{L_p(Q)} ≤ 2 (∫ |φ|) ‖h‖_{L_p(Q)}` for
`1 ≤ p < ∞` and measurable `h`. -/
theorem eLpNorm_liftMollify_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q) {φ : ℝ × (Fin d → ℝ) → ℝ}
    (hφ : Measurable φ) (hsupp : ∀ q, φ q ≠ 0 → q.2 k ≤ 1 / 2 ∧ MapsTo (liftPt k q) Q Q)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Measurable h) :
    eLpNorm (liftMollify k φ h) p (volume.restrict Q) ≤
      2 * (∫⁻ q, ‖φ q‖ₑ) * eLpNorm h p (volume.restrict Q) := by
  rw [← eLpNorm_norm h hh.aestronglyMeasurable]
  refine eLpNorm_integral_le_of_dominated hp1 hpt k hQ hφ hsupp hh.norm
    (measurable_liftMollify_integrand k hφ hh) fun z q => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm]

/-- For the half-space cylinder `Q = {t > T, x_k > 0}` and a kernel supported in
`{s ≤ 0, z_k ≤ 1/2}`: `‖P_φ h‖_{L_p(Q)} ≤ 2 (∫ |φ|) ‖h‖_{L_p(Q)}`. -/
theorem eLpNorm_liftMollify_neumannCyl_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ∞) (k : Fin d)
    (T : WithBot ℝ) {φ : ℝ × (Fin d → ℝ) → ℝ} (hφ : Measurable φ)
    (hsupp : ∀ q, φ q ≠ 0 → q.1 ≤ 0 ∧ q.2 k ≤ 1 / 2)
    {h : ℝ × (Fin d → ℝ) → ℂ} (hh : Measurable h) :
    eLpNorm (liftMollify k φ h) p (volume.restrict (neumannCyl k T)) ≤
      2 * (∫⁻ q, ‖φ q‖ₑ) * eLpNorm h p (volume.restrict (neumannCyl k T)) :=
  eLpNorm_liftMollify_le hp1 hpt k
    ((measurableSet_halfSpace' T).inter (measurableSet_lt measurable_const
      ((measurable_pi_apply k).comp measurable_snd))) hφ
    (fun q hq => ⟨(hsupp q hq).2, mapsTo_liftPt_neumannCyl k T (hsupp q hq).1
      (by linarith [(hsupp q hq).2])⟩) hh

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
