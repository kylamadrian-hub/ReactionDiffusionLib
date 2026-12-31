/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Linear
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.Invariance
import ReactionDiffusionLib.LamLou.Internal.Ch04Decomp.L2Limits
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.SliceIdentity
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Slice
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operations on classical solutions of (4.23) (internal, Remark 4.2.3)

* `tendsto_eLpNorm_slice`: a function continuous on `Ω̄ × J` takes its value at `t₀ ∈ J` as an
  `L²(Ω)` trace;
* `isC21UpToBoundary_mono`, `_sub`, `_time_mul`, `_shift`: the class `C^{2,1}(Ω̄ × J)`;
* `divParabolicOp_time_mul`, `divParabolicOp_shift` (time-independent coefficients);
* `sub_floquet`: `u − k φ` is a classical solution with initial value `u₀ − k φ(·, t₀)`;
* `timeWeight_solution`: `g(t) u` solves (4.23) with `H` replaced by `H'` if `g' = (H' − H) g`,
  `g(t₀) = 1`;
* `shift_floquet`: for time-independent coefficients, `φ(·, · + s)` is a classical solution of
  (4.23) with `H(· + s)`, from any `t₀`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy
open ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- A bound on `Ω` of a function continuous on `Ω̄` holds on `Ω̄`. -/
theorem abs_le_on_closure {Ω : Set E} {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) {R : ℝ}
    (h : ∀ x ∈ Ω, |f x| ≤ R) : ∀ x ∈ closure Ω, |f x| ≤ R := by
  have hc : IsClosed (closure Ω ∩ (fun x => |f x|) ⁻¹' Iic R) :=
    hf.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hsub : closure Ω ⊆ closure Ω ∩ (fun x => |f x|) ⁻¹' Iic R :=
    closure_minimal (fun x hx => ⟨subset_closure hx, h x hx⟩) hc
  exact fun x hx => (hsub hx).2

/-- A function continuous on `Ω̄` (`Ω` bounded) is in `L²(Ω)`. -/
theorem memLp_two_of_continuousOn {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) : MemLp f 2 (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  refine MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩo.measurableSet) C ?_
  rw [ae_restrict_iff' hΩo.measurableSet]
  exact Eventually.of_forall fun x hx => hC x (subset_closure hx)

/-- **Continuity gives the `L²` trace.** -/
theorem tendsto_eLpNorm_slice {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {J : Set ℝ} (hJ : IsOpen J) {f : E × ℝ → ℝ} (hf : ContinuousOn f (closure Ω ×ˢ J))
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) :
    Tendsto (fun t => eLpNorm (fun x => f (x, t) - f (x, t₀)) 2 (volume.restrict Ω))
      (𝓝[>] t₀) (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hJ t₀ ht₀
  have hIcc : Icc (t₀ - δ / 2) (t₀ + δ / 2) ⊆ J := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  have hf0 : ContinuousOn (fun X : E × ℝ => f (X.1, t₀)) (closure Ω ×ˢ J) :=
    hf.comp (continuous_fst.prodMk continuous_const).continuousOn fun X hX => ⟨hX.1, ht₀⟩
  have hFc : ContinuousOn (fun X : E × ℝ => (f X - f (X.1, t₀)) ^ 2) (closure Ω ×ˢ J) :=
    (hf.sub hf0).pow 2
  obtain ⟨B, hB⟩ := exists_bound_window hΩb hFc hIcc
  have hslice : ∀ t ∈ J, ContinuousOn (fun x => f (x, t)) (closure Ω) := fun t ht =>
    continuousOn_slice hf ht
  have hnear : ∀ᶠ t in 𝓝[>] t₀, t ∈ Icc (t₀ - δ / 2) (t₀ + δ / 2) := by
    filter_upwards [Ioo_mem_nhdsGT (show t₀ < t₀ + δ / 2 by linarith)] with t ht
    exact ⟨by linarith [ht.1], ht.2.le⟩
  have hint : Tendsto (fun t => ∫ x in Ω, (f (x, t) - f (x, t₀)) ^ 2) (𝓝[>] t₀) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _x in Ω, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
      (integrable_const B) ?_
    · filter_upwards [hnear] with t ht
      exact ((((hslice t (hIcc ht)).sub (hslice t₀ ht₀)).pow 2).mono
        subset_closure).aestronglyMeasurable hΩo.measurableSet
    · filter_upwards [hnear] with t ht
      rw [ae_restrict_iff' hΩo.measurableSet]
      exact Eventually.of_forall fun x hx =>
        (Real.norm_eq_abs _).trans_le (hB x (subset_closure hx) t ht)
    · rw [ae_restrict_iff' hΩo.measurableSet]
      refine Eventually.of_forall fun x hx => ?_
      have hc : ContinuousOn (fun t => f (x, t)) J :=
        hf.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht =>
          ⟨subset_closure hx, ht⟩
      have hca : ContinuousAt (fun t => (f (x, t) - f (x, t₀)) ^ 2) t₀ :=
        ((hc.continuousAt (hJ.mem_nhds ht₀)).sub continuousAt_const).pow 2
      have h1 := hca.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))
      simpa using h1
  have heq : ∀ t ∈ J, eLpNorm (fun x => f (x, t) - f (x, t₀)) 2 (volume.restrict Ω) =
      ENNReal.ofReal (Real.sqrt (∫ x in Ω, (f (x, t) - f (x, t₀)) ^ 2)) := fun t ht => by
    have hm : MemLp (fun x => f (x, t) - f (x, t₀)) 2 (volume.restrict Ω) :=
      memLp_two_of_continuousOn hΩo hΩb ((hslice t ht).sub (hslice t₀ ht₀))
    rw [integral_sq_eq_toReal_eLpNorm hm.aestronglyMeasurable, ← ENNReal.toReal_rpow, Real.rpow_two,
      Real.sqrt_sq ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
  have hlim : Tendsto (fun t => ENNReal.ofReal (Real.sqrt (∫ x in Ω, (f (x, t) - f (x, t₀)) ^ 2)))
      (𝓝[>] t₀) (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hint
    rw [Real.sqrt_zero] at h1
    have h2 := (ENNReal.continuous_ofReal.tendsto 0).comp h1
    rwa [ENNReal.ofReal_zero] at h2
  refine hlim.congr' ?_
  filter_upwards [hnear] with t ht
  exact (heq t (hIcc ht)).symm

/-- Continuity of differences of bilinear-map-valued fields (the instance is supplied by hand). -/
theorem continuousOn_sub_bilin {s : Set (E × ℝ)} {f g : E × ℝ → E →L[ℝ] E →L[ℝ] ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) : ContinuousOn (fun X => f X - g X) s := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  exact hf.sub hg

section C21

variable {Ω : Set E} {J : Set ℝ} {θ θ' : E × ℝ → ℝ}

theorem isC21UpToBoundary_mono (hΩo : IsOpen Ω) {J' : Set ℝ} (hJ' : IsOpen J') (hJJ : J' ⊆ J)
    (h : IsC21UpToBoundary Ω J θ) : IsC21UpToBoundary Ω J' θ := by
  obtain ⟨h21, hc, ut, Du, D2u, h1, h2, h3, h4⟩ := h
  have hs : closure Ω ×ˢ J' ⊆ closure Ω ×ˢ J := prod_mono subset_rfl hJJ
  have hs' : Ω ×ˢ J' ⊆ Ω ×ˢ J := prod_mono subset_rfl hJJ
  exact ⟨Ch01Gen.IsC21On.mono h21 (hΩo.prod hJ') hs', hc.mono hs, ut, Du, D2u, h1.mono hs,
    h2.mono hs, h3.mono hs, fun X hX => h4 X (hs' hX)⟩

theorem isC21UpToBoundary_sub (h : IsC21UpToBoundary Ω J θ) (h' : IsC21UpToBoundary Ω J θ') :
    IsC21UpToBoundary Ω J (fun X => θ X - θ' X) := by
  obtain ⟨h21, hc, ut, Du, D2u, h1, h2, h3, h4⟩ := h
  obtain ⟨h21', hc', ut', Du', D2u', h1', h2', h3', h4'⟩ := h'
  refine ⟨Ch01Gen.IsC21On.sub h21 h21', hc.sub hc', fun X => ut X - ut' X,
    fun X => Du X - Du' X, fun X => D2u X - D2u' X, h1.sub h1', h2.sub h2',
    continuousOn_sub_bilin h3 h3',
    fun X hX => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h4 X hX
  obtain ⟨b1, b2, b3⟩ := h4' X hX
  have hd := Ch01Gen.IsC21On.differentiableAt_slice h21 hX
  have hd' := Ch01Gen.IsC21On.differentiableAt_slice h21' hX
  refine ⟨a1.sub b1, by rw [fderiv_fun_sub hd hd', a2, b2], ?_⟩
  have hev : fderiv ℝ (fun y => θ (y, X.2) - θ' (y, X.2)) =ᶠ[𝓝 X.1]
      fun y => fderiv ℝ (fun y => θ (y, X.2)) y - fderiv ℝ (fun y => θ' (y, X.2)) y := by
    filter_upwards [Ch01Gen.slice_mem_nhds h21.1 hX] with y hy
    exact fderiv_fun_sub (Ch01Gen.IsC21On.differentiableAt_slice h21 (X := (y, X.2)) hy)
      (Ch01Gen.IsC21On.differentiableAt_slice h21' (X := (y, X.2)) hy)
  rw [hev.fderiv_eq, fderiv_fun_sub (Ch01Gen.IsC21On.differentiableAt_fderiv_slice h21 hX)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice h21' hX), a3, b3]

theorem isC21UpToBoundary_time_mul (h : IsC21UpToBoundary Ω J θ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) : IsC21UpToBoundary Ω J (fun X => g X.2 * θ X) := by
  obtain ⟨h21, hc, ut, Du, D2u, h1, h2, h3, h4⟩ := h
  have hgc : Continuous fun X : E × ℝ => g X.2 := hg.continuous.comp continuous_snd
  have hg'c : Continuous fun X : E × ℝ => deriv g X.2 :=
    (hg.continuous_deriv le_rfl).comp continuous_snd
  have hF : ∀ t : ℝ, fderiv ℝ (fun y => g t * θ (y, t)) = g t • fderiv ℝ (fun y => θ (y, t)) :=
    fun t => fderiv_const_smul_field (f := fun y => θ (y, t)) (g t)
  refine ⟨Ch01Gen.IsC21On.time_mul h21 hg, hgc.continuousOn.mul hc,
    fun X => deriv g X.2 * θ X + g X.2 * ut X, fun X => g X.2 • Du X, fun X => g X.2 • D2u X,
    (hg'c.continuousOn.mul hc).add (hgc.continuousOn.mul h1), hgc.continuousOn.smul h2,
    hgc.continuousOn.smul h3, fun X hX => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h4 X hX
  refine ⟨((hg.differentiable (by norm_num) X.2).hasDerivAt.mul a1), ?_, ?_⟩
  · rw [hF, Pi.smul_apply, a2]
  · rw [hF, fderiv_const_smul_field (f := fderiv ℝ (fun y => θ (y, X.2))) (g X.2),
      Pi.smul_apply, a3]

theorem isC21UpToBoundary_shift (h : IsC21UpToBoundary Ω univ θ) (s : ℝ) :
    IsC21UpToBoundary Ω univ (fun X => θ (X.1, X.2 + s)) := by
  obtain ⟨h21, hc, ut, Du, D2u, h1, h2, h3, h4⟩ := h
  have hsh : Continuous fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ) := by fun_prop
  have hm : MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ)) (closure Ω ×ˢ univ)
      (closure Ω ×ˢ univ) := fun X hX => ⟨hX.1, mem_univ _⟩
  refine ⟨Ch04Harnack.isC21On_timeShift h21 s, hc.comp hsh.continuousOn hm,
    fun X => ut (X.1, X.2 + s), fun X => Du (X.1, X.2 + s), fun X => D2u (X.1, X.2 + s),
    h1.comp hsh.continuousOn hm, h2.comp hsh.continuousOn hm, h3.comp hsh.continuousOn hm,
    fun X hX => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h4 (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩
  exact ⟨HasDerivAt.comp_add_const X.2 s a1, a2, a3⟩

end C21

/-- `∂_t(g θ) + L(g θ) = g (∂_t θ + L θ) + g' θ` for a function `g` of time. -/
theorem divParabolicOp_time_mul (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    {θ : E × ℝ → ℝ} {g : ℝ → ℝ} {X : E × ℝ} (hg : DifferentiableAt ℝ g X.2)
    (hθ : DifferentiableAt ℝ (fun s => θ (X.1, s)) X.2) :
    divParabolicOp a b (fun Y => g Y.2 * θ Y) X =
      g X.2 * divParabolicOp a b θ X + deriv g X.2 * θ X := by
  have h0 : deriv (fun s => g s * θ (X.1, s)) X.2 =
      deriv g X.2 * θ (X.1, X.2) + g X.2 * deriv (fun s => θ (X.1, s)) X.2 :=
    deriv_fun_mul hg hθ
  have hF : fderiv ℝ (fun z => g X.2 * θ (z, X.2)) = g X.2 • fderiv ℝ (fun z => θ (z, X.2)) :=
    fderiv_const_smul_field (f := fun z => θ (z, X.2)) (g X.2)
  have h1 : ∀ i, (fun y => ∑ j, a (y, X.2) i j *
      fderiv ℝ (fun z => g X.2 * θ (z, X.2)) y (EuclideanSpace.single j 1)) =
      fun y => g X.2 * ∑ j, a (y, X.2) i j *
        fderiv ℝ (fun z => θ (z, X.2)) y (EuclideanSpace.single j 1) := fun i => by
    funext y
    rw [hF, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, FunLike.coe_smul, smul_eq_mul]
    ring
  have h2 : ∀ i, (fun y => b (y, X.2) i * (g X.2 * θ (y, X.2))) =
      fun y => g X.2 * (b (y, X.2) i * θ (y, X.2)) := fun i => by
    funext y; ring
  have h3 : ∀ F : E → ℝ, fderiv ℝ (fun y => g X.2 * F y) = g X.2 • fderiv ℝ F := fun F =>
    fderiv_const_smul_field (f := F) (g X.2)
  simp only [divParabolicOp, h0, h1, h2]
  simp only [h3, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Time translates** for time-independent coefficients. -/
theorem divParabolicOp_shift {Ω : Set E} (hΩo : IsOpen Ω) {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c : E × ℝ → ℝ}
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (θ : E × ℝ → ℝ) (s : ℝ) {X : E × ℝ} (hX : X.1 ∈ Ω) :
    divParabolicOp a b (fun Y => θ (Y.1, Y.2 + s)) X = divParabolicOp a b θ (X.1, X.2 + s) := by
  have hab : ∀ y ∈ Ω, a (y, X.2) = a (y, X.2 + s) ∧ b (y, X.2) = b (y, X.2 + s) :=
    fun y hy => by
      obtain ⟨h1, h2, -⟩ := hat y (subset_closure hy) X.2
      obtain ⟨h1', h2', -⟩ := hat y (subset_closure hy) (X.2 + s)
      exact ⟨h1.trans h1'.symm, h2.trans h2'.symm⟩
  have hd : deriv (fun r => θ (X.1, r + s)) X.2 = deriv (fun r => θ (X.1, r)) (X.2 + s) :=
    deriv_comp_add_const (fun r => θ (X.1, r)) s X.2
  have h1 : ∀ i, fderiv ℝ (fun y => ∑ j, a (y, X.2) i j *
      fderiv ℝ (fun z => θ (z, X.2 + s)) y (EuclideanSpace.single j 1)) X.1 =
      fderiv ℝ (fun y => ∑ j, a (y, X.2 + s) i j *
        fderiv ℝ (fun z => θ (z, X.2 + s)) y (EuclideanSpace.single j 1)) X.1 := fun i => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hΩo.mem_nhds hX] with y hy
    simp only [(hab y hy).1]
  have h2 : ∀ i, fderiv ℝ (fun y => b (y, X.2) i * θ (y, X.2 + s)) X.1 =
      fderiv ℝ (fun y => b (y, X.2 + s) i * θ (y, X.2 + s)) X.1 := fun i => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hΩo.mem_nhds hX] with y hy
    simp only [(hab y hy).2]
  simp only [divParabolicOp]
  rw [hd]
  simp only [h1, h2]

section Sol

variable {Ω : Set E} {β : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ : E × ℝ → ℝ} {H : ℝ → ℝ} {t₀ : ℝ} {u₀ : E → ℝ} {u : E × ℝ → ℝ}

/-- **`u − k φ`** is a classical solution of (4.23) with initial value `u₀ − k φ(·, t₀)`. -/
theorem sub_floquet (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) (k : ℝ) :
    IsDivClassicalSolutionFrom Ω a b c p0 H t₀ (fun x => u₀ x - k * φ (x, t₀))
      (fun X => u X - k * φ X) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  obtain ⟨Dv, -, -, hDvc, hDv, hveq, hvbc⟩ := sub_solution hΩo hA h418 hu k le_rfl
  have hφ' : IsC21UpToBoundary Ω (Ioi t₀) (fun X => (fun _ : ℝ => k) X.2 * φ X) :=
    isC21UpToBoundary_time_mul (isC21UpToBoundary_mono hΩo isOpen_Ioi (subset_univ _) h418.1)
      contDiff_const
  refine ⟨isC21UpToBoundary_sub hu.1 hφ', fun X hX => ?_,
    ⟨fun X => -Dv X, hDvc.neg, fun X hX => ?_, fun X hX => ?_⟩, ?_⟩
  · have e : (fun X => u X - k * φ X) = fun Y => -(k * φ Y - u Y) := by funext Y; ring
    rw [e, divParabolicOp_neg, hveq X hX]
    ring
  · have e : (fun y => u (y, X.2) - k * φ (y, X.2)) =
        fun y => -(k * φ (y, X.2) - u (y, X.2)) := by funext y; ring
    rw [e]
    exact (hDv X hX).neg
  · have h := hvbc X hX
    simp only [neg_apply]
    have e : ∀ i, (-inwardUnitNormal Ω X.1) i *
        (∑ j, a X i j * -Dv X (EuclideanSpace.single j 1) - b X i * (u X - k * φ X)) =
        -((-inwardUnitNormal Ω X.1) i *
          (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * (k * φ X - u X))) :=
      fun i => by
        simp only [mul_neg, Finset.sum_neg_distrib]
        ring
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_neg_distrib]
    linear_combination -h
  · have hφtr := tendsto_eLpNorm_slice hΩo hΩb isOpen_univ h418.1.2.1 (mem_univ t₀)
    have hup := hu.2.2.2.add (ENNReal.Tendsto.const_mul hφtr (Or.inr (eNorm_ne_top (x := k))))
    rw [mul_zero, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) fun t => ?_
    have hfun : (fun x => (u (x, t) - k * φ (x, t)) - (u₀ x - k * φ (x, t₀))) =
        (fun x => u (x, t) - u₀ x) - k • (fun x => φ (x, t) - φ (x, t₀)) := by
      funext x
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only
    rw [hfun]
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul]

/-- **Time weights.** If `g ∈ C¹`, `g(t₀) = 1` and `g' = (H' − H) g`, then `g(t) u` is a
classical solution of (4.23) with `H'` in place of `H`, with the same initial value. -/
theorem timeWeight_solution (hΩ : IsSmoothConnectedDomain Ω) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hg0 : g t₀ = 1) {H' : ℝ → ℝ}
    (hgd : ∀ t, deriv g t = (H' t - H t) * g t)
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u)
    (hu₀ : ContinuousOn u₀ (closure Ω)) :
    IsDivClassicalSolutionFrom Ω a b c p0 H' t₀ u₀ (fun X => g X.2 * u X) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  obtain ⟨hC, heq, ⟨Du, hDuc, hDu, hbc⟩, htr⟩ := hu
  have hgc : Continuous fun X : E × ℝ => g X.2 := hg.continuous.comp continuous_snd
  refine ⟨isC21UpToBoundary_time_mul hC hg, fun X hX => ?_,
    ⟨fun X => g X.2 • Du X, hgc.continuousOn.smul hDuc, fun X hX => (hDu X hX).const_mul (g X.2),
      fun X hX => ?_⟩, ?_⟩
  · rw [divParabolicOp_time_mul a b (hg.differentiable (by norm_num) X.2)
      (Ch01Gen.IsC21On.differentiableAt_time hC.1 hX), heq X hX, hgd]
    ring
  · have h := hbc X hX
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have e : ∀ i, (-inwardUnitNormal Ω X.1) i *
        (∑ j, a X i j * (g X.2 * Du X (EuclideanSpace.single j 1)) - b X i * (g X.2 * u X)) =
        g X.2 * ((-inwardUnitNormal Ω X.1) i *
          (∑ j, a X i j * Du X (EuclideanSpace.single j 1) - b X i * u X)) := fun i => by
      have hs : ∑ j, a X i j * (g X.2 * Du X (EuclideanSpace.single j 1)) =
          g X.2 * ∑ j, a X i j * Du X (EuclideanSpace.single j 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hs]
      ring
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum]
    linear_combination g X.2 * h
  · have hm := memLp_two_of_continuousOn hΩo hΩb hu₀
    have hg1 : Tendsto (fun t => ‖g t‖ₑ) (𝓝[>] t₀) (𝓝 ‖g t₀‖ₑ) :=
      (continuous_eNorm.tendsto _).comp
        ((hg.continuous.tendsto t₀).mono_left nhdsWithin_le_nhds)
    have hg2 : Tendsto (fun t => ‖g t - 1‖ₑ) (𝓝[>] t₀) (𝓝 0) := by
      have hc : Continuous fun t => ‖g t - 1‖ₑ :=
        continuous_eNorm.comp (hg.continuous.sub continuous_const)
      have := (hc.tendsto t₀).mono_left (nhdsWithin_le_nhds (s := Ioi t₀))
      simpa [hg0] using this
    have hup := (ENNReal.Tendsto.mul hg1 (Or.inr ENNReal.zero_ne_top) htr
      (Or.inr eNorm_ne_top)).add (ENNReal.Tendsto.mul_const hg2 (Or.inr hm.eLpNorm_ne_top))
    rw [mul_zero, zero_mul, add_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => bot_le) fun t => ?_
    have hfun : (fun x => g t * u (x, t) - u₀ x) =
        g t • (fun x => u (x, t) - u₀ x) + (g t - 1) • u₀ := by
      funext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only
    rw [hfun]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul]

/-- **Time translates of `φ`** (time-independent coefficients) are classical solutions of (4.23)
with `H(· + s)`. -/
theorem shift_floquet (hΩ : IsSmoothConnectedDomain Ω)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H) (s t₀ : ℝ) :
    IsDivClassicalSolutionFrom Ω a b c p0 (fun t => H (t + s)) t₀ (fun x => φ (x, t₀ + s))
      (fun X => φ (X.1, X.2 + s)) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  obtain ⟨hC, -, heq, ⟨Dφ, hDφc, hDφ, hbc⟩, -, -⟩ := h418
  have hCs := isC21UpToBoundary_shift hC s
  have hsh : Continuous fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ) := by fun_prop
  have hm : MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ)) (closure Ω ×ˢ univ)
      (closure Ω ×ˢ univ) := fun X hX => ⟨hX.1, mem_univ _⟩
  refine ⟨isC21UpToBoundary_mono hΩo isOpen_Ioi (subset_univ _) hCs, fun X hX => ?_,
    ⟨fun X => Dφ (X.1, X.2 + s), (hDφc.comp hsh.continuousOn hm).mono
      (prod_mono subset_rfl (subset_univ _)), fun X hX => hDφ (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩,
      fun X hX => ?_⟩, ?_⟩
  · rw [divParabolicOp_shift hΩo hat φ s hX.1, heq (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩]
    have hc : c (X.1, X.2 + s) = c X := by
      rw [(hat X.1 (subset_closure hX.1) (X.2 + s)).2.2, (hat X.1 (subset_closure hX.1) X.2).2.2]
    rw [hc]
  · have h := hbc (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩
    have hx : X.1 ∈ closure Ω := frontier_subset_closure hX.1
    have ha : a (X.1, X.2 + s) = a X := by
      rw [(hat X.1 hx (X.2 + s)).1, (hat X.1 hx X.2).1]
    have hb : b (X.1, X.2 + s) = b X := by
      rw [(hat X.1 hx (X.2 + s)).2.1, (hat X.1 hx X.2).2.1]
    have hp : p0 (X.1, X.2 + s) = p0 X := by
      rw [hp0t X.1 hX.1 (X.2 + s), hp0t X.1 hX.1 X.2]
    rw [ha, hb, hp] at h
    exact h
  · exact tendsto_eLpNorm_slice hΩo hΩb isOpen_univ hCs.2.1 (mem_univ t₀)

end Sol

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
