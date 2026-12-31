/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2214Spatial
public import ReactionDiffusionLib.LamLou.Ch02.FrequencyFunctional
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux

/-!
# Lam–Lou, Lemma 2.2.14 (internal)

Lam–Lou, Lemma 2.2.14 (p. 46): for `ζ ∈ 𝕊₊`,
`J_τ(u_τ) − J_τ(ζ) = ∫_C u_τ v_τ |∇ log(ζ/u_τ)|²`.

Route (a direct identity instead of the Gateaux derivative of
`J_τ`). With `w = log(ζ/u)` and the equations `τ u_t − Δu − c u = λ u`,
`−τ v_t − Δv − c v = λ v`, the integrand
`u v (λ − L_τ ζ / ζ) − u v |∇w|²` equals, at every point of `Ω × (0, 1)`,
`(−v Δu + (u v/ζ) Δζ − u v |∇w|² + w (v Δu − u Δv)) − τ ∂_t (u v w)`
(`integrand_eq`). The first part has zero integral over `Ω` for each `t`
(`spatial_identity`, Green's identity), the second zero integral over `(0, 1)` for each `x`
(periodicity of `u v w`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open scoped NNReal ENNReal Gradient

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `∂_t (u v w)`, `w = log(ζ/u)`. -/
@[expose] def qt (u v ζ ut vt ζt : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  (ut X * v X + u X * vt X) * wlog u ζ X + u X * v X * ζt X / ζ X - v X * ut X

namespace AdmData

variable {Ω : Set E} {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}

/-- `G Δf` is integrable on `Ω × (0, 1)` for `G` continuous on `Ω̄ × [0, 1]`. -/
theorem integrableOn_mul_lap (h : AdmData Ω f ft Df) (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {G : E × ℝ → ℝ} (hG : ContinuousOn G (closure Ω ×ˢ Icc 0 1)) :
    IntegrableOn (fun X => G X * lap f X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := h.abs_hess_le hΩo
  obtain ⟨M, hM⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hG
  have hS : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 ((measure_mono cyl_subset).trans_lt
      (hΩb.isCompact_closure.prod isCompact_Icc).measure_lt_top).ne
  have hc : ContinuousOn (fun X => G X * lap f X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hG.mono cyl_subset).mul (continuousOn_finsetSum _ fun i _ => h.continuousOn_hess i i)
  refine memLp_one_iff_integrable.1 (MemLp.of_bound (hc.aestronglyMeasurable hS) (M * (N * K))
    (ae_restrict_of_forall_mem hS fun X hX => ?_))
  have hl : |lap f X| ≤ N * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |hess f i i X| ≤ ∑ _i : Fin N, K := Finset.sum_le_sum fun i _ => hK i i X hX
      _ = N * K := by simp
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul (hM X (cyl_subset hX)) hl (abs_nonneg _) ((norm_nonneg _).trans
    (hM X (cyl_subset hX)))

end AdmData

/-- **The time step**: `∫_0^1 ∂_t (u v w)(x, t) dt = 0` for `x ∈ Ω` (periodicity). -/
theorem integral_qt {Ω : Set E} {u v ζ ut vt ζt : E × ℝ → ℝ} {Du Dv Dζ : E × ℝ → E →L[ℝ] ℝ}
    (hu : AdmData Ω u ut Du) (hv : AdmData Ω v vt Dv) (hζ : AdmData Ω ζ ζt Dζ) {x : E}
    (hx : x ∈ Ω) : ∫ t in (0 : ℝ)..1, qt u v ζ ut vt ζt (x, t) = 0 := by
  have hmapc : MapsTo (fun s : ℝ => (x, s)) (Icc 0 1) (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    fun s hs => ⟨subset_closure hx, hs⟩
  have hsl : ∀ {g : E × ℝ → ℝ}, ContinuousOn g (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun s => g (x, s)) (Icc 0 1) := fun hg =>
    hg.comp (continuousOn_const.prodMk continuousOn_id) hmapc
  have hu0 : ∀ s ∈ Icc (0 : ℝ) 1, u (x, s) ≠ 0 := fun s hs => (hu.pos _ (hmapc hs)).ne'
  have hz0 : ∀ s ∈ Icc (0 : ℝ) 1, ζ (x, s) ≠ 0 := fun s hs => (hζ.pos _ (hmapc hs)).ne'
  set Q : ℝ → ℝ := fun s => u (x, s) * v (x, s) * wlog u ζ (x, s) with hQ
  have hQc : ContinuousOn Q (Icc 0 1) :=
    ((hsl hu.cont).mul (hsl hv.cont)).mul (((hsl hζ.cont).log hz0).sub ((hsl hu.cont).log hu0))
  have hqc : ContinuousOn (fun s => qt u v ζ ut vt ζt (x, s)) (Icc 0 1) := by
    simp only [qt, wlog]
    exact (((((hsl hu.contT).mul (hsl hv.cont)).add ((hsl hu.cont).mul (hsl hv.contT))).mul
      (((hsl hζ.cont).log hz0).sub ((hsl hu.cont).log hu0))).add
      ((((hsl hu.cont).mul (hsl hv.cont)).mul (hsl hζ.contT)).div (hsl hζ.cont) hz0)).sub
      ((hsl hv.cont).mul (hsl hu.contT))
  have hQd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Q (qt u v ζ ut vt ζt (x, s)) s := by
    intro s hs
    have hX : (x, s) ∈ Ω ×ˢ Ioo (0 : ℝ) 1 := ⟨hx, hs⟩
    have hU : HasDerivAt (fun s => u (x, s)) (ut (x, s)) s := (hu.der _ hX).1
    have hV : HasDerivAt (fun s => v (x, s)) (vt (x, s)) s := (hv.der _ hX).1
    have hZ : HasDerivAt (fun s => ζ (x, s)) (ζt (x, s)) s := (hζ.der _ hX).1
    have h1 := (hU.mul hV).mul ((hZ.log (hz0 s (Ioo_subset_Icc_self hs))).sub
      (hU.log (hu0 s (Ioo_subset_Icc_self hs))))
    have := hu0 s (Ioo_subset_Icc_self hs)
    have := hz0 s (Ioo_subset_Icc_self hs)
    convert h1 using 1
    · rfl
    · simp only [qt, wlog, Pi.mul_apply, Pi.sub_apply]
      field_simp
      ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hQc hQd
    (hqc.intervalIntegrable_of_Icc zero_le_one)
  rw [h]
  simp only [hQ, wlog, hu.per x hx, hv.per x hx, hζ.per x hx, sub_self]

/-- **The pointwise identity** on `Ω × (0, 1)`. -/
theorem integrand_eq {u v ζ ut vt ζt c : E × ℝ → ℝ} {Du Dζ : E × ℝ → E →L[ℝ] ℝ} {τ lam : ℝ}
    {X : E × ℝ} (hu0 : u X ≠ 0) (hz0 : ζ X ≠ 0)
    (e1 : τ * ut X - (lap u X + c X * u X) = lam * u X)
    (e2 : -τ * vt X - (lap v X + c X * v X) = lam * v X) :
    lam * (u X * v X) - u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X) -
        u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2 =
      spInt u v ζ Du Dζ X - τ * qt u v ζ ut vt ζt X := by
  have hB : u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X) =
      u X * v X * τ * ζt X / ζ X - u X * v X * lap ζ X / ζ X - u X * v X * c X := by
    field_simp
    ring
  rw [hB]
  simp only [spInt, qt]
  linear_combination ((wlog u ζ X - 1) * v X) * e1 + (-(wlog u ζ X * u X)) * e2

/-- **Lemma 2.2.14** (internal form of the statement). -/
theorem lem_2_2_14 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ)) {τ : ℝ}
    {lam : ℝ} {u v : E × ℝ → ℝ} (hu : IsPeriodicNeumannAdmissible Ω u)
    (hv : IsPeriodicNeumannAdmissible Ω v)
    (hu_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp τ c u X = lam * u X)
    (hv_eq : ∀ X ∈ Ω ×ˢ Set.Ioo (0 : ℝ) 1, frequencyOp (-τ) c v X = lam * v X)
    {ζ : E × ℝ → ℝ} (hζ : IsPeriodicNeumannAdmissible Ω ζ) :
    frequencyFunctional Ω τ c u v u - frequencyFunctional Ω τ c u v ζ =
      ∫ X in Ω ×ˢ Set.Icc (0 : ℝ) 1,
        u X * v X * ‖gradient (fun y => Real.log (ζ (y, X.2) / u (y, X.2))) X.1‖ ^ 2 := by
  obtain ⟨ut, Du, hu'⟩ := exists_admData hu
  obtain ⟨vt, Dv, hv'⟩ := exists_admData hv
  obtain ⟨ζt, Dζ, hζ'⟩ := exists_admData hζ
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    (hK.continuousOn hα).mono (Set.prod_mono subset_rfl (subset_univ _))
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩ.isBounded
  set S := Ω ×ˢ Ioo (0 : ℝ) 1 with hSdef
  set C := closure Ω ×ˢ Icc (0 : ℝ) 1 with hCdef
  have hSC : S ⊆ C := AdmData.cyl_subset
  have hSm : MeasurableSet S := hΩo.measurableSet.prod measurableSet_Ioo
  have hae : (Ω ×ˢ Icc (0 : ℝ) 1 : Set (E × ℝ)) =ᵐ[volume] S := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq (by rfl) Ioo_ae_eq_Icc.symm
  have hpos : ∀ {f ft : E × ℝ → ℝ} {Df : E × ℝ → E →L[ℝ] ℝ}, AdmData Ω f ft Df →
      ∀ X ∈ S, f X ≠ 0 := fun hf X hX => (hf.pos X (hSC hX)).ne'
  -- the three integrands on `S`
  have hJu : ∀ X ∈ S, u X * v X * (frequencyOp τ c u X / u X) = lam * (u X * v X) :=
    fun X hX => by
      rw [hu_eq X hX]
      field_simp [hpos hu' X hX]
  have hJz : ∀ X ∈ S, u X * v X * (frequencyOp τ c ζ X / ζ X) =
      u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X) := fun X hX => by
    rw [hζ'.frequencyOp_eq τ c hX]
    rfl
  have hR : ∀ X ∈ S, u X * v X * ‖gradient (fun y => Real.log (ζ (y, X.2) / u (y, X.2))) X.1‖ ^ 2
      = u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2 := fun X hX => by
    have hd : HasFDerivAt (fun y => Real.log (ζ (y, X.2) / u (y, X.2)))
        ((ζ X)⁻¹ • Dζ X - (u X)⁻¹ • Du X) X.1 := by
      have h1 := (((hζ'.der X hX).2.log (hpos hζ' X hX))).sub
        ((hu'.der X hX).2.log (hpos hu' X hX))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hΩo.mem_nhds hX.1] with y hy
      exact Real.log_div (hpos hζ' _ ⟨hy, hX.2⟩) (hpos hu' _ ⟨hy, hX.2⟩)
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ParamDependence.fderiv_single_eq_gradient, hd.fderiv]
    simp only [sub_apply, smul_apply, smul_eq_mul, pd]
    ring
  -- integrability on `S`
  have Iu : IntegrableOn (fun X => lam * (u X * v X)) S :=
    integrableOn_cyl_of_continuousOn hΩb (continuousOn_const.mul (hu'.cont.mul hv'.cont))
  have Iz : IntegrableOn (fun X => u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X)) S := by
    have h1 : IntegrableOn (fun X => u X * v X * τ * ζt X / ζ X - u X * v X * c X) S :=
      integrableOn_cyl_of_continuousOn hΩb
        (((((hu'.cont.mul hv'.cont).mul continuousOn_const).mul hζ'.contT).div hζ'.cont
          fun X hX => (hζ'.pos X hX).ne').sub ((hu'.cont.mul hv'.cont).mul hcc))
    have h2 := hζ'.integrableOn_mul_lap hΩo hΩb (G := fun X => u X * v X / ζ X)
      ((hu'.cont.mul hv'.cont).div hζ'.cont fun X hX => (hζ'.pos X hX).ne')
    refine (h1.sub h2).congr_fun (fun X hX => ?_) hSm
    have := hpos hζ' X hX
    simp only [Pi.sub_apply]
    field_simp
    ring
  have hRc : ContinuousOn (fun X => u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2) C :=
    (hu'.cont.mul hv'.cont).mul (continuousOn_finsetSum _ fun i _ =>
      (((hζ'.contDi i).div hζ'.cont fun X hX => (hζ'.pos X hX).ne').sub
        ((hu'.contDi i).div hu'.cont fun X hX => (hu'.pos X hX).ne')).pow 2)
  have IR : IntegrableOn (fun X => u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2) S :=
    integrableOn_cyl_of_continuousOn hΩb hRc
  have Isp : IntegrableOn (spInt u v ζ Du Dζ) S := by
    have h1 := (hu'.integrableOn_mul_lap hΩo hΩb (G := fun X => -v X + wlog u ζ X * v X)
      (hv'.cont.neg.add (((hζ'.cont.log fun X hX => (hζ'.pos X hX).ne').sub
        (hu'.cont.log fun X hX => (hu'.pos X hX).ne')).mul hv'.cont)))
    have h2 := hζ'.integrableOn_mul_lap hΩo hΩb (G := fun X => u X * v X / ζ X)
      ((hu'.cont.mul hv'.cont).div hζ'.cont fun X hX => (hζ'.pos X hX).ne')
    have h3 := hv'.integrableOn_mul_lap hΩo hΩb (G := fun X => -(wlog u ζ X * u X))
      ((((hζ'.cont.log fun X hX => (hζ'.pos X hX).ne').sub
        (hu'.cont.log fun X hX => (hu'.pos X hX).ne')).mul hu'.cont).neg)
    refine (((h1.add h2).sub IR).add h3).congr_fun (fun X _ => ?_) hSm
    simp only [Pi.add_apply, Pi.sub_apply, spInt]
    ring
  have Iq : IntegrableOn (qt u v ζ ut vt ζt) S := by
    refine integrableOn_cyl_of_continuousOn hΩb ?_
    have hw : ContinuousOn (wlog u ζ) C :=
      (hζ'.cont.log fun X hX => (hζ'.pos X hX).ne').sub
        (hu'.cont.log fun X hX => (hu'.pos X hX).ne')
    exact ((((hu'.contT.mul hv'.cont).add (hu'.cont.mul hv'.contT)).mul hw).add
      (((hu'.cont.mul hv'.cont).mul hζ'.contT).div hζ'.cont
        fun X hX => (hζ'.pos X hX).ne')).sub (hv'.cont.mul hu'.contT)
  -- the two vanishing integrals
  have hsp0 : ∫ X in S, spInt u v ζ Du Dζ X = 0 := by
    rw [integral_cyl_time Isp]
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => spatial_identity hΩ hu' hv' hζ' ht]
    simp
  have hq0 : ∫ X in S, qt u v ζ ut vt ζt X = 0 := by
    rw [integral_cyl_space Iq,
      setIntegral_congr_fun hΩo.measurableSet fun x hx => integral_qt hu' hv' hζ' hx]
    simp
  -- assembly
  have hΦ : ∫ X in S, (lam * (u X * v X) -
      u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X) -
        u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2) = 0 := by
    have e : ∀ X ∈ S, lam * (u X * v X) -
        u X * v X * ((τ * ζt X - (lap ζ X + c X * ζ X)) / ζ X) -
          u X * v X * ∑ i, (pd Dζ i X / ζ X - pd Du i X / u X) ^ 2 =
        spInt u v ζ Du Dζ X - τ * qt u v ζ ut vt ζt X := fun X hX => by
      have e1 := hu_eq X hX
      rw [hu'.frequencyOp_eq τ c hX] at e1
      have e2 := hv_eq X hX
      rw [hv'.frequencyOp_eq (-τ) c hX] at e2
      exact integrand_eq (hpos hu' X hX) (hpos hζ' X hX) e1 e2
    rw [setIntegral_congr_fun hSm e, integral_sub Isp (Iq.const_mul τ), integral_const_mul, hsp0,
      hq0]
    simp
  simp only [frequencyFunctional]
  rw [setIntegral_congr_set hae, setIntegral_congr_set hae, setIntegral_congr_set hae,
    setIntegral_congr_fun hSm hJu, setIntegral_congr_fun hSm hJz, setIntegral_congr_fun hSm hR]
  rw [integral_sub (by exact Iu.sub Iz) (by exact IR), integral_sub (by exact Iu) (by exact Iz)]
    at hΦ
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
