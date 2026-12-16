/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Smooth

/-!
# Krylov, Theorem 4.3.1 (pp. 104–106)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 4, §3, p. 104:

"**1. Theorem.** There is a constant `N`, depending only on `d` and `κ`, such that for any
`u ∈ W^{1,2}_{2,loc}`, `r ∈ (0,∞)`, and `ν ≥ 4`
`⨍_{Q_r} |u_xx(t,x) − (u_xx)_{Q_r}|² dxdt ≤ N ν^{d+2} ⨍_{Q_{νr}} |f|² dxdt
  + N ν^{-2} ⨍_{Q_{νr}} |u_xx|² dxdt`, (1)
where `f := Lu + u_t`."

`L = a^{ij}(t) D_{ij}` with `a` as on p. 93 (`IsCh4Coeff κ a`, `κ ∈ (0,1)`); `N` is chosen
after `d, κ` and before `a`. Local spaces (Krylov, p. 10, before Exercise 1.3.6): "`W^k_{p,loc}(Ω)`
[is the] space of functions `u` on `Ω` such that `uζ ∈ W^k_p(Ω)` for any `ζ ∈ C_0^∞(Ω)`". Here
`u ∈ W^{1,2}_{2,loc}(ℝ^{d+1})` is encoded with its Sobolev derivatives `(u_t, D_i u, D_jD_i u)`
(`IsW12LocSobolev`): for every real `ζ ∈ C_0^∞(ℝ^{d+1})`, `ζu ∈ W^{1,2}_2(ℝ^{d+1})` with the
derivatives given by the Leibniz rule.

Proof. Krylov's reductions ("we may certainly assume that the `a^{ij}` are infinitely
differentiable [...] `u ∈ C_0^∞(ℝ^{d+1})`") are `thm_4_3_1_test` (mollified coefficients, and
`C_0^∞` density through the cut-off `ζ₀ u`, here). For smooth `a` and `u ∈ C_0^∞` the splitting
`u = v + w` follows Krylov with two changes recorded in `Thm4_3_1Core`: `w` is obtained from
Theorem 2.2.12 with `λ = μ = (νr)^{-2} > 0` applied to `e^{μt} f ζ` (instead of Remark 2.5.4 with
`λ = 0`), and the smoothness of `v` needed for Theorem 4.2.6 (Krylov: Corollary 2.4.3) is
obtained for the mollification `ρ *_x v` in `x`, which is again `L`-caloric because `a` does
not depend on `x` (`SmoothBootstrap`); `ρ` is removed at the end (`thm_4_3_1_test_smooth`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal NNReal

variable {d : ℕ}

/-- **`u ∈ W^{1,2}_{2,loc}(ℝ^{d+1})`** (Krylov, p. 10 and Definition 2.2.1), with Sobolev
derivatives `ut = ∂_t u`, `ux i = D_i u`, `uxx i j = D_j D_i u`: for every real
`ζ ∈ C_0^∞(ℝ^{d+1})`, `ζu ∈ W^{1,2}_2(ℝ^{d+1})` with derivatives `ζ u_t + ζ_t u`,
`ζ D_i u + D_i ζ u`, `ζ D_jD_i u + D_jζ D_i u + D_iζ D_j u + D_jD_iζ u`. -/
def IsW12LocSobolev (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ∀ ζ : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
    IsW12pSobolev 2 univ (fun z => (ζ z : ℂ) * u z)
      (fun z => (ζ z : ℂ) * ut z + (dT ζ z : ℂ) * u z)
      (fun i z => (ζ z : ℂ) * ux i z + (dX ζ i z : ℂ) * u z)
      (fun i j z => (ζ z : ℂ) * uxx i j z + (dX ζ j z : ℂ) * ux i z + (dX ζ i z : ℂ) * ux j z +
        (dXX ζ i j z : ℂ) * u z)

/-- `⨍_{Q_ρ} |g|² ≤ |Q_ρ|⁻¹ ‖g‖²_{L_2(ℝ^{d+1})}`. -/
theorem setAverage_sq_le_eLpNorm {E : Type*} [NormedAddCommGroup E] {g : ℝ × (Fin d → ℝ) → E}
    (hg : MemLp g 2 volume) (ρ : ℝ) :
    ⨍ z in cylQ d ρ, ‖g z‖ ^ 2 ≤
      (volume.real (cylQ d ρ))⁻¹ * (eLpNorm g 2 volume).toReal ^ 2 := by
  rw [setAverage_eq, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 measureReal_nonneg)
  have hi : Integrable (fun z => ‖g z‖ ^ 2) volume := hg.norm.integrable_sq
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)).trans
    (le_of_eq ?_)
  have h2 : (eLpNorm g 2 volume).toReal ^ 2 = (∫⁻ z, ‖g z‖ₑ ^ 2).toReal := by
    rw [← ENNReal.toReal_pow, eLpNorm_two_sq hg.aestronglyMeasurable]
  rw [h2, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _)
    hi.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem tendsto_sq_toReal {f : ℕ → ℝ≥0∞} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => (f n).toReal ^ 2) atTop (𝓝 0) := by
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hf).pow 2
  simpa using this

/-- Set averages only depend on the values on the set. -/
theorem setAverage_congr_cylQ {ρ : ℝ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : ℝ × (Fin d → ℝ) → G} (h : ∀ z ∈ cylQ d ρ, f z = g z) :
    ⨍ z in cylQ d ρ, f z = ⨍ z in cylQ d ρ, g z := by
  rw [setAverage_eq, setAverage_eq, setIntegral_congr_fun (measurableSet_cylQ ρ) h]

theorem oscQ_congr {r : ℝ} {F G : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ i j, ∀ z ∈ cylQ d r, F i j z = G i j z) : oscQ r F = oscQ r G := by
  have havg : ∀ i j, ⨍ w in cylQ d r, F i j w = ⨍ w in cylQ d r, G i j w := fun i j =>
    setAverage_congr_cylQ (h i j)
  refine setAverage_congr_cylQ fun z hz => ?_
  simp only [hessNorm, havg, h _ _ z hz]

theorem memLp_hessNorm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {F : Fin d → Fin d → X → ℂ} (hF : ∀ i j, MemLp (F i j) 2 μ) : MemLp (hessNorm F) 2 μ :=
  (eLpNorm_hessNorm_le one_le_two fun i j => (hF i j).aestronglyMeasurable).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ => hF i j)

theorem hessNorm_sub_comm {X : Type*} (F G : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (fun i j z => F i j z - G i j z) z = hessNorm (fun i j z => G i j z - F i j z) z := by
  simp only [hessNorm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [norm_sub_rev]

theorem aestronglyMeasurable_modelOp_vol {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, AEStronglyMeasurable (F i j) volume) :
    AEStronglyMeasurable (fun z => modelOp a F z) volume := by
  have h := aestronglyMeasurable_modelOp ha (T := ⊥) (v := F) fun i j => by
    rw [halfSpace_bot, Measure.restrict_univ]; exact hF i j
  rwa [halfSpace_bot, Measure.restrict_univ] at h

theorem memLp_modelOp {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, MemLp (F i j) 2 volume) : MemLp (fun z => modelOp a F z) 2 volume := by
  refine MemLp.of_le ((memLp_hessNorm hF).const_mul (κ⁻¹ * d ^ 2))
    (aestronglyMeasurable_modelOp_vol ha fun i j => (hF i j).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _) :
    (0 : ℝ) ≤ κ⁻¹ * d ^ 2 * hessNorm F z)]
  exact norm_modelOp_le ha hκ F z

/-- **Krylov, Theorem 4.3.1 (p. 104).** Let `κ ∈ (0,1)`. There is `N = N(d, κ)` such that for
every coefficient `a` as on p. 93, all `ν ≥ 4`, `r > 0` and every `u ∈ W^{1,2}_{2,loc}` with
Sobolev derivatives `u_t`, `u_x`, `u_xx`,
`⨍_{Q_r} |u_xx − (u_xx)_{Q_r}|²
  ≤ N ν^{d+2} ⨍_{Q_{νr}} |Lu + u_t|² + N ν^{-2} ⨍_{Q_{νr}} |u_xx|²`.
-/
theorem krylov_thm_4_3_1 (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ N : ℝ, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a → ∀ ν r : ℝ, 4 ≤ ν → 0 < r →
      ∀ (u ut : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ)
        (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ), IsW12LocSobolev u ut ux uxx →
        ⨍ z in cylQ d r, hessNorm (fun i j z => uxx i j z - ⨍ w in cylQ d r, uxx i j w) z ^ 2 ≤
          N * ν ^ (d + 2) * (⨍ z in cylQ d (ν * r), ‖modelOp a uxx z + ut z‖ ^ 2) +
            N * ν ^ (-2 : ℤ) * ⨍ z in cylQ d (ν * r), hessNorm uxx z ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := thm_4_3_1_test (d := d) hκ
  refine ⟨4 * C, fun a ha ν r hν hr u ut ux uxx hu => ?_⟩
  set R := ν * r
  have hR : 0 < R := by positivity
  -- the cut-off `ζ₀ = 1` near `Q_R`
  let b : ContDiffBump (0 : ℝ × (Fin d → ℝ)) := ⟨R ^ 2 + R + 1, R ^ 2 + R + 2, by positivity,
    by linarith⟩
  set ζ : ℝ × (Fin d → ℝ) → ℝ := fun z => b z
  have hζs : ContDiff ℝ ∞ ζ := b.contDiff
  have hU := hu ζ hζs b.hasCompactSupport
  set Ut := fun z => (ζ z : ℂ) * ut z + (dT ζ z : ℂ) * u z
  set Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ := fun i j z => (ζ z : ℂ) * uxx i j z +
    (dX ζ j z : ℂ) * ux i z + (dX ζ i z : ℂ) * ux j z + (dXX ζ i j z : ℂ) * u z
  have hball : ∀ z ∈ cylQ d R, z ∈ Metric.ball (0 : ℝ × (Fin d → ℝ)) (R ^ 2 + R + 1) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    obtain ⟨⟨h1, h2⟩, h3⟩ := hz
    have h4 : ‖z.2‖ < R := (norm_le_sqrt_sum_sq z.2).trans_lt h3
    rw [Real.norm_of_nonneg h1.le]
    constructor <;> nlinarith
  have hone : ∀ w ∈ Metric.ball (0 : ℝ × (Fin d → ℝ)) (R ^ 2 + R + 1), ζ w = 1 :=
    fun w hw => b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
  have hd0 : ∀ w ∈ Metric.ball (0 : ℝ × (Fin d → ℝ)) (R ^ 2 + R + 1), fderiv ℝ ζ w = 0 := by
    intro w hw
    have : ζ =ᶠ[𝓝 w] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hone
    rw [this.fderiv_eq]; simp
  have hdX : ∀ i, ∀ z ∈ cylQ d R, dX ζ i z = 0 := fun i z hz => by
    simp [dX, hd0 z (hball z hz)]
  have hdT : ∀ z ∈ cylQ d R, dT ζ z = 0 := fun z hz => by simp [dT, hd0 z (hball z hz)]
  have hdXX : ∀ i j, ∀ z ∈ cylQ d R, dXX ζ i j z = 0 := by
    intro i j z hz
    have : dX ζ i =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (hball z hz)) fun w hw => by
        simp [dX, hd0 w hw]
    simp [dXX, this.fderiv_eq]
  have hUxx : ∀ i j, ∀ z ∈ cylQ d R, Uxx i j z = uxx i j z := by
    intro i j z hz
    simp [Uxx, hone z (hball z hz), hdX i z hz, hdX j z hz, hdXX i j z hz]
  have hUt : ∀ z ∈ cylQ d R, Ut z = ut z := by
    intro z hz; simp [Ut, hone z (hball z hz), hdT z hz]
  -- density
  obtain ⟨φ, hφ, -, ht, hxx⟩ := exists_isTestC_tendsto hU
  have hle : (volume.restrict (cylQ d R)) ≤ volume := Measure.restrict_le_self
  have hUxxL : ∀ i j, MemLp (Uxx i j) 2 volume := fun i j => by
    simpa using hU.2.2.2.1 i j
  have hUtL : MemLp Ut 2 volume := by simpa using hU.2.1
  have hF : HessL2 R Uxx := fun i j => (hUxxL i j).mono_measure hle
  set fU : ℝ × (Fin d → ℝ) → ℂ := fun z => modelOp a Uxx z + Ut z
  have hfU : MemLp fU 2 volume := (memLp_modelOp hκ.1 ha hUxxL).add hUtL
  set V := volume.real (cylQ d R)
  set K : ℝ := κ⁻¹ * d ^ 2
  set e1 : ℕ → ℝ := fun n => V⁻¹ * (eLpNorm (hessNorm fun i j => Uxx i j - dXXcF (φ n) i j) 2
    volume).toReal ^ 2
  set e2 : ℕ → ℝ := fun n => V⁻¹ * (eLpNorm (Ut - dd dirT (φ n)) 2 volume).toReal ^ 2
  have he1 : Tendsto e1 atTop (𝓝 0) := by
    have h : (fun n => eLpNorm (hessNorm fun i j => Uxx i j - dXXcF (φ n) i j) 2 volume) =
        fun n => eLpNorm (hessNorm fun i j => dXXcF (φ n) i j - Uxx i j) 2 volume := by
      funext n; congr 1; funext z; exact hessNorm_sub_comm _ _ z
    have := (tendsto_sq_toReal (h ▸ hxx)).const_mul V⁻¹
    simpa using this
  have he2 : Tendsto e2 atTop (𝓝 0) := by
    have h : (fun n => eLpNorm (Ut - dd dirT (φ n)) 2 volume) =
        fun n => eLpNorm (dd dirT (φ n) - Ut) 2 volume := by
      funext n; rw [← eLpNorm_neg, neg_sub]
    have := (tendsto_sq_toReal (h ▸ ht)).const_mul V⁻¹
    simpa using this
  have hEL : ∀ n i j, MemLp (fun z => Uxx i j z - dXXcF (φ n) i j z) 2 volume := fun n i j =>
    (hUxxL i j).sub (((hφ n).hess i j).memLp 2 volume)
  have hEt : ∀ n, MemLp (Ut - dd dirT (φ n)) 2 volume := fun n =>
    hUtL.sub (((hφ n).ddir dirT).memLp 2 volume)
  have hA : ∀ n, avgH R (fun i j z => Uxx i j z - dXXcF (φ n) i j z) ≤ e1 n := by
    intro n
    have := setAverage_sq_le_eLpNorm (memLp_hessNorm (hEL n)) R
    refine le_trans (le_of_eq ?_) this
    unfold avgH
    congr 1; funext z
    rw [Real.norm_of_nonneg (show (0 : ℝ) ≤ hessNorm (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z
      from Real.sqrt_nonneg _)]
  have hN : ∀ n, avgN R (fun z => fU z - heatF a (φ n) z) ≤ 2 * K ^ 2 * e1 n + 2 * e2 n := by
    intro n
    have hpt : ∀ z, ‖fU z - heatF a (φ n) z‖ ^ 2 ≤
        2 * (K ^ 2 * hessNorm (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z ^ 2) +
          2 * ‖(Ut - dd dirT (φ n)) z‖ ^ 2 := by
      intro z
      have e : fU z - heatF a (φ n) z =
          modelOp a (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z + (Ut - dd dirT (φ n)) z := by
        simp only [fU, heatF, modelOp, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dTcF, dd]
        ring
      rw [e]
      have h1 := norm_modelOp_le ha hκ.1 (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z
      refine (sq_norm_add_le _ _).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        le_rfl)
      calc ‖modelOp a (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z‖ ^ 2
          ≤ (K * hessNorm (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := by ring
    have hg1 : IntegrableOn (fun z => K ^ 2 * hessNorm
        (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z ^ 2) (cylQ d R) :=
      ((integrable_hessNorm_sq fun i j => (hEL n i j).mono_measure hle).const_mul _)
    have hg2 : IntegrableOn (fun z => ‖(Ut - dd dirT (φ n)) z‖ ^ 2) (cylQ d R) :=
      integrable_norm_sq ((hEt n).mono_measure hle)
    have hg : IntegrableOn (fun z => ‖fU z - heatF a (φ n) z‖ ^ 2) (cylQ d R) := by
      have hmem : MemLp (fun z => fU z - heatF a (φ n) z) 2 volume := by
        have : MemLp (heatF a (φ n)) 2 volume :=
          (memLp_modelOp hκ.1 ha fun i j => ((hφ n).hess i j).memLp 2 volume).add
            (((hφ n).ddir dirT).memLp 2 volume)
        exact hfU.sub this
      exact integrable_norm_sq (hmem.mono_measure hle)
    have := setAverage_le_two_add hg1 hg2 hg hpt
    have h3 : ⨍ z in cylQ d R, K ^ 2 * hessNorm (fun i j z => Uxx i j z - dXXcF (φ n) i j z) z ^ 2
        = K ^ 2 * avgH R (fun i j z => Uxx i j z - dXXcF (φ n) i j z) := by
      simp only [avgH, setAverage_eq, smul_eq_mul, integral_const_mul]; ring
    have h4 := setAverage_sq_le_eLpNorm (hEt n) R
    rw [h3] at this
    calc avgN R (fun z => fU z - heatF a (φ n) z) ≤ 2 * (K ^ 2 * avgH R
          (fun i j z => Uxx i j z - dXXcF (φ n) i j z)) + 2 * e2 n := by
          refine this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 zero_le_two))
      _ ≤ 2 * K ^ 2 * e1 n + 2 * e2 n := by
          have := mul_le_mul_of_nonneg_left (hA n) (sq_nonneg K)
          nlinarith
  -- passage to the limit
  have hfQ : MemLp fU 2 (volume.restrict (cylQ d R)) := hfU.mono_measure hle
  have key := oscQ_le_of_approx hr (by linarith : 1 ≤ ν) (A := C * ν ^ (d + 2))
    (B := C * (ν ^ 2)⁻¹) (by positivity) (by positivity) (F := Uxx) (f := fU) hF hfQ
    fun ε hε => ?_
  · have h1 : oscQ r Uxx = oscQ r uxx := oscQ_congr fun i j z hz =>
      hUxx i j z (cylQ_mono hr.le (by nlinarith) hz)
    have h2 : avgN R fU = avgN R (fun z => modelOp a uxx z + ut z) :=
      setAverage_congr_cylQ fun z hz => by simp only [fU, modelOp, hUxx _ _ z hz, hUt z hz]
    have h3 : avgH R Uxx = avgH R uxx :=
      setAverage_congr_cylQ fun z hz => by simp only [hessNorm, hUxx _ _ z hz]
    have hz : ν ^ (-2 : ℤ) = (ν ^ 2)⁻¹ := by rw [zpow_neg, zpow_ofNat]
    rw [h1, h2, h3] at key
    change oscQ r uxx ≤ _
    refine key.trans (le_of_eq ?_)
    simp only [avgN, avgH, hz]
    ring
  · have h0 : Tendsto (fun n => 2 * K ^ 2 * e1 n + 2 * e2 n) atTop (𝓝 0) := by
      simpa using (he1.const_mul (2 * K ^ 2)).add (he2.const_mul 2)
    obtain ⟨n, hn1, hn2⟩ :=
      ((he1.eventually (ge_mem_nhds hε)).and (h0.eventually (ge_mem_nhds hε))).exists
    have hmem : MemLp (heatF a (φ n)) 2 volume :=
      (memLp_modelOp hκ.1 ha fun i j => ((hφ n).hess i j).memLp 2 volume).add
        (((hφ n).ddir dirT).memLp 2 volume)
    exact ⟨dXXcF (φ n), heatF a (φ n),
      HessL2.of_continuous (fun i j => ((hφ n).hess i j).continuous) R, hmem.mono_measure hle,
      hC a ha ν r hν hr (φ n) (hφ n), (hA n).trans hn1, (hN n).trans hn2⟩

end ReactionDiffusionLib.Krylov

end
