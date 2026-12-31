/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.NeumannEstimate
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.LargeDiffusion
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.PoincareSmooth
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import ReactionDiffusionLib.LamLou.Internal.ParamDependence.NeumannBounds
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# `W^{2,q}` decay of the normalized Neumann eigenfunction as `d → ∞`

Lam–Lou, proof of Proposition 1.3.19 (p. 26): "we normalize the principal eigenfunction `φ_1`
by `sup_Ω φ_1 = 1`" and show `φ_1 → 1` as `d → ∞`. Quantitatively: with `m_d = ⨍_Ω φ_1` and
`u_d = φ_1 − m_d`,
* the Poincaré–Wirtinger inequality and the energy identity `d ∫|∇φ_1|² = ∫(c + μ_1)φ_1²` give
  `∫_Ω u_d² ≤ C/d`, and `|u_d| ≤ 1`, so `‖u_d‖_{L^q} → 0`;
* `u_d` solves `−Δu_d + λu_d = (μ_1 + c)φ_1/d + λu_d`, `∂u_d/∂n = 0`, so the Neumann `W^{2,q}`
  estimate (`exists_neumann_w2p_estimate`) gives `‖D u_d‖_{L^q}, ‖D² u_d‖_{L^q} → 0`, for any
  choice of the weak derivatives.

## Main statements

* `tendsto_eLpNorm_of_witness`
-/

public section

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

open ReactionDiffusionLib.GilbargTrudinger

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The `L^r` norm (`r ≥ 2`) of a function with values in `[-1, 1]` is at most
`(∫ u²)^{1/r}`. -/
theorem eLpNorm_le_of_abs_le_one {μ : Measure E} {u : E → ℝ} (hum : AEStronglyMeasurable u μ)
    (hu : ∀ᵐ x ∂μ, |u x| ≤ 1) (hint : Integrable (fun x => u x ^ 2) μ) {r : ℝ} (hr : 2 ≤ r) :
    eLpNorm u (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (∫ x, u x ^ 2 ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr0).ne'
    ENNReal.ofReal_ne_top hum, ENNReal.toReal_ofReal hr0.le,
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _)]
  refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  filter_upwards [hu] with x hx
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.norm_eq_abs, ← sq_abs, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hx (by positivity)
    (by push_cast; linarith)

/-- The average of a function with values in `[0, 1]` lies in `[0, 1]`. -/
theorem setAverage_mem_unit {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {φ : E → ℝ} (h0 : ∀ x ∈ Ω, 0 ≤ φ x) (h1 : ∀ x ∈ Ω, φ x ≤ 1) :
    0 ≤ ⨍ x in Ω, φ x ∧ ⨍ x in Ω, φ x ≤ 1 := by
  have hV : 0 < volume.real Ω := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hΩo.measure_pos (volume : Measure E) hne).ne'
      hΩb.measure_lt_top.ne
  rw [setAverage_eq, smul_eq_mul]
  have hI0 : 0 ≤ ∫ x in Ω, φ x := setIntegral_nonneg hΩo.measurableSet h0
  have hI1 : ∫ x in Ω, φ x ≤ volume.real Ω := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (hΩb.measure_lt_top (μ := volume)) (f := φ) (C := 1)
      fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]; exact h1 x hx
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hI0] at this
    exact this
  refine ⟨by positivity, ?_⟩
  rw [inv_mul_le_iff₀ hV, mul_one]
  exact hI1

/-- A function continuous on `Ω̄` (`Ω` bounded) with `sup_Ω φ = 1` is `≤ 1` on `Ω`. -/
theorem le_one_of_sSup {Ω : Set E} (hΩb : Bornology.IsBounded Ω) {φ : E → ℝ}
    (hφc : ContinuousOn φ (closure Ω)) (hsup : sSup (φ '' Ω) = 1) : ∀ x ∈ Ω, φ x ≤ 1 := by
  have hbdd : BddAbove (φ '' Ω) :=
    ((hΩb.isCompact_closure.image_of_continuousOn hφc).bddAbove).mono
      (image_mono subset_closure)
  intro x hx
  rw [← hsup]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- `HasW2pWeakDerivs` is unchanged by subtracting a constant (bounded `Ω`). -/
theorem hasW2pWeakDerivs_sub_const {Ω : Set E} (hΩb : Bornology.IsBounded Ω) {q : ℝ≥0∞}
    {φ : E → ℝ} {Dφ : Fin N → E → ℝ} {D2φ : Fin N → Fin N → E → ℝ}
    (h : HasW2pWeakDerivs Ω q φ Dφ D2φ) (m : ℝ) :
    HasW2pWeakDerivs Ω q (fun x => φ x - m) Dφ D2φ := by
  have h' := StrongMax.HasW2pWeakDerivs.add h
    (StrongMax.HasW2pWeakDerivs.const_mul (ParamDependence.hasW2pWeakDerivs_one hΩb h.1) (-m))
  refine PrincipalEigen.HasW2pWeakDerivs.congr_ae h' (Eventually.of_forall fun x => ?_)
    (fun i => Eventually.of_forall fun x => ?_) (fun i j => Eventually.of_forall fun x => ?_)
  · simp [sub_eq_add_neg]
  · simp
  · simp

/-- The data of a strong eigenfunction of (1.37) with `p^0 ≡ 0`, in the form used by
`ParamDependence.energy_of_neumann_eigen`. -/
theorem eigen_data {Ω : Set E} {c : E → ℝ} {d μ : ℝ} {φ : E → ℝ}
    (h : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) 0 φ (fun x => μ * φ x)) :
    ∃ (Dφ : Fin N → E → ℝ) (D2φ : Fin N → Fin N → E → ℝ),
      ContinuousOn φ (closure Ω) ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ) ∧
      (∀ i, ContinuousOn (Dφ i) (closure Ω)) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x) ∧
      ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = 0 := by
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, hL, hB⟩ := h
  refine ⟨Dφ, D2φ, hφc, hW, hDc, hL.mono fun x hx => ?_, fun x hx => ?_⟩
  · rw [← ParamDependence.strongOp_smul_one]
    exact hx
  · have := hB x hx
    simp only [PiLp.neg_apply, neg_mul, Finset.sum_neg_distrib, Pi.zero_apply, zero_mul,
      add_zero, neg_eq_zero] at this
    exact this

/-- **The equation of `u = φ − m`.** If `−dΔφ − cφ = μφ`, `n · ∇φ = 0`, then `u = φ − m`
solves `−Δu + λu = (μ + c̄)φ/d + λu`, `n · ∇u = 0`, for any `c̄ = c` in `Ω`. -/
theorem isObliqueStrongSolution_shift {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {c cb : E → ℝ} (hcb : EqOn cb c Ω) {d μ : ℝ} (hd : 0 < d)
    (lam m : ℝ) {φ : E → ℝ}
    (h : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) 0 φ (fun x => μ * φ x)) :
    IsObliqueStrongSolution Ω (fun _ => (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun _ => -lam) (fun x => -inwardUnitNormal Ω x) 0 (fun x => φ x - m)
      (fun x => (μ + cb x) * φ x / d + lam * (φ x - m)) := by
  obtain ⟨hφc, Dφ, D2φ, hW, hDc, hL, hB⟩ := h
  refine ⟨hφc.sub continuousOn_const, Dφ, D2φ,
    fun q hq hq' => hasW2pWeakDerivs_sub_const hΩb (hW q hq hq') m, hDc, ?_, fun x hx => ?_⟩
  · filter_upwards [hL, ae_restrict_mem hΩo.measurableSet] with x hx hxΩ
    simp only [ParamDependence.strongOp_smul_one] at hx ⊢
    have hS : ∑ i, D2φ i i x = -((μ + c x) * φ x) / d := by
      rw [eq_div_iff hd.ne']
      linear_combination -hx
    rw [hS, hcb hxΩ]
    ring
  · have := hB x hx
    simpa using this

/-- **`W^{2,q}` decay as `d → ∞`** (`q = r ≥ N + 3`). Let `φ_1(d)` be strong positive
eigenfunctions of (1.37) with `p^0 ≡ 0`, normalized by `sup_Ω φ_1(d) = 1`, with eigenvalues
`μ_1(d)` converging as `d → ∞`. Then for every choice of weak derivatives `Dφ(d)`, `D2φ(d)` in
`W^{2,r}(Ω)`: `‖φ_1(d) − ⨍φ_1(d)‖_{L^r} → 0`, `‖Dφ(d)‖_{L^r} → 0`, `‖D2φ(d)‖_{L^r} → 0`. -/
theorem tendsto_eLpNorm_of_witness (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) {c : E → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {μ1 : ℝ → ℝ} {φ1 : ℝ → E → ℝ} {L : ℝ} (hlim : Tendsto μ1 atTop (𝓝 L))
    (hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (φ1 d) (fun x => μ1 d * φ1 d x))
    (hpos : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, 0 < φ1 d x)
    (hsup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1)
    {r : ℝ} (hr : (N : ℝ) + 3 ≤ r) {Dφ : ℝ → Fin N → E → ℝ}
    {D2φ : ℝ → Fin N → Fin N → E → ℝ}
    (hW : ∀ d : ℝ, 0 < d → HasW2pWeakDerivs Ω (ENNReal.ofReal r) (φ1 d) (Dφ d) (D2φ d)) :
    Tendsto (fun d => eLpNorm (fun x => φ1 d x - ⨍ y in Ω, φ1 d y) (ENNReal.ofReal r)
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun d => eLpNorm (Dφ d i) (ENNReal.ofReal r) (volume.restrict Ω)) atTop
        (𝓝 0)) ∧
      ∀ i j, Tendsto (fun d => eLpNorm (D2φ d i j) (ENNReal.ofReal r) (volume.restrict Ω))
        atTop (𝓝 0) := by
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hne : Ω.Nonempty := hΩc.nonempty
  have hfin : volume Ω < ∞ := hΩb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hfin.ne
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hr0 : 0 < r := by linarith
  have hr2 : 2 ≤ r := by linarith
  have hr1 : 1 ≤ ENNReal.ofReal r := ENNReal.one_le_ofReal.2 (by linarith)
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c Ω := hK.continuousOn hα
  have hcb := ParamDependence.isBounded_image_of_holderOnWith hΩb hK
  obtain ⟨B, hB⟩ := hcb.exists_norm_le
  have hBc : ∀ x ∈ Ω, |c x| ≤ B := fun x hx => hB _ ⟨x, hx, rfl⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBc _ hne.some_mem)
  obtain ⟨cb, hcbc, hcbe⟩ := PrincipalEigen.exists_continuousOn_closure_of_holder
    (M := K) (α := α) (by exact_mod_cast hα) (f := c) (Ω := Ω) fun x hx y hy => by
      rw [← Real.dist_eq]; exact hK.dist_le hx hy
  obtain ⟨Bb, hBb⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hcbc
  set M := |L| + 1 with hM
  have hμb : ∀ᶠ d in atTop, |μ1 d| ≤ M := by
    filter_upwards [hlim.eventually (Metric.ball_mem_nhds L one_pos)] with d hd
    rw [Real.dist_eq] at hd
    have := abs_sub_abs_le_abs_sub (μ1 d) L
    rw [hM]
    linarith
  obtain ⟨CP, hCP, hPW⟩ := ParamDependence.exists_poincareWirtinger hΩ
  have hG := ParamDependence.neumannGreen_of_isSmoothConnectedDomain hΩ
  obtain ⟨lam, hlam, C, hC, hEst⟩ := exists_neumann_w2p_estimate hN hΩ hr
  set V := volume.real Ω with hVdef
  -- pointwise facts
  have hφc : ∀ d, 0 < d → ContinuousOn (φ1 d) (closure Ω) := fun d hd => (hφ1 d hd).1
  have hφle : ∀ d, 0 < d → ∀ x ∈ Ω, φ1 d x ≤ 1 := fun d hd =>
    le_one_of_sSup hΩb (hφc d hd) (hsup d hd)
  have hm : ∀ d, 0 < d → 0 ≤ ⨍ y in Ω, φ1 d y ∧ ⨍ y in Ω, φ1 d y ≤ 1 := fun d hd =>
    setAverage_mem_unit hΩo hΩb hne (fun x hx => (hpos d hd x hx).le) (hφle d hd)
  have hu1 : ∀ d, 0 < d → ∀ x ∈ Ω, |φ1 d x - ⨍ y in Ω, φ1 d y| ≤ 1 := fun d hd x hx => by
    have h1 := hpos d hd x hx
    have h2 := hφle d hd x hx
    obtain ⟨h3, h4⟩ := hm d hd
    rw [abs_le]
    constructor <;> linarith
  -- the `L²` bound
  have hI : ∀ᶠ d in atTop, ∫ x in Ω, (φ1 d x - ⨍ y in Ω, φ1 d y) ^ 2 ≤
      CP * ((B + M) * V) / d := by
    filter_upwards [hμb, eventually_gt_atTop 0] with d hμd hd
    obtain ⟨Ds, D2s, hφc', hWs, hDc, hL, hBn⟩ := eigen_data (hφ1 d hd)
    have hPWd := hPW (φ1 d) Ds D2s hWs hφc' hDc
    have hen := ParamDependence.energy_of_neumann_eigen hΩo hΩb hφc' hWs hDc hL hBn hcc hcb hG
    have hbd : ∫ x in Ω, (c x + μ1 d) * φ1 d x ^ 2 ≤ (B + M) * V := by
      have h := norm_setIntegral_le_of_norm_le_const hfin
        (f := fun x => (c x + μ1 d) * φ1 d x ^ 2) (C := B + M) fun x hx => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow]
          have h1 : |φ1 d x| ≤ 1 := by
            rw [abs_of_pos (hpos d hd x hx)]; exact hφle d hd x hx
          have h2 : |c x + μ1 d| ≤ B + M := (abs_add_le _ _).trans (add_le_add (hBc x hx) hμd)
          have h3 : |φ1 d x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
          calc |c x + μ1 d| * |φ1 d x| ^ 2 ≤ (B + M) * 1 :=
                mul_le_mul h2 h3 (by positivity) (by linarith [abs_nonneg (μ1 d)])
            _ = B + M := mul_one _
      exact (le_abs_self _).trans (by simpa using h)
    have hgrad : ∫ x in Ω, ∑ i, (Ds i x) ^ 2 ≤ (B + M) * V / d := by
      rw [le_div_iff₀ hd, mul_comm]
      linarith
    calc ∫ x in Ω, (φ1 d x - ⨍ y in Ω, φ1 d y) ^ 2 ≤ CP * ∫ x in Ω, ∑ i, (Ds i x) ^ 2 := hPWd
      _ ≤ CP * ((B + M) * V / d) := by gcongr
      _ = CP * ((B + M) * V) / d := by ring
  -- `‖u_d‖_{L^r} → 0`
  have hu : Tendsto (fun d => eLpNorm (fun x => φ1 d x - ⨍ y in Ω, φ1 d y) (ENNReal.ofReal r)
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have hup : Tendsto (fun d : ℝ => ENNReal.ofReal (CP * ((B + M) * V) / d) ^ (1 / r)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun d : ℝ => CP * ((B + M) * V) / d) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      have h3 := ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto 0).comp h2
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
      exact h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hI, eventually_gt_atTop 0] with d hId hd
    have hcu : ContinuousOn (fun x => φ1 d x - ⨍ y in Ω, φ1 d y) (closure Ω) :=
      (hφc d hd).sub continuousOn_const
    refine (eLpNorm_le_of_abs_le_one ((hcu.mono subset_closure).aestronglyMeasurable
      hΩo.measurableSet) ((ae_restrict_mem hΩo.measurableSet).mono fun x hx => hu1 d hd x hx)
      (ParamDependence.integrableOn_of_continuousOn_closure hΩb (hcu.pow 2)) hr2).trans ?_
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hId) (by positivity)
  -- the right-hand side `f_d`
  set f : ℝ → E → ℝ := fun d x =>
    (μ1 d + cb x) * φ1 d x / d + lam * (φ1 d x - ⨍ y in Ω, φ1 d y) with hf
  have hfc : ∀ d, 0 < d → ContinuousOn (f d) (closure Ω) := fun d hd =>
    (((continuousOn_const.add hcbc).mul (hφc d hd)).div_const d).add
      (continuousOn_const.mul ((hφc d hd).sub continuousOn_const))
  have hfL : Tendsto (fun d => eLpNorm (f d) (ENNReal.ofReal r) (volume.restrict Ω)) atTop
      (𝓝 0) := by
    set A : ℝ≥0∞ := volume.restrict Ω univ ^ (ENNReal.ofReal r).toReal⁻¹ with hA
    have hAt : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
    have hup1 : Tendsto (fun d : ℝ => A * ENNReal.ofReal ((M + Bb) / d)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℝ => (M + Bb) / d) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 := ENNReal.tendsto_ofReal h1
      rw [ENNReal.ofReal_zero] at h2
      simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hAt)
    have hup2 : Tendsto (fun d => ‖lam‖ₑ * eLpNorm (fun x => φ1 d x - ⨍ y in Ω, φ1 d y)
        (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hu (Or.inr eNorm_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by
      simpa using hup1.add hup2) (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hμb, eventually_gt_atTop 0] with d hμd hd
    set g1 : E → ℝ := fun x => (μ1 d + cb x) * φ1 d x / d with hg1
    set g2 : E → ℝ := fun x => φ1 d x - ⨍ y in Ω, φ1 d y with hg2
    have hg1m : AEStronglyMeasurable g1 (volume.restrict Ω) :=
      ((((continuousOn_const.add hcbc).mul (hφc d hd)).div_const d).mono
        subset_closure).aestronglyMeasurable hΩo.measurableSet
    have hg2m : AEStronglyMeasurable g2 (volume.restrict Ω) :=
      (((hφc d hd).sub continuousOn_const).mono subset_closure).aestronglyMeasurable
        hΩo.measurableSet
    have hfe : f d = g1 + lam • g2 := by
      funext x; simp [hf, hg1, hg2, smul_eq_mul]
    rw [hfe]
    refine (eLpNorm_add_le hr1).trans (add_le_add ?_ (by rw [eLpNorm_const_smul]))
    refine (eLpNorm_le_of_ae_bound hg1m ?_).trans le_rfl
    filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
    rw [hg1, Real.norm_eq_abs, abs_div, abs_of_pos hd, abs_mul]
    have h1 : |φ1 d x| ≤ 1 := by rw [abs_of_pos (hpos d hd x hx)]; exact hφle d hd x hx
    have h2 : |μ1 d + cb x| ≤ M + Bb :=
      (abs_add_le _ _).trans (add_le_add hμd (by simpa using hBb x (subset_closure hx)))
    have hMB : 0 ≤ M + Bb := (abs_nonneg _).trans h2
    gcongr
    calc |μ1 d + cb x| * |φ1 d x| ≤ (M + Bb) * 1 := mul_le_mul h2 h1 (abs_nonneg _) hMB
      _ = M + Bb := mul_one _
  -- the estimate
  have hfinal : ∀ {G : ℝ → E → ℝ}, (∀ᶠ d in atTop, eLpNorm (G d) (ENNReal.ofReal r)
      (volume.restrict Ω) ≤ C * eLpNorm (f d) (ENNReal.ofReal r) (volume.restrict Ω)) →
      Tendsto (fun d => eLpNorm (G d) (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0) := by
    intro G hG'
    have h := ENNReal.Tendsto.const_mul hfL (Or.inr hC)
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => zero_le) hG'
  have hEd : ∀ d : ℝ, 0 < d → _ := fun d hd => hEst _ (f d) (hfc d hd)
    (isObliqueStrongSolution_shift hΩo hΩb hcbe hd lam (⨍ y in Ω, φ1 d y) (hφ1 d hd))
    (Dφ d) (D2φ d) (hasW2pWeakDerivs_sub_const hΩb (hW d hd) _)
  refine ⟨hu, fun i => hfinal ?_, fun i j => hfinal ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (hEd d hd).2.1 i
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (hEd d hd).1 i j

end ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit

end
