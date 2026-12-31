/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ResCompact
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.PerBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.Assembly
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.MulOp
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Smoothness of `d ↦ λ₁(d, c)` (internal)

For a smooth connected domain `Ω`, a potential `c` continuous on
`Ω̄ × [0, 1]` and `lam d` the periodic Neumann principal eigenvalue
(`IsPeriodicParabolicPrincipalEigenvalue`, `T = 1`, `a = d I`, `b = 0`, `p = −ν_in`, `p⁰ = 0`)
for every `d > 0`, the function `lam` is `C^n` at every `d₀ > 0`, for every `n`
(`contDiffAt_lam`). This is `contDiffAt_eigen_of_pertRes` with `X = L_q(Ω × (0, 1])`,
`q = N + 3`, `k = 1`, `R₀, B, R_Y` from `exists_resolvent_ops_compact` at `d₀`, `σ = id`,
`A = M_c` (`mulOp`):

* `φ₀` the class of the principal eigenfunction `φ₁` at `d₀`; the resolvent equation by
  uniqueness in the class `IsPerNeumannSol`;
* simplicity in resolvent form from item 1 (the kernel and range conditions give periodic strong
  solutions by the bootstrap `strongSol_all_of_isPerNeumannSol`, since the right sides are
  continuous);
* `P` the ball around `φ₁` in `Ω̄ × [0, 1] →ᵇ ℝ` of radius `min φ₁ > 0` (positive functions);
* `hid` from item 4 at `d`: the `g`-equation makes `u = R₀ g` a positive periodic strong
  eigenfunction at diffusion `d` (`isPerNeumannSol_diffusion`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.isPerNeumannSol_diffusion`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.contDiffAt_lam`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **Changing the diffusion coefficient.** A solution in the class at `d₀` with explicit
witnesses solves the class problem at `d` with right side `g − (d − d₀) Δu`. -/
theorem isPerNeumannSol_diffusion {d₀ d k q : ℝ} {g F u ut : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {ux : Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {uxx : Fin N → Fin N → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : IsPerNeumannSol Ω d₀ k q g u)
    (hW : IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
      (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)))
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      ut X - d₀ * ∑ i, uxx i i X + k * u X = g X)
    (hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      g X - (d - d₀) * ∑ i, uxx i i X = F X) :
    IsPerNeumannSol Ω d k q F u := by
  refine ⟨h.1, h.2.1, ⟨ut, ux, uxx, hW, ?_⟩, h.2.2.2⟩
  filter_upwards [heq, hF] with X h1 h2
  rw [sum_constA_mul, ← h2, ← h1]
  simp only [Pi.zero_apply, PiLp.zero_apply, zero_mul, Finset.sum_const_zero]
  ring

/-- A function continuous on `Ω̄ × [0, 1]` is a.e.-strongly measurable and in every `L_r` on
`Ω × (0, 1]`. -/
theorem memLp_of_continuousOn_K (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 1)) :
    AEStronglyMeasurable F (volume.restrict (Ω ×ˢ Ioc 0 1)) ∧
      ∀ r : ℝ≥0∞, MemLp F r (volume.restrict (Ω ×ˢ Ioc 0 1)) := by
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hfin : volume (Ω ×ˢ Ioc (0 : ℝ) 1) ≠ ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by simp)
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 hfin
  have hm : AEStronglyMeasurable F (volume.restrict (Ω ×ˢ Ioc 0 1)) :=
    (hF.mono hQK).aestronglyMeasurable hQm
  obtain ⟨M, hM⟩ := (hΩb.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hF
  refine ⟨hm, fun r => MemLp.of_bound hm M ?_⟩
  filter_upwards [ae_restrict_mem hQm] with X hX
  exact hM X (hQK hX)

/-- Basic facts on a smooth connected domain. -/
theorem smoothConnected_facts (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) :
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty := by
  obtain ⟨κ, K, δ, θ, lam', Λ, k', β, γ, -, -, -, hS⟩ :=
    exists_evolSetting_const hN hΩ one_pos 1
  have S := hS ((N : ℝ) + 3) 1 (by linarith) one_pos
  have h := hΩ
  rw [TauCeti.PDE.isSmoothConnectedDomain_def] at h
  exact ⟨S.hΩ, S.hΩb, h.2.nonempty⟩

/-- The specification of the resolvent operators at `d₀` (`exists_resolvent_ops`, without the
bounds). -/
@[expose] def ResSpec (Ω : Set (EuclideanSpace ℝ (Fin N))) (d₀ k q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] (R0 B : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1)) →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) (RY : Lp ℝ
            (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ] (↥(closure Ω ×ˢ Icc (0
                : ℝ) 1) →ᵇ ℝ)) : Prop :=
  ∀ g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
  ∃ (u ut : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) (ux : Fin N → (EuclideanSpace ℝ (Fin N) × ℝ → ℝ))
      (uxx : Fin N → Fin N → (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)),
    IsPerNeumannSol Ω d₀ k q g u ∧
    IsW21pSobolev q (Ω ×ˢ Ioc 0 1) (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
      (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
    (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)), ut X - d₀ * ∑ i, uxx i i X + k * u X = g X) ∧
    (R0 g : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] u ∧ (∀ X
        : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X) ∧
    (B g : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] fun X =>
        ∑ i, uxx i i X

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {R0 B : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω
    ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
  {RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ] (↥(closure Ω ×ˢ Icc (0
      : ℝ) 1) →ᵇ ℝ)}

/-- **Identification of `R₀ h`** with any solution in the class with right side `h`. -/
theorem ResSpec.rep (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ k : ℝ}
    (hd₀ : 0 < d₀) (hk : 0 < k) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ k q R0 B RY)
    (h : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {r : ℝ} {F u :
        (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hr : (N : ℝ) + 1 ≤ r) (hu : IsPerNeumannSol Ω d₀ k r F
            u)
    (hF : F =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] h) :
    (R0 h : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] u ∧ ∀ X
        : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY h X = u X := by
  obtain ⟨hΩo, -, -⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  obtain ⟨u', -, -, -, hs', -, -, hR0, hRY, -⟩ := hspec h
  have hE := hs'.eqOn hN hΩ hd₀ hk hq1 hr hu hF.symm
  refine ⟨?_, fun X => (hRY X).trans (hE X X.2)⟩
  filter_upwards [hR0, ae_restrict_mem hQm] with X h1 hX
  rw [h1, hE X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩]

omit [Fact (1 ≤ ENNReal.ofReal q)] in
/-- **Bootstrap to a Lam–Lou periodic strong solution** for a continuous right side. -/
theorem periodic_of_continuous (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {c : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hq1 : (N
        : ℝ) + 1 ≤ q) {d : ℝ}
    (hd : 0 < d) {f u : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hf : ContinuousOn f (closure Ω ×ˢ Icc
        0 1))
    (hu : IsPerNeumannSol Ω d 1 q (fun X => f X + (c X - -1) * u X) u) :
    LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d) 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 u f := by
  obtain ⟨hΩo, hΩb, -⟩ := smoothConnected_facts hN hΩ
  have hFc : ContinuousOn (fun X => f X + (c X - -1) * u X) (closure Ω ×ˢ Icc 0 1) :=
    hf.add ((hc.sub continuousOn_const).mul hu.1)
  have hL := memLp_of_continuousOn_K hΩo hΩb hFc
  exact periodic_of_isPerNeumannSol hu
    (strongSol_all_of_isPerNeumannSol hN hΩ hd one_pos hq1 hu hL.1 fun r _ => hL.2 _)

/-- **The resolvent equation for the principal eigenfunction.** -/
theorem ResSpec.eigen_eq (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ 1 q R0 B RY) {c : (EuclideanSpace
        ℝ (Fin N) × ℝ → ℝ)}
    (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {lam0 : ℝ} {φ1 : (EuclideanSpace ℝ
        (Fin N) × ℝ → ℝ)} (hφL : MemLp φ1 (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hφs : LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 φ1
          (fun X => lam0 * φ1 X)) :
    hφL.toLp φ1 - R0 ((lam0 + 1) • hφL.toLp φ1 + mulOp _ _ hcm (hφL.toLp φ1)) = 0 ∧
      ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY ((lam0 + 1) • hφL.toLp φ1 + mulOp _ _ hcm (hφL.toLp
          φ1)) X = φ1 X := by
  obtain ⟨hΩo, -, -⟩ := smoothConnected_facts hN hΩ
  have hφ1cls : IsPerNeumannSol Ω d₀ 1 q (fun X => lam0 * φ1 X + (c X - -1) * φ1 X) φ1 :=
    isPerNeumannSol_of_periodic (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith) hΩo hφs
  have hh0ae : (fun X => lam0 * φ1 X + (c X - -1) * φ1 X) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))]
      ((lam0 + 1) • hφL.toLp φ1 + mulOp _ _ hcm (hφL.toLp φ1) : Lp ℝ (ENNReal.ofReal q)
          (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) := by
    filter_upwards [Lp.coeFn_add ((lam0 + 1) • hφL.toLp φ1) (mulOp _ _ hcm (hφL.toLp φ1)),
      Lp.coeFn_smul (lam0 + 1) (hφL.toLp φ1), coeFn_mulOp hcm (hφL.toLp φ1),
      hφL.coeFn_toLp] with X e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]
    ring
  obtain ⟨hR00, hRY0⟩ := hspec.rep hN hΩ hd₀ one_pos hq1 _ hq1 hφ1cls hh0ae
  exact ⟨sub_eq_zero.2 (Lp.ext (hφL.coeFn_toLp.trans hR00.symm)), hRY0⟩

/-- **Geometric simplicity in resolvent form.** -/
theorem ResSpec.ker (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ 1 q R0 B RY) {c : (EuclideanSpace
        ℝ (Fin N) × ℝ → ℝ)}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1))) {lam0 : ℝ}
    {φ1 : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hφL : MemLp φ1 (ENNReal.ofReal q) (volume.restrict
        (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hsimp : ∀ φ : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ), LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 φ
          (fun X => lam0 * φ X) →
      ∃ t : ℝ, ∀ X ∈ closure Ω ×ˢ Icc 0 1, φ X = t * φ1 X) :
    ∀ w, w - R0 ((lam0 + 1) • w + mulOp _ _ hcm w) = 0 → ∃ t : ℝ, w = t • hφL.toLp φ1 := by
  obtain ⟨hΩo, -, -⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  intro w hw
  have hw' := sub_eq_zero.1 hw
  obtain ⟨u, -, -, -, hs, -, -, hR0, -, -⟩ := hspec ((lam0 + 1) • w + mulOp _ _ hcm w)
  have hwu : (w : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] u
      := by rw [hw']; exact hR0
  have hsrc : ((lam0 + 1) • w + mulOp _ _ hcm w : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ
      Ioc (0 : ℝ) 1))) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))]
      fun X => lam0 * u X + (c X - -1) * u X := by
    filter_upwards [Lp.coeFn_add ((lam0 + 1) • w) (mulOp _ _ hcm w), Lp.coeFn_smul (lam0 + 1) w,
      coeFn_mulOp hcm w, hwu] with X e1 e2 e3 e4
    rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, smul_eq_mul]
    ring
  have hper := periodic_of_continuous hN hΩ hc hq1 hd₀ (continuousOn_const.mul hs.1)
    (hs.congr_src hsrc)
  obtain ⟨t, ht⟩ := hsimp u hper
  refine ⟨t, Lp.ext ?_⟩
  filter_upwards [hwu, Lp.coeFn_smul t (hφL.toLp φ1), hφL.coeFn_toLp, ae_restrict_mem hQm]
    with X e1 e2 e3 hX
  rw [e1, e2, Pi.smul_apply, e3, smul_eq_mul,
    ht X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩]

/-- **Algebraic simplicity in resolvent form.** -/
theorem ResSpec.range (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ 1 q R0 B RY) {c : (EuclideanSpace
        ℝ (Fin N) × ℝ → ℝ)}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1))) {lam0 : ℝ}
    {φ1 : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hφc : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1))
    (hφL : MemLp φ1 (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (halg : ¬ ∃ ψ : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ), LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 ψ
          (fun X => lam0 * ψ X + φ1 X)) :
    ∀ w, w - R0 ((lam0 + 1) • w + mulOp _ _ hcm w) ≠ R0 (hφL.toLp φ1) := by
  intro w hw
  have hw' : w = R0 ((lam0 + 1) • w + mulOp _ _ hcm w + hφL.toLp φ1) := by
    rw [map_add, ← hw]; abel
  obtain ⟨u, -, -, -, hs, -, -, hR0, -, -⟩ :=
    hspec ((lam0 + 1) • w + mulOp _ _ hcm w + hφL.toLp φ1)
  have hwu : (w : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] u
      := by rw [hw']; exact hR0
  have hsrc : ((lam0 + 1) • w + mulOp _ _ hcm w + hφL.toLp φ1 : Lp ℝ (ENNReal.ofReal q)
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) =ᵐ[(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))]
      fun X => (lam0 * u X + φ1 X) + (c X - -1) * u X := by
    filter_upwards [Lp.coeFn_add ((lam0 + 1) • w + mulOp _ _ hcm w) (hφL.toLp φ1),
      Lp.coeFn_add ((lam0 + 1) • w) (mulOp _ _ hcm w), Lp.coeFn_smul (lam0 + 1) w,
      coeFn_mulOp hcm w, hwu, hφL.coeFn_toLp] with X e0 e1 e2 e3 e4 e5
    rw [e0, Pi.add_apply, e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, smul_eq_mul]
    ring
  exact halg ⟨u, periodic_of_continuous hN hΩ hc hq1 hd₀
    ((continuousOn_const.mul hs.1).add hφc) (hs.congr_src hsrc)⟩

omit [Fact (1 ≤ ENNReal.ofReal q)] in
/-- **The class of a positive function is nonzero.** -/
theorem toLp_ne_zero_of_pos (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {φ1 : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hφL : MemLp φ1 (ENNReal.ofReal q) (volume.restrict
        (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ1 X) : hφL.toLp φ1 ≠ 0 := by
  obtain ⟨hΩo, -, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  intro h
  have h1 : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)), False := by
    filter_upwards [hφL.coeFn_toLp, Lp.coeFn_zero (E := ℝ) (p := ENNReal.ofReal q)
      (μ := (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))), ae_restrict_mem hQm] with X e1 e2 hX
    have e3 : (hφL.toLp φ1 : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)) X = 0 := by rw [h]; exact e2
    rw [e1] at e3
    exact (hφpos X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩).ne' e3
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at h1
  have hpos : 0 < volume (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hΩo.prod isOpen_Ioo).measure_pos volume ⟨(x₁, 1 / 2), hx₁, by norm_num, by norm_num⟩
  have := measure_mono (μ := volume) (prod_mono subset_rfl Ioo_subset_Ioc_self :
    Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ Ω ×ˢ Ioc 0 1)
  rw [h1] at this
  exact hpos.ne' (le_antisymm this zero_le)

/-- **The identification `hid`.** -/
theorem ResSpec.hid (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hd₀ : 0 < d₀) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ 1 q R0 B RY) {c : (EuclideanSpace
        ℝ (Fin N) × ℝ → ℝ)}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1))) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {P : Set (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)} (hP : ∀ f ∈ P, ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ)
        1), 0 < f X) :
    ∀ᶠ s in 𝓝 d₀, ∀ (μ : ℝ) (g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))),
      g - (id s - d₀) • B g = (μ + 1) • R0 g + (fun _ : ℝ => mulOp _ _ hcm) s (R0 g) →
      RY g ∈ P → lam s = μ := by
  obtain ⟨-, -, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  filter_upwards [Ioi_mem_nhds hd₀] with s hs' μ g hg hgP
  have hs : 0 < s := hs'
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, hR0, hRY, hB⟩ := hspec g
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)), g X - (s - d₀) * ∑ i, uxx i i X = μ * u X
      + (c X - -1) * u X := by
    filter_upwards [Lp.coeFn_sub g ((s - d₀) • B g), Lp.coeFn_smul (s - d₀) (B g), hB,
      Lp.coeFn_add ((μ + 1) • R0 g) (mulOp _ _ hcm (R0 g)), Lp.coeFn_smul (μ + 1) (R0 g),
      coeFn_mulOp hcm (R0 g), hR0] with X e1 e2 e3 e4 e5 e6 e7
    have h := congrFun (congrArg (fun f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1)) => (f : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ))) hg) X
    simp only [id] at h
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e4 e5
    linear_combination -e1 + e2 + (s - d₀) * e3 + h + e4 + e5 + e6 + (μ + 1 + c X) * e7
  have hcls : IsPerNeumannSol Ω s 1 q (fun X => μ * u X + (c X - -1) * u X) u :=
    isPerNeumannSol_diffusion hus hW hequ hF
  have hper := periodic_of_continuous hN hΩ hc hq1 hs (f := fun X => μ * u X)
    (continuousOn_const.mul hus.1) hcls
  obtain ⟨-, -, -, -, -, -, h4⟩ := hlam s hs
  have hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X := fun X hX => by
    rw [← hRY ⟨X, hX⟩]; exact hP _ hgP ⟨X, hX⟩
  exact (h4 μ u hper (fun X hX => (hpos X hX).le)
    ⟨(x₁, 1), ⟨hx₁, zero_lt_one, le_rfl⟩,
      (hpos _ ⟨subset_closure hx₁, zero_le_one, le_rfl⟩).ne'⟩).symm

/-- **`d ↦ λ₁(d, c)` is `C^n` at every `d₀ > 0`** (see the module docstring), for `n ≠ 0`. -/
theorem contDiffAt_lam_of_ne_zero (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {c : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {lam : ℝ
        → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) {n : WithTop ℕ∞} (hn : n ≠ 0) : ContDiffAt ℝ n lam d₀ := by
  have hq : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  have : Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3)) :=
    ⟨ENNReal.one_le_ofReal.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])⟩
  obtain ⟨hΩo, hΩb, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, D, -, -, R0, B, RY, hR0c, hsp⟩ := exists_resolvent_ops_compact hN hΩ hd₀ one_pos hq
  have hspec : ResSpec Ω d₀ 1 ((N : ℝ) + 3) R0 B RY := fun g => by
    obtain ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6, -⟩ := hsp g
    exact ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6⟩
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  have hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) := memLp_top_of_continuousOn hKc hc
      hQm hQK
  obtain ⟨φ1, hφs, hφpos, hsimp, halg, -, -⟩ := hlam d₀ hd₀
  have hφc : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφs.2.1.1
  have hφL := (memLp_of_continuousOn_K hΩo hΩb hφc).2 (ENNReal.ofReal ((N : ℝ) + 3))
  obtain ⟨heq, hRY0⟩ := hspec.eigen_eq hN hΩ hd₀ hq1 hcm hφL hφs
  have hne := toLp_ne_zero_of_pos hN hΩ hφL hφpos
  obtain ⟨g₁, -, hg₁⟩ := exists_dual_vector ℝ (hφL.toLp φ1) (norm_ne_zero_iff.2 hne)
  have hnorm : (‖hφL.toLp φ1‖⁻¹ • g₁) (hφL.toLp φ1) = 1 := by
    rw [smul_apply, hg₁, smul_eq_mul, RCLike.ofReal_real_eq_id, id,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  -- the neighbourhood of positive functions
  obtain ⟨X₀, hX₀, hmin⟩ := hKc.exists_isMinOn ⟨(x₁, 1), subset_closure hx₁, zero_le_one, le_rfl⟩
    hφc
  have hm0 : 0 < φ1 X₀ := hφpos X₀ hX₀
  set f0 := RY ((lam d₀ + 1) • hφL.toLp φ1 + mulOp _ _ hcm (hφL.toLp φ1)) with hf0
  have hP : ∀ f ∈ Metric.ball f0 (φ1 X₀), ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), 0 < f X := by
    intro f hf X
    have h1 : dist (f X) (f0 X) < φ1 X₀ :=
      (BoundedContinuousFunction.dist_coe_le_dist X).trans_lt hf
    rw [hf0, hRY0 X, Real.dist_eq] at h1
    have h2 : φ1 X₀ ≤ φ1 X := hmin X.2
    linarith [neg_abs_le (f X - φ1 X)]
  exact (contDiffAt_eigen_of_pertRes hR0c RY (σ := id) (A := fun _ => mulOp _ _ hcm)
    (s0 := d₀) (d0 := d₀) rfl hn contDiffAt_id contDiffAt_const heq hnorm
    (hspec.ker hN hΩ hd₀ hq1 hc hcm hφL hsimp) (hspec.range hN hΩ hd₀ hq1 hc hcm hφc hφL halg)
    (Metric.ball_mem_nhds f0 hm0) (hspec.hid hN hΩ hd₀ hq1 hc hcm hlam hP)).1

/-- **`d ↦ λ₁(d, c)` is `C^n` on `(0, ∞)`, for every `n`.** -/
theorem contDiffAt_lam (hN : 0 < N) (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω)
    {c : (EuclideanSpace ℝ (Fin N) × ℝ → ℝ)} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {lam : ℝ
        → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) (n : WithTop ℕ∞) : ContDiffAt ℝ n lam d₀ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact (contDiffAt_lam_of_ne_zero hN hΩ hc hlam hd₀ one_ne_zero).of_le zero_le
  · exact contDiffAt_lam_of_ne_zero hN hΩ hc hlam hd₀ hn

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
