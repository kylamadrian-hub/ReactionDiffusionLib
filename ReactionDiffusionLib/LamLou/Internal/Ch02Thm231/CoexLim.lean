/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.CoexRep
import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.Strict
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer

/-!
# Theorem 2.3.1: limits of coexistence states (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), compactness of coexistence states, second part.

* `norm_toLp_sub_le`: an `L^q` bound by the supremum on `Ω̄ × [0, 1]`;
* `T1Data.false_of_small`: a coexistence state with `u + v ≤ ũ − κ` (`κ > 0`) on
  `Ω̄ × [0, 1]` is impossible (`λ(d₁, m − u − v) ≤ λ(d₁, c + λ₁) − κ = −κ < 0`, but it is `0`);
* `T1Data.lim_cases`: a nonnegative `W`, continuous on `Ω̄ × [0, 1]`, with
  `W = R_Y((m − W + 1) W)` (resolvent at `d₁`) is `ũ` or `0` on `Ω̄ × [0, 1]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.false_of_small`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.lim_cases`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2
open scoped ENNReal NNReal BoundedContinuousFunction

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E}

/-- **`L^q` bound by the supremum on `Ω̄ × [0, 1]`.** -/
theorem norm_toLp_sub_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))] (hΩo : IsOpen Ω) {F G : E × ℝ → ℝ}
    (hF : MemLp F p (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hG : MemLp G p (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {S : ℝ} (hS : 0 ≤ S)
    (hle : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |F X - G X| ≤ S) :
    ‖hF.toLp F - hG.toLp G‖ ≤
      (measureUnivNNReal (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) : ℝ) ^ p.toReal⁻¹ * S := by
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  rw [← MemLp.toLp_sub]
  refine (Lp.norm_le_of_ae_bound hS ?_).trans_eq (by simp)
  filter_upwards [(hF.sub hG).coeFn_toLp, ae_restrict_mem hQm] with X hX hXQ
  rw [hX, Pi.sub_apply, Real.norm_eq_abs]
  exact hle X ⟨subset_closure hXQ.1, Ioc_subset_Icc_self hXQ.2⟩

namespace T1Data

variable (D : T1Data Ω)

/-- `λ(d₁, c + λ(d₁, c)) = 0`. -/
theorem isTauEig_qi : IsTauEig Ω 1 D.d₁ (fun X => D.c X + D.lam D.d₁) 0 := by
  have h := isTauEig_add_const (k := D.lam D.d₁) (c' := fun X => D.c X + D.lam D.d₁)
    (fun _ => rfl) (D.hlam D.d₁ D.hd₁)
  rwa [sub_self] at h

/-- **Small coexistence states are impossible.** -/
theorem false_of_small (hΩ : IsSmoothConnectedDomain Ω) {d₂ : ℝ} (hd₂ : 0 < d₂)
    {U V : E × ℝ → ℝ} (h : IsCoexPair Ω D.d₁ d₂ D.m U V) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, U X + V X ≤ D.η * D.φ X - κ) : False := by
  have e1 := (h.isTauEig_zero hΩ D.hd₁ hd₂ D.m_cont D.m_per).1
  obtain ⟨cU, cV, pU, pV, -⟩ := h
  have hsub : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  have hle := isTauEig_le_sub_of_potential hΩ (c₁ := fun X => D.c X + D.lam D.d₁)
    (c₂ := fun X => D.m X - U X - V X) ((D.hc.add continuousOn_const).mono hsub)
    (((D.m_cont.sub cU).sub cV).mono hsub) (fun x _ t => by simp only [D.hcper])
    (fun x _ t => by simp only [D.m_per, pU, pV]) one_pos D.hd₁ D.isTauEig_qi e1
    (κ := κ) (fun X hX => by
      have := hs X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
      simp only [m]
      linarith)
  linarith

/-- **Limits of coexistence states**: a nonnegative `W` with `W = R_Y((m − W + 1) W)` on
`Ω̄ × [0, 1]` is `ũ` or `0` there. -/
theorem lim_cases (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω)
    [Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3))]
    {R0 B : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
    {RY : Lp ℝ (ENNReal.ofReal ((N : ℝ) + 3)) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
      (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}
    (hspec : ResSpec Ω D.d₁ 1 ((N : ℝ) + 3) R0 B RY) {W : E × ℝ → ℝ}
    (hWc : ContinuousOn W (closure Ω ×ˢ Icc 0 1))
    (hWn : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ W X)
    (hm : MemLp (fun X => (D.m X - W X + 1) * W X) (ENNReal.ofReal ((N : ℝ) + 3))
      (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)))
    (hrep : ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY (hm.toLp _) X = W X) :
    (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, W X = D.η * D.φ X) ∨
      ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, W X = 0 := by
  have hN0 : 0 < N := hN
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, -, hRY, -⟩ := hspec (hm.toLp _)
  have huW : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, u X = W X := fun X hX => by
    rw [← hRY ⟨X, hX⟩, hrep ⟨X, hX⟩]
  have hcK : ContinuousOn (fun X => D.m X - W X) (closure Ω ×ˢ Icc 0 1) :=
    (D.m_cont.mono (prod_mono subset_rfl (subset_univ _))).sub hWc
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      hm.toLp _ X - (D.d₁ - D.d₁) * ∑ i, uxx i i X =
        (fun _ => (0 : ℝ)) X + ((fun X => D.m X - W X) X - -1) * u X := by
    filter_upwards [hm.coeFn_toLp, ae_restrict_mem hQm] with X hX hXQ
    rw [hX, huW X (hQK hXQ)]
    ring
  have hcls := isPerNeumannSol_diffusion hus hW hequ hF
  have hper := periodic_of_continuous hN0 hΩ hcK hq1 D.hd₁ (f := fun _ => 0)
    continuousOn_const hcls
  have hucK : ContinuousOn u (closure Ω ×ˢ Icc 0 1) := hus.1
  have hp01 := Ch02Qual.eq_one_closure hucK hper.2.2.2
  set Wp := perIco u with hWpdef
  have hWpeq : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, Wp X = u X := perIco_eq hp01
  have hWps : IsPeriodicParabolicStrongSolution Ω 1 (constA N D.d₁) 0
      (fun X => D.m X - Wp X) (fun X => -inwardUnitNormal Ω X.1) 0 Wp (fun _ => 0) := by
    have h1 := isPeriodicStrong_congr_eqOn hΩo zero_le_one hper
      (fun X hX => (hWpeq X hX).symm) (fun _ _ => rfl)
    refine Ch02Thm232.isPeriodicStrong_congr_c (fun X hX => ?_) h1 hΩo
    rw [hWpeq X (hQK hX), huW X (hQK hX)]
  have hWpc : ContinuousOn Wp (closure Ω ×ˢ univ) := continuousOn_perIco hucK hp01
  have hWpn : ∀ X ∈ closure Ω ×ˢ univ, 0 ≤ Wp X := fun X hX => by
    have hm' := toIcoMod_mem_Ico one_pos (0 : ℝ) X.2
    have hmem : (X.1, toIcoMod one_pos 0 X.2) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hX.1, hm'.1, by linarith [hm'.2]⟩
    change 0 ≤ u (X.1, toIcoMod one_pos 0 X.2)
    rw [huW _ hmem]
    exact hWn _ hmem
  by_cases hz : ∃ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, Wp X ≠ 0
  · left
    intro X hX
    rw [← huW X hX, ← hWpeq X hX]
    exact D.eq_u_of_periodic hN hΩ hWpc (perIco_add_one u) hWpn hz hWps X hX
  · right
    push Not at hz
    intro X hX
    rw [← huW X hX, ← hWpeq X hX]
    exact hz X hX

end T1Data

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
